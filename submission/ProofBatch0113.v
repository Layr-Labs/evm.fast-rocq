From Candidate Require Import ProofBatch0094 ProofBatch0092 ProofBatch0093 ProofBatch0095 ProofBatch0112 ProofBatch0105 ProofBatch0089 ProofBatch0054 ProofBatch0083 ProofBatch0000 ProofBatch0035 ProofBatch0091 ProofBatch0016 ProofBatch0004 ProofBatch0081 ProofBatch0082 ProofBatch0053 ProofBatch0080 ProofBatch0022 ProofBatch0007 ProofBatch0042 ProofBatch0014 ProofBatch0015 ProofBatch0057 ProofBatch0084 ProofBatch0102 ProofBatch0009 ProofBatch0071 ProofBatch0066 ProofBatch0043 ProofBatch0062 ProofBatch0077 ProofBatch0018 ProofBatch0063 ProofBatch0023 ProofBatch0013 ProofBatch0098 ProofBatch0079 ProofBatch0073 ProofBatch0101 ProofBatch0096 ProofBatch0100 ProofBatch0047 ProofBatch0075 ProofBatch0044 ProofBatch0086 ProofBatch0060 ProofBatch0055 ProofBatch0024 ProofBatch0065 ProofBatch0061 ProofBatch0005 ProofBatch0059 ProofBatch0052 ProofBatch0028 ProofBatch0072 ProofBatch0036 ProofBatch0056 ProofBatch0046 ProofBatch0070 ProofBatch0003 ProofBatch0027 ProofBatch0001 ProofBatch0067 ProofBatch0006 ProofBatch0078 ProofBatch0099 ProofBatch0097 ProofBatch0020 ProofBatch0026 ProofBatch0012 ProofBatch0045 ProofBatch0108 ProofBatch0041 ProofBatch0011 ProofBatch0058 ProofBatch0103 ProofBatch0019 ProofBatch0090 ProofBatch0109 ProofBatch0110 ProofBatch0034 ProofBatch0107 ProofBatch0088 ProofBatch0033 ProofBatch0064 ProofBatch0030 ProofBatch0076 ProofBatch0037 ProofBatch0104 ProofBatch0085 ProofBatch0111 ProofBatch0074.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.

Module Qdra.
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
Import QlL QFS Qbax QaAp Qh6 QS1 QsK Qt9 QaNq Qamq Qdq9 QcSS QbyR Qcyb Qrq Qas QIJ QT Qap QamV QyY QaU QZ Qip QaK Qts QaE QpV QQ QaS QbO Qo6 Qai QJ Qaa QaQ QN QG.
Import QaTQ.
Import QawR.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Theorem selfbalance_log_step input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
selfbalance_ready s bs tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Ready
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live) ((Res & Pack) & Clear & Capacity).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
destruct(Ready ev E)as(cm & target & Lim & Msg & Tgt & TK).
destruct(selfbalance_dispatch_placed_cache input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak ws item kb
D Root Site U P Time Floor Order N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo (conj X(conj C(fun addr _=>eq_refl))) Ix L Fetch Call Work Placed Prefix)as(Pt & Ct).
destruct(selfbalance_dispatch_packet input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak
D Root Site U P Time Floor Order N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo (conj X(conj C(fun addr _=>eq_refl))) Ix L Buf Fetch Call)as(((Xt & _) & _) & _).
pose proof(proj1(proj1 Xt))as(Et & _).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
preserves_regions s t bs tx msg fence first /\memory t x=memory s x).
{ intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp x (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(selfbalance_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak x
D Root Site U P Time Floor Order N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo (conj X(conj C(fun addr _=>eq_refl))) Ix L Fetch Call
(conj Cls(conj Unt(conj Rx Skip))) Hand Cell). }
pose proof(packet_headers_preserved s t ev rec Fr Full (fun x A H=>proj2(Keep x A H)))as Stable.
assert(Transfer:preserves_regions s t bs tx msg fence first).
{ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
refine(proj1(Keep (ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- rewrite Off by lia;lia. }
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full (fun x A H=>proj2(Keep x A H))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns data (8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
- destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec (or_introl eq_refl) _ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(other & Ro & O);exact(proj2(O ev rec (or_introl eq_refl) _ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(items & Rows & Apart).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact(selfbalance_dispatch_rows input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first (n2w 0) address lo items
D Root Site U P Time Floor Order Before After N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo (conj X(conj C(fun addr _=>eq_refl))) Ix L Rows Fetch Call).
+ intros r I b len c z Alloc Seg;exact(Apart r I b len c z (Stable b len Alloc) Seg).
- intros e Ae (w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q (proj1 Ct) Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj (proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qdra.

Module Qdrb.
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
Import QlL QcA QFS Qbax QaAp Qh6 QS1 Qt9 QaNq Qamq Qrq Qbpo QbLD Qas QIJ QY QT QL1 Qap QamV QyY QaU QZ Qip QaK QaE QpV QQ QaS QcW QbO Qo6 Qai QJ Qaa QaQ QN QG QaJ Qgz.
Import QaTQ.
Import QawR.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Theorem tstore_log_step input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Fields Key Kpl PL Layout ((Res & Pack) & Clear & Capacity).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
assert(FloorT:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(items & Rows & Apart).
destruct(tstore_dispatch_rows input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower first (n2w 0) address lo items
D M Base Root Site Cut U P After Fr Gap Lo (proj1(proj1 X)) FloorT Rows Fetch Call)as(RowsT & _ & _ & _ & Et & _).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
(exists w q,live_cache s w q /\live_cache t w q) /\preserves_regions s t bs tx msg fence first /\memory t x=memory s x).
{ intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp x (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x
D M Base Root Site Cut U P After Fr Gap Lo (proj1(proj1 X)) Fields Key Kpl PL Layout Fetch Call
(conj Cls(conj Unt(conj Rx Skip))) Hand Cell). }
pose proof(packet_headers_preserved s t ev rec Fr Full (fun x A H=>proj2(proj2(Keep x A H))))as Stable.
assert(Shared:(exists w q,live_cache s w q /\live_cache t w q) /\preserves_regions s t bs tx msg fence first).
{ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(O:owned_packet_cell s ev (ev+n2w 88)%w).
2:{ destruct(Keep _ O ltac:(rewrite Off by lia;lia))as(W & Reg & _);auto. }
- left;exists tab;split;[exact Name|now left].
}
destruct Shared as((ws & item & Prefix & Ct) & Transfer).
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full (fun x A H=>proj2(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns data (8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
- destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec (or_introl eq_refl) _ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(other & Ro & O);exact(proj2(O ev rec (or_introl eq_refl) _ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact RowsT.
+ intros r I b len c z Alloc Seg;exact(Apart r I b len c z (Stable b len Alloc) Seg).
- intros e Ae (w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q Ct Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj Prefix(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qdrb.

Module Qdrc.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import BBCopy Qiq QcA Qaeb QFS Qbax Qarw QbCw QaGW QawQ Qt9 Qu2 Qrq Qas QT Qah QdT QaU QaE Qdi QQ QaS QbO Qab Qai QJ Qaa QN QG Qad.
Import QbQx QaHY QbdQ QS1 Qh6 QbdN QaNq QamV Qdd QaK QbhK QqI QUD QY QvM QiN.
Import QaKG QaTQ.
Import QawR.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Theorem log_packet_layout_step start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo kb:
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros main builder M Base U P Root Path At Time AtHead Range Fetch Call After Head Layout.
assert(Ready:log_layout_ready s bs pl rows n bo arr tx log buf address msg fence first lo).
{ destruct(classic(log_layout_ready s bs pl rows n bo arr tx log buf address msg fence first lo))as[Yes|No];[exact Yes|].
exfalso;apply(active_packet_clear s bs pl rows n bo arr tx log buf address msg fence first lo (proj1 Head)(proj1(proj2 Head))).
refine(log_layout_obstruction start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout _ No).
intro Scr;apply No;exact(scratch_log_layout s bs pl rows n bo arr tx log buf address msg fence first lo Scr). }
destruct Head as((Res & Pack) & Clear & Capacity).
destruct Layout as(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live).
pose proof Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))
as(R & ReadyR & Safe).
destruct(log_layout_storage s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm
X After Prefix Lay Gap0 Live Ready)as(L & Gap & Rows & Storage).
destruct(copy_cells s ev Buf Arena (Copy ev E))as(H32 & H64 & Gas & Align & _).
pose proof(log_protected_dispatch start s t root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Ms N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)as Foot.
pose proof Foot as(St & Bs & Ts & Keep & High & top & Pt & Al & Span).
pose proof(dispatch_counter_frame s t _ Ms Fetch (log_counters op Range) Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
pose proof Lay as(H & _ & Max & BT & TF & FM & MF & FH & _).
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(row0 & b & len & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists row0,b,len;split;[apply in_or_app;now right|auto]. }
pose proof X as(_ & _ & _ & Slot).
pose proof(active_log_range start s t root stack ev rec tail l op _ _ bs tx msg fence first hp C H Max (Res ev E)
M Site Range Fetch Ms N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)as Origin.
pose proof(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte LK)as Post.
pose proof(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte LK)as Saved.
assert(Unique:forall e,active_child t e ->e=ev).
{ intros e A;assert(B:active_child t ev)by exact(proj1(proj1(proj1(proj1 Origin))));unfold active_child in A,B;rewrite B in A;now injection A. }
assert(Big:gas_cell s l 16<>panSem.Word(n2w 1)).
{ destruct Storage as(d & n0 & c & _ & _ & (Data & _) & _).
exact(Capacity ev E l d Slot Data). }
split.
- split.
+ intros e A;rewrite(Unique e A).
exact(reserve_log_range s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm ev rec l
Lay Post Saved Slot (Res ev E) Origin Big).
+ intros e A;rewrite(Unique e A).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L R Rows ReadyR)
as(Q & Common & Sub).
apply(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Q).
* apply(log_rows_post s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm Q
Common Lay After Dom Byte J).
refine(conj St(conj Bs(conj Ts(conj _ (proj2(proj2(proj2(proj2 Foot)))))))).
intros a Hit;apply Keep;left.
destruct Hit as[[B|[T|[Msg|(r & b & len & I & Seg & Cell)]]]|D];[left;now left|left;right;now left|left;right;right;now left| |now right].
left;right;right;right;exists r,b,len;split;[|auto].
apply in_or_app;apply in_app_or in I as[I|I];[left;exact(proj1(Sub r I))|now right].
* intros r I;refine(log_packet_apart s t ev rec l hp r Slot Origin _ (Safe r (proj2(Sub r I)))).
destruct Common as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
intros c k;exact(ready_segments_below s hp r c k (proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))).
- split.
2:{ intros e A v d S D Tiny;rewrite(Unique e A)in S.
destruct Origin as((_ & _ & _ & Name) & _ & stop & _ & O).
rewrite Name in S;injection S as <-.
destruct(O d 1 D Tiny ltac:(change(dimword 64)with 18446744073709551616;lia))
as[(_ & Old)|(_ & _ & Size & _)];[contradiction|lia]. }
intros e A;rewrite(Unique e A).
assert(Ct:live_cache t ws item).
{ pose proof Cache as(h & H0 & _ & _ & Low & C0).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(cache_regions_frame s t hp top ws item C0 (proj1 Span) _ Dom Byte _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Call).
- intros base len a W Fit;apply Keep;right;right;exists base,len;auto. }
intros(w & q & b & len & c & k & Cq & Alloc & Seg & Low & Above & Bad).
destruct(live_cache_unique t ws item w q Ct Cq)as(-> & ->).
destruct(log_packet_origin s t ev rec l hp Slot Origin b len Alloc)as[Prev|Fresh].
+ apply(Clear ev E);exists ws,item,b,len,c,k;auto 8.
+ destruct Cache as(h & H0 & _ & _ & Ws & C0).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
destruct(cache_regions_fit s hp ws item Ws C0 c k (or_intror Seg))as(_ & _ & End).
apply Bad;right;lia.
Qed.
End Qdrc.

Module Qdrd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 BBCopy QlL QbCV QFS Qbax QaTQ QaAp QS1 Qt9 QaNq Qamq QpX QAg QbdN QOm Qby2 Qca3 QbmF QbQl Q0D Qrq Qas QT QL1 Qap Qq6 QamV QyY QaU QaK QaE Qja QpV QGJ QQ QaS Qo6 Qai QJ Qaa QaQ QN QG Qaz QdJ.
Import QawR.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem sload_log_step input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->installed_key_before start pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
storage_operand s bs tx pl ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Kpl Target ((Res & Pack) & Clear & Capacity) Layout.
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & _ & _ & Al & _).
destruct(Target ev E)as(cm & target & PC & Fit & Ptr & Cell & Where).
assert(K:lookup_key s bs tx target).
{ destruct Where as[LowT|Known];[exact(low_lookup_key s bs pl rows n bo arr tx log _ msg fence first target (proj1 Ix) LowT)|exact Known]. }
pose proof(proj2(key_facts_of_lookup s bs tx target(proj2(proj2(proj1 Ix)))K))as Account.
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(sload_dispatch_reservations input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys (reached_trans _ _ _ _ _ _ Path At) Time U P Sponge Nib (or_introl Early) PL KeyGap After O BA Low
Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key ltac:(right;split;[exact Fit|right;lia]) Ptr Cell Account
Work Prefix Sep Loc Rows Before Fetch Call)as KeptRegions.
assert(Transfer:preserves_regions s t bs tx msg fence first).
{ intros X0 R0;exists X0;split;[exact(KeptRegions X0 R0)|auto]. }
destruct(sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys (reached_trans _ _ _ _ _ _ Path At) (ex_intro _ driver Path) Time U P Sponge Nib Early PL KeyGap After O BA Low
Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key Fit ltac:(right;lia) Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)
as(RowsT & Pt & next & Ct & GapT & LocT & Carry).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
destruct(initialized_sload_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Site Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Time U P CacheHead Fetch Call)
as((((Et & _) & _) & _) & _).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls & Hand & Unt & Rx & Watch).
exact(initialized_sload_cell input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Site Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Time U P CacheHead Fetch Call Cls Rx Hand Watch). }
pose proof(packet_headers_preserved s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns data (8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & SmallC & High & Eq)].
- destruct C as(owns & Rt & DelOwned);exists owns;exact(conj Rt(proj1(DelOwned ev rec (or_introl eq_refl) _ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z SmallC High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & SmallC & High & Eq)].
+ destruct C as(other & Ro & DelOwned);exact(proj2(DelOwned ev rec (or_introl eq_refl) _ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z SmallC High)).
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact RowsT.
+ intros r I region len c z Alloc Seg;exact(Safe r (proj2(Both r I)) region len c z (Stable region len Alloc) Seg).
- intros e Ae;rewrite(Id e Ae).
exact(cache_carry_packet s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C (Res ev E)
(proj1 Prefix) Loc (Clear ev E) (Carry hp Hp) (proj1 Ct) Stable).
Qed.
End Qdrd.

Module Qdre.
Import Qcb QcJ QaJT.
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
Import QQY QkH QhR Qcaq Qu2 QpX Qdd QmN Q8F Qayh QaMB QbLy QaWH QaRQ QEV Q0D QclP Qke Qas QY QT QU Qap QpG Qaq QaE Qeg QQ Qa7 Qtp QSA Qab Qai Qan QJ Qde QhW Qac Qaa QN Qa9 QG Qaz Qbv QdJ Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem sstore_current_reservations input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
read_indexes x bs tx ->preserves_reservations x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib PW Placed Loc Position Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
destruct(beacon_sstore_original input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)
as((Gz & Rz) & _).
destruct(sstore_prelude head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b original_phrase read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_target h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(sstore_address_entry u target read_args op ol ort (lreach_code _ _ _ _ (proj1 M)Visit) Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_placed_slab h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pe.
destruct(original_placed input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(account_block_key_frame_k u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep K88 ltac:(lia) PW Pe Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & _).
pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(original_index_key z bs pl rows n bo arr tx log builder msg fence first target RMz
(proj2(read_indexes_state_frame x z bs tx (eq_sym Close) Ix)) Position)as Kz.
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
apply(preserve_reservations_trans x c t bs tx msg fence first (preserve_reservations_frame x c bs tx msg fence first eq_refl)).
exact(get_storage_reservations input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
Qed.
End Qdre.

Module Qdrf.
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
Import QQY QkH QcRy QpX Qdd QmN QaWH QaRQ QEV Q0D Qke Qas QY QT Qap QpG Qaq QaE Qeg QQ Qa7 Qtp QSA Qab Qai Qan QJ Qde Qaa QN Qa9 QG Qaz Qbv QdJ Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem sstore_original_reservations input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->preserves_reservations x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_ & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_target h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
apply(preserve_reservations_trans x c t bs tx msg fence first (preserve_reservations_frame x c bs tx msg fence first eq_refl)).
exact(original_reservations input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
Qed.
End Qdrf.

Module Qdrg.
Import Qar QaEr.
Import Qcb QcJ.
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
Import Qbaz QaGo QQY QkH QaEu QbhJ QhR QVz Qu2 QpX Qdd QmN QcP7 Qcze Qa61 Q8F Qayh Qdre QaMB QaN7 QaDp QaO6 QbLy Qdrf QbV7 QaWH QaJl Qcat QEV Q0D QbCr Qbsg QcQa Qke QamO Qas QY QT Qqf Qcn QsQ Qap QpG Qaq Qlb QaE Qa4 QHP Qeg QQ Qa7 Qtp Qab Qai QJ Qde QhW Qac Qaa QqI QaQ QN Qar Qa9 QG Qaz Qbv QdJ Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem sstore_reserved_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
w2n target+20<=w2n bs ->w2n log+journal_bytes<=w2n bo ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
runtime_tables_owning h bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
G t /\runtime_tables_owning t bs tx msg fence first X /\exists L,R t L /\(forall q,List.In q L ->apart_from X q).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Target LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time RH Away0.
assert(Position:w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64))by now left.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Forest:exists beg last,88<=beg /\block_witness_forest h ws bs beg last).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & Hp & _ & Limit & BT & TF & FM & MF & FH & Bs & _).
pose proof(proj1 Cache)as(_ & _ & _ & _ & _ & W & _).
destruct Ph as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
exists beg,last;split;[exact Min|].
refine(forest_graph_frame h h ws bs beg last bound kinds live child Graph Bs _ W (fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
set(RO:=fun u:state 64 HostMemory.HostMemory=>runtime_tables_owning u bs tx msg fence first X).
set(Inv:=fun u=>G u /\RO u /\exists L,R u L /\(forall q,List.In q L ->apart_from X q)).
refine(sstore_flow h t ev Inv r lower M Ev Fr _ _ (conj Gh(conj RH(ex_intro _ items(conj Rh Away0)))) Run Good Time).
- intros x y Mx Op (Gx & RX & L & Rx & Ax).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[|exists L;exact(conj(operand_rows x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After Op Rx) Ax)].
destruct Op as(Gl & Dm & B & W).
refine(runtime_tables_heap_frame x y bs tx msg fence first X RX Dm B _ W);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here (Gx & RX & L & Rx & Ax) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->preserves_reservations x z bs tx msg fence first ->Inv z)
by(intros ((A & B) & _) Cz;exact(conj A(conj(Cz X RX)(ex_intro _ items(conj B Away0))))).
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
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior (n2w 0) address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia) Order Gl Dom Byte _ X RX).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
exact(storage_warm_reservations head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v ltac:(lia) Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body X (preserve_reservations_frame x e bs tx msg fence first eq_refl X RX)).
+ apply Keep.
* exact(beacon_sstore_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Body Bound).
* exact(sstore_original_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound).
+ assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(beacon_sstore_original input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz) Iu). }
apply Keep.
2:{ exact(sstore_current_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib PW Ph Loc Position Gh Rh At Here En Body Bound Ix). }
destruct(beacon_sstore_owned input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position ltac:(lia) Forest Gh Rh At Here En Body Bound)as(Post & CurIx & _);exact(conj Post CurIx).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(sstore_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Top Away Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(write_site_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Position PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(set_storage_low_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) Target Addr KeyArg Work
(cache_placed_eq x y ws bs eq_refl P0) (cache_frame_eq x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & _).
destruct(set_storage_low_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v X
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) Target Addr KeyArg
(preserve_reservations_frame x y bs tx msg fence first eq_refl X RX) Away0 Kpl Older Above Packet Body Bound)as(RZ & next & Wz & SepZ).
split;[exact Gz|split;[exact RZ|exists next;split;[|exact SepZ]]].
refine(storage_buffer_rows z bs pl rows n bo arr tx prior log kb (n2w 0) address builder msg fence first lo next _ Wz).
change(w2n (n2w 0:word 64))with 0;lia.
Qed.
End Qdrg.

Module Qdrh.
Import QaJT QjM.
Import Qcb QcJ.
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
Import QQY QkH QbhJ QhR Qb2u QQo Qati Qu2 QaLk QpX QAg Qdd QmN Qazz Qcx4 Q8F Qb2w Qdrg QcPY QbV7 QaWH QaJl QaHn Qbb7 QaRQ QaKD Qcat QEV Q0D Qcx8 QaL5 Qke QamO Qas QY QT Qah QL1 Qij QMJ Qazj QaxS Qap QpG QaU Qaq Qts QaE Q7W Qeg QQ Qye QSA Qab Qai Qcu Qaf QcC QJ QaY Qde QhW Qac Qag Qaa Q0L QaQ QN Qar Qa9 QeP QG Qaz Qbv Qad QdJ Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem sstore_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target X items ws cache:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->installed_key_before start pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
w2n target+20<=w2n bs ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
startup_stack t ev rec /\runtime_tables_owning t bs tx msg fence first X /\
exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\
(forall q,List.In q L ->apart_from X q).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run RX Away0.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcC.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
destruct HeadPath as(phead & AtHead).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
pose proof(cache_input_gap pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia) ltac:(lia) Loc)as InputGap.
pose proof(Early kb Init)as Kpl.
assert(Away:w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32)by(right;lia).
assert(Below:w2n pl<=w2n ws)by lia.
assert(Forest0:exists beg last,88<=beg /\block_witness_forest s ws bs beg last).
{ pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & W & _).
destruct Placed as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
exists beg,last;split;[exact Min|].
refine(forest_graph_frame s s ws bs beg last bound kinds live child Graph Bs _ W (fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
destruct Forest0 as(beg & last & Lbeg & Forest).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>runtime_tables_owning t bs tx msg fence first X /\(forall q,List.In q items ->apart_from X q)).
set(Q:=fun items (x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\Q L t) /\startup_stack t ev rec).
2:{ destruct Result as((L & Rt & Qt) & St).
destruct(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))as(RtX & AtL).
exact(conj St(conj RtX(ex_intro _ L(conj Rt AtL)))). }
refine(sstore_coupled_dispatch Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo
Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
assert(Fh:block_witness_forest h ws bs beg last).
{ change(block_witness_forest (state_frame h) ws bs beg last);rewrite Eq;exact Forest. }
pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BK.
destruct(sstore_reserved_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r X D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Room Away Ptr Cell BK Ch Sep OriginHead InputGap Position O LowFloor Older Above Packet PW
(cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Eval Good End
(preserve_reservations_frame s h bs tx msg fence first Eq X RX) Away0)
as(Gy & RY & L0 & Ry & Ay).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words;split;[|exact Ay].
pose proof RY as(top & _ & _ & _ & H & A & Lim & _).
refine(owning_heap_frame y t bs tx msg fence first X top top RY _).
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim). }

assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
refine(sstore_stack_tables h y ev rec r lower kb bs Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px En Call Bound.
- destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call).
- destruct(sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Room Away Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BlockKey.
set(c:=set_locals ls(dec_clock x))in *.
exact(original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
- pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BlockKey.
destruct(beacon_sstore_owned input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap
(or_introl Position) Below (ex_intro _ beg(ex_intro _ last(conj Lbeg Fh))) Gh Rh At Here En Call Bound)
as(_ & _ & Stay).
exact(Stay rec Base Bs0 Px).
- pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BlockKey.
destruct(beacon_write_indexes input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Room Away Ptr Cell BlockKey Ch Sep OriginHead InputGap
(or_introl Position) Below (ex_intro _ beg(ex_intro _ last(conj Lbeg Fh))) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as(Gx & Rx & Ix).
destruct(sstore_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Room Away Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
destruct(low_storage_keys c bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)
(proj2(proj1(proj2 Gc))) (read_indexes_state_frame x c bs tx eq_refl Ix) Position)as(Phase & Block).
destruct(sstore_lookup input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(sstore_selection head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
apply(startup_stack_frame_eq fin z ev rec (eq_trans Exit Finish)).
exact(selected_stack en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(lia) A K T
(WidthLookup(WidthQuery(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En))) Fr
(startup_stack_frame_eq mid en ev rec Frame (KeepQuery ev rec Fr (startup_stack_frame_eq x c ev rec eq_refl Px))) Update).
Qed.
End Qdrh.

Module Qdri.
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
Import Qaw QaA Qcln Qcyr QaLk QbLw Qa1X Qa29 QaHn QaL5 QfL Qas Qah QU QC6 QEY QpG Qaq Qbb QaE QQ Qcu QbQ QaH QN Qar Qxh Qwt Qad Qb0.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Import panProps.
Import Parameters.
Theorem selected_word {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret:
let builder:=BuilderKeyBuffer buf in
mapped s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n log+journal_bytes<=w2n tx ->w2n target<=w2n log ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
four_word_value s ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
Proof.
intros builder M (prev & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & PF & Cover & Choice) After Low Addr K Table Four Run watch High.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(Room:w2n log+journal_bytes<=w2n hp)by lia.
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
pose proof(storage_early_query s tx hp log kb outer registry target Live Low)as Q.
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_group s u hp log outer target owns (items++rest) M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log Sel)
as(h & row & src & PtrU & A & Grow & Id & Width & New & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Closed) Checked;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
rewrite <-(storage_miss_word s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(value_word u t h log src kb ret (mapped_preserved _ _ _ _ Sel M) PtrU (proj2 Grow) Ready ltac:(rewrite New;lia) ltac:(lia)
_
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr & Earlier & Far & _).
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address r))s)in *.
assert(T:has_word u(strlit "inner")(table_address r))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")kb)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
refine(value_word u t hp log r kb ret M H Fit (truncate_row_frame s u hp r eq_refl Tr) Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End Qdri.

Module Qdrj.
Import Qcb QcJ QaJT.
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
Import QQY QkH QcQP QhR Qcaq Qu2 QpX QmN Q8F Qayh QaMB QbLy QaWH QaRQ QEV Q0D Qke Qas QY QT QU Qap QpG Qaq QaE Qeg QQ Qa7 Qtp QSA Qab Qai Qan QJ Qde QhW Qac Q8Q Qaa QN Qa9 QG Qaz Qbv QdJ Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem sstore_current_word input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v sp watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
read_indexes x bs tx ->base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
scratch_value sp(globals x) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->memory t watch=memory x watch.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib PW Placed Loc Position Gh Rh At Here En Run Time Ix Base Bs HighPtr High Below.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
destruct(beacon_sstore_original input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)
as((Gz & Rz) & _).
destruct(sstore_prelude head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b original_phrase read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_target h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(sstore_address_entry u target read_args op ol ort (lreach_code _ _ _ _ (proj1 M)Visit) Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_placed_slab h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pe.
destruct(original_placed input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(account_block_key_frame_k u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep K88 ltac:(lia) PW Pe Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & _).
pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(original_index_key z bs pl rows n bo arr tx log builder msg fence first target RMz
(proj2(read_indexes_state_frame x z bs tx (eq_sym Close) Ix)) Position)as Kz.
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
exact(current_storage_word input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb sp watch D Map Base Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Work Bs ltac:(lia) HighPtr High Below Ax (All _ _ At) Order PL Gap After O BA Low
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
(account_block_key_frame_k z c bs target Close Kz)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
Qed.
End Qdrj.

Module QbpK.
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
Import QOq Qazz QEV QT QU QpG QaU Qaq QaE Qa4 QQ QbO QaO Qcu QJ Qac Qag QmR QN QEz QaF.
Import Qar.
Import Qee QfH QlI Qjy.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Lemma sstore_route:exists n,dispatch_route(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP guest_table(strlit "op_sstore")=Some([], (function_body guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma sstore_word_call {F} main(start a out:state 64 F)ev rec watch:
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 85)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->handler_outside ev rec watch ->
(forall h y r,reached main start (function_body guestFn_op_sstore)h ->
state_frame h=state_frame a ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\memory y watch=memory h watch) ->
evaluate(frame_dispatch_call,a)=(None,out) ->memory out watch=memory a watch.
Proof.
intros Site Fetch M Fe Gap Hand Body Call.
set(en_d:=dispatch_entry a(n2w 85)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,state_frame y=state_frame x ->
startup_stack x ev rec /\memory x watch=memory a watch ->
startup_stack y ev rec /\memory y watch=memory a watch).
{ intros x y SF (St & Mem);split;[exact(startup_stack_data x y ev rec (f_equal (@memory_globals _) SF) St)|].
now rewrite(f_equal (@memory 64 _) SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\memory z watch=memory a watch).
2:{ destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- exact(proj2(Transfer z _ Run Logic.I)).
- destruct(Transfer z _ Run eq_refl)as((Ev & Cur & Empty & _) & Az).
pose proof(mapped_preserved _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Act & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fe Gap Arg Act)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Keep2 watch Hand);exact Az. }
intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w 85)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
apply(Pcl y z Fin);rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
apply(Pcl y z Fin);rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval eq_refl).
Qed.
End QbpK.

Module Qdrk.
Import QaJT.
Import Qcb QcJ.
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
Import Qbaz QQY QkH QbhJ QhR QcaH Qb2u QQo Qati Qu2 QaLk Qb2G QpX QAg QmN Qcx4 Qdri Q8F Qayh QaMB Qdrj QaGY QbLy QbV7 QaWH QaJl QaHn QaRQ QaKD QbpK QbLG Qcat QEV Q0D QaQS Qcx8 QaL5 Qke QamO Qas QY QT Qah QL1 QfH Qsc QMJ QsQ Qazj QaxS Qap QpG QaU Qaq Qts Qlb QaE Q7W Qeg QQ QSA Qab Qai Qaf QcC QJ QaY Qde QhW Qac Qag Qaa Q0L QN Qa9 QG Qaz Qbv QdJ Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem sstore_dispatch_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->installed_key_before start pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
w2n target+20<=w2n bs ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
sstore_word ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->handler_outside ev rec watch ->
memory t watch=memory s watch.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead (phead & AtHead) Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level Hand.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcC.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
pose proof(cache_input_gap pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia) ltac:(lia) Loc)as InputGap.
pose proof(Early kb Init)as Kpl.
assert(Away:w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32)by(right;lia).
assert(Below:w2n pl<=w2n ws)by lia.
assert(Forest0:exists beg last,88<=beg /\block_witness_forest s ws bs beg last).
{ pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & W & _).
destruct Placed as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
exists beg,last;split;[exact Min|].
refine(forest_graph_frame s s ws bs beg last bound kinds live child Graph Bs _ W (fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
destruct Forest0 as(beg & last & Lbeg & Forest).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(sstore_word_call main sys s t ev rec watch Path Fetch Ms Fr Gap Hand _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
assert(Fh:block_witness_forest h ws bs beg last).
{ change(block_witness_forest (state_frame h) ws bs beg last);rewrite Eq;exact Forest. }
pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BK.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(sstore_word_tables h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px) Fr Links (Sk _ _ (lreach_reached _ _ _ _ At)) Order Call watch High).
- destruct(sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Room Away Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BlockKey.
set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
+ exact(original_storage_word input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Sx High BelowSp
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
- pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BlockKey.
destruct(beacon_sstore_owned input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap
(or_introl Position) Below (ex_intro _ beg(ex_intro _ last(conj Lbeg Fh))) Gh Rh At Here En Call Bound)
as(_ & _ & Stay).
split;[exact(Stay rec Base Bs0 Px)|].
assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Ch Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(beacon_sstore_original input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap Gh Rh Visit Called Enter Read Tz) Iu). }
exact(sstore_current_word input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v sp watch D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Room Away Ptr Cell BlockKey Ch Sep OriginHead PW (cache_placed_eq s h ws bs Eq Placed)
Loc (or_introl Position) Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp).
- pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BlockKey.
destruct(beacon_write_indexes input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Room Away Ptr Cell BlockKey Ch Sep OriginHead InputGap
(or_introl Position) Below (ex_intro _ beg(ex_intro _ last(conj Lbeg Fh))) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as(Gx & Rx & Ix).
destruct(sstore_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Room Away Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
destruct(low_storage_keys c bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)
(proj2(proj1(proj2 Gc))) (read_indexes_state_frame x c bs tx eq_refl Ix) Position)as(Phase & Block).
destruct(sstore_lookup_word input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & KeepWord & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(sstore_selection head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
split.
2:{ rewrite(f_equal (@memory 64 _) (eq_trans Exit Finish):memory z=memory fin).
rewrite(selected_word en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v Me Re Selected After ltac:(lia) A K T
(WidthLookup(WidthQuery(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En))) Update watch High).
rewrite(f_equal (@memory 64 _) Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High). }
apply(startup_stack_frame_eq fin z ev rec (eq_trans Exit Finish)).
exact(selected_stack en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(lia) A K T
(WidthLookup(WidthQuery(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En))) Fr
(startup_stack_frame_eq mid en ev rec Frame (KeepQuery ev rec Fr (startup_stack_frame_eq x c ev rec eq_refl Px))) Update).
Qed.
End Qdrk.

Module Qdrl.
Import QjM.
Import Qcb QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QbCV QFS Qbax QaTQ QaAp QS1 Qt9 QaNq Qamq QpX QAg Qbze QbdN Qdrh Qdrk QbV8 Qcx9 Q0D Qrq Qas QIJ QT QL1 Qap Qq6 QamV QyY QaU QZ Qip QaK QaE QpV QQ QaS Qo6 Qai QJ QhW Qaa QN QG Qaz QdJ.
Import QawR.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem sstore_log_step input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->installed_key_before start pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->low_storage_operand s bs pl ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Reads Older Above Packet Target Layout ((Res & Pack) & Clear & Capacity).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path)as OriginHead.
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & _ & _ & Al & _).
destruct(Target ev E)as(cm & target & PC & Fit & Ptr & Cell & Where).
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(reserve_active_packet s bs tx msg fence first ev rec tail C (Res ev E))as RX.
destruct(sstore_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s ev) items ws cache
D M Base Sys (reached_trans _ _ _ _ _ _ Path At) Time U P Sponge Nib (ex_intro _ driver Path) Early PL KeyGap After O BA Low
Older Above Packet Reads Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key PC Fit Ptr Cell Where
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q I=>Safe q(proj2(Both q I))))
as((Et & _) & RT & advanced & RowsT & Apart).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros watch Owned High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Limit watch Owned High)
as(_ & Hand & _ & Level & _).
refine(sstore_dispatch_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys (reached_trans _ _ _ _ _ _ Path At) Time U P Sponge Nib OriginHead (ex_intro _ driver Path) Early PL KeyGap After O BA Low
Older Above Packet Reads Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key PC Fit Ptr Cell Where
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ High Level Hand).
intros i I Eq;subst watch.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(active_cell_shape_hp s ev rec hp _ (full_pair s ev rec Full) Fr Hp Owned)as[H|[H|[H|H]]];
try apply(f_equal w2n)in H;cbn[List.In]in I;rewrite !Off in H by lia;lia. }
pose proof(packet_headers_preserved s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
split;[exact(proj1(allocated_packet_ranges s bs tx msg fence first ev rec tail hp Hp C (Res ev E) _ _ Old))|].
exists(packet_allocations s ev);exact(conj RT Old).
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT _).
intros q I region len c z Alloc Seg;exact(Apart q I region len c z (Stable region len Alloc) Seg).
- intros e Ae;rewrite(Id e Ae);destruct(sstore_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial
D M Base Sys (reached_trans _ _ _ _ _ _ Path At) Time U P Sponge Nib (ex_intro _ driver Path) Early PL KeyGap After O BA Low
Older Above Packet Reads Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key PC Fit Ptr Cell Where
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call)
as(_ & _ & _ & next & Ct & _ & _ & Carry).
exact(cache_carry_packet s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C (Res ev E)
(proj1 Prefix) Loc (Clear ev E) (Carry hp Hp) (proj1 Ct) Stable).
Qed.
End Qdrl.

Module QcBz.
Import Qcb QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QFS Qdq6 Qdq7 Qdra QsK Qbpi QbaE QS1 Qt9 Qrq Qas QT Qav Qap Qak QeE QaE QpV QQ QaS QdL QbO Qab Qai QrG QJ Qaa QN QG Qaz.
Import Qdrb Qgz QL1 QaU Qb4.
Import Qdrc.
Import Qdrd Q15 QbLC QmN QpX QAg QdJ QY.
Import QbV8 Qdrl QhW.
Import QawR.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Section LogCases.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).



Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb (x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).


Definition log_account_filter (head a:S)(b:word 8):Prop:=
log_writer_filter a b /\
(~(w2n b=49 \/w2n b=63 \/w2n b=59)) /\ w2n b<>60 /\ w2n b<>93 /\ (w2n b=71 -> target_change head a msg /\ ~selfbalance_ready a bs tx) /\
(w2n b=84 -> target_change head a msg /\ ~storage_operand a bs tx pl) /\
(w2n b=85 -> target_change head a msg /\ ~low_storage_operand a bs pl) /\
~(160<=w2n b<=164).

Lemma log_loss_accounts input ctxt s0 k sys head lower bound cut kb cell dir floor packet stop dst:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->lower<=bound ->bound<cut ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo bound ->
past_meter head bound ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
(forall p x,reached driver head p x ->FLOOKUP(globals x)evm_key_name=Some(ValWord kb)) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->installed_key_before start pl ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
gas_cell head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->w2n msg+40<=scratchStart ->
(forall x,Qb4.driver_prefix head x ->cut<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x) ->
log_remaining bs pl rows n bo arr tx log buf address msg fence first lo head cut (Layout start kb) log_writer_filter ->
log_remaining bs pl rows n bo arr tx log buf address msg fence first lo head cut (Layout start kb) (log_account_filter head).
Proof.
intros D start main U P Root Path Time Floor Key Before After BoundLe Lt Past Credit Kpl PL Stable SP Nib Early O BA Low Older Above Packet To DstEnd Fit Prior Loss.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Path)as At.
refine(log_filter bs pl rows n bo arr tx log buf address msg fence first lo start head bound cut kb
log_writer_filter (log_account_filter head) M At Before After Lt (fun x Pr On L=>proj1(Past x Pr On L)) _ Loss).
intros x y j pc b u root stack ev rec tail l en Pr On Step Next Bound W NC Pc Other Site Men Fetch Call Nest Xen Cen Prefix LayoutEn Hen Bad.
split;[exact Other|].
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Past x Pr On ltac:(lia))as(_ & _ & Joint).
pose proof(buffer_prefix_reached head x Pr)as Loop.
destruct(frame_loop_enter x On)as(w & G & Pos & Eq).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Eq))as Iter.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Iter))as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Dispatch.
assert(AtHead:layout_funding start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists bound,x;refine(conj BoundLe(conj Pr(conj On(conj _(conj eq_refl(conj Past Credit))))));lia. }
pose proof(Prior x Pr ltac:(lia))as Gx.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
split;[|split;[|split;[|split;[|split;[|split]]]]];intro Kind.
- apply Bad;refine(account_log_step input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb (w2n b)
D M (declaration_base guestAst _ s0 D) U P Root Path Dispatch Time AtHead Floor Fetch Call After Before
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl Joint)
Key Kind LayoutEn Hen).
- apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(extcopy_log_step input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Root Path Dispatch Time AtHead Floor Fetch Call After Before
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl Joint)
Key LayoutEn Hen).
- apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(tstore_log_step input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Root Path Dispatch Time AtHead Floor Fetch Call After Before
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl Joint)
(proj2(proj1(proj2 Gx))) (Stable _ _ Dispatch) Kpl PL LayoutEn Hen).
- assert(No:~selfbalance_ready (dec_clock x) bs tx).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
exact(root_self_ready head (dec_clock x) bs msg dst To DstEnd Fit tx (unchanged_target head (dec_clock x) msg Same)). }
intro Ready;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(selfbalance_log_step input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Root Path Dispatch Time AtHead Floor Fetch Call After Before
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl Joint)
Ready LayoutEn Hen).
- assert(No:~storage_operand (dec_clock x) bs tx pl).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
destruct(unchanged_target head (dec_clock x) msg Same)as(Link & Eq32).
pose proof(proj1(proj1 Gx))as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
intros child Active;exists msg,dst;split;[lia|split;[exact Fit|split;[exact(Link child Active)|]]].
split;[rewrite Eq32;exact To|now left]. }
intro Target;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(sload_log_step input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M (declaration_base guestAst _ s0 D) U P Root Path Dispatch Time AtHead
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl Joint)
SP Nib PL Before After ltac:(lia) BA ltac:(lia) Key Early Fetch Call Ge (Stable _ _ Dispatch) ltac:(lia) _ Hen LayoutEn).
intros child Active.
destruct(Target child Active)as(cm & target & LowCm & TopCm & C1 & C2 & Where).
exists cm,target;refine(conj LowCm(conj TopCm(conj C1(conj C2 _)))).
destruct Where as[Small|Known];[now left|right].
exact(lookup_key_data (dec_clock x) en bs tx target Known eq_refl eq_refl eq_refl).
- assert(No:~low_storage_operand (dec_clock x) bs pl).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
destruct(unchanged_target head (dec_clock x) msg Same)as(Link & Eq32).
pose proof(proj1(proj1 Gx))as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
intros child Active;exists msg,dst;split;[lia|split;[exact Fit|split;[exact(Link child Active)|]]].
split;[rewrite Eq32;exact To|exact DstEnd]. }
intro Target;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
exact(sstore_log_step input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M (declaration_base guestAst _ s0 D) U P Root Path Dispatch Time AtHead
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl Joint)
SP Nib PL Before After O BA Low Key Early Fetch Call Ge (Stable _ _ Dispatch)
(read_indexes_state_frame (dec_clock x) en bs tx eq_refl (proj2(proj2(proj1(proj1 Joint)))))
Older Above Packet Target LayoutEn Hen).
- apply Bad.
refine(log_packet_layout_step start sys head en u lower (w2n b) bs pl rows n bo arr tx log buf address msg fence first lo kb
M (declaration_base guestAst _ s0 D) U P Root Path Dispatch Time AtHead Kind Fetch Call After Hen LayoutEn).
Qed.
End LogCases.
End QcBz.

Module QcBA.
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
Import QaBe QbdQ Qh6 QS1 Qck9 QaNq Qrq Q0E Qas QY QyY Qbf QaK Qb4 QdL Qac QN.
Import Qapu.
Open Scope N_scope.
Local Opaque guest_table evaluate.



Section Trace.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Lemma strict_trace_through head (C:S->Prop) pre x:
layout_trace head C pre ->Qb4.driver_prefix head x ->
clock pre<clock x -> C x.
Proof.
intros T P.
assert(Tail:clock pre<=clock x ->layout_path C x pre).
{ pose proof(trace_path _ _ _ T)as Path.
induction P as[|u v Pr IH On Step];intro Bound;[exact Path|].
destruct(frame_loop_enter u On)as(w & G & Pos & Eq).
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock v<=clock u-1)in Le.
specialize(IH ltac:(lia)).
inversion IH;subst;[lia|].
match goal with H:evaluate(frame_iteration,dec_clock u)=(None,?y) |- _ =>
first [exact H | congruence] end. }
intro Lt;specialize(Tail ltac:(lia));inversion Tail;subst;[lia|assumption].
Qed.
End Trace.

Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).



End Head.
End QcBA.

Module QcUW.
Import Base Classical.
Import words.
Import panSem.
Import HostMemory.
Import Qcbr QcBz QnJ.
Open Scope N_scope.

 
Lemma final_packet_writer bs pl rows n bo arr tx log buf address msg fence first lo head cut C G:
log_loss_between bs pl rows n bo arr tx log buf address msg fence first lo head cut C G
(log_account_filter bs pl tx msg head) ->
cleanup_packet_loss bs pl rows n bo arr tx log buf address msg fence first lo head cut C G.
Proof.
intros(x & y & j & Trace & On & Iter & Next & Bound & Cx & Gx & Cy & Gy & Shape & Old & Lost & Work & Cases).
exists x,y,j;do 13 (split;[assumption|]).
destruct Cases as[Done|(NC & pc & b & Pc & Fetch & Filter & Ready & Rest)];[exact Done|].
exfalso.
destruct Filter as((_ & In) & Small & Copy & Transient & _ & _ & _ & Logs).
destruct Rest as(Destruct & Create & Store & Read & Self & (Delegate & Static) & Calls).
cbn[packet_writers List.In]in In.
repeat destruct In as[Eq|In];try lia;contradiction.
Qed.
End QcUW.

Module Qdrm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QfH QyY QZ Qaq Qip QbO QN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem catch_packet_headers {F}(x y:state 64 F) ev rec:
frame_record ev ->full_packet y ev rec ->
(forall p,handler_outside ev rec p ->memory y p=memory x p) ->
(forall b len,packet_allocations y ev b len ->packet_allocations x ev b len) /\
forall v d cap,gas_cell y ev 88=panSem.Word v ->gas_cell y v 0=panSem.Word d ->
gas_cell y v 16=panSem.Word(n2w cap) ->
gas_cell x ev 88=panSem.Word v /\gas_cell x v 0=panSem.Word d /\gas_cell x v 16=panSem.Word(n2w cap).
Proof.
intros (_ & Roof & _) (tab & keys & nodes & ord & cap & size & stride & Init & _ &
(Lo & ON & NK & KT & TE) & (l & data & n0 & count & Read & _ & High & Gap & _) & Rec & Head & _) Keep.
specialize(Head l Read).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall p, (w2n rec+104<=w2n p /\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/ w2n p=w2n ev+136) ->memory y p=memory x p).
{ intros p H;apply Keep;split;[|intro E;apply(f_equal w2n)in E;lia];
intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia. }
assert(Pub:gas_cell y ev 136=gas_cell x ev 136)by(apply Kp;rewrite Off by lia;lia).

assert(Log:forall v d c,gas_cell y ev 88=panSem.Word v ->gas_cell y v 0=panSem.Word d ->
gas_cell y v 16=panSem.Word(n2w c) ->
gas_cell x ev 88=panSem.Word v /\gas_cell x v 0=panSem.Word d /\gas_cell x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as <-.
assert(Slot:gas_cell y ev 88=gas_cell x ev 88)by(apply Kp;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->gas_cell y l i=gas_cell x l i).
{ intros i I;apply Kp;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite <-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len [(d & k & n & o & c & S0 & K & N & O & C & Rest)|(v & c & S0 & D & Size & More)].
- rewrite Init in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->gas_cell y tab i=gas_cell x tab i).
{ intros i Small;apply Kp;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite <-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A & B & C);right;exists v,c;auto 8.
Qed.
End Qdrm.

Module Qdrn.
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

Import QcA Qdrm Qaeb QaBe QS1 QaNq Qazz Qby Qas QjL Qah Qee Qfd QamV QbL Qaq Qip QaK QaE QQ Qcu Qlj QqI QN Qam Qjy Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma catch_packet (s t:state 64 F):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->(exists ev rec,frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\
startup_stack t ev rec /\full_packet t ev rec) ->
evaluate(child_catch,s)=(None,t) ->Good s ->Good t.
Proof.
intros Before After Ms Stack Run Old.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(ev & rec & Fr & Lo & Gap & (Ev & Cur & (ew & Empty) & _) & Packet).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
destruct(exception_catalog_footprint en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
assert(J:forall key,List.In key Qaeb.rollback_counter_keys ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }

destruct(exception_frame_keys en u ev rec err rv [strlit "ev"] ltac:(vm_compute;reflexivity) Ms E A C Fr Gap eq_refl Body)as(_ & Keep).
destruct(catch_packet_headers en u ev rec Fr Packet Keep)as(Alloc & Header).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo u (set_locals(locals s)u) eq_refl).
destruct(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Old)
as((Logs & Active) & Clear & Capacity).
assert(Id:forall e,active_child u e ->e=ev).
{ intros e Ae;change(active_child u ev)in Ev;unfold active_child in Ae,Ev;rewrite Ev in Ae;now injection Ae. }
split;[split|split].
- intros e Ae;rewrite(Id e Ae);intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1 & H2 & H3).
destruct(Logs ev A v d c H1 H2 H3 Small Heap)as(Floor & owns & R & Has).
split;[exact Floor|exists owns;split;[|exact Has]].
refine(runtime_tables_heap_frame en u bs tx msg fence first owns R D B0 Keys _).
intros;apply Words;lia.
- intros e Ae;rewrite(Id e Ae).
destruct(packet_live_rows en en ev bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first lo (Active ev A))as(L & Rows & Sep).
refine(packet_from_rows u ev bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L _ _).
+ refine(rows_dispatch_words bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L Before After en u exception_fn _ Rows Body _ J _).
* intros key I;apply Keys;apply in_or_app;now left.
* intros;apply Words;lia.
+ intros r I b len c k Hit;exact(Sep r I b len c k (Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(ws & item & b & len & c & k & (hp & H & Al & Max & Low & R) & Hit & Rest).
apply(Clear ev A);exists ws,item,b,len,c,k;refine(conj _ (conj (Alloc b len Hit) Rest)).
exists hp;split;[unfold heap_ptr_at in H;rewrite Keys in H by(apply in_or_app;left;cbn;tauto);exact H|].
refine(conj Al(conj Max(conj Low(cache_regions_frame u en hp hp ws item R (N.le_refl _) _ (eq_sym D) (eq_sym B0) _)))).
+ symmetry;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key (strlit "ws") allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);vm_compute;reflexivity.
+ intros b0 n0 p Seg Fit;symmetry;apply Words.
pose proof(cache_regions_fit u hp ws item Low R b0 n0 Seg)as(_ & _ & End).
unfold contained_word in Fit;change(w2n hp<=scratchStart)in Max;lia.
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1 & H2 & H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End Qdrn.

Module Qcnf.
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
Import Qaw QaeL QalS QFm Qatj QBX QbjO QpX QaQV QVJ QmN QNy QboV QgR Qas QY QpT QamV Qu4 Qdm QaE QpV QQ Qo6 Qte Qac Qhl QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem cleanup_parent_live (pre x ep en:S) child rec parent prev kind message rest:
mapped x ->G x ->G en ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
state_frame x=state_frame pre ->clock x<=clock pre ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
banked_buffer_head start pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) ->
readable_launcher bs tx msg fence first pre ->
evaluate(epilogue_call,x)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame en=state_frame ep ->
return_parent pre en child rec parent prev kind message rest ->
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(epilogue_trans x ep en High(epilogue_frame ep en Same))as Hentry.
destruct(readable_same bs tx msg fence first pre x X Ready)as(_ & _ & Fields & _).
pose proof(selected_buffer start pre x X Cut Buffer)as Bank.
destruct(separated_selection start start pre x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
X Bank Sep)as(Head & _ & All).
pose proof(undo_words_frame x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:packet_seed bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(group_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) owns b len Lx RT O S). }
destruct Target as((Act & Cur & Chain) & _ & _ & _ & Floor & Gap & Above & Fp & _).
assert(Ch:current_chain x child rec ((parent,prev)::rest)).
{ unfold current_chain;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(spill_chain_memory pre x _ _ _ (f_equal memory X) Chain))). }
destruct(Fields rec parent (ex_intro _ child(ex_intro _ rec(ex_intro _ ((parent,prev)::rest)
(conj Ch(or_introl eq_refl))))))as((_ & _ & Logx) & _).
pose proof(All child rec _ Ch parent prev(or_introl eq_refl))as Live.
pose proof(pass_end x ep en log Same Pass)as PassEnd.
destruct(saved_packet bs tx log msg fence first start x en child rec parent prev rest Head ReservedWords
PassEnd Seed Ch Fp ltac:(lia)
(fun b len Seg=>or_introl(packet_journal x parent bs pl rows n bo arr tx log address (BuilderKeyBuffer buf)
msg fence first (w2n packet+96) b len Live(or_introl Seg))))as(Cx & Fullx & LowKeep).
assert(Reg:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
refine(packet_replay x ep en parent bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)
M ltac:(lia) Addr Low Reg Before After Epi Same PassEnd _ Live).
destruct Hentry as(Hi & _).
intros b len Alloc.
assert(K:forall a,owned_packet_cell x parent a ->memory en a=memory x a).
{ intros a A;destruct(N.lt_ge_cases(w2n a)scratchStart)as[L|H];[exact(LowKeep a A L)|exact(Hi a H)]. }
destruct Alloc as[T|(l & cap & Slot & Data & Cap & Small & Heap & ->)].
- pose proof(relocated_back x en parent prev b len Fullx K T)as Old.
destruct Cx as(O & Rt & Seg);split;[now left|exists O;exact(conj Rt(proj1(Seg parent prev(or_introl eq_refl)b len Old)))].
- destruct Fullx as(tab & keys & nodes & ord & max & size & stride & Tab & _).
assert(P:gas_cell x parent 88=panSem.Word l).
{ rewrite <-Slot;unfold gas_cell;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i [0;8;16] ->gas_cell en l i=gas_cell x l i).
{ intros i I;unfold gas_cell;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
split;[right;exists l,cap;auto 8|exact(proj2(Logx l b cap P Data Cap Small Heap))].
Qed.
End Entry.
End Qcnf.

Module QcBB.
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
Import Qdrn QaCR QbQQ QaBe Qb2s QS1 QpX Qdd QmN Qrq QY Qij Qc2 QcY Qbf QbM Qip Qdm QeE QaE Qb4 QbB QQ QcZ QcW Qab Qcu QJ Qac Qaa QN.
Import QVJ Qa8P QNy Qapv.
Import Qcbs QaQV QFm QaP.
Import Qb3h QbjO QamV Qaw Qas.
Import QaWT QcmH Qcn QaK.
Import QcA Qag.
Import Qb3i Q5U Qbpl QFT QbD.
Import Qcnf.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qc2.finish_body).

Definition finish_packet_loss cut:Prop:=
exists x y en z result,Qb4.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\cut<=clock y /\
Layout y /\G y /\Boundary y /\~Good y /\
Layout x /\G x /\Good(dec_clock x) /\Boundary x /\
reached frame_iteration (dec_clock x) body en /\mapped en /\G en /\Layout en /\
epilogue_protected x en /\preserves_reservations x en bs tx msg fence first /\
evaluate(body,en)=(Some result,z) /\cut<=clock z /\~Good z /\
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\
(forall rv,result=panSem.Return rv ->state_frame y=state_frame z) /\
(forall e r,active_child z e ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) ->return_view z e r) /\
(exists ws item,live_cache x ws item /\live_cache en ws item) /\
exists child rec parent prev kind message rest,
current_chain x child rec ((parent,prev)::rest) /\frame_link x rec parent prev kind message /\
kind<>n2w 0 /\w2n child+280<=w2n prev /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell en rec 16=panSem.Word kind /\
parked_return_entry bs pl rows n bo arr tx log buf msg fence first en /\
call_records x en tx msg /\return_parent x en child rec parent prev kind message rest /\
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo /\
(kind<>n2w 2 ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first en) /\
parent_ready x bs tx msg fence first parent rec /\
joint_log_rows x child parent bs pl rows n bo arr tx log buf address msg fence first lo.

Theorem finish_loss_at cut:
mapped head ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
child_packet_loss bs pl rows n bo arr tx log buf address msg fence first lo start head cut Layout G ->
finish_packet_loss cut.
Proof.
intros M Fit Before After Low Addr (x & y & Trace & On & Iter & Next & Bound & Cx & Gx & Cy & Gy & Shape & Old & Bad &
Bx & By & Ready & mid & fin & ep & en & z & At & X & Done & End & Go & Y & Epi & Test & Arm & Eval & Same & Visit & Exit).
pose proof(path_mapped _ _ _ _ M(buffer_prefix_reached head x Trace))as Mx.
destruct(cleanup_epilogue start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)
as(Me & Ge & Ce & H & R & Cache & Rows).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Arm Visit))as Hit.
assert(Fy:state_frame y=state_frame fin)by(rewrite Y;reflexivity).
assert(Out:exists result,evaluate(body,en)=(Some result,z) /\~Good z /\
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn)).
{ destruct Exit as[(rv & Return & Frame)|(exn & Throw & h & u & Hz & Catch & U)].
- exists(panSem.Return rv);split;[exact Return|split;[|left;now exists rv]].
intro Ok;apply Bad;exact(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo z y (eq_trans Fy Frame) Ok).
- exists(Exception(strlit "EvmErr")exn);split;[exact Throw|split;[|right;now exists exn]].
intro Ok;apply Bad.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite Hz;exact(mapped_preserved _ _ _ _ Throw Me)).
pose proof(eq_trans Fy U)as Yu.
apply(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo u y Yu).
refine(catch_packet bs pl rows n bo arr tx log buf address msg fence first lo h u Before After Mh _ Catch
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo z h Hz Ok)).
destruct By as(((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & Inv) & _) & _) & _).
pose proof(proj1 Live)as St;pose proof St as(Ev & Cur & _).
destruct(Inv ev rec tail(conj Ev(conj Cur Spill)))as((l & _ & (Full & _) & _) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exists ev,rec;refine(conj Fr(conj (executing_stack_floor y ev rec Live)(conj Gap _))).
change(startup_stack(state_frame u)ev rec /\full_packet(state_frame u)ev rec);rewrite <-Yu;exact(conj St Full). }
destruct Out as(result & Run & Lost & Flow).
assert(ReturnFrame:forall rv,result=panSem.Return rv ->state_frame y=state_frame z).
{ intros rv Eq;rewrite Eq in Run;destruct Exit as[(v & E & Fz)|(ex & E & _)].
- exact(eq_trans Fy Fz).
- rewrite Run in E;discriminate. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Iter Run)as Le.
exists x,y,en,z,result;do 20 (split;[assumption|]);split;[lia|];refine(conj Lost(conj Flow(conj ReturnFrame _))).
split.
{ refine(boundary_view start y z bs pl rows n bo arr tx log buf address msg fence first lo By _).
destruct Exit as[(rv & Return & Frame)|(exn & Throw & h & u & Hz & Catch & U)].
- left;exact(eq_trans Fy Frame).
- right;exists h,u;split;[|exact(conj Hz(conj Catch(eq_trans Fy U)))].
change(mapped(state_frame h));rewrite Hz;exact(mapped_preserved _ _ _ _ Throw Me). }
split;[exact Cache|].
destruct Rows as(child & rec & parent & prev & kind & message & rest & Chain & Link & Nk & Ahead & Cur & Tag & JointRows).
exists child,rec,parent,prev,kind,message,rest;do 6(split;[assumption|]).
assert(L:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) mid X).
destruct Old as((_ & Active) & _).
destruct(Active child (proj1 Chain))as(prior & Reg & Fl & _);exists prior;exact(conj Reg Fl). }
pose proof(path_clock_bound _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep & Bank & Joint).
split.
{ exact(cleanup_parked start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en (path_mapped _ (dec_clock x) _ _ Mx At)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
Ge L Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same). }
split.
{ pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address lo mid ep
(path_mapped _ (dec_clock x) _ _ Mx At) L Before After Low Addr Epi)as Restore.
exact(call_records_trans x mid en tx msg (call_records_frame x mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same))). }
assert(Selected:return_parent x en child rec parent prev kind message rest).
{ destruct(selected_parent start x ep en Bank Test Same H)as(c & r & p & v & tag & m & tail & Target).
pose proof Target as((A & B & Sp) & (_ & _ & T0 & M0) & _).
pose proof Chain as(Ev & Rc & Sc).
rewrite Ev in A;injection A as <-;rewrite Rc in B;injection B as <-.
pose proof(chain_determined x child rec _ Sc _ Sp)as Eq;injection Eq as <- <- <-.
destruct Link as(_ & _ & T1 & M1).
rewrite T1 in T0;injection T0 as <-;rewrite M1 in M0;injection M0 as <-;exact Target. }
split;[exact Selected|].
split.
{ exact(cleanup_parent_live start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en child rec parent prev kind message rest (path_mapped _ (dec_clock x) _ _ Mx At)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
Ge L Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same Selected). }
split.
{ intro Kind.
destruct(cleanup_entry start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en (path_mapped _ (dec_clock x) _ _ Mx At)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
Ge L Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same)
as[(Entry & Live)|(r & Rc & Two)].
{ exact Entry. }
rewrite Cur in Rc;injection Rc as <-;rewrite Tag in Two;exfalso;apply Kind;now injection Two. }
destruct Ready as(_ & _ & Saved & _).
split;[|exact JointRows].
apply(proj1(Saved rec parent (ex_intro _ child(ex_intro _ rec(ex_intro _ ((parent,prev)::rest)
(conj Chain(or_introl eq_refl))))))).
Qed.
End Cleanup.
End QcBB.

Module QccB.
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
Import Qnx QFT Qjm Qdd QmN QNy QgR QY QZ QaK QN Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma deposit_head (before s:state 64 HostMemory.HostMemory) start bs tx msg fence first child rec parent prev message rest:
banked_buffer_head start before ->epilogue_protected before s ->call_records before s tx msg ->preserves_reservations before s bs tx msg fence first ->
readable_target bs tx msg fence first before child ->gas_cell before child 112=panSem.Word message ->
return_parent before s child rec parent prev (n2w 2) message rest ->
readable_target bs tx msg fence first s child /\gas_cell s child 112=panSem.Word message /\
bank_excludes_record s child rec.
Proof.
intros Bank Protection Calls Pass Loc Msg Return.
pose proof Return as((Ev & Cur & _) & _ & _ & Fr & _).
destruct Bank as(e & r & tail & root & stack & ((A & C & _) & Ex & _) & _).
unfold active_child in A;rewrite Ev in A;injection A as <-.
rewrite Cur in C;injection C as <-.
destruct Protection as(High & Keys & _).
assert(WordKeep:forall i,i<=232 ->gas_cell s child i=gas_cell before child i).
{ intros i Small;unfold gas_cell;apply High.
destruct Fr as(Lo & Hi & _);change(w2n heap_limit)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
assert(LocS:readable_target bs tx msg fence first s child).
{ refine(readable_target_regions bs tx msg fence first before s child _ _ (WordKeep 112 ltac:(lia)) Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n heap_limit)with scratchStart;pose proof(proj1 Fr);lia. }
assert(ExS:bank_excludes_record s child rec).
{ destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto. }
exact(conj LocS(conj(eq_trans(WordKeep 112 ltac:(lia))Msg)ExS)).
Qed.
End QccB.

Module QbWY.
Import Qcb QcJ.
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
Import Qnx QFT QaWO QWj QFm Qczq QpX Q5U Qjm Qdd QmN Q44 QNy Qa13 Qavg QgR QY QT QU Qc2 QlY Qap QZ QaK QaE QQ QIf Qa7 Qai QJ Qac QbE QN QG QdJ Qae.
Import QjA Qacz.
Import QccB.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition creation_resume (head s z:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:Prop:=
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
exists sn mid u last,reached finish_body s creation_finish_prefix sn /\state_frame sn=state_frame s /\
has_word sn(strlit "kind")(n2w 2) /\has_word sn(strlit "child")child /\has_word sn(strlit "msg")message /\
evaluate(creation_finish_prefix,sn)=(None,mid) /\
G mid /\mapped mid /\call_records s mid tx msg /\replay_extension s mid bs tx msg /\
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory s a) /\
(forall name,List.In name [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\
(gas_cell mid child 160<>panSem.Word(n2w 0) \/
(gas_cell mid child 160=panSem.Word(n2w 0) /\returned_deposit s sn mid child message /\Live mid /\setter_child mid child rec bs tx msg /\
setter_words s mid bs tx msg fence first)) /\
reached finish_body s finish_dispatch u /\
has_word u(strlit "child")child /\has_word u(strlit "kind")(n2w 2) /\has_word u(strlit "msg")message /\
state_frame u=state_frame(switch_parent mid parent prev) /\
evaluate(finish_dispatch,u)=(Some result,last) /\state_frame last=state_frame z /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\
saved_exit s u parent prev bs tx msg fence first.

Theorem creation_handoff input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
banked_buffer_head start before ->epilogue_protected before s ->call_records before s tx msg ->preserves_reservations before s bs tx msg fence first ->
readable_target bs tx msg fence first before child ->gas_cell before child 112=panSem.Word message ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
evaluate(finish_body,s)=(Some result,z) ->
creation_resume head s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return M Gs Ls Fit Low Addr Flow Run.
destruct(classic(normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Failed].
2:{ destruct(failed_switch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run)
as(en & mid & Site & Frame & Kind & Ch & Ms & Pre & _ & _ & Next).
destruct(Next Failed)as(Gm & (High & Keys) & Records & Flag & Pres & Replay & u & last & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
exists en,mid,u,last;do 6(split;[assumption|]).
refine(conj Gm(conj(mapped_preserved _ _ _ _ Pre Me)
(conj(call_records_trans s en mid tx msg (call_records_frame s en tx msg Frame) Records)
(conj(replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay)
(conj _(conj _(conj(or_introl Flag) Rest))))))).
- intros q I Away;rewrite <- (f_equal memory Frame:memory en=memory s).
destruct Return as(_ & _ & _ & _ & Bottom & _);exact(High q ltac:(lia) Away).
- intros key I;rewrite(Keys key I),(f_equal globals Frame:globals en=globals s);reflexivity. }
destruct(deposit_head before s start bs tx msg fence first child rec parent prev message rest
Bank Protection Calls Pass Loc Msg Return)as(LocS & MatchS & ExS).
destruct(normal_switch input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
MatchS ExS Parked Return Normal)
as(mid & u & last & (sn & Site & Frame & Kind & Ch & Ms & Pre & Ret) & Kept & Dom & Grow & Gm & Lm & Cm & Zero & Mm & Records & Replay & Upper & Globals & Rest).
exists sn,mid,u,last;do 6(split;[assumption|]).
exact(conj Gm(conj Mm(conj Records(conj Replay(conj Upper(conj Globals
(conj(or_intror(conj Zero(conj Ret(conj Lm(conj Cm Kept)))))Rest))))))).
Qed.
End QbWY.

Module QcUX.
Import alignment.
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

Import QcA Qaeb QS1 Qa7f QaNq QEV QaXY Qas QamV Qaq Qip QaK QaE Qye QN Qam QeP Qad Qbk Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma packet_high_frame (en u:state 64 F) ev rec:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->active_child en ev ->active_child u ev ->full_packet u ev rec ->
memaddrs u=memaddrs en ->be u=be en ->
(forall k,List.In k storage_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) ->
(forall p,w2n p+8<=scratchStart ->memory u p=memory en p) ->
(forall p,packet_header_band ev rec p ->memory u p=memory en p) ->
Good en ->Good u.
Proof.
intros Before After Fr A Ev Packet D B0 Keep Words Band ((Logs & Active) & Clear & Capacity).
destruct(packet_header_band_back en u ev rec Fr Packet Band)as(Alloc & Header).
assert(J:forall k,List.In k rollback_counter_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k)
by(intros k I;apply Keep;right;apply in_or_app;now right).
assert(Keys:forall k,List.In k table_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k)
by(intros k I;apply Keep;right;apply in_or_app;now left).

assert(HeapStep:forall hp,heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->table_heap_frame en u hp hp).
{ intros hp H Al Max;constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|
exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B0|].
intros;apply Words;change(w2n hp<=scratchStart)in Max;lia. }
assert(Id:forall e,active_child u e ->e=ev).
{ intros e Ae;change(active_child u ev)in Ev;unfold active_child in Ae,Ev;rewrite Ev in Ae;now injection Ae. }
split;[split|split].
- intros e Ae;rewrite(Id e Ae);intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1 & H2 & H3).
destruct(Logs ev A v d c H1 H2 H3 Small Heap)as(Floor & owns & R & Has).
split;[exact Floor|exists owns;split;[|exact Has]].

pose proof R as(hp & _ & _ & _ & H & Al & Max & _).
exact(owning_heap_frame en u bs tx msg fence first owns hp hp R (HeapStep hp H Al Max)).
- intros e Ae;rewrite(Id e Ae).
destruct(packet_live_rows en en ev bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first lo (Active ev A))as(L & Rows & Sep).
refine(packet_from_rows u ev bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L _ _).

+ pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
exact(rows_heap_step en u hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows (HeapStep hp H Al Max) J Before After).
+ intros r I b len c k Hit;exact(Sep r I b len c k (Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(ws & item & b & len & c & k & (hp & H & Al & Max & Low & R) & Hit & Rest).
apply(Clear ev A);exists ws,item,b,len,c,k;refine(conj _ (conj (Alloc b len Hit) Rest)).
exists hp;split;[unfold heap_ptr_at in H;rewrite Keys in H by(cbn;tauto);exact H|].
refine(conj Al(conj Max(conj Low(cache_regions_frame u en hp hp ws item R (N.le_refl _) _ (eq_sym D) (eq_sym B0) _)))).

+ symmetry;apply Keep;now left.
+ intros b0 n0 p Seg Fit;symmetry;apply Words.
pose proof(cache_regions_fit u hp ws item Low R b0 n0 Seg)as(_ & _ & End).
unfold contained_word in Fit;change(w2n hp<=scratchStart)in Max;lia.
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1 & H2 & H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End QcUX.

Module Qdro.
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

Import QS1 Qa7f QcUX QaXY QaW QqX QZ Qaq Qb5 Qip Qbo QaK QaE QQ QJ QN QLb QbH.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.



Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.
Lemma packet_release(s t:state 64 F) (ev rec:word 64) r:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
active_child t ev ->full_packet t ev rec ->evaluate(cleanup_release,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Et Packet Run Gi.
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
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_registered _ Kk) s t _ (proj1 M) Run). }

refine(packet_high_frame bs pl rows n bo arr tx log buf address msg fence first lo s t ev rec Before After Fe Ev Et Packet Dom Be Keys _ _ Gi).
- intros;apply HK;lia.
- intros p H;apply HK;unfold packet_header_band in H;lia.
Qed.
End CatchPacket.
End Qdro.

Module QcBC.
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
Import QaCR Qdro QS1 QpX Qrq QtP Qah Qcn Qc2 QlY QqX Qip QaK QaE QEv QQ QcW Qac QN Qcs.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qc2.finish_body).

Lemma loss_before_release u last result parent prev:
mapped u ->active_child u parent ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord prev) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,u)=(Some result,last) ->~Good last ->
(forall rv,result=panSem.Return rv ->exists y,Boundary y /\state_frame y=state_frame last) ->
exists v o,evaluate(dispatch_before_release,u)=(o,v) /\~Good v /\
((o=None /\evaluate(cleanup_release,v)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(o=Some result /\v=last /\exists exn,result=Exception(strlit "EvmErr")exn)).
Proof.
intros M A Cur Before After Flow Run Bad Packet.
destruct(finish_dispatch_globals u last _ (proj1 M) Run)as(Evr & Cvr).
change(evaluate(Seq dispatch_before_release cleanup_release,u)=(Some result,last))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,u))as[[q|]v]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Prefix|split;[exact Bad|]].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mv.
destruct Flow as[(rv & ->)|(exn & ->)].
2:{ exfalso;exact(cleanup_helpers_avoid_evm cleanup_release ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) v last exn (proj1 Mv) Run). }
destruct(Packet rv eq_refl)as(y & (((((e & r & tail & root & stack & Live & Nest & Spill & _) & Inv) & _) & _) & _) & Y).
pose proof(proj1 Live)as(Act & Rc & _);unfold active_child in Act.
rewrite(f_equal (@globals 64 _) Y:globals y=globals last),Evr in Act.
rewrite(f_equal (@globals 64 _) Y:globals y=globals last),Cvr,Cur in Rc;injection Rc as <-.
unfold active_child in A;rewrite A in Act;injection Act as <-.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & _) & _).
pose proof(proj1 Live)as(Ay & Cy & _).
destruct(Inv parent prev tail(conj Ay(conj Cy Spill)))as((l & _ & (Fy & _) & _) & _).
assert(Full:full_packet last parent prev)by(change(full_packet(state_frame last)parent prev);rewrite <-Y;exact Fy).
assert(Ev:active_child v parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,u)(proj1 M)dispatch_before_release_check None v Prefix);exact A. }
assert(Et:active_child last parent)by(unfold active_child;rewrite Evr;exact A).
exists v,None;split;[exact Prefix|split].
+ intro Ok;apply Bad;exact(packet_release bs pl rows n bo arr tx log buf address msg fence first lo Before After v last parent prev _ Mv Fr Ev Et Full Run Ok).
+ left;split;[reflexivity|split;[exact Run|now exists rv]].
Qed.
End Cleanup.
End QcBC.

Module QcUY.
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
Import QcBC QaCR QbRe QaBe QS1 Qa7f QpX QaZC QaWT Qrq QY Qah QU QMv Qcn Qc2 QlY QqX Qb5 Qbo QaK QaE QEv QQ QcW Qnz QJ Qac QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qc2.finish_body).

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Definition creation_arm_loss en s child parent prev:Prop:=
exists p x v o,state_frame x=state_frame s /\has_word x(strlit "child")child /\
((gas_cell s child 160<>panSem.Word(n2w 0) /\p=failed_message_arm) \/
(gas_cell s child 160=panSem.Word(n2w 0) /\p=successful_create_result)) /\
reached body en p x /\evaluate(p,x)=(o,v) /\
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\
~Good v /\return_view v parent prev.

Lemma creation_arm_loss_at en s last result parent prev child empty:
mapped s ->active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached body en finish_dispatch s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->~Good last ->
(forall rv,result=panSem.Return rv ->exists y,Boundary y /\state_frame y=state_frame last) ->
return_view last parent prev ->creation_arm_loss en s child parent prev.
Proof.
intros M A Cur K Child Empty At Before After Result Dispatch Bad Packet View.
destruct(loss_before_release start bs pl rows n bo arr tx log buf msg fence first packet address
s last result parent prev M A Cur Before After Result Dispatch Bad Packet)as(t & r & Run & Lost & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
destruct(creation_arm_at body en s t child empty r At K Child Empty Run Flow)as(p & v & C & CasesP & Site & Arm & Frame).
exists p,(set_var(strlit "empty")(ValWord empty)s),v,r.
refine(conj eq_refl(conj C(conj CasesP(conj Site(conj Arm(conj Flow(conj _ _))))))).
- intro Ok;apply Lost;exact(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo v t Frame Ok).
- refine(view_back v last parent prev _ View).
intros q Obs;rewrite <-(f_equal (@memory 64 _) Frame:memory t=memory v).
destruct Cases as[(-> & Release & rv & Return)|(_ & -> & _)];[|reflexivity].
destruct(Packet rv Return)as(y & (((((e & rec & tail & root & stack & Live & Nest & _) & _) & _) & _) & _) & Y).
pose proof(proj1 Live)as(Act & _);unfold active_child in Act,A.
destruct(finish_dispatch_globals s last _ (proj1 M) Dispatch)as(Evr & _).
rewrite(f_equal (@globals 64 _) Y:globals y=globals last),Evr,A in Act;injection Act as <-.
destruct(nested_frame_geometry _ _ _ Nest)as(((_ & Roof & _) & _) & _).
change scratchEnd with 2965299200 in Roof.
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
refine(run_memory_cell cleanup_release t q(proj1 Mt)_ (cleanup_release,t)(reached_root _ _)release_writes_checked _ last Release).
destruct release_checked as(Calls & Glob & Checked).
apply(frame_slots_separate _ _ _ _ _ _(proj1 Mt)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Checked).
intros i[<-|[]] Eq.
unfold return_observed,packet_header_band in Obs;rewrite Eq,(proj1 WORD_ADD_0)in Obs;lia.
Qed.
End Cleanup.
End QcUY.

Module Qdrp.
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

Import QS1 Qa7f QcUX QaXY QaW QqX QZ Qaq Qb5 Qip Qbo QaK QaE QQ QJ QN QLb QbH.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma packet_copy_release (x s t:state 64 F) (ev rec:word 64) r:
mapped x ->frame_record ev ->active_child x ev ->active_child s ev ->active_child t ev ->
full_packet t ev rec ->w2n rec+104<=w2n ev ->selected_output_range x scratchStart (w2n rec) ->
evaluate(cleanup_copy,x)=(None,s) ->evaluate(cleanup_release,s)=(r,t) ->Good x ->Good t.
Proof.
intros Mx Fe Ex Ev Et Packet Gap Range Copy Run Gi.
pose proof(mapped_preserved _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(selected_copy_frame x s scratchStart (w2n rec)(proj1 Mx) End Range Copy)as K.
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
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_registered _ Kk) s t _ (proj1 M) Run). }


refine(packet_high_frame bs pl rows n bo arr tx log buf address msg fence first lo x t ev rec Before After Fe Ex Et Packet
(eq_trans Dom Dx) (eq_trans Be Bx) _ _ _ Gi).
- intros k I;rewrite Keys by exact I.
exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))copy_registered _ I) x s _ (proj1 Mx) Copy).
- intros;rewrite HK by lia;apply K;now left.
- intros p H;unfold packet_header_band in H;rewrite HK by lia;apply K;right;lia.
Qed.
End CatchPacket.
End Qdrp.

Module Qdrq.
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
Import QcBC QaCR Qdrp QS1 QpX Qrq QtP Qah QU Qc2 QlY QqX Qnu Qip QaE QEv QQ QsD QcW Qnz QJ Qac QN Qug QLb.
Import QaWT QcmH Qcn QaK.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qc2.finish_body).

Definition message_arm_loss en s parent (prev:word 64):Prop:=
exists p u o,(p=failed_message_arm \/p=returned_message_arm) /\reached body en p s /\
evaluate(p,s)=(o,u) /\(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\
((~Good u /\return_view u parent prev) \/ (o=None /\~selected_output_range u scratchStart(w2n prev))).

Lemma message_arm_loss_at en s last result parent prev kind:
mapped s ->active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached body en finish_dispatch s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->~Good last ->
(forall rv,result=panSem.Return rv ->exists y,Boundary y /\state_frame y=state_frame last) ->
return_view last parent prev ->message_arm_loss en s parent prev.
Proof.
intros M A Cur K NC At Before After Result Dispatch Bad Packet View.
destruct(loss_before_release start bs pl rows n bo arr tx log buf msg fence first packet address
s last result parent prev M A Cur Before After Result Dispatch Bad Packet)as(t & r & Run & Lost & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
((~Good u /\return_view u parent prev) \/ (o=None /\~selected_output_range u scratchStart(w2n prev))) ->message_arm_loss en s parent prev).
{ intros u o Pick OK Fail;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists failed_message_arm,u,o;exact(conj(or_introl eq_refl)(conj Arm(conj Pick(conj OK Fail)))).
- exists returned_message_arm,u,o;exact(conj(or_intror eq_refl)(conj Arm(conj Pick(conj OK Fail)))). }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
exact(Transfer u (Some q) Pick Flow (or_introl(conj Lost View))).
- refine(Transfer u None Pick (or_introl eq_refl) _).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run). }
destruct Cases as[(_ & Release & rv & ->)|(E & _)];[|discriminate E].
destruct(classic(selected_output_range u scratchStart(w2n prev)))as[Range|No];[|right;auto].
destruct(finish_dispatch_globals s last _ (proj1 M) Dispatch)as(Evr & Cvr).
destruct(Packet rv eq_refl)as(y & (((((e & r & tail & root & stack & Live & Nest & Spill & _) & Inv) & _) & _) & _) & Y).
pose proof(proj1 Live)as(Act & Rc & _);unfold active_child in Act.
rewrite(f_equal (@globals 64 _) Y:globals y=globals last),Evr in Act.
rewrite(f_equal (@globals 64 _) Y:globals y=globals last),Cvr,Cur in Rc;injection Rc as <-.
unfold active_child in A;rewrite A in Act;injection Act as <-.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(Ay & Cy & _).
destruct(Inv parent prev tail(conj Ay(conj Cy Spill)))as((l & _ & (Fy & _) & _) & _).
assert(Full:full_packet last parent prev)by(change(full_packet(state_frame last)parent prev);rewrite <-Y;exact Fy).
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
assert(Et:active_child last parent)by(unfold active_child;rewrite Evr;exact A).

assert(Eu:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(choice,s)(proj1 M) ltac:(vm_compute;reflexivity) None u Pick);exact A. }
left;split.
2:{ refine(view_back u last parent prev _ View).
exact(copy_release_observed u t last parent prev _ (mapped_preserved _ _ _ _ Pick M) Fr Ev Gap Range Run Release). }
intro Ok;apply Bad.
exact(packet_copy_release bs pl rows n bo arr tx log buf address msg fence first lo Before After u t last parent prev _
(mapped_preserved _ _ _ _ Pick M) Fr Eu Ev Et Full Gap Range Run Release Ok).
Qed.
End Cleanup.
End Qdrq.

Module Qdrr.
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
Import QbdQ QaQV Qas QY QamV QcY QaK QIf Qac QqI QN QeP.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma resume_log_packet {F}(s u:state 64 F) child rec parent previous kind message bs pl rows n bo arr tx log buf address msg fence first lo:
beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->
active_child s child ->active_child u parent ->
state_frame u=state_frame(switch_parent s parent previous) ->
packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo ->
active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & Old) Cur (Pa & Pr & Ki & Ms) Act New Frame Safe.
pose proof Stack as(Ev & Rc & _);unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).

assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Unique:forall e,active_child u e ->e=parent).
{ intros e H;unfold active_child in H,New;rewrite New in H;now injection H. }
split;intros e E;rewrite(Unique e E);[|exact Safe].
intros l data cap Slot Data Cap Small Cold.
unfold gas_cell in Slot,Data,Cap;rewrite Mem in Slot,Data,Cap.
destruct(Old l data cap Slot Data Cap Small Cold)as(Fit & owns & Rt & O).
split;[exact Fit|exists owns;split;[|exact O]].
apply(runtime_tables_heap_frame s u bs tx msg fence first owns Rt Dom(f_equal(@be 64 F)Frame)).
- intros k InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity.
- intros;now rewrite Mem.
Qed.
End Qdrr.

Module Qdrs.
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
Import QaCR QS1 QpX QaQV QmN QcmE QbfR QaWT Q1k Q2B Qby Qas QY QU Qwf QqX Qnu QcY Qip Qdm QaK Qct Qmd QaE QQ QED QIf QsD Qnz QMP Qac Qlj Qhl QN QeP QgK.
Import QbL9 Qrq QaXY QbdQ QbhK.
Import QcmF QaTQ.
Import QcAC Qa8X QbL8 Qad.
Import QbfQ QcA.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition accounting_loss (start:S) kb (u:S) parent previous:Prop:=
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\
full_packet u parent previous /\
(parked_cache_overlap u parent msg \/ ~log_capacity_ok u).

Theorem accounting_loss_at (start head x s u v:S) child rec parent previous kind message rest p o cell dir floor packet stop kb:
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
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo ->
~Good v ->(exists ws item,live_cache x ws item /\live_cache s ws item) ->
suspended_loss x parent msg /\accounting_loss start kb u parent previous.
Proof.
intros builder G Bx Chain Prot Before After M Gs (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _) Act Cur (Pa & Pr & Ki & Ms) Ahead Pl Bo Frame Ch Which Arm Flow ViewEnd Layout Active Lost Caches.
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
pose proof(storage_switch start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u parent previous Frame Layout)as Lu.
enough(BadStart:parked_cache_overlap u parent msg \/ ~log_capacity_ok u).
{ exact(conj (before_resume x s u parent previous msg Prot Frame Caches (proj1(proj1 Iu)) Fr Pu BadStart)
(conj Lu(conj Pu BadStart))). }
destruct(classic(parked_cache_overlap u parent msg))as[Conflict|Clear];[now left|right].
destruct(classic(log_capacity_ok u))as[Capacity|Small];[exfalso|exact Small].
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold active_child in E,A.
rewrite A in E;injection E as <-;exact Clear. }
destruct Which as[->| ->].
- destruct(failed_arm_result_entry s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
destruct(failed_layout_before_result start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
s u a c child parent Joint Act Mu Ch Fr (proj1(proj1 Ic)) View Lu Roll Account)as(La & Lc).
exfalso;apply Lost.
pose proof(failed_packet_before_result start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
s u a c child parent previous Joint Act Mu Ch Fr Low Gap Parent Iu Bu Zero Pu View Lu La Roll Account Gu0)as Ok.
destruct Lc as(ws & item & L & _ & _ & _ & _ & (Cache & _) & _).
exact(result_packet c v failed_message_result parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After (or_introl eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd (ex_intro _ ws(ex_intro _ item Cache)) Ok).
- destruct(returned_arm_result_entry head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).
destruct(success_layout_before_result start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
u c child parent previous Mu Fr Above Ch Iu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Active Lu Succ)
as[Lc|Conflict];[|contradiction].
assert(Bad:~Good c).
{ intro Ok;apply Lost.
destruct Lc as(ws & item & L & _ & _ & _ & _ & (Cache & _) & _).
exact(result_packet c v cleanup_result parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After (or_intror eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd (ex_intro _ ws(ex_intro _ item Cache)) Ok). }
destruct(success_headers_loss start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb
Before After Mu Fr Above Ch Iu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Lu Succ (proj1(proj1 Ic)) Gu0 Bad)as(hp & Hhp & Missing).
apply Missing.
refine(return_headers u c hp child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Succ Capacity Hhp _).
destruct(proj1(proj1(proj2 Iu)))as(h & _ & _ & _ & Ptr & Al & Max & _).
unfold heap_ptr_at in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as <-.
exact(return_collection u c parent previous hp child Mu Fr Above (proj1(proj1 Iu)) Ch Hhp Max Al Pu Succ).
Qed.
End Return.
End Qdrs.

Module Qdrt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWG Qbpi QMy Qapv Qajj Qrq QaJo Qbzh QGa QiE Qij QaU Qfs Qbf Qc5 QaK QLn Qql QQ QcW QbO QaO QeI QwH QrG QJ Qac Qag QMK Qaa QN Q2C QG QaF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem suspended_after_load input ctxt s0 clock0 (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb r p k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock clock0 s0 in
let s:=dec_clock x in
reached QG.entry_call start frame_iteration s ->
mapped x ->reserved_full_head start x bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
parked_edge t r p ->suspended_writer x t pl bs msg r p ->saved_pending s t k after_load_filter.
Proof.
intros D start s At M (((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & _)
(ws & item & _ & _ & _ & _ & Loc & (Cache & _) & _) Run Work Edge Bad.
pose proof(proj1 Live)as(Ev & Cur & _).
pose proof Cache as(hp & H & A & Max & _).
destruct(classic(cleanup_step s t k))as[Finish|Go];[now left|right].
destruct(frame_iteration_split s t k(proj1 M)Run Work)as[Finish|(pc & u & op & j & Pc & Fetch & Call & Grade & End & Cost)];[contradiction|].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj
(reached_iteration_dispatch frame_iteration s s t k pc(proj1 M)(reached_root _ _)Run Work Go Pc)
(conj Call(conj End _))))).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor x ev rec Live)as Low.
assert(Fail:priced_stack_at en op ->bank_words en u ev rec ->False).
{ intros Price Bank.
assert(Bt:bank_words x t ev rec).
{ refine(bank_words_data x u t ev rec _ Bank).
change(Qag.memory_globals(state_frame t)=Qag.memory_globals(state_frame u));now rewrite End. }
refine(observed_safe x t ev rec tail root stack r p pl bs msg (conj Ev(conj Cur Spill)) Nest
(proj1(proj1 Bt))(proj2 Bt) _ Edge Bad).
change(cache_step x (state_frame t) pl bs msg);rewrite End.
exact(priced_cache_step en u ev rec hp ws item pl bs msg op Cache Loc H Price Fetch M Fr Low Gap(proj1 Live) Call). }
assert(No:~(w2n op=53 \/exists c,w2n op=jump_byte c)).
{ intro Test.
assert(Price:priced_stack_at en op)by(left;right;right;right;destruct Test as[Hit|Hit];[now left|right;now left]).
apply(Fail Price).
change(eval en frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Test as[Data|(c & Jump)].
- rewrite Data in Fetch.
exact(calldata_frame_bank input ctxt s0 clock0 en u ev rec D
(reached_trans _ _ _ _ _ _ At (reached_iteration_dispatch frame_iteration s s t k pc(proj1 M)(reached_root _ _)Run Work Go Pc))
Fetch M Fr Gap Live Call).
- rewrite Jump in Fetch;exact(jump_frame_banks c en u ev rec Fetch M Fr Gap Live Call). }
split.
- destruct(extended_bank_byte(w2n op))eqn:C;[|exact(outside_bank op C)].
exfalso;apply(Fail(or_introl(bank_priced op C))).
exact(extended_bank_byte_frame en u ev rec hp (w2n op) C Fetch M Fr Low Gap H Max Live Call).
- split.
+ intro E;exact(Fail (or_intror(or_introl E))(early_bank en u ev rec op E Fetch M Fr Gap Live Call)).
+ split.
2:{ exact(conj(fun E=>No(or_introl E))(conj(fun E=>No(or_intror(ex_intro _ false E)))(fun E=>No(or_intror(ex_intro _ true E))))). }
intro Short;apply(Fail(or_intror(or_intror Short))).
destruct Short as(other & Active & Test);unfold active_child in Active;change(active_child x other)in Active.
unfold active_child in Active,Ev;rewrite Ev in Active;injection Active as <-.
exact(short_operand_dispatch_bank en u ev rec op M Fr Gap Live Test Fetch Call).
Qed.
End Qdrt.

Module Qdru.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QsJ Qiq Qbpi Qczi QbCT Qh6 QBX Qbb5 Qapv Qajj Qrq Q0E Qcmg QaJo Qbzh QgR Qah QL1 QiE Qij QaU Qbf Qc5 QaK QaE QQ QMh QzB QcW QbO Qrp QJ Qac Qag Qaa QN QG Qad QLv Qax.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem suspended_after_memory input ctxt s0 k (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped x ->reached QG.entry_call start frame_iteration (dec_clock x) ->
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->guest_arenas x ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n pl+64<=w2n bs ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->banked_buffer_head start x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
parked_edge t r p ->suspended_writer x t pl bs msg r p ->
saved_pending (dec_clock x) t j after_arith_filter ->saved_pending (dec_clock x) t j after_memory_filter.
Proof.
intros D start M At Key Arena Before After PL ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & _) & Pre & _)
BufHead Layout Edge Bad [Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj (conj Other _) _)))))).
all: pose proof(proj1 Live)as(Ev & Cur & _);
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _);
pose proof(executing_stack_floor x ev rec Live)as Low;
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit;
change(eval en frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;
intro Test.
all: assert(Fail:bank_words en u ev rec ->cache_step en u pl bs msg ->False)by(
intros Bank Keep;
assert(Bt:bank_words x t ev rec)by(refine(bank_words_data x u t ev rec _ Bank);
change(memory_globals(state_frame t)=memory_globals(state_frame u));now rewrite End);
refine(observed_safe x t ev rec tail root stack r p pl bs msg (conj Ev(conj Cur Spill)) Nest
(proj1(proj1 Bt))(proj2 Bt) _ Edge Bad);
change(cache_step x (state_frame t) pl bs msg);rewrite End;exact Keep).
- destruct(lookup_keeps_cache input ctxt s0 k en u ev rec (w2n op) bs pl rows n bo arr tx log buf address msg fence first lo kb
D Hit Test Fetch M Fr Gap Live (owned_packet_frame x en _ _ _ _ _ eq_refl Pre)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) Key Call)
as(ws & item & Cache & Late).
apply Fail.
+ destruct Test as[E|E];rewrite E in Fetch.
* exact(arithmetic_frame_banks input ctxt s0 k en u ev rec (n2w 64) D Hit ltac:(vm_compute;reflexivity) Fetch M Fr Gap Live Call).
* exact(tload_frame_bank input ctxt s0 k en u ev rec D Hit Fetch M Fr Gap Live Call).
+ destruct Layout as(w & q & _ & _ & _ & _ & Loc & (Old & _) & _).
destruct(live_cache_unique en ws item w q Cache Old)as(-> & ->).
pose proof Cache as(h & H & _).
exists h,ws,item,item;split;[exact H|split;[exact Cache|split;[exact Loc|split;[intros X Away _;exact Away|exact Late]]]].
- destruct BufHead as(e & a0 & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold active_child in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
destruct Pre as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
destruct Layout as(ws & item & _ & _ & PW & _ & Loc & (Cache & _) & _).
pose proof Cache as(hp & H & _).
pose proof Hit as HitSite;clear Hit.
assert(Facts:bank_words en u ev rec /\
(forall key,List.In key [strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)key=FLOOKUP(globals en)key) /\
forall a,w2n a+8<=scratchStart ->memory u a=memory en a).
{ destruct Test as[Hit|(rev & Hit)];rewrite Hit in Fetch.
- exact(conj(mload_dispatch_bank en u ev rec Fetch M Fr Gap Live Buf Arena Call)
(proj2(mload_low_dispatch en u ev rec Fetch M Fr Low Gap(proj1 Live)Buf Arena Call))).
- exact(conj(output_dispatch_bank input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Gap Live Buf Arena Call)
(proj2(output_low_dispatch input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Low Gap Live Buf Arena Call))). }
destruct Facts as(Bank & Keys & Keep).

apply(Fail Bank).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
refine(interval_cache_step en u hp ws item pl bs msg ltac:(lia) ltac:(lia) Cache Loc H _ _ Dom Be _).
+ unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,en) (proj1 M) eq_refl _ _ Call).
+ intros a _;apply Keep.
Qed.
End Qdru.

Module Qdrv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiq QbCT QbaE QsK QrB QBX Qapv Qbj5 Qajj Qrq Qcmg QaJo Qbzh QgR Qah Qav QiE Qij Qap QaU Qbf Qc5 QaK QHc QQ QcW QbO QJ Qac Qag Qaa QN QG Qad Qax.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem suspended_after_range input ctxt s0 k (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->mapped x ->reached QG.entry_call start frame_iteration (dec_clock x) ->
guest_arenas x ->metered_head x ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->banked_buffer_head start x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
parked_edge t r p ->suspended_writer x t pl bs msg r p ->
saved_pending (dec_clock x) t j after_memory_filter ->saved_pending (dec_clock x) t j log_writer_filter.
Proof.
intros D start M Mx At Arena Meter Sponge PL ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & _) & Pre & _)
BufHead (ws & item & _ & _ & PW & _ & Loc & (Cache & _) & _) Edge Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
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
destruct BufHead as(e & r0 & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold active_child in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
pose proof Cache as(hp & H & _ & Max & _).
pose proof(keccak_ready_at_dispatch start en M (declaration_base guestAst _ s0 D) Hit)as KR.
destruct(memory_read_interval input ctxt s0 k en u (w2n op) ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap H Max Call)
as(_ & Keys & Keep).
destruct(saved_range_cells input ctxt s0 k en u (w2n op) ev rec D Hit Test (proj2 Other) KR Mx Arena Live Buf Fetch Fr Low Gap Call)
as(Bank & _).
assert(Bt:bank_words x t ev rec).
{ refine(bank_words_data x u t ev rec _ Bank).
change(memory_globals(state_frame t)=memory_globals(state_frame u));now rewrite End. }
refine(observed_safe x t ev rec tail root stack r p pl bs msg (conj Ev(conj Cur Spill)) Nest
(proj1(proj1 Bt))(proj2 Bt) _ Edge Bad).
change(cache_step x (state_frame t) pl bs msg);rewrite End.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
refine(cursor_cache_step en u hp ws item pl bs msg ltac:(lia) ltac:(lia) Cache Loc H _ _ Dom Be _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,en) (proj1 Mx) eq_refl _ _ Call).
- intros a A Bound;apply Keep;lia.
Qed.
End Qdrv.

Module Qdrw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QlL Qh6 QrB QQo Qatj QBX Qamq Qapv QaX5 QbfO Qayw Qajj QbhR QbmJ Qrq Q0E Qbch QaJo Qbzh Qbpo QgR Qas QY QT Qav QL1 QiE QdT QaU QZ Qbf QaK Qak QaE QpV QQ QbO Qo6 Qai QJ Qac Qaa QN QG Qgz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem suspended_tstore_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock sys ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
suspended_safe s t pl bs msg.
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
pose proof(Qav.declaration_base guestAst _ s0 D)as Base.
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
destruct(Watch 72(or_introl eq_refl))as((Xt & Obs) & _).
intros q v Edge.
refine(observed_safe s t ev rec tail root stack q v pl bs msg (conj Ev(conj Cur Spill)) N (proj1 Xt) Obs _ Edge).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(O:owned_packet_cell s ev (ev+n2w 88)%w)by(left;exists tab;split;[exact Name|now left]).
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi _ O ltac:(rewrite Off by lia;lia))
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:(ev+n2w 88)%w<>(ev+n2w 32)%w /\(ev+n2w 88)%w<>(ev+n2w 40)%w).
{ split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
destruct(tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb _
D M Base Root Site Cut U P After Fr Gap Lo (proj1 Live) Fields Key Kpl PL Layout Fetch Call
(conj Cls(conj Unt(conj Rx Skip))) Hand Cell)as((ws & item & Old & Late) & _).
destruct Layout as(w & z & _ & _ & _ & _ & Loc & (Cache & _) & _).
destruct(live_cache_unique s ws item w z Old Cache)as(-> & ->).
exists hp,ws,item,item;split;[exact Hp|split;[exact Old|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.

Theorem suspended_after_tstore input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
metered_head x ->parked_edge t r p ->suspended_writer x t pl bs msg r p ->
saved_pending s t j saved_extcopy_left ->saved_pending s t j saved_tstore_left.
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Edge Bad Pending.
refine(suspended_exclude x t j pl bs msg r p saved_extcopy_left (fun v=>v=93) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(suspended_tstore_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (proj1(meter_ranges x en Fuel Eq)) Sys (reached_trans _ _ _ _ _ _ At Site) U P Cut After _ _ Kpl PL
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call).
- change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qdrw.

Module Qdrx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlL QFT QK8 Q6E Qatj QBX QVJ QbmL Qapv QaX5 QbfP Qbj6 Qajj QbhR QbjU Qbph Qrq Q0E Qbch QaJo Qbzh QgR Qas QT QfH QiE Qap QaU QZ Qbf QaK Qts QaE QpV QlI QqJ Qai QJ Qac Qaa QN QG Qgz.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem suspended_self input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record s tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->suspended_safe s t pl bs msg.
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
destruct(W _ (or_intror Clear0) Hand0 Cell0)as(_ & ((Xt & _) & Obs) & _).
pose proof(proj1(readable_self_dispatch_rows input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first (n2w 0) address lo L0 ws item kb
D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Work Prefix LiveRows Fetch Call))as Ct.
intros q v Edge.
refine(observed_safe s t ev rec tail root stack q v pl bs msg (conj Ev(conj Cur Spill)) N Xt Obs _ Edge).
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact(proj1 Ct)]]]].
Qed.

Theorem suspended_after_self input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record x tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
readable_launcher bs tx msg fence first x ->parked_edge t r p ->suspended_writer x t pl bs msg r p ->
saved_pending s t j saved_tstore_left ->saved_pending s t j saved_self_left.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Edge Bad Pending.
refine(suspended_exclude x t j pl bs msg r p saved_tstore_left (fun v=>v=71) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(suspended_self input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor _ Before After
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read)).
change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
Qed.
End Qdrx.

Module Qdry.
Import QpX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QrB QQo Qatj QBX QpX QaaG QVJ QbQM QmN Qapv QbfP Qajj QbQI QOm QbmF Qrq Q0E Qbch QaJo Qbzh QgR Qas QT QL1 Qap Qq6 QdT QaU Qbf QaK QaE QpV QQ Qai QJ Qaa QN QG Qaz QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem suspended_sload_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
readable_launcher bs tx msg fence first s ->

storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
suspended_safe s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time (((Bank & Xs) & Chain) & _) Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Target Layout.
destruct Bank as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & SlotSafe & Account).
assert(LocalG:beacon_state s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 Before)(conj(proj1(proj2 Before))(fun _ _=>eq_refl))). }
destruct(readable_sload_placed_dispatch input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib (ex_intro _ _ Site) (or_intror Early) PL KeyGap After O BA Low
Fr Gap Align L Key (or_introl SlotSafe) Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows LocalG Fetch Call)
as(_ & _ & RowsT & Pt & next & Ct & GapT & LocT & Carry).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.

destruct(initialized_sload_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)
as((Xt & Obs) & _).
intros q v Edge.
refine(observed_safe s t ev rec tail root stack q v pl bs msg (conj Ev(conj Cur Spill)) N (proj1 Xt) Obs _ Edge).
exists hp,ws,cache,next;exact(conj Hp(conj (proj1 Prefix)(conj Loc(conj (Carry hp Hp)(proj1 Ct))))).
Qed.

Theorem suspended_after_sload input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
parked_edge t r p ->suspended_writer x t pl bs msg r p ->
saved_pending s t j saved_self_left ->saved_pending s t j saved_sload_left.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib PL B After O BA Low KeyGap Early Before Key Ready Layout Edge Bad Pending.
refine(suspended_exclude x t j pl bs msg r p saved_self_left (fun v=>v=84) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(suspended_sload_dispatch input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys (reached_trans _ _ _ _ _ _ At Site) Time
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(proj1(meter_ranges x en Fuel Eq))
(joint_frame bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)
SP Nib PL B After O BA Low KeyGap Early Fetch Call
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before) _
(readable_same bs tx msg fence first x en Eq Ready)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qdry.

Module Qdrz.
Import Qcb QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qb27 Qcl6 Qb3c QbLM Qcl8 Qb3d Qby1 Qapd QaBe QS1 Q6E QrB QQo Qatj QBX Q8Y QpX QaaG QVJ Qbze QmN QbdN Qapv Qajj QbQI QbQJ QaGY Q0D Qrq Q0E Qbch QaJo Qbzh QNd QgR Qas QT QL1 QiN Qap Qq6 QamV QyY QdT QaU QZ Qbf Qdm QaK QaE QpV QQ QcW Qai QJ QhW Qhl Qaa QN QG Qaz QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters.
Theorem located_sstore_suspended input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->target_location s ev msg bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
suspended_safe s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout ((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_target_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) Target)
as(cm & target & Ptr & Cell & SlotSafe & Lookup).
destruct Target as(pm & addr & Ep & Ec & K0 & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:sstore_word ev (ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(reserve_active_packet s bs tx msg fence first ev rec tail C (Res ev E))as RX.
destruct(located_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s ev) items ws cache (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q I=>Safe q(proj2(Both q I))) Off112 ltac:(lia) Lev)
as(Stt & _).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
destruct(located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia) Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
intros q v Edge.
refine(observed_safe s t ev rec tail root stack q v pl bs msg Chain N Stt _ _ Edge).
2: { exists hp,ws,cache,next;exact(conj Hp(conj (proj1 Prefix)(conj Loc(conj (Carry hp Hp)(proj1 Ct))))). }
intros watch (Obs & Diff).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Bound:w2n rec<=w2n watch /\(w2n watch<w2n ev \/w2n ev+280<=w2n watch)).
{ destruct Obs as[(i & I & ->)|Hi];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia. }
refine(proj2(located_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ ltac:(lia) (proj1 Bound) (conj _ Diff))).
all: intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.

Theorem created_sstore_suspended input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->created_target s ev bs tx msg fence first ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
suspended_safe s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout ((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
pose proof Target as(pm0 & addr0 & P0 & C0 & K0 & Linit).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)Linit))))))
as(cm & target & Ptr & Cell & SlotSafe & Account).
rewrite Ptr in P0;injection P0 as <-;rewrite Cell in C0;injection C0 as <-.
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:sstore_word ev (ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(reserve_active_packet s bs tx msg fence first ev rec tail C (Res ev E))as RX.
destruct(created_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s ev) items ws cache (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q I=>Safe q(proj2(Both q I))) Off112 ltac:(lia) Lev)
as(Stt & _).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
destruct(created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia) Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
intros q v Edge.
refine(observed_safe s t ev rec tail root stack q v pl bs msg Chain N Stt _ _ Edge).
2: { exists hp,ws,cache,next;exact(conj Hp(conj (proj1 Prefix)(conj Loc(conj (Carry hp Hp)(proj1 Ct))))). }
intros watch (Obs & Diff).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Bound:w2n rec<=w2n watch /\(w2n watch<w2n ev \/w2n ev+280<=w2n watch)).
{ destruct Obs as[(i & I & ->)|Hi];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia. }
refine(proj2(created_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ ltac:(lia) (proj1 Bound) (conj _ Diff))).
all: intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.

Theorem readable_sstore_suspended input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
suspended_safe s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Saved.
pose proof(proj1(proj1 X))as(E & _).
pose proof(proj2(proj2(proj1(proj1 Joint))))as Reads.
destruct(proj1 Saved ev E)as(pm & addr & Ptr & Cell & [K|K] & Place).

- refine(located_sstore_suspended input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved)) Reads Older Above Packet _).
exists pm,addr;auto.

- refine(created_sstore_suspended input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved)) Reads Older Above Packet _).
exists pm,addr;auto.
Qed.

Theorem suspended_after_sstore input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
parked_edge t r p ->suspended_writer x t pl bs msg r p ->
saved_pending s t j saved_sload_left ->saved_pending s t j saved_sstore_left.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Good Ready Layout Edge Bad Pending.
refine(suspended_exclude x t j pl bs msg r p saved_sload_left (fun v=>v=85) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)as(((H & Xs) & C) & _).
destruct H as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l & X) & _).
refine(readable_sstore_suspended input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys (reached_trans _ _ _ _ _ _ At Site) Time Chain N X (C ev rec tail Chain)
(proj1(meter_ranges x en Fuel Eq))
(joint_frame bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)
SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before) _ Older Above Stop
(readable_same bs tx msg fence first x en Eq Ready)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qdrz.

Module QdrA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qiq QckS QcA Qar6 Qarw QaBe QbCw QbdQ Qh6 QS1 QrB Qatj QBX Qapv QbdX Qajj QbQJ Qrq Q0E Qbch QaJo Qbzh QgR Qas Qah QkY QdT QaU Qbf QaK Qct QaE QQ QcW QbO Qab QJ Qac Qaa QN QG Qad Qax.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem suspended_after_log (start x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
let s:=dec_clock x in
mapped start ->reached QG.entry_call start frame_iteration s ->
guest_arenas x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->
parked_edge t r p ->suspended_writer x t pl bs msg r p ->
saved_pending s t j saved_sstore_left ->saved_pending s t j saved_log_left.
Proof.
intros s M At Ax Good La Before After Sep Bank Fuel Edge Bad Pending.
refine(suspended_exclude x t j pl bs msg r p saved_sstore_left (fun v=>160<=v<=164) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
pose proof(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq La)as Layout.
assert(Arena:guest_arenas en)by(change(guest_arenas(state_frame en));rewrite Eq;exact Ax).
pose proof(proj1(meter_ranges x en Fuel Eq))as Copy.
assert(Ready:log_layout_ready en bs pl rows n bo arr tx log buf address msg fence first lo).
{ destruct(classic(log_layout_ready en bs pl rows n bo arr tx log buf address msg fence first lo))as[Yes|No];[exact Yes|].
exfalso;apply(active_packet_clear en bs pl rows n bo arr tx log buf address msg fence first lo (proj1 Head)(proj1(proj2 Head))).
refine(log_layout_obstruction start en bs pl rows n bo arr tx log buf address msg fence first lo kb Layout _ No).
intro Scr;apply No;exact(scratch_log_layout en bs pl rows n bo arr tx log buf address msg fence first lo Scr). }
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(selected_buffer start x en Eq Le Bank)as Bn.
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)
as(((B & Xs) & _) & (P & Rt & _) & _).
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
intros q v Park.
refine(observed_safe en u ev rec tail root stack q v pl bs msg (conj Ev(conj Cur Spill)) N (proj1 St) Obs _ Park).
destruct Layout as(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Rows).
destruct Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep0).
pose proof X as(_ & (Act & _) & _ & L88).
pose proof(log_cache_storage en ev rec l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm ws item Act L88 Ev (proj1 Ready) Cache Lay)as Storage.
destruct(log_protected_dispatch start en u root stack ev rec tail l (w2n op) _ _ hp _ Storage
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_ & Bs & Ts & Keep & _ & stop & Ptr & A & Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Be & _).
exists hp,ws,item,item;split;[exact(proj1 Lay)|split;[exact Cache|split;[exact Loc|split;[intros F Away _;exact Away|]]]].
destruct Cache as(h & H & _ & _ & Low & C).
pose proof(proj1 Lay)as H0;unfold heap_ptr_at in H,H0;rewrite H0 in H;injection H as <-.
exists stop;split;[exact Ptr|split;[exact A|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(cache_regions_frame en u hp stop ws item C (proj1 Bounds) _ D Be _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,en)(proj1 Men) eq_refl _ _ Call).
- intros base len a Region Fit;apply Keep;right;exists base,len;auto.
Qed.
End QdrA.

Module QdrB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaaH QbhT Qaow QaBe Qh6 QS1 Qatj QBX Qa4G Qbj7 QVJ Qapv Qbj8 QbdX Qajj Qrq Q0E Qbch QaJo Qbzh QgR Qas QT Qap QaU Qbf Qc5 QaK Qak Qts QaE QpV QqJ QQ QbO Qab Qai QJ Qac Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem suspended_destruct_dispatch input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->suspended_safe s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved.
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
destruct(readable_destruct_reserved input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch (conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as(Pres & Et & Ct & Keep).
destruct(readable_destruct_message_records input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch (conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as((Msg & Mark) & _ & Slot & High).
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & Tables & _ & Links) & _).
pose proof Stt as(Epost & Cpost & _).
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
intros q v Edge.
refine(observed_safe s t ev rec tail root stack q v pl bs msg (conj Ev(conj Cur Spill)) N Stt _ _ Edge).
- intros a ([(i & I & ->)|HiA] & Diff);[|exact(High _ HiA)].
apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
- pose proof(destruct_layout_preserved s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Fetch Call)as Step.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)
as(ws & item & items & Placed & Gap0 & Common & Prefix).
pose proof(proj2(Step ws item items Placed Gap0 Common Prefix))as PostCache.
destruct Layout as(w & row & _ & _ & _ & _ & Position & Original & _).
destruct(live_cache_unique s ws item w row (proj1 Prefix)(proj1 Original))as(-> & ->).
exists hp,ws,item,item;refine(conj Hp(conj (proj1 Original)(conj Position(conj _ (proj1 PostCache))))).
intros F Away _;exact Away.
Qed.

Theorem suspended_after_destruct input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->readable_launcher bs tx msg fence first s ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
parked_edge t r p ->suspended_writer x t pl bs msg r p ->
saved_pending s t j saved_log_left ->saved_pending s t j saved_destruct_left.
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Edge Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
refine(suspended_destruct_dispatch input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After
(orders_memory msg tx s en eq_refl Orders)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good)
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (readable_same bs tx msg fence first s en eq_refl Ready) r p (move_edge t u r p (eq_sym End) Edge) _).
destruct Bad as[No|[(ev & Act & Fail)|Fail]].
- left;intro E;exact(No(move_edge en x r p eq_refl E)).
- right;left;exists ev;split;[exact Act|].
intro Hi;apply Fail;intros q Above;rewrite(f_equal memory End:memory t=memory u);exact(Hi q Above).
- right;right;intro Keep;apply Fail;change(cache_step x (state_frame t) pl bs msg);rewrite End;exact Keep.
Qed.
End QdrB.

Module QdrC.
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
Import QaCR QbQQ Qcbs QcR3 Qb3h QFm QaBe QS1 QpX QVJ QmN Qrq QaJo Qcbt QaCS QY Qc2 Qbf QaP QaE QQ Qab QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qc2.finish_body).

Theorem suspended_creation_only x y r p:
mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->
readable_launcher bs tx msg fence first x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->
suspended_child_exit (dec_clock x)y r p msg (fun _ _=>True) ->
suspended_child_exit (dec_clock x)y r p msg (fun en z=>
cache_header_write en z pl bs /\
exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\gas_cell en ptr 16=panSem.Word(n2w 2)).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache
(mid & ep & en & z & result & At & X & Epi & Test & Same & Hit & Run & Exit & Tail & _ & Park & Damage).
exists mid,ep,en,z,result;do 9(split;[assumption|]);split;[|exact(conj Park Damage)].
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x (dec_clock x) eq_refl GoodX)as Old.
destruct(cleanup_epilogue start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)
as(Me & Ge & Ce & H & R & Cache & Rows).
assert(Write:cache_header_write en z pl bs).
{ refine(pop_header_write start x y en z bs pl rows n bo arr tx log buf address msg fence first lo kb Mx Iter Cx Cy Cache _ NoCache).
intros q End;apply Tail.
destruct(proj1(proj1(proj1(proj2(proj2 Bx)))))as(hp & _ & _ & _ & _ & _ & Cap & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Cap;lia. }
split;[exact Write|].
destruct Rows as(child & rec & parent & prev & kind & message & rest & Chain & Link & Nk & Ahead & Cur & Tag & JointRows).
destruct(classic(kind=n2w 2))as[->|Kind];[exists rec;auto|].
destruct(protected_continuation start bs pl rows n bo arr tx log buf msg fence first packet address
x en child rec _ parent prev kind message Bx H Chain Link)as(Act & LinkEn).
exfalso;refine(ordinary_descriptor_safe bs pl rows n bo arr tx log buf address msg fence first lo
start head x en z child rec parent prev kind message rest result cell dir floor packet stop kb
Bx Chain H Before After Me Ge _ Act Cur LinkEn Ahead Fence Pl Bo Ce Kind _ Run Write).
2:{ destruct Exit as[(rv & T & _)|E];[left;now exists rv|now right]. }
assert(L:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) mid X).
destruct Old as((_ & Active) & _).
destruct(Active child (proj1 Chain))as(prior & Reg & Fl & _);exists prior;exact(conj Reg Fl). }
pose proof(path_clock_bound _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep & Bank & Joint).
destruct(cleanup_entry start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en (path_mapped _ (dec_clock x) _ _ Mx At)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
Ge L Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same)
as[(Entry & Live)|(ptr & Rc & Two)].
- exact Entry.
- rewrite Cur in Rc;injection Rc as <-;rewrite Tag in Two;exfalso;apply Kind;now injection Two.
Qed.
End Cleanup.
End QdrC.

Module QcUZ.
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
Import QaCR QbQQ Qb3i QaWO QcR4 QFm QaBe QS1 QpX Q5U QVJ QmN QbfR QNy Qrq QaJo Qcbt QaCS QdrC QY Qc2 QZ Qbf QaP QaE QQ Qab QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qc2.finish_body).

Definition successful_pop x en z:Prop:=
cache_header_write en z pl bs /\
exists child rec parent prev message result rest,
return_parent x en child rec parent prev (n2w 2) message rest /\
parked_return_entry bs pl rows n bo arr tx log buf msg fence first en /\
evaluate(body,en)=(Some result,z) /\
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en z child rec parent prev message result.

Theorem suspended_success_only x y r p:
mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->
readable_launcher bs tx msg fence first x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->
suspended_child_exit (dec_clock x)y r p msg (fun _ _=>True) ->
suspended_child_exit (dec_clock x)y r p msg (successful_pop x).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost.
destruct(suspended_creation_only start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x y r p Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost)
as(mid & ep & en & z & result & At & X & Epi & Test & Same & Hit & Run & Exit & Tail & (Write & ptr & Rc & Two) & Park & Damage).
exists mid,ep,en,z,result;do 9(split;[assumption|]);split;[|exact(conj Park Damage)].
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x (dec_clock x) eq_refl GoodX)as Old.
destruct(cleanup_epilogue start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)
as(Me & Ge & Ce & H & R & Cache & Rows).
split;[exact Write|].
destruct(selected_parent start x ep en (proj1(proj2 Bx)) Test Same H)
as(child & rec & parent & prev & kind & message & rest & Target).
pose proof Target as(Chain & Link & Nk & Fc & Rlo & Rhi & Ahead & Fr & Gap & Act & Cur & Lk).
rewrite Cur in Rc;injection Rc as <-;rewrite(proj1(proj2(proj2 Lk)))in Two;injection Two as ->.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv & T & _)|E];[left;now exists rv|now right]. }
pose proof(switched_return_bank start x en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain H eq_refl Fr)as Bank0.
assert(L:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) mid X).
destruct Old as((_ & Active) & _).
destruct(Active child (proj1 Chain))as(prior & Reg & Fl & _);exists prior;exact(conj Reg Fl). }
pose proof(path_clock_bound _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep & Bank & Joint).
pose proof(cleanup_parked start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en (path_mapped _ (dec_clock x) _ _ Mx At)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
Ge L Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same)
as Entry.
exists child,rec,parent,prev,message,result,rest;refine(conj Target(conj Entry(conj Run _))).
apply NNPP;intro Fail.
assert(Le:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(w & t & ls & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Floor).
exists prior;split;[now exists rn,ls|exact Floor]. }
pose proof(failed_creation_early x en z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest Me Ge Le Fit Before After Low Addr Bank0 Entry Target Flow Run Fail)as Keep.
destruct Write as(ws & item & (hp & _ & _ & _ & Base & _) & Early & Tab & EndTab & Bad).
unfold sourceBase in Base.
destruct Bad as[Change|(i & I & Change)];apply Change;unfold gas_cell;apply Keep;
try (cbn in I);rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Cleanup.
End QcUZ.

Module QdrD.
Import Qcb QcJ.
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
Import QFT QaCR QbQQ QaP1 Qbpl QFm QaBe Qh6 QS1 QcSd QpX QVJ QbfR Qrq Qcbt QcUZ QY QT Qap QZ Qbf QaE QQ Qa7 QbO Qab Qai QJ Qaa QN QG QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem no_successful_pop_loss input ctxt s0 k lower sys head pre t
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let lo:=w2n packet+96 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys frame_iteration (dec_clock pre) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start pre ->
readable_launcher bs tx msg fence first pre ->
log_packet_head pre bs pl rows n bo arr tx log buf address msg fence first lo ->
forall r p,~suspended_child_exit (dec_clock pre) t r p msg
(successful_pop head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre).
Proof.
intros D start main lo M0 Base Sys SysIter U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder
Fit Low Addr Pl Bo G Layout Bx Ready GoodX r p
(mid & ep & en & z & result & At & X & Epi & Test & Same & Hit & Run & Exit & Tail & Q & Park & Damage).
destruct Q as(Write & child & rec & parent & prev & message & ret & rest & Target & Entry & Finish & Normal).
rewrite Run in Finish;injection Finish as <-.
pose proof Target as(Chain & Link & Nk & Fc & Rlo & Rhi & Ahead & Fr & Gap & Act & Cur & Lk).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M0 Sys) SysIter)as Mp.
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo pre (dec_clock pre) eq_refl GoodX)as Old.
destruct(cleanup_epilogue start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
pre mid ep en Mp G Layout Bx Old Fit Before After Low Addr X Epi Test Same)
as(Me & Ge & Ce & H & R & Cache & Rows).
pose proof(switched_return_bank start pre en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain H eq_refl Fr)as Bank0.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv & T & _)|E];[left;now exists rv|now right]. }
destruct Layout as(w & t0 & items & Work0 & _ & _ & _ & _ & _ & prior & (rn & Data) & Base0).
assert(L:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo pre).
{ exists prior;split;[now exists rn,items|exact Base0]. }
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address lo mid ep (path_mapped _ _ _ _ Mp At)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo pre mid X L)
Before After Low Addr Epi)as Restore.
pose proof(call_records_trans pre mid en tx msg (call_records_frame pre mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
assert(Matched:gas_cell pre child 112=panSem.Word message).
{ apply NNPP;intro Bad;apply(creation_matches pre (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
destruct Write as(ws & item & C & Early & Tab & EndTab & Bad).
destruct Ce as(w1 & t1 & ls & Work & _ & _ & _ & Pref & _).
destruct(live_cache_unique en ws item w1 t1 C (proj1 Pref))as(-> & ->).
assert(BaseWs:88<=w2n ws).
{ destruct C as(_ & _ & _ & _ & Bound & _);unfold sourceBase in Bound;lia. }
pose proof(normal_at_selection_band ws input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Work BaseWs ltac:(lia) ltac:(lia) M0 Base Sys (reached_trans _ _ _ _ _ _ SysIter Hit)
U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder (proj1(proj2 Bx)) H Calls R
(proj1 Ready child (proj1 Chain)) Matched Entry Target Normal Bank0 Pl Bo Flow)as Keep.
destruct Bad as[Change|(i & I & Change)];apply Change;unfold gas_cell;apply Keep;
try (cbn in I);rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
Qed.
End QdrD.

Module QdrE.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QmQ QGy QbCV QauH Qa8P Qapv Qa1Y QaJo QaJ0 QY QhB Qi0 QZ Qip Qdm QaK QcW QMK Qhl QbD Qku Ql3.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem suspended_pop (start s t:S) child top ev rec tail bs pl tx msg fence first:
reserved_full_head start s bs tx msg fence first ->
current_chain s child top ((ev,rec)::tail) ->
readable_saved bs tx msg fence first s ->suspended_clear s msg ->
active_child t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
observed_equal s t ev rec ->cache_step s t pl bs msg ->
suspended_clear t msg.
Proof.
intros (((e & cr & fs & root & stack0 & Ex & Nested & Spill & _) & All) & Reservations) Chain Old Clear Et Ct Obs
(hp & ws & item & next & Ptr & Live & Loc & Carry & New) r p
(e0 & rt & tl & (E0 & R0 & Sp) & Edge).
pose proof(proj1 Ex)as(E0' & Rc & _).
pose proof Chain as(Act & Cur & Ch).
unfold active_child in E0';rewrite Act in E0';injection E0' as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq0;injection Eq0 as ->.
destruct(All _ _ _ Chain)as((label & _ & (_ & Full0 & _) & _) & _).
pose proof(Reservations _ _ _ Chain)as C.
inversion Nested as[|? stack ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(Full:tail_full s tail)by(intros q v I;exact(Full0 q v(or_intror I))).
assert(Prev:spill_chain s ev rec ((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest & Eq);injection Eq as <- <- <-;exact Sub. }
pose proof(transport_spill_links s t ev rec _ _ Prev
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Post.
unfold active_child in Et;rewrite Et in E0;injection E0 as <-;rewrite Ct in R0;injection R0 as <-.
pose proof(chain_determined _ _ _ _ Post _ Sp)as Eq1;injection Eq1 as <-.
assert(Park:parked_edge s r p).
{ exists child,top,((ev,rec)::tail);split;[exact Chain|now right]. }
assert(Hi:above_active_frame s t ev).
{ destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap1 & _) & _).
change scratchEnd with 2965299200 in Roof.
intros q H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Old r p Park)as((_ & _ & Log) & _).
destruct(saved_position root stack ev rec tail r p N Edge)as(prev & I & Fit & Bound & Pos).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Gap & Fr).
pose proof(Full p prev I)as Pk.
assert(Single:reserved_chain s bs tx msg fence first [(p,prev)]).
{ destruct C as(owns & T & R);exists owns;split;[exact T|].
intros q v [Eq|[]];injection Eq as <- <-;apply R with (r:=prev);right;now right. }
intros[Bad|(l & L & Tiny)].
- refine(cache_carry_packet s t bs pl tx msg fence first p prev [] hp ws item next Ptr Single Log Live Loc _
Carry New (parked_allocations_high s t ev p prev Hi Fr Gap Pk) Bad).
intro Fail;exact(Clear r p Park(or_introl Fail)).
- destruct Pk as(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & D & E & F) & (v & data & count & max & V & _ & _ & Room & _) & Lower & Above & _).
specialize(Above v V).
pose proof Fr as(_ & Roof & _);change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->gas_cell t q i=gas_cell s q i).
{ intros q i H End;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in L by lia;rewrite V in L;injection L as <-.
rewrite High in Tiny by lia;apply(Clear r p Park);right;exists v;auto.
Qed.
End QdrE.

Module QdrF.
Import Qcb QcJ.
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
Import QFT QcQB QaCR Qa3a QaP1 Qbpl QFm Qatj QpX QVJ QmN QcRM Q1k Qrq QaJo QaJ0 QdrE QaWI QT Qap Qbf QaE QQ Qa7 QbO Qab Qte Qai QeI QJ Qac QN QG Qad QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem suspended_pop_cache input ctxt s0 k lower sys head pre t
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let lo:=w2n packet+96 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys frame_iteration (dec_clock pre) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start pre ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start t ->
readable_launcher bs tx msg fence first pre ->
suspended_clear pre msg ->child_cleanup (dec_clock pre) t ->
cache_step pre t pl bs msg ->suspended_clear t msg.
Proof.
intros D start main lo M0 Base Sys SysIter U P Time PL LogStart JournalEnd Output Array Height SP Nib OriginHead StorageOrder
Fit Low Addr PlFence BoFence G Layout (Sep & Bank & J) (_ & _ & Jt) Ready Clear Clean Cache.
pose proof(readable_same bs tx msg fence first pre (dec_clock pre) eq_refl Ready)as(Located & Links & Saved & Matched).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M0 Sys) SysIter)as Mp.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre (dec_clock pre) eq_refl G)as Gpre.
destruct Layout as(ws & item & items & _ & _ & _ & _ & _ & _ & prior & (rn & Data) & Base0).
assert(LiveZ:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo pre).
{ exists prior;split;[exists rn,items;exact Data|exact Base0]. }
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 J)))as(hp & old & fresh & warm & Hp & _ & Cap & _ & T & F & A & B0 & _);change(w2n hp<=scratchStart)in Cap;lia. }
assert(Stack:driver_stack_placed t).
{ destruct Jt as(_ & (ev & rec & aa & ak & Fr & Lo & Gap & St & _) & _).
exists ev,rec;exact(conj Fr(conj Lo(conj Gap St))). }
assert(Heap:exists hp,heap_ptr_at t hp /\w2n hp<=scratchStart /\w2n msg+176<=w2n hp /\w2n tx+72<=w2n hp).
{ destruct(proj1(proj1(proj1 Jt)))as(hp & old & fresh & warm & Hp & _ & Cap & _ & T & F & A & B0 & _).
exists hp;split;[exact Hp|split;[exact Cap|split;lia]]. }
intros r p Edge Loss.
apply(creation_matches _ Matched).
refine(saved_finish_creation input ctxt s0 k lower sys head (dec_clock pre) t
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D M0 Base Sys SysIter U P Time PL LogStart JournalEnd
Output Array Height SP Nib OriginHead StorageOrder
(selected_buffer start pre (dec_clock pre) eq_refl ltac:(change(clock pre-1<=clock pre);lia) Bank)
Located _).
refine(parked_pop_cases bs pl rows n bo arr tx log buf address msg fence first start head pre t cell dir floor packet stop
Mp Gpre LiveZ Fit LogStart JournalEnd Low Addr PlFence BoFence Sep Bank J Links Limit Stack
(fun q v Park=>proj1(Saved q v Park)) _ _).
- intros child rec parent prev tail Chain ((A & C & _) & Obs & _) _ _ _.
refine(suspended_pop start pre t child rec parent prev tail bs pl tx msg fence first (proj1 Sep) _
(proj1(proj2(proj2 Ready))) Clear A C Obs Cache r p Edge Loss).
destruct Chain as(Ev & Cur & Spill);exact(conj Ev(conj Cur(spill_chain_memory (dec_clock pre) pre _ _ _ eq_refl Spill))).
- destruct Clean as(mid & fin & ep & en & z & Site & Frame & Done & Finish & _ & Final & Epi & Test & At & Arm & Same & Visit & Exit).
assert(End:state_frame t=state_frame fin)by(rewrite Final;reflexivity).
pose proof(path_mapped _ _ _ _ Mp Site)as Mid.
pose proof(mapped_preserved _ _ _ _ Epi Mid)as Me.
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mid
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo pre mid Frame LiveZ)
LogStart JournalEnd Low Addr Epi)as Restore.
pose proof(call_records_trans (dec_clock pre) mid en tx msg (call_records_frame (dec_clock pre) mid tx msg Frame)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Keep.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ Me Visit).
assert(Suffix:call_records z t tx msg /\ (located_target z msg bs ->located_target t msg bs)).
{ destruct Exit as[(v & R & Eq)|(ex & R & h & u & H & Catch & Ut)].
- apply(record_suffix z t tx msg bs (mapped_preserved _ _ _ _ R Men) Stack Heap).
left;exact(eq_trans End Eq).
- apply(record_suffix z t tx msg bs (mapped_preserved _ _ _ _ R Men) Stack Heap).
right;exists h,u;exact(conj H(conj Catch(eq_trans End Ut))). }
exists mid,fin,ep,en,z;exact(conj Site(conj Frame(conj Done(conj Finish(conj End(conj (f_equal (@clock 64 _) Final)
(conj Epi(conj Test(conj At(conj Arm(conj Same(conj Visit (conj Keep(conj(proj1 Suffix)(conj(proj2 Suffix)Exit))))))))))))))).
Qed.
End QdrF.

Module QcU0.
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
Import QaCj QbjR QcmV Q70 Qacz QWj QFm QpX Qrq QaXY Qas QY QT QU QJt Q2P QxK QOc QjA Qc2 Qaq QaK Ql7 QaE QQ QJ Qac QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Variable start:state 64 F.
Variable kb:word 64.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb.

Lemma recovery_layout (x y:state 64 F) child:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record child ->recovery_change x y child ->Layout x ->Layout y.
Proof.
intros Before After Fr R.
pose proof R as(G0 & D & B & _).
exact(storage_high_frame start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
Before After x y D B ltac:(intros;now rewrite G0) (recovery_low x y child Fr R)).
Qed.






End Handler.
End QcU0.

Module QdrG.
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
Import QIg QcA Qagp QS1 Qbzu QaZC QbvU Qcb8 QaWT Q1k Q6F QaXY Qas QY QaW QZ Qaq QaK Qmd QaE QbC QQ Qcu Qac QN Qw3 Qacd Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_result_packet (s t:S) ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:
let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
return_view t ev rec ->
(exists ws item,live_cache s ws item) ->Good s ->Good t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow (v & l & Pz & Slot & Place & Post) Old Ok.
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
assert(PlaceT:bank_placement t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->gas_cell v ev i=gas_cell t ev i).
{ intros i I;unfold gas_cell;apply Post;unfold return_observed;right.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite <-!K by auto;apply Place. }
assert(High:forall a,return_band ev rec l a ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal (@memory _ _) End:memory t=memory z).
transitivity(memory x a).
- refine(discard_push_return_band x z [Var Local(strlit "av")] ev rec l r Mx Fr Sx Gap Bk _ Push Flow a Small).
unfold bank_placement in *;unfold gas_cell in *;rewrite <-(f_equal (@memory _ _) End:memory t=memory z);exact PlaceT.
- apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;unfold return_band in Small;
rewrite frame_slot_offset in Eq by lia;lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal (@globals _ _) End:globals t=globals z),<-G.
refine(full_globals_sound k _ (preserves_key_sound k 8) push_address _ x z _ (proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
pose proof Old as(ws & item & hp & H & A & Cap & _).
assert(Et:active_child t ev)by(change(active_child(state_frame t)ev);rewrite End;exact Ez).
refine(return_packet_frame bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp hp Before After
Act Et _ _ Old (return_band_back s t v ev rec l Fr Pz Slot (fun a Q=>Post a(or_introl Q)) High) Ok).
- constructor;[exact H|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Cap)|
apply K;cbn;tauto|apply K;cbn;tauto|exact(eq_trans(f_equal (@memaddrs _ _) End)(eq_trans D Dx))|
exact(eq_trans(f_equal (@be _ _) End)(eq_trans B Bx))|].
intros a Fit;rewrite(f_equal (@memory _ _) End:memory t=memory z);apply W;change(w2n hp<=scratchStart)in Cap;lia.
- intros k I;apply K;destruct I as[<-|I];[now left|right;apply in_or_app;now right].
Qed.
End QdrG.

Module QdrH.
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
Import QdrG QbHI QbdQ QS1 QbL8 Qa8X QbL9 QcAC QaWT Q1k Q6F Qrq Q43 Q2B Qas QtP QU Qwf QMv Qnu Qaq QaK QaE QQ QN Q1d Qacd Qad.
Open Scope N_scope.
Local Opaque guest_table evaluate guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_success_loss (start head u v:S) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:
let builder:=BuilderKeyBuffer buf in
let lo:=w2n packet+96 in
let Good:=fun s:S=>log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
creation_success_ready head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->
evaluate(successful_create_result,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
return_view v parent previous ->~Good v ->
~(storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\
active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo).
Proof.
intros builder lo Good Before After Mu Fr Low Gap Above Ch Pl Bo
(Gu & Iu & Bank & Cu & Pu & Logs & Fu & ReservedLog & Clear & Capacity) Arm Ok ViewEnd Lost (Lu & Active).
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold active_child in E,A.
rewrite A in E;injection E as <-;exact Clear. }
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(cleanup_step_then incorporate_success_call create_success_tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
pose proof(mapped_preserved _ _ _ _ Succ Mu)as Mc.
destruct(success_layout_before_result start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
u c child parent previous Mu Fr Above Ch Iu Cu Pu
Logs Fu Active Lu Succ)
as[Lc|Conflict];[|contradiction].
assert(Bad:~Good c).
{ intro GC;apply Lost.
destruct Lc as(ws & item & L & _ & _ & _ & _ & (Cache & _) & _).
exact(creation_result_packet c v parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After Mc Fr Low Gap Bc Ic Tail Ok ViewEnd (ex_intro _ ws(ex_intro _ item Cache)) GC). }
destruct(success_headers_loss start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb
Before After Mu Fr Above Ch Iu Cu Pu
Logs Fu Lu Succ (proj1(proj1 Ic)) Gu0 Bad)as(hp & Hhp & Missing).
apply Missing.
refine(return_headers u c hp child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu
Logs Fu Succ Capacity Hhp _).
destruct(proj1(proj1(proj2 Iu)))as(h & _ & _ & _ & Ptr & Al & Max & _).
unfold heap_ptr_at in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as <-.
exact(return_collection u c parent previous hp child Mu Fr Above (proj1(proj1 Iu)) Ch Hhp Max Al Pu Succ).
Qed.

Import QbWg QamV QIf QaXY Qac.

Lemma creation_success_mid_loss (start head mid u v:S) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:
let lo:=w2n packet+96 in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
state_frame u=state_frame(switch_parent mid parent previous) ->
creation_success_ready head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->
evaluate(successful_create_result,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
return_view v parent previous ->~log_packet_head v bs pl rows n bo arr tx log buf address msg fence first lo ->
~(storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb /\
packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo).
Proof.
intros lo Before After Mu Fr Low Gap Above Ch Pl Bo Frame Ready Arm Ok View Lost (Layout & Live).
apply(creation_success_loss start head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
Before After Mu Fr Low Gap Above Ch Pl Bo Ready Arm Ok View Lost).
split;[exact(storage_switch start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After mid u parent previous Frame Layout)|].
destruct Ready as(_ & Ix & _ & _ & _ & _ & _ & Res & _).
assert(Unique:forall e,active_child u e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as A;unfold active_child in E,A;rewrite A in E;now injection E. }
split;intros ev E;rewrite(Unique ev E);[exact Res|].
exact(switch_packet_live mid u parent previous bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo Frame Before After Live).
Qed.
End QdrH.

Module Qcng.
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
Import Qaw QcA QaCj QcA2 QaeL Qh6 Qdd Qas QamV QyY Qaq QaE QiL QQ Qac QkW QqI QaQ QN Qam Qad.
Open Scope N_scope.
Import alignment.

Local Opaque evaluate guest_table.

 
Section Rollback.
Context {F:Type}(p:state 64 F)(parent bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).

Let Alloc:=packet_allocations p parent.
Definition rollback_packet_state (x:state 64 F):Prop:=
packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\
(forall b len,Alloc b len ->exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns b len) /\
(forall b len,Alloc b len ->forall a,contained_word b len a ->memory x a=memory p a) /\
exists ws item,live_cache p ws item /\live_cache x ws item.

Lemma recovery_packet_state (x y:state 64 F) child:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record child ->recovery_change x y child ->rollback_packet_state x ->rollback_packet_state y.
Proof.
intros Before After Fr R (Live & Own & Keep & ws & item & Seed & hp & H & A & Cap & Low & Ready).
pose proof R as(G & D & B & _).
pose proof(recovery_low _ _ _ Fr R)as W.
split;[exact(packet_recovery p x y parent child bs pl rows n bo arr tx log address builder msg fence first lo Before After Fr R Live)|].
split.
- intros b len Seg;destruct(Own b len Seg)as(o & Rt & O).
exists o;split;[|exact O].
exact(runtime_tables_heap_frame x y bs tx msg fence first o Rt D B ltac:(intros;now rewrite G) W).
- split.
+ intros b len Seg a C;rewrite <- (Keep b len Seg a C).
destruct(Own b len Seg)as(o & (h & os & fs & warm & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & O).
destruct(Bounds b len O)as(_ & _ & Fit).
change(w2n h<=scratchStart)in Lim;apply W;unfold contained_word in C;lia.
+ exists ws,item;split;[exact Seed|exists hp;split;[unfold heap_ptr_at;now rewrite G|]].
refine(conj A(conj Cap(conj Low _))).
refine(cache_regions_frame x y hp hp ws item Ready (N.le_refl _) ltac:(now rewrite G) D B _).
intros b len a Seg C;apply W.
pose proof(cache_regions_fit x hp ws item Low Ready b len Seg)as(_ & _ & Fit).
change(w2n hp<=scratchStart)in Cap;unfold contained_word in C;lia.
Qed.

Lemma restore_packet_state (x y e w:state 64 F):
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame e=state_frame x ->witer QiL.journal_guard QiL.journal_body e w ->
state_frame y=state_frame w ->group_pass x y log ->preserves_reservations x y bs tx msg fence first ->
(exists ws item,live_cache x ws item /\live_cache y ws item) ->
rollback_packet_state x ->rollback_packet_state y.
Proof.
intros M Tx Ord Low Before After E W T Pass Pres (z & q & Old & New) (Live & Own & Keep & ws & item & Seed & At).
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
destruct(packet_restore p x y e w parent bs pl rows n bo arr tx log address builder msg fence first lo
M Tx Ord Low Reg Before After E W T Pass Own Live)as(Post & Same).
split;[exact Post|split].
- intros b len Seg;destruct(Own b len Seg)as(o & Rt & O).
exists o;exact(conj(Pres o Rt)O).
- split;[intros b len Seg a C;exact(eq_trans(Same b len Seg a C)(Keep b len Seg a C))|].
destruct(live_cache_unique x ws item z q At Old)as(-> & ->).
exists ws,item;exact(conj Seed New).
Qed.
End Rollback.
End Qcng.

Module QcBD.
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
Import QWj Qccl Q5U Q0R Qcng QNy Qrq Qas QamV QaK QaE Qac QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Parent.
Context {F:Type}(start before s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb child rec parent prev message:word 64)(rest:list(word 64*word 64)).
Let builder:=BuilderKeyBuffer buf.
Let Packet:=fun y:state 64 F=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Let Saved:=rollback_packet_state s parent bs pl rows n bo arr tx log address builder msg fence first lo.
Hypothesis Parked:parked_return_entry bs pl rows n bo arr tx log buf msg fence first s.
Hypothesis Target:return_parent before s child rec parent prev (n2w 2) message rest.

Lemma rollback_seed (en:state 64 F):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Packet s ->state_frame en=state_frame s ->Saved en.
Proof.
intros Before After (ws & item & L & _ & _ & _ & _ & (Cache & _) & _) Live Frame.
pose proof Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & StackSaved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
pose proof Target as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
refine(recovery_packet_state s parent bs pl rows n bo arr tx log address builder msg fence first lo s en child Before After Fc _ _).
- refine(conj(f_equal (@globals _ _)Frame)(conj(f_equal (@memaddrs _ _)Frame)(conj(f_equal (@be _ _)Frame)_))).
intros a _;now rewrite(f_equal (@memory _ _)Frame:memory en=memory s).
- split;[exact Live|split].
+ intros b len [Rel|(l & cap & Slot & Data & Cap & Small & Heap & ->)].
* destruct Chain as(owns & Rt & Seg);exists owns;exact(conj Rt(proj1(Seg parent prev (or_introl eq_refl)b len Rel))).
* exact(proj2(Rlog l b cap Slot Data Cap Small Heap)).
+ split;[intros;reflexivity|exists ws,item;auto].
Qed.

Lemma rollback_packet_exit (mid:state 64 F):
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory s a) ->
Saved mid ->Packet mid.
Proof.
intros High ((prior & Rm & Fl & Apart) & _).
pose proof Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & StackSaved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
pose proof Target as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
exists prior;split;[exact Rm|split;[exact Fl|]].
intros hp r0 H Ready Reg b len c k Alloc Seg.
refine(Apart hp r0 H Ready Reg b len c k _ Seg).
refine(deposit_packet_back s mid parent prev Fr Pk _ b len Alloc).
intros a Hi;apply High;[lia|apply recovery_away;[exact Fc|right;lia]].
Qed.
End Parent.
End QcBD.

Module QcBE.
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
Import QaCj QcU0 QaFN QbjR QcmV Q70 Qacz QWj QFm QpX Qcng Qrq Qas QY QT QU QJt Q2P QxK QOc QjA Qc2 Qaq QaK Ql7 QaE QQ QJ Qac QaN QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Variable start:state 64 F.
Variable kb:word 64.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb.

Variable p:state 64 F.
Variable parent:word 64.
Let Saved:=rollback_packet_state p parent bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96).
Let Grow:=fun (x y:state 64 F)=>forall low,allocated_through low(globals x) ->allocated_through low(globals y).

Theorem caught_packet(s en z h last t:state 64 F) child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
Layout s ->Saved s ->Layout t /\Saved t /\Grow s t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End LayoutS SavedS.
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
pose proof(recovery_layout bs pl rows n bo arr tx log buf msg fence first packet address start kb s h child Before After Fr Fee LayoutS)as LayoutH.
destruct(creation_restore_layout head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
start h u kb failed_create_restore Mh Gh Lh Fit Before After Low Ord (or_introl eq_refl) Restore LayoutH)as(LayoutU & ws & item & Old & New & _).
split;[exact(recovery_layout bs pl rows n bo arr tx log buf msg fence first packet address start kb u t child Before After Fr Change LayoutU)|].
split.
- refine(recovery_packet_state p parent bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96)
u t child Before After Fr Change _).
refine(restore_packet_state p parent bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96)
h u e w Mh ltac:(lia) Ord Low Before After E W T Pass Pres (ex_intro _ ws(ex_intro _ item(conj Old New))) _).
exact(recovery_packet_state p parent bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96)
s h child Before After Fr Fee SavedS).
- unfold Grow;rewrite(proj1 Change),<-Keys;exact(proj2(proj2(proj2 High))).
Qed.

Theorem deposit_packet (s en mid:state 64 F)child message empty:
code s=guest_table ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s creation_finish_prefix en ->has_word en(strlit "kind")(n2w 2) ->
has_word en(strlit "child")child ->has_word en(strlit "msg")message ->
evaluate(creation_finish_prefix,en)=(None,mid) ->
Layout en ->Saved en ->returned_deposit s en mid child message \/ (Layout mid /\Saved mid /\Grow en mid).
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La Initial.
destruct(classic(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right.
destruct(creation_restore_layout head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
start en mid kb creation_finish_prefix Me Ge Le Fit Before After Low Ord
(or_intror(conj eq_refl(ex_intro _ child(conj K(conj Ch Fail))))) Pre La)as(Post & ws & item & Old & New & _).
destruct(failed_replay_path en mid child Me K Ch Fail Pre)as(e & w & E0 & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as((_ & Pres) & High & _ & _ & Pass).
split;[exact Post|split;[|exact(proj2(proj2(proj2 High)))]].
exact(restore_packet_state p parent bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96)
en mid e w Me ltac:(lia) Ord Low Before After E0 W T Pass Pres (ex_intro _ ws(ex_intro _ item(conj Old New))) Initial). }
destruct(deposit_frames _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(caught_packet en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La Initial).
Qed.
End Handler.
End QcBE.

Module QcBF.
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
Import QcA QaCR QbHr QbHI QWj Qh6 QS1 QpX Q5U Q8G Q0F Q0R QmN QcmE QbfR QcmF QbL9 QaWT Qcng Q44 Q1k Q6F QNy Qrq QaXY QaJ0 QbWg Qby Qas QY QU QamV QZ QaK Qct Qmd QaE QpV QQ QED QIf Qnz Qcu Qac QaN Qlj QaQ QN QeP QgK.
Import Qclu.
Import QbVY.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma failed_creation_packet (start before s mid x v:S) o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start before ->
epilogue_protected before s ->suspended_clear before msg ->
(exists ws item,live_cache before ws item /\live_cache s ws item) ->
mapped s ->mapped mid ->G mid ->replay_extension s mid bs tx msg ->recovery_safe s mid child ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory s a) ->
rollback_packet_state s parent bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96) mid ->
(forall low,allocated_through low(globals s) ->allocated_through low(globals mid)) ->
state_frame x=state_frame(switch_parent mid parent prev) ->
saved_exit s x parent prev bs tx msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96) ->
mapped x ->has_word x(strlit "child")child ->
evaluate(failed_message_arm,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
(w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->storage_layout start v bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb /\G v) /\
(return_view v parent prev ->log_packet_head v bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).
Proof.
intros G builder Bx Prot Suspend (ws & item & Old & New) M Mid Gm Replay Safe
Parked Return High (_ & _ & LowCells & w & q & Now & Post) Grow X Ix0 Before After Layout Live Mx Name Arm Flow.
destruct(live_cache_unique s ws item w q New Now)as(-> & ->).
pose proof Return as Target.
pose proof(switched_return_bank start before s s child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
Bx (proj1 Return) Prot eq_refl (proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Return)))))))))as Bank.
assert(Domain:memaddrs mid=memaddrs s)by now rewrite(proj2 M),(proj2 Mid).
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
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal (@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal (@be _ _)X).
assert(Names:forall name,List.In name (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(GrowX:forall low,allocated_through low(globals s) ->allocated_through low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(creation_packet s x bs tx msg fence first parent prev Fr (eq_trans Dom Domain) GrowX
(proj1(proj2(proj2(proj2 Ix0)))) Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;exact(LowCells b len (or_introl Rel) a C)))
as(Cx & Px & Lx).
destruct(creation_suspended before s mid x child rec parent prev message rest msg Target Suspend Prot High X
(ex_intro _ ws(ex_intro _ item(conj Old Post))) (proj1 Ix0) Px)as(Clear & Capacity).
assert(BufferX:placed_frame_buffer x parent).
{ apply(buffer_fields_transfer mid x parent);[rewrite(f_equal (@globals _ _)X:globals x=globals(switch_parent mid parent prev));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr (or_intror Above) Buf). }
assert(Zero:gas_cell x parent 216=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal (@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal (@be _ _)X:be x=be mid);reflexivity. }
destruct(failed_arm_result_entry mid x v child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix BufferX Rx Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
pose proof(storage_switch start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After mid x parent prev X Layout)as Lu.
assert(Gu0:log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).
{ assert(Unique:forall e,active_child x e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as Active;unfold active_child in E,Active;rewrite Active in E;now injection E. }
split;[|split;[intros ev E;rewrite(Unique ev E);exact Clear|exact Capacity]].
split;intros ev E;rewrite(Unique ev E);[exact Lx|].
exact(switch_packet_live mid x parent prev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96) X Before After Live). }
destruct(failed_layout_before_result start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After
mid x a c child parent Jm (proj1 St) Mx Name Fr (proj1(proj1 Ic)) View Lu Roll Account)as(La & Lc).
split.
- intros PlF BoF;split.
2:{ assert(Gx:G x).
{ eapply beacon_heap_transfer;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
exact(beacon_failed_arm head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix BufferX (or_introl Zero) View PlF BoF (or_introl Zero) Gx Arm Flow). }
exact(storage_message_result start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After
c v failed_message_result parent prev o (or_introl eq_refl) Mc Fr Ic FC Lc Tail Flow).
- intro ViewEnd.
pose proof(failed_packet_before_result start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After
mid x a c child parent prev Jm (proj1 St) Mx Name Fr Low Gap Pm Ix BufferX Zero Px View Lu La Roll Account Gu0)as Ok.
destruct Lc as(ws1 & item1 & L & _ & _ & _ & _ & (Cache & _) & _).
exact(result_packet c v failed_message_result parent prev o bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
Before After (or_introl eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd (ex_intro _ ws1(ex_intro _ item1 Cache)) Ok).
Qed.
End QcBF.

Module QdrI.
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
Import Qnx QFT QWj QFm Qczq QpX Q5U Qjm Qdd QmN Q44 QNy Qa13 Qavg QgR QY QT QU Qc2 QlY Qap QZ QaK QaE QQ QIf Qa7 Qai QJ Qac QbE QN QG QdJ Qae.
Import QjA.
Import QcUY QbWY QaWT QaBe QS1 Qnz QMv Qab.
Import QcA QhR Q8F QkH Qas.
Import QcU0 Qrq Q0E QaWO.
Import QbHI QaCR QaJ0 QaN.
Import QdrH QamV.
Import Qcck Qccl QpG.
Import QcBD QcBE QcBF Q0R Qacz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma select_creation_loss start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:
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
mapped en ->(forall u last,reached finish_body en finish_dispatch u ->has_word u(strlit "child")child ->
has_word u(strlit "kind")(n2w 2) ->evaluate(finish_dispatch,u)=(Some result,last) ->
state_frame last=state_frame z ->saved_exit en u parent prev bs tx msg fence first ->
creation_arm_loss bs pl rows n bo arr tx log buf msg fence first packet address en u child parent prev) ->
(forall sn mid,state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
returned_deposit en sn mid child message ->gas_cell mid child 160=panSem.Word(n2w 0) /\
(forall low,allocated_through low(globals en) ->allocated_through low(globals mid)) /\
((exists L,floored_rows en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L /\
~floored_rows mid bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L) ->
False) /\
(exists ws item,live_cache en ws item /\cache_placed mid ws bs /\cache_locations pl bs msg item /\
cache_prefix mid ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first)) ->
creation_resume head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->
False.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M Arm Cache (sn & mid & u & last & Site & Frame & K & Ch & Ms & Pre &
Gm & Mm & Records & Replay & High & Keys & Choice & At & Child & Kind & Msg &
Shift & Dispatch & End & Mark & Mem & Saved).
destruct(Arm u last At Child Kind Dispatch End Saved)as
(p & x & v & o & Eq & Name & Which & Seen & Run & Flow & Lost & View).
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
pose proof(rollback_seed start before en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb child rec parent prev message rest
Parked Target sn Before After Layout ParentLive Frame)as Seed.
destruct(deposit_packet head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
start kb en parent en sn mid child message empty (proj1 M) Me
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) en sn Frame Le)
Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre
(storage_layout_frame start en sn bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After Frame Layout) Seed)
as[Returned|(Post & State & Grow)];[exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
destruct(deposit_outcome head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en sn mid child message empty (proj1 M) Me
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) en sn Frame Le)
Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_ & Protect & _)];[exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
apply Lost.
refine(proj2(failed_creation_packet start before en mid x v o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
Bx Prot Safe Caches M Mm Gm Replay (recovery_from_frame en sn mid child Frame Protect) Parked Target High State _
(eq_trans Eq Shift)(saved_exit_frame en u x parent prev bs tx msg fence first Eq Saved) Before After Post _
(path_mapped _ _ _ _ M Seen) Name Run Flow) View).
+ intros low Al;apply Grow;rewrite(f_equal globals Frame:globals sn=globals en);exact Al.
+ exact(rollback_packet_exit before en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) child rec parent prev message rest
Parked Target mid High State).
- exfalso;destruct(Cache sn mid Frame Pre Ret)as(_ & Grow & Reduce & Prefix).
destruct Rest as(Live & Setter & Words).
pose proof Prefix as(ws & item & Old & _ & _ & New).
pose proof(creation_success_parent start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
Bx Prot Safe Caches (ex_intro _ ws(ex_intro _ item(conj Old(proj1 New)))) M Mm Gm Setter Parked Target High Words Grow
(eq_trans Eq Shift)(saved_exit_frame en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_ & _ & _ & _ & Bottom & Room & Ahead & Fr & Gap & _).
subst p.
pose proof(creation_success_mid_loss start head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
Before After (path_mapped _ _ _ _ M Seen) Fr ltac:(lia) Gap ltac:(lia) Name Pl Bo (eq_trans Eq Shift) Ready Run Flow View Lost)as Damage.
apply Reduce.
exact(deposit_rows_failure start before en mid bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
child rec parent prev message rest Parked Target High Layout ParentLive Prefix Damage). }
Qed.
End QdrI.

Module Qcnh.

Import Qcb QcJ.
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
Import Qnx QcA QQY QkH Qcmf QcA6 Qb3b Qacz QhR QFm Qu2 QpX Q5U Q8G Qjm QmN QNy Qa13 Q9c Q8F Qrq Qas QY QT Qah QjA Qc2 Qap QaK QaE QQ Qa7 Qab Qai QJ Qac Qaa QN QG Qlf QdJ.
Import QaN.
Import Qcck QpG.
Import QcA7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem returned_cache kb input ctxt s0 k lower sys head before s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first s child ->gas_cell s child 112=panSem.Word message ->
bank_excludes_record s child rec ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
state_frame en=state_frame s ->evaluate(creation_finish_prefix,en)=(None,mid) ->
G s ->Live s ->returned_deposit s en mid child message ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
gas_cell mid child 160=panSem.Word(n2w 0) /\
(forall low,allocated_through low(globals s) ->allocated_through low(globals mid)) /\
((exists L,floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L /\
~floored_rows mid bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L) ->
False) /\
exists ws item,live_cache s ws item /\cache_placed mid ws bs /\cache_locations pl bs msg item /\
cache_prefix mid ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
(_ & _ & sp & _ & _ & Sp & Low & _)
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
Frame Pre Gs Ls Ret Layout.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s en Frame Ls)as Le.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
destruct Layout as(ws & item & L & Work & PW & Placed & Location & Prefix & _).
pose proof(proj1 Prefix)as(hp & _ & _ & _ & LowWs & _ & (_ & Slot) & _ & Earlier & _).
pose proof Placed as(l & h & _ & tab & _ & _ & _ & _ & Id & TabEnd & _).
unfold gas_cell in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(BaseWs:88<=w2n ws)by(unfold sourceBase in LowWs;lia).
assert(Prior:w2n pl<=w2n ws)by lia.
assert(FitWs:w2n ws+40<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as M.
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
destruct(deposit_complete input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi ltac:(rewrite Gl;exact Sp) Low Ret)
as(Kept & Dm & Grow & Gm & Lm & Cm & Zero & Pres & Records & Replay & High & Keys).
pose proof(deposit_band ws input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message
D Work BaseWs Prior FitWs Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi Ret)as Band.
pose proof(cache_frame_eq s en ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Frame Prefix)as Pe.
destruct(evaluate_invariants _ _ _ _ Pre)as(_ & _ & Byte & _).
destruct(deposit_cache en mid ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Pe (cache_placed_eq s en ws bs Frame Placed) Location Band Kept Pres Grow
(run_keeps_key _ _ (proj1 decoder_keeps_ws) (creation_finish_prefix,en)(proj1 Me) ltac:(vm_compute;reflexivity) _ _ Pre)
Dm Byte)as(New & C).
split;[exact Zero|].
split;[intros low Bound;apply Grow;rewrite Gl;exact Bound|].
split.
{ intro Loss.
apply(no_setter_rows_loss input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec
D Map Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order).
exact(deposit_setter_loss input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi ltac:(rewrite Gl;exact Sp) Low Ret Frame Loss). }
exists ws,item;exact(conj(proj1 Prefix)(conj New(conj Location C))).
Qed.
End Qcnh.

Module QcU1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmQ QcA QaOc QazB QaOb Qbh6 QSh QbhN Qaho QBX QPO QbdS Qa8N QbHH QbCX Qa8O QbQy Qbkf QVJ QbvF QU5 QaGn QaBg Q3a Qapv Qb3K Q5E Qrq Q0E Qbch QaJ0 QbRc QaBh QaFO QgR Qas QY QT Qdo Qap QaU Qbf Qbg Qdm QaK Qjp Qak Qts QaE QpV QbC Qks QQ QcW Qab Qte Qai Qp7 QJ Qac Qag QmM QMK Qaa QN QG Qaz Qlm Qgz Qax.
Open Scope N_scope.

Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Definition quiet_parked_setup (s:S):Prop:=
forall d op h pre r,
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
(op=244 \/op=250) ->reached frame_dispatch_call d(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(started_prefix(function_body(opcode_decl op)),h)=(r,pre) ->
launch_flow r ->
readable_prefix_ready bs tx msg fence first pre /\
(forall t,memory_globals pre=memory_globals t ->memaddrs t=memaddrs pre ->be t=be pre ->
suspended_clear t msg) /\
forall en mid rp p,memory_globals pre=memory_globals en ->reached(function_body(opcode_decl op))h begin_generic en ->
guest_arenas en ->quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
parked_edge mid rp p ->launch_damage s mid pl bs p ->
False.

Lemma reached_quiet_parked_setup input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
transaction_fields_after_record x tx ->readable_launcher bs tx msg fence first (dec_clock x) ->
log_ready x bs tx msg fence first ->
suspended_clear x msg ->quiet_parked_setup (dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _) Joint TxOrder Old Logs Clear
d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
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
assert(Ok:quiet_prefix_ok (dec_clock x) pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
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
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(paid_lookup (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qks.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(quiet_priced_sites (dec_clock x) bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h (opcode_decl op) ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr (proj1 Xs) Init Ix)as Pricing.
pose proof(fun site args st p ls rt v z=>record_lookup input ctxt s0 k sys lower h (opcode_decl op)
site args st p ls rt v z ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Sys Hit U P Time Sponge Order Gap)as Lookup.
destruct(quiet_tables (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start h pre (opcode_decl op) r ev rec kb Kind (reached_trans _ _ _ _ _ _ Sys Hit) H Exec Flow
Before After M Buf Arena Mx Fr Gap (proj1 Xs) LayoutTick Init Safe Pricing Lookup (conj Ix(conj TxOrder (proj1(proj2 Old)))))
as((((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _) & Keep).
pose proof(setup_upper (dec_clock x) pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell (dec_clock x) msg i).
{ intros i [<-|I];[exact Msg|].
refine(saved_handles (dec_clock x) pre ev msg (proj2(proj2 Linked)) (proj2(proj2 New)) _ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up)) j ltac:(cbn;lia)). }
split.
- split;[|exists ev,rec;auto].
refine(readable_local (dec_clock x) pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack) _
(regions_to_reserved _ _ _ _ _ _ _ Pres) Handles (fun i I=>Keep i ltac:(lia)) Slot (fun _=>Marks) Old).
intros q ([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
+ intros t Eq Dom Byte.
refine(prefix_parked_clear start (dec_clock x) pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb
(reserved_tick start x _ _ _ _ _ (proj1 Sep0)) (proj1(proj2(proj2 Old))) _ LayoutTick (proj1 Xs) Stack Up Ok Eq Dom Byte).
intros rp par E Bad;exact(Clear rp par (move_edge (dec_clock x) x rp par eq_refl E) Bad).
+ intros en mid rp p Data R Aen Args Call Edge Damage.
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Stack)as St.
assert(L:log_between en ev rec).
{ unfold log_between,gas_cell;rewrite <-(f_equal fst Data:memory pre=memory en).
exact(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 Xs))))). }
pose proof(reached_message_site en mid ev rec (proj1 Men) Aen Fr Gap St L Args Call)as Push.
assert(Cs:current_chain (dec_clock x) ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(C:current_chain en ev rec tail).
{ exact(conj (proj1(proj1 St))(conj (proj1(proj2(proj1 St)))
(spill_chain_memory pre en ev rec _ (eq_sym(f_equal fst Data))
(upper_spill (dec_clock x) pre ev rec tail root stack Cs Nest Up)))). }
pose proof(child_entry_at en mid ev rec tail root stack C Nest Men Aen Fr Gap St L Push)as Entry.
destruct(child_started input ctxt s0 k en mid ev rec tail root stack D Here Fr Gap L Entry)
as(child & next & cm & Now & _ & Step & _).
assert(Lift:upper_switch (dec_clock x) en ev rec).
{ unfold upper_switch,above_active_frame,record_words,gas_cell.
rewrite <-(f_equal fst Data:memory pre=memory en);exact Up. }
destruct(pushed_damage (dec_clock x) mid ev rec tail root stack child next rp p pl bs
Cs Nest (proj1(proj2(proj1(proj2 Xs)))) Now (upper_trans _ _ _ _ _ Lift Step) Edge Damage)
as[Cache|(_ & -> & Del)].
2:{ exact(setup_deletion (dec_clock x) pre en mid ev rec tail root stack l hp
bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok Data (quiet_upper input ctxt s0 k en mid ev rec D Here Men Aen Fr Gap St Args Call) Del). }
destruct LayoutTick as(ws & item & labels & (Front & _) & _ & _ & _ & Prefix & _).
pose proof(proj1(proj2(proj2 Ok) ws item kb Prefix))as PreCache.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Hit))as Mh.
pose proof(live_cache_same pre en ws item PreCache (eq_sym Data)
(eq_trans(proj2 Men)(eq_trans(eq_sym(proj2 Mh))(eq_sym Dom)))
(eq_trans(Qbg.reached_byte_order _ _ _ _ R)(eq_sym Byte)))as EnCache.
exact(quiet_cache_stable input ctxt s0 k op h en mid ev rec tail root stack ws item (dec_clock x) pl bs
D (reached_trans _ _ _ _ _ _ Sys Hit) Op R Entry Front (proj1 Prefix) EnCache Cache).
Qed.
End Setup.
End QcU1.

Module QcU2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qiq Qbsd QaQW QcaL QBX Qclv QbvF Qa4z QbfQ Qapv Qbch Qb3j QT Qah QaU Qbg QaK Qjp QFg QVF QaL QQ QmY QbO Qab Qp7 QJ Qac Qag QmM QN Qlm Qax.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition parked_damage (s:S) r p msg:= parked_edge s r p /\ suspended_loss s p msg.

Lemma quiet_return_damage (start h t y:S) op value bs pl rows n bo arr tx log buf address msg fence first lo r p:
mapped h ->(op=244 \/op=250) ->
evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return value),t) ->
state_frame y=state_frame t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
parked_damage y r p msg ->
(forall pre,evaluate(started_prefix(function_body(opcode_decl op)),h)=(None,pre) ->
readable_prefix_ready bs tx msg fence first pre) ->
exists pre en mid flag,evaluate(started_prefix(function_body(opcode_decl op)),h)=(None,pre) /\
memory_globals pre=memory_globals en /\reached (function_body(opcode_decl op)) h begin_generic en /\
evaluate(begin_generic,en)=(Some(panSem.Return flag),mid) /\ quiet_generic_arguments en /\
(parked_damage en r p msg \/ (flag=ValWord(n2w 1) /\state_frame t=state_frame mid /\ parked_damage mid r p msg)).
Proof.
intros M Op Run Exit Post (Edge & Loss) Setup.
set(body:=function_body(opcode_decl op))in *.
assert(Args:fst(started_parts body)=fst(started_parts(operand_suffix op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target started_mark [] body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts body))QFg.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(checked_recipient_post op body h t value eq_refl Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & R & Call & Recipient & Qg & One & Fp & Mp & Tail & End).

exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Qg _))))).
pose proof(Setup _ Pre)as Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(readable_prefix_ready_data bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qbg.reached_byte_order _ _ _ _ R)(eq_sym B)) Ready)as New.
destruct(classic(flag=ValWord(n2w 1)))as[H|Reject].

- right;refine(conj H(conj (One H) _)).
pose proof(eq_trans Exit(One H))as F.
split;[exact(move_edge y mid r p (eq_sym F) Edge)|].
change(suspended_loss(state_frame mid)p msg);rewrite <-F;exact Loss.
- left;destruct New as(Old & ev & rec & Fr & Gap & Live).
pose proof(proj1 Live)as(A & C & (empty & Empty) & _).
pose proof(reject_depth en mid ev empty flag(proj1 Me) A Empty Call Reject)as Depth.
refine(suspended_refund_back start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p
Post A C (refund_normal ev rec Fr Gap en mid post fin y flag value Me Live Depth Fp Mp Tail (eq_trans Exit End)) _ Edge Loss).
rewrite(f_equal globals Exit:globals y=globals t),(f_equal globals End:globals t=globals fin).
transitivity(FLOOKUP(globals post)(strlit "ws")).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (QFg.after_started,post)(proj1 Mp) eq_refl _ _ Tail).
+ rewrite(f_equal globals Fp:globals post=globals mid).
exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (begin_generic,en)(proj1 Me) eq_refl _ _ Call).
Qed.

Lemma quiet_throw_damage (start h t y z u:S) op exn bs pl rows n bo arr tx log buf address msg fence first lo r p:
mapped h ->(op=244 \/op=250) ->
evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) ->
(forall en,reached (function_body(opcode_decl op)) h begin_generic en ->guest_arenas en) ->
state_frame z=state_frame t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,u) ->state_frame y=state_frame u ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->

parked_damage y r p msg ->
(forall pre,evaluate(started_prefix(function_body(opcode_decl op)),h)=(None,pre) ->
readable_prefix_ready bs tx msg fence first pre) ->
(evaluate(started_prefix(function_body(opcode_decl op)),h)=(Some(Exception(strlit "EvmErr")exn),t) /\ parked_damage t r p msg) \/
exists pre en mid,evaluate(started_prefix(function_body(opcode_decl op)),h)=(None,pre) /\
memory_globals pre=memory_globals en /\reached (function_body(opcode_decl op)) h begin_generic en /\
quiet_generic_arguments en /\evaluate(begin_generic,en)=(Some(Exception(strlit "EvmErr")exn),mid) /\
state_frame t=state_frame mid /\ parked_damage en r p msg.
Proof.
intros M Op Run Arena Z Err Catch Fin Post (Edge & Loss) Setup.
pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
set(body:=function_body(opcode_decl op))in *.
assert(Args:fst(started_parts body)=fst(started_parts(operand_suffix op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target started_mark [] body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts body))QFg.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(checked_throw op body h t exn Op Args Cut M Run)as[Early|(pre & en & mid & Pre & Data & R & Qg & Call & End)].

- left;split;[exact Early|].
destruct(catch_refund start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
Mt Z Err Catch Fin Post)as(ev & rec & A & C & W).
refine(suspended_refund_back start t y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p
Post A C W _ Edge Loss).
rewrite(f_equal globals Fin:globals y=globals u),<-(f_equal globals Z:globals z=globals t).
assert(Mz:mapped z)by(change(mapped(state_frame z));rewrite Z;exact Mt).
exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_error_call,z)(proj1 Mz) eq_refl _ _ Catch).
- right;exists pre,en,mid;refine(conj Pre(conj Data(conj R(conj Qg(conj Call(conj End _)))))).
pose proof(Setup _ Pre)as Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(readable_prefix_ready_data bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qbg.reached_byte_order _ _ _ _ R)(eq_sym B)) Ready)as New.
destruct New as(Old & ev & rec & Fr & Gap & Live).
pose proof(proj1 Live)as(A & C & _).
pose proof(refund_throw ev rec Fr Gap en mid exn Me (Arena en R) Live Call)as W.
pose proof(refund_equal ev rec mid t End (proj1(proj1 W)))as Wt.
destruct(catch_refund start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
Mt Z Err Catch Fin Post)as(e & rt & Et & Ct & Wy).
pose proof(proj1(proj1(proj1 Wt)))as(Ev & Cur & _).
unfold active_child in Et,Ev;rewrite Ev in Et;injection Et as <-;rewrite Cur in Ct;injection Ct as <-.

refine(suspended_refund_back start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p
Post A C (refund_join ev rec _ _ _ W (refund_join ev rec _ _ _ Wt Wy)) _ Edge Loss).
rewrite(f_equal globals Fin:globals y=globals u).
assert(Mz:mapped z)by(change(mapped(state_frame z));rewrite Z;exact Mt).
transitivity(FLOOKUP(globals z)(strlit "ws")).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_error_call,z)(proj1 Mz) eq_refl _ _ Catch).
+ rewrite(f_equal globals Z:globals z=globals t),(f_equal globals End:globals t=globals mid).
exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (begin_generic,en)(proj1 Me) eq_refl _ _ Call).
Qed.
End QcU2.

Module QdrJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbh6 QaWL QBX QcU2 QcU1 QbvF QbfQ Qapv Qbch QaJo QaJ0 QT Qbf Qbg Qjp QQ QbO Qab QJ Qac Qag QmM Qaa QN Qlm Qax.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma quiet_push_damage (start s y:S) bs pl rows n bo arr tx log buf address msg fence first lo rp p:
mapped (dec_clock s) ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached frame_iteration (dec_clock s) begin_generic en ->guest_arenas en) ->
quiet_parked_setup bs pl tx msg fence first (dec_clock s) ->
parked_damage y rp p msg ->launch_handler (dec_clock s) y (fun op h t r=>parked_edge t rp p /\suspended_loss t p msg /\suspended_writer h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage s t pl bs p) ->
launch_handler (dec_clock s) y (fun op h t r=>(parked_edge t rp p /\suspended_loss t p msg /\suspended_writer h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage s t pl bs p) /\(op=240 \/op=241 \/op=242 \/op=245)).
Proof.
intros M Post Arena Setup Damage
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Park & Lost0 & W & Ws & Changes) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj (conj (conj Park(conj Lost0(conj W(conj Ws Changes)))) _) End))))))))).
enough(Exclude:~(w2n b=244 \/w2n b=250))by(clear - Kind Exclude;lia).
intro Op.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite E;exact M).
pose proof(fun pre r=>Setup _ (w2n b) h pre r Site eq_refl Op Path E)as Step.
assert(Ready:forall pre,evaluate(started_prefix(function_body(opcode_decl(w2n b))),h)=(None,pre) ->
readable_prefix_ready bs tx msg fence first pre).
{ intros pre Pre;exact(proj1(Step pre None Pre Logic.I)). }
assert(Clear:forall pre en,evaluate(started_prefix(function_body(opcode_decl(w2n b))),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body(opcode_decl(w2n b)))h begin_generic en ->
suspended_clear en msg).
{ intros pre en Pre Data R.
pose proof(path_mapped _ _ _ _ Mh R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
exact(proj1(proj2(Step pre None Pre Logic.I))en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 Mh))(eq_sym D)))
(eq_trans(Qbg.reached_byte_order _ _ _ _ R)(eq_sym B))). }
destruct End as[(v & Ret & Fin)|(exn & z & u & Ret & Z & Err & Catch & Fin)].
- destruct(quiet_return_damage start h t y (w2n b) v bs pl rows n bo arr tx log buf address msg fence first lo rp p
Mh Op (eq_trans Run (f_equal (fun a=>(a,t)) Ret)) Fin Post Damage Ready)
as(pre & en & mid & flag & Pre & Data & R & Call & Args & Loss).
pose proof(Clear pre en Pre Data R)as Good.
destruct Loss as[(Edge & Lost)|(-> & Exit & Bad)];[exact(False_rect _ (Good rp p Edge Lost))|].
refine(proj2(proj2(Step pre None Pre Logic.I))en mid rp p Data R
(Arena en (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path R))) Args Call (proj1 Bad) _).
change(launch_damage (dec_clock s) (state_frame mid) pl bs p);rewrite <-Exit.
destruct Changes as[Cache|[Pkt|(No & Old)]].
+ left;exact Cache.
+ right;left;exact Pkt.
+ right;right;split;[exact No|].
intros rp1 Parked;exact(Old rp1(move_edge (dec_clock s) s rp1 p eq_refl Parked)).
- destruct(quiet_throw_damage start h t y z u (w2n b) exn bs pl rows n bo arr tx log buf address msg fence first lo rp p
Mh Op (eq_trans Run (f_equal (fun a=>(a,t)) Ret))
(fun en R=>Arena en (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path R))) Z Err Catch Fin Post Damage Ready)
as[(Early & Edge & Lost)|(pre & en & mid & Pre & Data & R & _ & _ & _ & Edge & Lost)].
+ exact(proj1(proj2(Step t _ Early eq_refl))t eq_refl eq_refl eq_refl rp p Edge Lost).
+ exact(Clear pre en Pre Data R rp p Edge Lost).
Qed.
End QdrJ.

Module QcU3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbpe QBX Qbj1 QPO Qakw Q9W QbhP QVJ QcaY QbvF QbdV QaBg Q3a Qrq Q0E Qbch QaJ0 QbRc QaFO QgR Qas QDk QY QT Qap QaU Qbf Qbu QaK Qjp Qak Qts QaE QpV QbC Qks QQ QcW Qab Qai QJ Qac Qag QMK Qaa QN QG Qaz Qgz Qax.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.

Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition paid_parked_setup (s:S):Prop:=
forall d op h pre r,
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
(op=241 \/op=242) ->reached frame_dispatch_call d(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(before_mark funds_mark(function_body(opcode_decl op)),h)=(r,pre) ->
launch_flow r ->
readable_prefix_ready bs tx msg fence first pre /\
forall t,memory_globals pre=memory_globals t ->memaddrs t=memaddrs pre ->be t=be pre ->
suspended_clear t msg.

Lemma reached_paid_parked_setup input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
transaction_fields_after_record x tx ->readable_launcher bs tx msg fence first (dec_clock x) ->
suspended_clear x msg ->paid_parked_setup (dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _) Joint TxOrder Old Clear
d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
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
Qks.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder (proj1(proj2 Old))):
paid_tables bs pl rows n bo arr tx log buf msg fence first (dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:quiet_prefix_ok (dec_clock x) pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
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
destruct(readable_paid_joint (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op r ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow
Before After Buf Arena Fr Gap (proj1 Xs) LayoutTick Init Safe Seed Target)
as(((((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _) & Keep) & Sender & Watch).
pose proof(setup_upper (dec_clock x) pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell (dec_clock x) msg i).
{ intros i [<-|I];[exact Msg|].
refine(saved_handles (dec_clock x) pre ev msg (proj2(proj2 Linked)) (proj2(proj2 New)) _ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up)) j ltac:(cbn;lia)). }
split.
- split;[|exists ev,rec;auto].
refine(readable_local (dec_clock x) pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack) _
(regions_to_reserved _ _ _ _ _ _ _ Pres) Handles (fun i I=>Keep i ltac:(lia)) Slot (fun _=>Marks) Old).
intros q ([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
- intros t Eq Dom Byte.
refine(prefix_parked_clear start (dec_clock x) pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb
(reserved_tick start x _ _ _ _ _ (proj1 Sep0)) (proj1(proj2(proj2 Old))) _ LayoutTick (proj1 Xs) Stack Up Ok Eq Dom Byte).
intros rp par E Bad;exact(Clear rp par (move_edge (dec_clock x) x rp par eq_refl E) Bad).
Qed.
End Setup.
End QcU3.

Module QcU4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qiq QbhQ Qbsd Qbh6 QaWL QaQW QBX QcU3 QcyY QcU2 QbvF QbfQ Qapv QaJo QaJ0 Qb3j QDk QT Qah QaU Qbf Qbg Qbu QaK Qjp QZz QPT QVG QbC QaL QQ QbO Qab QJ Qac Qag Qaa QN Qlm Qax.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition paid_push (f:decl 64) (h t:S) (r:option(result 64)) msg:Prop:=
exists pre u target ev,
evaluate(before_mark funds_mark(function_body f),h)=(None,pre) /\
caller_path funds_mark target u (function_body f) h /\memory_globals pre=memory_globals u /\
suspended_clear u msg /\paid_entry f h u t ev r.

Lemma paid_push_at (start h t y:S) f r bs pl rows n bo arr tx log buf address msg fence first lo rp p:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->
evaluate(function_body f,h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists ex z v,r=Some(Exception(strlit "EvmErr")ex) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some ex /\evaluate(frame_error_call,z)=(None,v) /\state_frame y=state_frame v)) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached(function_body f)h begin_generic en ->guest_arenas en) ->

(forall pre rr,evaluate(before_mark funds_mark(function_body f),h)=(rr,pre) ->launch_flow rr ->
readable_prefix_ready bs tx msg fence first pre /\
forall u,memory_globals pre=memory_globals u ->memaddrs u=memaddrs pre ->be u=be pre ->
suspended_clear u msg) ->
parked_damage t rp p msg ->parked_damage y rp p msg ->paid_push f h t r msg.
Proof.
intros Kind M Run End Post Arena Setup (Et & Lt) (Ey & Ly).
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v & Eq & _)|(ex & z & q & Eq & _)];[left;now exists v|right;now exists ex]. }
destruct(funds_run h t f r bs (fun _=>True) Kind Flow Run (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Exec & Data & Path & At & Bind & Exit & _)].

{ destruct(Setup t _ Early eq_refl)as(_ & Clear).
exact(False_rect _(Clear t eq_refl eq_refl eq_refl rp p Et Lt)). }
destruct(Setup pre None Exec Logic.I)as(Ok & Clear).
pose proof(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(readable_prefix_ready_data bs tx msg fence first pre u Data
(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B)) Ok)as New.
destruct New as(Old & ev & rec & Fr & Gap & Stack).

pose proof(Clear u Data (eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B)))as Good.
exists pre,u,target,ev;refine(conj Exec(conj Path(conj Data(conj Good _)))).
assert(No:~local_refund ev rec u last).
{ intro W.
assert(Same:FLOOKUP(globals last)(strlit "ws")=FLOOKUP(globals u)(strlit "ws")).
{ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (_,u) (proj1 Mu)
(proj1(reached_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body f) h _ u (proj1 M)
ltac:(destruct Kind as[->| ->];reflexivity) At)) _ _ Bind). }
assert(Fail:local_refund ev rec u y ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->False).
{ intros Ref Key.
destruct(suspended_refund_back start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo rp p
Post (proj1(proj1 Stack))(proj1(proj2(proj1 Stack))) Ref Key Ey Ly)as(E & L).
exact(Good rp p E L). }
destruct End as[(v & _ & Eq)|(ex & z & v & _ & Z & Err & Catch & Fin)].
- apply(Fail (refund_join ev rec u last y W(refund_equal ev rec last y (eq_trans Eq Exit)(proj1(proj1 W))))).
rewrite(f_equal globals (eq_trans Eq Exit):globals y=globals last);exact Same.
- pose proof(mapped_preserved _ _ _ _ Bind Mu)as Ml.
destruct(catch_refund start last y z v ex bs pl rows n bo arr tx log buf address msg fence first lo
Ml (eq_trans Z Exit) Err Catch Fin Post)as(e & rc & E & C & W2).
pose proof(proj1(proj1(proj1 W)))as(A & Cur & _).
unfold active_child in E;rewrite A in E;injection E as <-;rewrite Cur in C;injection C as <-.
apply(Fail(refund_join ev rec u last y W W2)).
assert(Mz:mapped z)by(change(mapped(state_frame z));rewrite Z,Exit;exact Ml).
rewrite(f_equal globals Fin:globals y=globals v).
transitivity(FLOOKUP(globals z)(strlit "ws")).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_error_call,z)(proj1 Mz) eq_refl _ _ Catch).
+ rewrite(f_equal globals (eq_trans Z Exit):globals z=globals last);exact Same. }
enough(paid_entry f h u last ev r)as(en & mid & val & Eq & Reach & A & G & Gen & E & Addr).
{ exists en,mid,val;exact(conj Eq(conj Reach(conj A(conj G(conj Gen(conj (eq_trans Exit E) Addr)))))). }
destruct Kind as[->| ->].
- destruct call_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,call_tail_shape in At,Bind.
exact(paid_suffix _ h u last ev rec M Fr Gap Stack No call_reject call_pay r
(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Flow Arena).
- destruct cc_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,cc_tail_shape in At,Bind.
exact(paid_suffix _ h u last ev rec M Fr Gap Stack No cc_reject cc_pay r
(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Flow Arena).
Qed.

Lemma paid_push_damage (start s y:S) bs pl rows n bo arr tx log buf address msg fence first lo rp p:
mapped (dec_clock s) ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached frame_iteration (dec_clock s) begin_generic en ->guest_arenas en) ->
paid_parked_setup bs tx msg fence first (dec_clock s) ->
parked_damage y rp p msg -> launch_handler (dec_clock s) y (fun op h t r=>(parked_edge t rp p /\suspended_loss t p msg /\suspended_writer h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage s t pl bs p) /\(op=240 \/op=241 \/op=242 \/op=245)) ->
launch_handler (dec_clock s) y (fun op h t r=>(parked_edge t rp p /\suspended_loss t p msg /\suspended_writer h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage s t pl bs p) /\((op=240 \/op=245) \/ ((op=241 \/op=242) /\paid_push (opcode_decl op) h t r msg))).
Proof.
intros M Post Arena Setup Damage
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Old & Ops) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj (conj Old _) End))))))))).
destruct(classic(w2n b=240 \/w2n b=245))as[Yes|No];[now left|right].
assert(Op:w2n b=241 \/w2n b=242)by lia.
split;[exact Op|].
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite E;exact M).
refine(paid_push_at start h t y (opcode_decl(w2n b)) r bs pl rows n bo arr tx log buf address msg fence first lo rp p
_ Mh Run End Post (fun en R=>Arena en (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path R)))
(fun pre rr Exec=>Setup _ (w2n b) h pre rr Site eq_refl Op Path E Exec) (conj (proj1 Old)(proj1(proj2 Old))) Damage).
destruct Op as[->| ->];[now left|now right].
Qed.
End QcU4.

Module QdrK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmQ QcA QazB Qbh6 QaWL Qh6 Qaho Qbpe QBX Qbj1 QPO Qakw QcU4 Q9W QbWQ QbhP QbHH QauU Qav1 QVJ QbLR QcaY QaAT Qazl Qarx QbdV QU5 QaBg QbfQ Qapv Qb3K Qrq Q0E Qbch QaJo QaCS QaBh QaFO QNd QgR Qas QY QT Qdo Qap QaU Qbf Qbg Qdm QaK Qjp Qak Qts QaE QpV QbC Qks QQ QcW Qab Qai QJ QaY Qac Qag Qaa QN QG Qaz Qlm Qgz Qax.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.

Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma paid_success_clear input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
transaction_fields_after_record x tx ->readable_launcher bs tx msg fence first (dec_clock x) ->
forall d op h t rv rp p,
reached frame_iteration (dec_clock x) frame_dispatch_call d ->state_frame d=state_frame(dec_clock x) ->
(op=241 \/op=242) ->reached frame_dispatch_call d(function_body(opcode_decl op))h ->
state_frame h=state_frame(dec_clock x) ->
(forall site,reached frame_iteration (dec_clock x) begin_generic site ->guest_arenas site) ->
paid_push (opcode_decl op) h t rv msg ->parked_edge t rp p ->launch_damage x t pl bs p ->False.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _) Joint TxOrder Old
d op h t rv rp p LocalSite Frame Op LocalHit H Arenas
(pre & u & target & e & Exec & Path & Eq & _ & en & mid & value & Ret & Reach & Act & Data & Gen & Out & Addresses & _) Edge Damage.
assert(Flow:launch_flow (@None (result 64)))by exact Logic.I.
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
Qks.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder (proj1(proj2 Old))):
paid_tables bs pl rows n bo arr tx log buf msg fence first (dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:quiet_prefix_ok (dec_clock x) pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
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
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }
destruct(readable_paid_joint (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op None ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow
Before After Buf Arena Fr Gap (proj1 Xs) LayoutTick Init Safe Seed Target)
as(((((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _) & Keep) & Sender & Watch).
pose proof(setup_upper (dec_clock x) pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(Arenas en (reached_trans _ _ _ _ _ _ LocalSite (reached_trans _ _ _ _ _ _ LocalHit Reach)))as Aen.
assert(Same:memory_globals en=memory_globals pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(executing_stack_data pre en ev rec Same Stack)as St.
pose proof(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 Xs)))))as Log.
assert(L:log_between en ev rec)by(unfold log_between,gas_cell;rewrite(f_equal fst Same:memory en=memory pre);exact Log).
assert(Cs:current_chain (dec_clock x) ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Chain:current_chain pre ev rec tail).
{ exact(conj (proj1(proj1 Stack))(conj (proj1(proj2(proj1 Stack)))
(upper_spill (dec_clock x) pre ev rec tail root stack Cs Nest Up))). }
destruct LayoutTick as(ws & item & labels & Work & _ & _ & _ & Prefix & _ & Regions).
destruct(row_transfer_tables pre bs pl rows n bo arr tx log buf address msg fence first lo labels
(proj1(proj2 Ok)labels Regions) (proj1 IxPre) OrderPre Marks)as(Tables & Journal).
pose proof(located_readable_current_key (dec_clock x) h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target (conj Msg High) Pres)as Input.
assert(Rows:readable_launch_rows en).
{ refine(handler_readable_launch_rows _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(readable_input_rows h pre u ev (opcode_decl op) target bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Kind Mh Fr Eh Path Tables Journal Input). }
pose proof(readable_paid_opening pre en mid ev rec tail root stack Men Aen Same Fr Gap Stack Chain Nest Log Rows Gen)as Entry.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as Clock.
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low.
destruct(readable_paid_child_started input ctxt s0 k lower en mid ev rec tail root stack D U P Low Gen Here Fr Gap L Entry)
as(child & next & cm & Now & _ & Step & _).
assert(Lift:upper_switch (dec_clock x) en ev rec).
{ unfold upper_switch,above_active_frame,record_words,gas_cell.
rewrite(f_equal fst Same:memory en=memory pre);exact Up. }
assert(Dmg:launch_damage (dec_clock x) mid pl bs p).
{ unfold launch_damage,cache_header_write,descriptor_change,packet_header_change,gas_cell in Damage.
rewrite(f_equal memory Out:memory t=memory mid)in Damage.
destruct Damage as[(w & q & Live0 & Rest)|[Bad|[Inactive NoneParked]]].
- left;exists w,q;split;[exact(live_cache_same x (dec_clock x) w q Live0 eq_refl eq_refl eq_refl)|exact Rest].
- right;left;exact Bad.
- right;right;split;[exact Inactive|].
intros j E;exact(NoneParked j (move_edge (dec_clock x) x j p eq_refl E)). }
destruct(pushed_damage (dec_clock x) mid ev rec tail root stack child next rp p pl bs
Cs Nest (proj1(proj2(proj1(proj2 Xs)))) Now (upper_trans _ _ _ _ _ Lift Step)
(move_edge t mid rp p (eq_sym Out) Edge) Dmg)as[Cache|(_ & -> & Del)].
2:{ exact(setup_deletion (dec_clock x) pre en mid ev rec tail root stack l hp
bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok (eq_sym Same) (paid_upper input ctxt s0 k lower en mid ev rec D Here Men Aen Fr Gap St Rows U P Low Gen) Del). }
pose proof(proj1(proj2(proj2 Ok) ws item kb Prefix))as PreCache.
pose proof Cache as(w & q & Other & _ & Base & Fit & _).
destruct(live_cache_unique (dec_clock x) ws item w q (proj1 Prefix) Other)as(-> & ->).
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(paid_keys_from_path h pre u en ev (opcode_decl op) target bs tx msg fence first
Kind Mh Fr Eh Path Eq Addresses Input)as Keys.
pose proof(live_cache_same pre en ws item PreCache Same De Be)as(hp1 & _ & _ & _ & Floor & Name & _).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
destruct(readable_paid_child_band pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws sys
input ctxt s0 k lower en mid ev rec tail root stack D U P Sys At ltac:(unfold sourceBase in Floor;lia) ltac:(lia)
Work (proj1 Work) Name Same De Be Clock BaseLow Tables Journal Keys Entry Dt Bt)as(_ & Band).
exact(band_cache_stable (dec_clock x) pre mid ws item pl bs (proj1 Prefix) PreCache Band Cache).
Qed.
Lemma creation_push_only y rp p input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
transaction_fields_after_record x tx ->readable_launcher bs tx msg fence first (dec_clock x) ->
(forall site,reached frame_iteration (dec_clock x) begin_generic site ->guest_arenas site) ->
launch_handler (dec_clock x) y (fun op h t r=>(parked_edge t rp p /\suspended_loss t p msg /\suspended_writer h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage x t pl bs p) /\((op=240 \/op=245) \/ ((op=241 \/op=242) /\paid_push (opcode_decl op) h t r msg))) ->
launch_handler (dec_clock x) y (fun op h t r=>(parked_edge t rp p /\suspended_loss t p msg /\suspended_writer h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage x t pl bs p) /\(op=240 \/op=245)).
Proof.
intros D start main U P Sys Iter Time Sponge KeyGap Before After Arena Layout Sep Bank Joint Fields Old Arenas
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Facts & Ops) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj (conj Facts _) End))))))))).
destruct Ops as[Yes|(Op & Push)];[exact Yes|exfalso].
destruct Facts as(Edge & _ & _ & _ & Damage).
exact(paid_success_clear input ctxt s0 k sys lower x kb D U P Sys Iter Time Sponge KeyGap Before After
Arena Layout Sep Bank Joint Fields Old _ (w2n b) h t r rp p Site eq_refl Op Path E Arenas Push Edge Damage).
Qed.
End Setup.
End QdrK.

Module QdrL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QPO Qa8P QU5 Qrq QaJo QaJ0 QaBh Qi0 Qdo Qdm QaK QMK QbD Qku.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_post_clear (start s pre t:S) ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:
reserved_full_head start s bs tx msg fence first ->readable_saved bs tx msg fence first s ->
suspended_clear s msg ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
executing_stack_state s ev rec ->upper_switch s pre ev rec ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w t ->
record_words pre t rec ->suspended_clear t msg.
Proof.
intros (((e & top & tail & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain) Read Clear
(ws & item & L & _ & _ & _ & Loc & Prefix & _) ((A & C & _) & _) Up
(((_ & ((Et & Ct & _) & _) & _) & ((_ & Cache) & _) & _ & _ & Hi) & _) Keep
r p (e1 & rec1 & tail1 & (A1 & C1 & Sp) & Edge) Loss.
unfold active_child in Act,A,Et;rewrite A in Act;injection Act as <-.
rewrite C in Cur;injection Cur as <-.
rewrite Et in A1;injection A1 as <-;rewrite Ct in C1;injection C1 as <-.
assert(Cs:current_chain s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(transport_spill_links s t ev rec _ _ Spill (proj1(nested_link_cells _ _ _ _ _ N)))as Trans.
assert(V:spill_chain t ev rec ((ev,rec)::tail)).
{ apply Trans;intros q ([(i & Small & ->)|Above] & _).
- exact(eq_trans(Keep i ltac:(lia))(proj1(proj2 Up) i ltac:(lia))).
- exact(Hi q Above). }
pose proof(chain_determined t ev rec _ V _ Sp)as Same;injection Same as <-.
destruct(Full ev rec tail Cs)as((_ & _ & (_ & Tf & _) & _) & _).
pose proof(proj1 Prefix)as Live.
pose proof Live as(hp & Ptr & _).
refine(suspended_carry s t ev rec tail root stack r p bs pl tx msg fence first hp ws item item Cs N Tf Edge Hi
(Chain ev rec tail Cs) Read Clear Ptr Live Loc _ (proj1(Cache ws item kb Prefix)) Loss).
intros X Away _;exact Away.
Qed.
End QdrL.

Module QdrM.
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

Import Qiq Qb2T Qac1 Qbsd QaQW QBX QbfQ Qapv QaJ0 Qb3j Qah Qdo QaU Qaq QaK QbC QQ Qac QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_refund_clear (start h t y u en mid a last:S) second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p:
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
parked_edge y rp p ->suspended_loss y p msg ->
mapped h ->evaluate(creation_body second,h)=(r,t) ->
((exists v,r=Some(panSem.Return v) /\state_frame y=state_frame t) \/
(exists ex z q,r=Some(Exception(strlit "EvmErr")ex) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some ex /\evaluate(frame_error_call,z)=(None,q) /\state_frame y=state_frame q)) ->
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->creation_outcome u en mid t r ->
state_frame mid=state_frame last ->executing_stack_state a ev rec ->suspended_clear a msg ->
FLOOKUP(globals a)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") ->
local_refund ev rec a last ->False.
Proof.
intros Head Edge Damage M Run End Me Fr Gap Out Exit St Clear World Reject.
assert(Fl:launch_flow r)by(destruct End as[(v & -> & _)|(ex & w & q & -> & _)];[exact I|reflexivity]).
pose proof(creation_refund_exit u en mid t a last ev rec r Me Fr Gap Fl Out Exit Reject)as Back.
assert(W:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals a)(strlit "ws")).
{ rewrite World;exact(run_keeps_key _ _ (proj1 ws_pointer_after_init)(creation_body second,h)
(proj1 M) ltac:(destruct second;reflexivity) _ _ Run). }
enough(R:local_refund ev rec t y /\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals t)(strlit "ws")).
{ destruct(suspended_refund_back start a y ev rec bs pl rows n bo arr tx log buf address msg fence first lo rp p
Head (proj1(proj1 St)) (proj1(proj2(proj1 St))) (refund_join ev rec a t y Back (proj1 R))
(eq_trans(proj2 R)W) Edge Damage)as(E & Bad).
exact(Clear rp p E Bad). }
destruct End as[(v & _ & Fin)|(exn & z & q & _ & Z & Err & Catch & Fin)].
- split;[exact(refund_equal ev rec t y Fin(proj1(proj1 Back)))|now rewrite(f_equal globals Fin:globals y=globals t)].
- pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
destruct(catch_refund start t y z q exn bs pl rows n bo arr tx log buf address msg fence first lo
Mt Z Err Catch Fin Head)as(e & cr & A & C & R).
pose proof(proj1(proj1(proj1 Back)))as(E & Cur & _).
unfold active_child in E,A;rewrite E in A;injection A as <-.
rewrite Cur in C;injection C as <-.
split;[exact R|].
rewrite(f_equal globals Fin:globals y=globals q),<-(f_equal globals Z:globals z=globals t).
assert(Mz:mapped z)by(change(mapped(state_frame z));rewrite Z;exact Mt).
exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_error_call,z)(proj1 Mz) eq_refl _ _ Catch).
Qed.
End QdrM.

Module QdrN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9X QjH QbHx QPO Qjm Qrq QT0 QNd Qas QT Qym QU QaU Qaq QSZ QaE QQ Qa7 Qab QJ Qaa QN QG.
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

Theorem nonce_commit_early input ctxt s0 k d kb ev rec (u t:S) v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_modify_state_commit)u ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped u ->has_word u(strlit "addr")addr ->readable_key bs tx msg fence first u addr ->
Live ev rec (ev+n2w 112)%w u ->
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory u a.
Proof.
intros D start Site Path Order Before After Layout Fr Gap M Arg Key LiveU Run.
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct LiveU as(((_ & Stack & _) & ((Rows & _) & _) & ((Ix & _) & Fields & Links) & _) & _).
pose proof(Rows L Seed)as At.
destruct(row_transfer_tables u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
destruct At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
assert(Range:separated_account_commit_key tx addr \/created_key u bs tx msg fence first addr).
{ destruct Key as[[Low|High]|Own];[left;left;lia|left;now right|now right]. }
destruct(transfer_early_commit u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Range Run)
as(_ & _ & _ & _ & _ & _ & Early).
intros a Low Upper;exact(Early a(conj Low Upper)).
Qed.
Lemma watched_commit_early input ctxt s0 k d kb ev rec (post u after:S) addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped post ->
Live ev rec (ev+n2w 112)%w u ->
watched_commit s bs pl rows n bo arr tx log buf address msg fence first lo post u after ev rec addr ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory after a=memory u a.
Proof.
intros D start Site Path Order Before After Layout Fr Gap Mp Lu (_ & At & A & Key & v & t & Edit & E) q Low Upper.
rewrite(f_equal memory E:memory after=memory t).
exact(nonce_commit_early input ctxt s0 k d kb ev rec u t v addr D Site
(reached_trans _ _ _ _ _ _ Path At) Order Before After Layout Fr Gap (path_mapped _ _ _ _ Mp At)
A Key Lu Edit q Low Upper).
Qed.
End Loss.
End QdrN.

Module QdrO.
Import string.
Import mlstring.
Import lemmas.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QmQ Qbh6 QS1 QPO QbHH QbLR Qa8P QU5 Qa1Y Qrq QaJ0 QaBh Qi0 Qdo QZ Qdm QaK QcW QMK QbD Qku Ql3.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma nonce_post_clear (start s pre u t:S) ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:
reserved_full_head start s bs tx msg fence first ->readable_saved bs tx msg fence first s ->
suspended_clear s msg ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
executing_stack_state s ev rec ->upper_switch s pre ev rec ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w u ->
record_words pre u rec ->executing_stack_state t ev rec ->
(forall q,w2n rec<=w2n q ->memory t q=memory u q) ->
(forall q,88<=w2n q ->w2n q+8<=w2n bs ->memory t q=memory u q) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->suspended_clear t msg.
Proof.
intros FullHead Read Clear Layout ((A & C & _) & _) Up
(((_ & _ & _) & ((_ & Cache) & _) & _ & _ & Hi) & _) Keep ((Et & Ct & _) & _) High Band World Good
r p (e1 & rec1 & tail1 & (A1 & C1 & Sp) & Edge) Loss.
pose proof FullHead as(((e & top & tail & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain).
pose proof Layout as(ws & item & labels & _ & _ & _ & Loc & Prefix & _).
unfold active_child in Act,A,Et;rewrite A in Act;injection Act as <-.
rewrite C in Cur;injection Cur as <-.
rewrite Et in A1;injection A1 as <-;rewrite Ct in C1;injection C1 as <-.
assert(Cs:current_chain s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(transport_spill_links s t ev rec _ _ Spill (proj1(nested_link_cells _ _ _ _ _ N)))as Trans.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(AboveAll:above_active_frame s t ev).
{ intros q I;rewrite High by lia;exact(Hi q I). }
assert(V:spill_chain t ev rec ((ev,rec)::tail)).
{ apply Trans;intros q ([(i & Small & ->)|Above] & _).
- rewrite High by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
exact(eq_trans(Keep i ltac:(lia))(proj1(proj2 Up) i ltac:(lia))).
- exact(AboveAll q Above). }
pose proof(chain_determined t ev rec _ V _ Sp)as Same;injection Same as <-.
destruct(Full ev rec tail Cs)as((_ & _ & (_ & Tf & _) & _) & _).
destruct(launch_damage_needed start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p
World Layout FullHead Read Good Clear Loss)as[Change|[Diff|(_ & No)]].
- refine(band_cache_stable s u t ws item pl bs (proj1 Prefix) (proj1(Cache ws item kb Prefix)) _ Change).
intros q Low Top;apply Band;[|exact Top].
pose proof(proj1 Prefix)as(_ & _ & _ & _ & Floor & _);unfold sourceBase in Floor;lia.
- destruct(saved_position root stack ev rec tail r p N Edge)as(prev & I & _).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Gap0 & Fr0).
exact(older_headers s t ev p prev AboveAll Fr0 Gap0 (Tf p prev I) Diff).
- apply(No r);exists ev,rec,tail;auto.
Qed.
End QdrO.

Module QdrP.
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
Import QbvE QaX2 QaqW Qbso Qcmd Qcbo QawS QaQW QPO Qas QY QU Qaq QQI QaE QQ Qab QJ Qaa QN.
Import Qcmc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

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

Local Abbreviation Watched:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem parked_deploy post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Watched ev rec post ->
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
(exists v,Live ev rec (ev+n2w 112)%w v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\local_refund ev rec v last) \/
watched_deploy_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Old (v & final & At & Key & L & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(gas_cut ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self (fun _ _=>eq_refl) F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(gas_positions post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Rec(conj Fields _))).
assert(Back:local_refund ev rec v final).
{ refine(refund_fields_step ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
exact(refund_join ev rec v final last Back(refund_equal ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(gas_room_positions post v u ev rec Fr Gap High Move)as(Rec & Fields).
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj Rec(conj Fields(conj _ (conj Tail(eq_trans Exit End))))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ exact(creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo v u ev rec Fr Gap
(creation_watch_high s bs pl rows n bo arr tx log buf address msg fence first lo post v ev rec Fr Gap Old L High) Lu Move).
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End QdrP.

Module QdrQ.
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
Import Qiq Qa3e QbvE QcaM Qb2S Qa4B QaX2 Q9X QaKL Qa0N QXh Qb2T QbjY Qac1 QaUE QaTT QbjZ Q1M QdrL QdrM Qbj0 Qbh6 QaWL QaQW QS1 QdrN QdrO QBX QPO QaqE QaDW Qbce Qa11 QVJ QcaZ Qa8P Qjm QU5 QbfQ Qapv Qrq QaJo QaJ0 Qas QY QT Qah QU Qnp Qav Qdo QnM Qap QaU QZ Qbf QbL Qaq QaK Qak QaE QauG QbU QOW QaL QQ Qa7 Qab Qai QJ Qac QbE Q1H QMK Qaa QN QG Qad Qae.
Import QbHx Qbsp Qbso Qcmd QdrP.
Import Qcmc.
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

Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).

Definition parked_after_loss:=watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo.

Theorem parked_nonce_required (base y d h t:S) rp p r second input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reserved_full_head start s bs tx msg fence first ->readable_saved bs tx msg fence first s ->suspended_clear s msg ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
separated_head base bs pl rows n bo arr tx log buf address msg fence first lo y ->
parked_edge y rp p ->suspended_loss y p msg ->
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->reached frame_dispatch_call d (creation_body second)h ->
state_frame h=state_frame s ->evaluate(creation_body second,h)=(r,t) ->
((exists v,r=Some(panSem.Return v) /\state_frame y=state_frame t) \/
(exists ex w q,r=Some(Exception(strlit "EvmErr")ex) /\state_frame w=state_frame t /\
FLOOKUP(locals w)(strlit "err")=Some ex /\evaluate(frame_error_call,w)=(None,q) /\state_frame y=state_frame q)) ->
Launch h ->readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->
parked_after_loss h t second r.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Site Frame Via E Run End Good.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Iter Site) Via)as Handler.
intros (pre & u & ls & rt & mid & o & Exec & Eq & Origin & Entry & At & Out & Setup & Body & Flow & Get).
pose proof Setup as(ev & rec & Fr & Gap & Stack & PreStack & Slot & _ & Quiet & _ & (Current & _) & _ & (tail & root & stack & _ & _ & hp & _ & _ & _ & _ & _ & Up & _) & LivePre & Early & Resume & Commit & _).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & (Key & pm & Ptr & MsgAt) & Read & Post & Tail & Exit).
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ pose proof(readable_same bs tx msg fence first h s (eq_sym E) Good)as Initial.
destruct(proj1 Initial ev (proj1(proj1 Stack)))as(pm0 & addr0 & P0 & A0 & K0 & _).
destruct Current as(pm1 & addr1 & P1 & _ & A1 & B1 & _).
unfold gas_cell in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
rewrite(f_equal memory E:memory h=memory s)in P1,A1.
rewrite <-(f_equal memory Eq:memory pre=memory(set_locals ls(dec_clock u)))in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
rewrite P0 in P1;injection P1 as <-.
rewrite A0 in A1;injection A1 as <-.
rewrite B1 in MsgAt;now injection MsgAt as <-. }
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
pose proof(post_getter_room s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as Slots.
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L & Record & Fields & Zero & Preserve & Transfer).
assert(AllSlots:forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->
gas_cell (set_var(strlit "sender")val(set_locals(locals x)z)) ev i=gas_cell pre ev i).
{ intros i [old|[logslot|roomslot]];[apply Fields;tauto|apply Fields;tauto|apply Slots;assumption]. }
assert(Rpre:forall i,i<=96 ->gas_cell (set_var(strlit "sender")val(set_locals(locals x)z)) rec i=gas_cell pre rec i).
{ intros i I;apply Record;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre (fun i I=>Fields i (or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
pose proof(creation_post_watch s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read Quiet)as WatchPost.
split;[exact WatchPost|].
assert(NoRefund:forall a,Live ev rec (ev+n2w 112)%w a ->record_words pre a rec ->
local_refund ev rec a last ->False).
{ intros a La Ra Reject.
refine(creation_refund_clear base h t y u _ mid a last second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p
Head Edge Damage Mh Run End Me Fr Gap Out Exit (proj1(proj2(proj1(proj1 La))))
(creation_post_clear start s pre a ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Full Saved Clean Layout Stack Up La Ra)
_ Reject).
destruct Layout as(ws & item & labels & _ & _ & _ & _ & Prefix & _).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Name & _).
pose proof La as((_ & ((_ & Cache) & _) & _) & _).
pose proof(proj1(Cache ws item kb Prefix))as(_ & _ & _ & _ & _ & NameA & _).
now rewrite(f_equal globals E:globals h=globals s),NameA,Name. }
destruct(insufficient_refund _ _ ev rec o Mp Fr Gap St Flow Tail)as[Reject|Warm].
{ exfalso;exact(NoRefund _ L Rpre Reject). }
assert(Cap:gas_cell x ev 216=panSem.Word(n2w 0)).
{ refine(creation_sender_zero _ _ _ (proj1 Me) _ _ Caller).
- unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals (set_locals ls(dec_clock u)));exact Act.
- unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals (set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj (conj L(conj Record(conj Go(conj Warm(conj AllSlots(eq_trans Zero Cap)))))) _).
destruct(contract_allocation h u x z second ls rt val Mh Origin Entry Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(heap_fold prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj (Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals Frame:globals d=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(reserve_address h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first
Mh ScratchH Origin Cut Exec Hp (Room Bound) Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(creation_key_ready h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak
Mh ScratchH Origin Cut Exec Hp (Room Bound) Fr Floor Link Handle)as(Allocated & Safe).
refine(conj Allocated(conj (Transfer ca Safe) _)).
pose proof(reach_alive s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Handler (reached_trans _ _ _ _ _ _ At Post)) U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow
(reach_warm s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack
Before After LocalKey (Transfer ca Safe) L Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Warm))as Alive.
split;[exact Alive|].
destruct(parked_deploy s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Before After Flow WatchPost Alive)as[(v & Lv & Rec & Handles & Reject)|Done].
2:{ enough(ExitCase:exists hit,watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo
(set_var(strlit "sender")val(set_locals(locals x)z)) last ev rec ca o hit).
{ destruct ExitCase as([] & Case);[|exact Case].
destruct Case as(q & after & stop & who & Edit & Lq & RecQ & _ & _ & _ & StA & Hi & _ & _ & _ & _ & Next & RunA & Last).
pose proof(watched_commit_early s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k d kb ev rec _ q after who D (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Iter Site))
(reached_trans _ _ _ _ _ _ Via (reached_trans _ _ _ _ _ _ At Post)) Order Before After Layout Fr Gap Mp Lq Edit)as Band.
assert(World:FLOOKUP(globals after)(strlit "ws")=FLOOKUP(globals h)(strlit "ws")).
{ exact(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) (creation_body second) h _ after
(proj1 Mh) ltac:(destruct second;reflexivity) (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Post Next)))). }
assert(OldQ:record_words pre q rec).
{ intros i I;refine(eq_trans _ (Rpre i I));apply RecQ;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
pose proof(nonce_post_clear start s pre q after ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb
Full Saved Clean Layout Stack Up Lq OldQ StA Hi Band (eq_trans World
(f_equal (fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s))) Packet)as SafeA.
pose proof(collision_refund after stop ev rec o (path_mapped _ _ _ _ Mp Next) Fr Gap StA Flow RunA)as Refund.
exfalso;exact(creation_refund_clear base h t y u _ mid after last second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p
Head Edge Damage Mh Run End Me Fr Gap Out Exit StA SafeA World
(refund_join ev rec after stop last Refund (refund_equal ev rec stop last Last (proj1(proj1 Refund))))). }
refine(reach_watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o
D Sys (reached_trans _ _ _ _ _ _ Iter Site)
(reached_trans _ _ _ _ _ _ Via (reached_trans _ _ _ _ _ _ At Post))
U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(watched_nonce s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Gap Before After Flow _).
refine(watched_collision s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Handler (reached_trans _ _ _ _ _ _ At Post)) U P Time Floor Before After
Layout Mp Fr Gap Stack Align _).
exact(watched_checks s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Handler (reached_trans _ _ _ _ _ _ At Post)) U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow Done). }
exfalso;refine(NoRefund v Lv _ Reject).
intros i I;refine(eq_trans _ (Rpre i I));apply Rec;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem parked_nonce_only (base y origin:S) rp p input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reserved_full_head start s bs tx msg fence first ->readable_saved bs tx msg fence first s ->suspended_clear s msg ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
separated_head base bs pl rows n bo arr tx log buf address msg fence first lo y ->
parked_edge y rp p ->suspended_loss y p msg ->
Launch s ->
launch_handler (s) y (fun op h t r=>(parked_edge t rp p /\suspended_loss t p msg /\suspended_writer h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage origin t pl bs p) /\((op=240 /\readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t false r) \/
(op=245 /\readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t true r))) ->
launch_handler (s) y (fun op h t r=>(parked_edge t rp p /\suspended_loss t p msg /\suspended_writer h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage origin t pl bs p) /\((op=240 /\parked_after_loss h t false r) \/
(op=245 /\parked_after_loss h t true r))).
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Old
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Facts & Ops) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj (conj Facts _) End))))))))).
pose proof(readable_same bs tx msg fence first s h E Old)as Good.
destruct Ops as[(Op & Sender)|(Op & Sender)];rewrite Op in Path,Run.
- left;split;[exact Op|].
exact(parked_nonce_required base y _ h t rp p r false input ctxt s0 k sys lower kb D Sys Iter U P Time Floor Order Before After
Layout Full Saved Clean Packet Head Edge Damage Site eq_refl Path E Run End Good Sender).
- right;split;[exact Op|].
exact(parked_nonce_required base y _ h t rp p r true input ctxt s0 k sys lower kb D Sys Iter U P Time Floor Order Before After
Layout Full Saved Clean Packet Head Edge Damage Site eq_refl Path E Run End Good Sender).
Qed.
End Loss.
End QdrQ.

Module QcU5.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QmQ Qa14 Qbh6 QS1 QbHH QbLR Qa8P QY Qa1Y Qrq QaJ0 Qi0 Qdo Qdm QaK QcW QMK QbD Qku Ql3.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_parked_clear (start s t:S) ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:
reserved_full_head start s bs tx msg fence first ->readable_saved bs tx msg fence first s ->
suspended_clear s msg ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
executing_stack_state s ev rec ->

executing_stack_state t ev rec ->
(forall i,i<64 ->(rec+n2w i)%w<>(rec+n2w 32)%w ->gas_cell t rec i=gas_cell s rec i) ->above_active_frame s t ev ->
packet_layout_step s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->suspended_clear t msg.
Proof.
intros FullHead Read Clear Layout ((A & C & _) & _)
((Et & Ct & _) & _) Keep AboveAll Step World Good
r p (e1 & rec1 & tail1 & (A1 & C1 & Sp) & Edge) Loss.
pose proof FullHead as(((e & top & tail & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain).
pose proof Layout as(ws & item & labels & _ & _ & Placed & Loc & Prefix & Sep & Rows).
unfold active_child in Act,A,Et;rewrite A in Act;injection Act as <-.
rewrite C in Cur;injection Cur as <-.
rewrite Et in A1;injection A1 as <-;rewrite Ct in C1;injection C1 as <-.
assert(Cs:current_chain s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(transport_spill_links s t ev rec _ _ Spill (proj1(nested_link_cells _ _ _ _ _ N)))as Trans.
assert(V:spill_chain t ev rec ((ev,rec)::tail)).
{ apply Trans;intros q ([(i & Small & ->)|Above] & Away).
- exact(Keep i ltac:(lia) Away).
- exact(AboveAll q Above). }
pose proof(chain_determined t ev rec _ V _ Sp)as Same;injection Same as <-.
destruct(Full ev rec tail Cs)as((_ & _ & (_ & Tf & _) & _) & _).
destruct(launch_damage_needed start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p
World Layout FullHead Read Good Clear Loss)as[Change|[Diff|(_ & No)]].
- destruct(Step ws item labels Placed Sep Rows Prefix)as(_ & End).
exact(band_cache_stable s t t ws item pl bs (proj1 Prefix) (proj1 End) (fun _ _ _=>eq_refl) Change).
- destruct(saved_position root stack ev rec tail r p N Edge)as(prev & I & _).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Gap0 & Fr0).
exact(older_headers s t ev p prev AboveAll Fr0 Gap0 (Tf p prev I) Diff).
- apply(No r);exists ev,rec,tail;auto.
Qed.
End QcU5.

Module QdrR.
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
Import Qac1 QczB Qbsp QcU5 Qbh6 QaWL QS1 Qa8P QbfQ Qapv Qrq QaJo QaJ0 Qas QT Qap QaU Qbf Qc5 Qak QaE QQ Qa7 Qab Qai QJ QaY QMK Qaa QN QG Qaz.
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

Local Abbreviation Lost:=(watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem parked_return_only (y origin:S) rp p input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reserved_full_head start s bs tx msg fence first ->readable_saved bs tx msg fence first s ->suspended_clear s msg ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
launch_handler (s) y (fun op h t r=>(parked_edge t rp p /\suspended_loss t p msg /\suspended_writer h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage origin t pl bs p) /\((op=240 /\Lost h t false r) \/
(op=245 /\Lost h t true r))) ->
launch_handler (s) y (fun op h t r=>(exists v,r=Some(panSem.Return v)) /\(parked_edge t rp p /\suspended_loss t p msg /\suspended_writer h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage origin t pl bs p) /\((op=240 /\Lost h t false r) \/
(op=245 /\Lost h t true r))).
Proof.
intros D start main Sys Iter U P Time Floor Order Before After KeyGap Layout Full Saved Clean Packet
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Facts & Ops) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj (conj _ (conj Facts Ops)) End))))))))).
destruct End as[(v & R & _)|(ex & z & u & Err & _)];[now exists v|].
exfalso.
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Dispatch Path))as Handler.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Handler)as Mh.
destruct Facts as(Edge & Loss & _ & World & _).
assert(Reject:forall second,reached frame_dispatch_call (frame_call_state(before_selection s)pc)(creation_body second)h ->
Lost h t second r ->False).
{ intros second Via L.
destruct(guard_packet input ctxt s0 k sys _ s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Time (N.le_trans _ _ _ Time (reached_return_time _ _ _ _ Dispatch)) Layout eq_refl Mh Floor
Order KeyGap After L (ex_intro _ ex Err))as(ev & rec & Orig & Now & Keep & High & _ & Step).
exact(creation_parked_clear start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb
Full Saved Clean Layout Orig Now (fun i I _=>Keep i ltac:(lia)) High Step
(eq_trans World (f_equal (fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s))) Packet rp p Edge Loss). }
destruct Ops as[(Op & L)|(Op & L)];rewrite Op in Path.
- exact(Reject false Path L).
- exact(Reject true Path L).
Qed.
End Loss.
End QdrR.

Module QdrS.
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
Import Qiq Q0Q Qac1 QbLT QWi Qaz1 Qbsp QaCP Qaz2 QcTA QcTB QbdU Q66 QS1 QaWM Qazl Qarx Qa8P Qjm Qdd QafN Qrq QaJ0 QfL Qas QY QT Qah Qap QcY QaU QZ QbL Qbg QaK Qak QaE QQ Qa7 Qab Qai QJ QaY Qac Qag QMK Qaa QN QG Qaz Qad Qbs Qax.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem parked_success_clear input ctxt s0 k sys d (s h t:S) second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(creation_body second)h ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->mapped h ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(panSem.Return x)) ->
reserved_full_head boot s bs tx msg fence first ->readable_saved bs tx msg fence first s ->
suspended_clear s msg ->log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->suspended_clear t msg.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret Full Read Clear Packet World.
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
assert(Live:frame_link t cr ev rec(n2w 2)m).
{ assert(Q:forall i,i<64 ->i<>32 ->gas_cell t cr i=gas_cell entry cr i).
{ intros i Small Diff;unfold gas_cell;rewrite Memory;apply Watch.
split;[left;exists i;auto|].
intro Bad;apply(f_equal (@w2n 64))in Bad;rewrite !frame_slot_offset in Bad by(pose proof(w2n_lt child);lia);lia. }
pose proof(Q 0 ltac:(lia) ltac:(lia))as Base;unfold gas_cell in Base;rewrite !(proj1 WORD_ADD_0)in Base.
unfold frame_link;rewrite Base,!Q by lia;exact Record. }
refine(creation_pushed_clear boot s a z t ev rec child cr m bs pl rows n bo arr tx log buf address msg fence first lo kb
Full Read Clear Layout Orig Saved Above Commit _ _ _ Live LayoutZ _ World Packet).
- intros q I;rewrite AboveChild by lia;apply High;lia.
- unfold active_child;rewrite(f_equal snd Exit:globals t=globals final);exact Active.
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- intros ws item Cache Work PL Top.
destruct Cache as(hp0 & _ & _ & _ & Low & Name & _).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(EntryName:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) frame_dispatch_call d _ _
(proj1(path_mapped _ _ _ _ M0 Site)) eq_refl At)).
rewrite(f_equal globals Eq:globals d=globals s);exact Name. }
assert(Initial:setter_band z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1 & old & fresh & warm & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n hp1<=scratchStart)in Lim;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) ltac:(unfold sourceBase in Low;lia) Top Work (proj1 Work) EntryName Initial Call TimeE
(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor)
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke)as(_ & Band).
intros q I H;rewrite Memory;exact(Band q I H).
Qed.
End QdrS.

Module QdrT.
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
Import Qac1 QdrS Qbsp QcU5 Qbh6 QaWL QS1 Qa8P QbfQ Qapv Qrq QaJo QaJ0 Qas QT Qap QaU Qbf Qc5 Qak QaE QQ Qa7 Qab Qai QJ QaY QMK Qaa QN QG Qaz.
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

Local Abbreviation Lost:=(watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem no_parked_return (y origin:S) rp p input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reserved_full_head start s bs tx msg fence first ->readable_saved bs tx msg fence first s ->suspended_clear s msg ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
launch_handler (s) y (fun op h t r=>(exists v,r=Some(panSem.Return v)) /\(parked_edge t rp p /\suspended_loss t p msg /\suspended_writer h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage origin t pl bs p) /\((op=240 /\Lost h t false r) \/
(op=245 /\Lost h t true r))) ->False.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After KeyGap Layout Full Saved Clean Packet
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Returned & Facts & Ops) & End).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Dispatch Path))as Handler.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Handler)as Mh.
destruct Facts as(Edge & Loss & _ & World & _).
assert(Reject:forall second,reached frame_dispatch_call (frame_call_state(before_selection s)pc)(creation_body second)h ->
Lost h t second r ->False).
{ intros second Via L.
exact(parked_success_clear input ctxt s0 k sys _ s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Time (N.le_trans _ _ _ Time (reached_return_time _ _ _ _ Dispatch)) Layout eq_refl Mh Floor
Order KeyGap After L Returned Full Saved Clean Packet
(eq_trans World (f_equal (fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s))) rp p Edge Loss). }
destruct Ops as[(Op & L)|(Op & L)];rewrite Op in Path.
- exact(Reject false Path L).
- exact(Reject true Path L).
Qed.
End Loss.
End QdrT.

Module QdrU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaKL QXh Qac1 Qbh6 QaWL QaDW Qa11 QVJ Qa8P QbfQ Qapv Qrq QaJo QaJ0 QbRc QS6 Qnp QaU Qbf QbL QaK QQ QbO Qab QJ Qac Qag QMK QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Section Loss.
Context (start s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Hypotheses (Full:reserved_full_head start s bs tx msg fence first)
(Read:readable_saved bs tx msg fence first s)
(Clear:suspended_clear s msg)
(Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma creation_prefix_clear h pre second:
Ready s h pre second ->forall t,state_frame t=state_frame pre ->suspended_clear t msg.
Proof.
intros (ev & rec & _ & _ & St & Stack & _ & _ & Ok & _ & _ & _ &
(tail & root & stack & _ & _ & hp & _ & _ & _ & _ & _ & Up & _) & _) t F.
exact(prefix_parked_clear start s pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb
Full Read Clear Layout St Stack Up Ok (eq_sym(f_equal (@memory_globals _) F)) (f_equal memaddrs F) (f_equal be F)).
Qed.

Lemma parked_sender_at (h t:S) second r rp p:
mapped h ->parked_edge t rp p ->suspended_loss t p msg ->
readable_create_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->
readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros M Edge Bad (pre & u & ls & rt & mid & Exec & _ & Path & Entry & Site & Out & Setup).
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path)as(z & E & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof Setup as(ev & rec & Fr & _ & _ & ((Ev & _ & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail & root & stack & _ & _ & hp & _ & _ & Room & Cap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Good)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame t=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Run].
- exfalso;pose proof(eq_trans Eq(eq_sym(eq_trans (Throw ex Fail)Back)))as F.
pose proof(creation_prefix_clear h pre second Setup)as Clean.
exact(Clean t (eq_sym F) rp p Edge Bad).
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold active_child in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Run). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.

Lemma creation_sender_required d h t second r rp p:
readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
reached frame_dispatch_call d (creation_body second)h ->state_frame h=state_frame s ->
mapped h ->creation_trace h t second r ->parked_edge t rp p ->suspended_loss t p msg ->
readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Setup Site Frame Hit E M [(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Origin & Enter & Root & Outcome)] Edge Loss.
- exfalso;exact(creation_prefix_clear h t second (Setup _ second _ _ _ Site Frame Hit E Early eq_refl) t eq_refl rp p Edge Loss).
- apply(parked_sender_at h t second r rp p M Edge Loss).
exists pre,u,ls,rt,mid.
exact(conj Exec(conj Data(conj Origin(conj Enter(conj Root(conj Outcome
(Setup _ second _ _ _ Site Frame Hit E Exec Logic.I))))))).
Qed.

Lemma creation_sender_only (origin y:S) rp p:
mapped s ->readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
launch_handler (s) y (fun op h t r=>(parked_edge t rp p /\suspended_loss t p msg /\suspended_writer h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage origin t pl bs p) /\(op=240 \/op=245)) ->
launch_handler (s) y (fun op h t r=>(parked_edge t rp p /\suspended_loss t p msg /\suspended_writer h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage origin t pl bs p) /\((op=240 /\readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t false r) \/
(op=245 /\readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t true r))).
Proof.
intros M Setup (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Facts & Ops) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj (conj Facts _) End))))))))).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite E;exact M).
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v & Eq & _)|(ex & z & q & Eq & _)];[left;now exists v|right;now exists ex]. }
destruct Facts as(Edge & Loss & _).
destruct Ops as[Op|Op];rewrite Op in Path,Run.
- left;split;[exact Op|].
exact(creation_sender_required _ h t false r rp p Setup Site eq_refl Path E Mh (creation_run h t false r Mh Flow Run) Edge Loss).
- right;split;[exact Op|].
exact(creation_sender_required _ h t true r rp p Setup Site eq_refl Path E Mh (creation_run h t true r Mh Flow Run) Edge Loss).
Qed.
End Loss.
End QdrU.

Module QcU6.
Import QjM.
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
Import QaCR QbWY Q5U QFT QaP1 Q44 QcBB Qb2s QS1 QpX Qdd QmN Qrq QY Qc2 QcY Qbf QbM Qdm QaE Qb4 QbB QQ QJ QN.
Import QcUY QcA QbS Qdrq QU QIf Qac QaBe QcBC QlY QEv QqX.
Import QVJ Qa8P QNy Qapv.
Import Qcbs QaQV QFm QaP.
Import Qcb6 Qafi Qnz QsD.
Import Qb3h QbjO QamV Qaw Qas.
Import QbWg.
Import QbdQ Qdrr.
Import QaWT QcmH Qcn QaK.
Import Qdrs QbfQ.
Import QaJ0 Qv4.
Import QaJo.
Import Qdrt Qajj Qab QaS Qaa QG Qbpi QdL QeE QaO QaF.
Import Qcmg Qdru QbCT Qkd Qax QL1.
Import Qdrv QbaE Qap QrB.
Import QT Qbch QbfO Qai Qaz.
Import Qdrw Qdrx QbfP.
Import Qdry QbQI QdJ Qav.
Import Qdrz QbQJ.
Import QdrA QbdX.
Import Qatj QBX Q0E Qca8 QdrB Qbj8 Qfs Qa0M.
Import Qb3j Qa3a QaWL Qbh6.
Import Qcbt QaCS QcUZ QdrD.
Import QdrF Qa7.
Import QdrI Qjm.
Import QccB Qcnh.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qjp Qlm QcU1 QdrJ QcU3 QcU4 QdrK QMK Qbch QdrQ QdrR QdrT QdrU Qa11 QaDW QaxX QfE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qc2.finish_body).

Local Abbreviation Valid:=(fun x:S=>Layout x /\G x /\Good x /\Boundary x /\
readable_launcher bs tx msg fence first x /\guest_arenas x /\metered_head x /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb)).

Lemma suspended_before_finish traceCut input ctxt s0 k sys lower:
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n(block_key_address bs)+64<=w2n log ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start driver head ->mapped head ->mapped start ->digit_workspace_before start pl ->w2n pl+64<=w2n bs ->w2n sponge_frontier<=w2n pl ->w2n kb+128<=w2n pl ->
input_nibble_order start pl ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
storage_key_order bs tx ->lo<=w2n stop ->0<traceCut ->(exists depth,reflected_potential 1 head=Some depth) ->
(forall x,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->traceCut<clock x ->Valid x) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
forall x,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
traceCut<clock x ->suspended_clear x msg.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive (depth & Meter) Prior Pl Bo Fit Before After Low Addr x Trace On Strict.
apply NNPP;intro Fail.
destruct(suspended_history head msg traceCut Valid depth Meter Prior x Trace On ltac:(lia) Fail)
as(a & b & r & p0 & P & O & I & N & Lt & Rest).
destruct Rest as(Va & Vb & Clear & Edge & Loss).
pose proof Va as(La & Ga & GoodA & (Sep & Bank & Joint) & Ready & Arena & Fuel & Key).
pose proof(proj1(proj2(proj2 Ready)))as Read.
pose proof(proj2(proj1(proj2 Ga)))as Fields.
pose proof(proj1 Sep)as ReservedHead.
pose proof(first_suspended_writer start a b r p0 bs pl tx msg fence first ReservedHead Read Clear Loss)as Writer.
destruct(source_work_total statement_steps frame_iteration(dec_clock a))as(j & W).
destruct(frame_loop_enter a O)as(w & Enter & Pos & Cl).
pose proof(reached_trans _ _ _ _ _ _ Seen(buffer_prefix_reached head a P))as Loop.
assert(AtA:reached QG.entry_call start frame_iteration(dec_clock a))
by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl)).
pose proof(path_mapped _ _ _ _ Mh (buffer_prefix_reached head a P))as Ma.
rewrite Start in AtA,ReservedHead,La,Sep,Bank,Mstart,Digits,Sys,Unpaired,Pairs,Nib.
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head a P))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
enough(Pending:saved_pending(dec_clock a)b j saved_destruct_left).
{ destruct(saved_boundary _ _ _ Pending)as[Finish|Launch].
- exfalso;pose proof(Qa3a.continuing_cleanup (dec_clock a) b j Ma I N Finish)as Clean.
assert(NoCache:~cache_step a b pl bs msg).
{ intro Keep.
pose proof(proj1(proj2(proj2(proj2 Vb))))as PostB.
unfold Boundary in PostB;rewrite Start in PostB.
exact(suspended_pop_cache input ctxt s0 k lower sys head a b
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb
D Mstart (declaration_base guestAst _ s0 D) Sys MainIter Unpaired Pairs TimeSys
PL Before After OutOrder BA Limit SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path) OrderK Fit Low Addr Pl Bo Ga La
(conj Sep(conj Bank Joint)) PostB Ready Clear Clean Keep r p0 Edge Loss). }
apply(no_successful_pop_loss input ctxt s0 k lower sys head a b
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb
D Mstart (declaration_base guestAst _ s0 D) Sys MainIter Unpaired Pairs TimeSys
PL Before After OutOrder BA Limit SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path) OrderK Fit Low Addr Pl Bo Ga La
(conj Sep(conj Bank Joint)) Ready GoodA r p0).
refine(suspended_success_only start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
a b r p0 Ma Ga (proj1 Va) (proj1 Vb) GoodA (proj1(proj2(proj2(proj2 Va)))) Ready
Fit Before After Low Addr ltac:(lia) Pl Bo I NoCache _).
exact(suspended_cleanup start (dec_clock a) b bs pl rows n bo arr tx log buf address msg fence first lo r p0
Ma Clean (proj1(proj1(proj2(proj2(proj2 Vb))))) Edge Loss).
- pose proof(classified_launch start a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0
Ma Launch (proj1(proj1(proj2(proj2(proj2 Vb))))) (proj1(proj1(proj1(proj2(proj2(proj2 Va)))))) Read (proj1 Va) GoodA Clear Edge Loss)as Class.
pose proof(reached_quiet_parked_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia) KeyGap Before After
Arena La Sep Bank Joint Fields (readable_same bs tx msg fence first a (dec_clock a) eq_refl Ready)
(proj1(proj1 GoodA)) Clear)as Setup.
pose proof(reached_paid_parked_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia) KeyGap Before After
Arena La Sep Bank Joint Fields (readable_same bs tx msg fence first a (dec_clock a) eq_refl Ready) Clear)as Paid.
assert(ArenasAt:forall site,reached frame_iteration (dec_clock a) begin_generic site ->guest_arenas site).
{ intros site SiteR.
pose proof(reached_trans _ _ _ _ _ _ MainIter SiteR)as AtSite.
refine(generic_arenas input ctxt s0 k lower site D Unpaired Pairs (reached_trans _ _ _ _ _ _ Sys AtSite) _).
exact(N.le_trans _ _ _ TimeSys (reached_exit_clock _ _ _ _ AtSite)). }
pose proof(reached_readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia) KeyGap Before After
Arena La Sep Bank Joint Fields (readable_same bs tx msg fence first a (dec_clock a) eq_refl Ready)
(proj1(proj1 GoodA)))as Creation.
pose proof(readable_same bs tx msg fence first a (dec_clock a) eq_refl Ready)as TickReady.
pose proof(reserved_tick (set_clock k s0) a _ _ _ _ _ (proj1 Sep))as TickHead.
pose proof(storage_layout_frame _ a (dec_clock a) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl La)as TickLayout.
assert(TickClear:suspended_clear (dec_clock a) msg).
{ intros rp par E0 BadEdge;exact(Clear rp par (move_edge (dec_clock a) a rp par eq_refl E0) BadEdge). }
refine(no_parked_return (dec_clock a) bs pl rows n bo arr tx log buf address msg fence first lo b a r p0
input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia) OrderK Before After KeyGap
TickLayout TickHead (proj1(proj2(proj2 TickReady))) TickClear
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo a (dec_clock a) eq_refl GoodA) _).
refine(parked_return_only (dec_clock a) bs pl rows n bo arr tx log buf address msg fence first lo b a r p0
input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia) OrderK Before After KeyGap
TickLayout TickHead (proj1(proj2(proj2 TickReady))) TickClear
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo a (dec_clock a) eq_refl GoodA) _).
refine(parked_nonce_only (dec_clock a) bs pl rows n bo arr tx log buf address msg fence first lo start b a r p0
input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia) OrderK Before After
TickLayout TickHead (proj1(proj2(proj2 TickReady))) TickClear
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo a (dec_clock a) eq_refl GoodA)
(proj1(proj1(proj2(proj2(proj2 Vb))))) Edge Loss TickReady _).
refine(creation_sender_only (set_clock k s0) (dec_clock a) bs pl rows n bo arr tx log buf address msg fence first lo kb
TickHead (proj1(proj2(proj2 TickReady))) TickClear TickLayout a b r p0 Ma Creation _).
refine(creation_push_only bs pl rows n bo arr tx log buf address msg fence first lo b r p0
input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia) KeyGap Before After
Arena La Sep Bank Joint Fields (readable_same bs tx msg fence first a (dec_clock a) eq_refl Ready) ArenasAt _).
refine(paid_push_damage start a b bs pl rows n bo arr tx log buf address msg fence first lo r p0
Ma (proj1(proj1(proj2(proj2(proj2 Vb))))) ArenasAt Paid (conj Edge Loss) _).
exact(quiet_push_damage start a b bs pl rows n bo arr tx log buf address msg fence first lo r p0
Ma (proj1(proj1(proj2(proj2(proj2 Vb))))) ArenasAt Setup (conj Edge Loss) Class). }
refine(suspended_after_destruct input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)
(readable_same bs tx msg fence first a (dec_clock a) eq_refl Ready)
(proj1(proj2 Ga))
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo a (dec_clock a) eq_refl GoodA)
Before After (storage_layout_frame _ a (dec_clock a) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl La)
(proj2(proj2(proj1(proj2(proj2(proj2 Vb))))))
(separated_tick (set_clock k s0) bs pl rows n bo arr tx log buf address msg fence first lo a Sep)
(selected_buffer _ a (dec_clock a) eq_refl ltac:(change(clock a-1<=clock a);lia) Bank) Joint Edge Writer _).
refine(suspended_after_log (set_clock k s0) a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
Mstart AtA Arena GoodA La Before After Sep Bank Fuel Edge Writer _).
refine(suspended_after_sstore input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p0 j
D Mstart (declaration_base guestAst _ s0 D) Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path) (ex_intro _ driver Path) PL Before After
OutOrder BA Limit KeyGap Kpl Ga Key Addr ltac:(lia) Len GoodA Ready La Edge Writer _).
refine(suspended_after_sload input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p0 j
D Mstart (declaration_base guestAst _ s0 D) Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib PL Before After
ltac:(lia) BA ltac:(lia) KeyGap Kpl Ga Key Ready La Edge Writer _).
refine(suspended_after_self input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
D Sys MainIter Unpaired Pairs TimeSys ltac:(lia) Fields Before After La Sep Bank Joint Ready Edge Writer _).
refine(suspended_after_tstore input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
D Sys MainIter Unpaired Pairs TimeSys Before After Fields Key Kpl PL La Sep Bank Joint Fuel Edge Writer _).
refine(suspended_after_accounts input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
D Sys (reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))
Unpaired Pairs TimeSys ltac:(lia) Before After KeyGap Sep Bank Joint La Fuel Edge Writer _).
refine(suspended_after_range input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
D Mstart Ma AtA Arena Fuel SP PL Sep Bank La Edge Writer _).
refine(suspended_after_memory input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
D Ma AtA Key Arena Before After PL Sep Bank La Edge Writer _).
refine(suspended_after_arith input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
D Mstart Ma AtA Digits PL ReservedHead La Edge Writer _).
exact(suspended_after_load input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D AtA
(path_mapped _ _ _ _ Mh (buffer_prefix_reached head a P)) ReservedHead La I W Edge Writer).
Qed.

Lemma route_finish_loss cut traceCut input ctxt s0 k sys lower:
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n(block_key_address bs)+64<=w2n log ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start driver head ->mapped head ->mapped start ->digit_workspace_before start pl ->w2n pl+64<=w2n bs ->w2n sponge_frontier<=w2n pl ->w2n kb+128<=w2n pl ->
input_nibble_order start pl ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
storage_key_order bs tx ->lo<=w2n stop ->0<traceCut ->cut<=traceCut ->(exists depth,reflected_potential 1 head=Some depth) ->
(forall x,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->traceCut<clock x ->Valid x) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
finish_packet_loss start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb traceCut ->
False.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive BoundCut (depth & Meter) Prior Pl Bo Fit Before After Low Addr (x & y & en & z & result & Trace & On & Iter & Next & Bound &
Cy & Gy & By & Bad & Cx & Gx & Old & Bx & At & M & Ge & Ce & H & R & Run & Time & Lost & Flow & ReturnFrame & View & Cache &
child & rec & parent & prev & kind & message & rest & Chain & Link & Nk & Ahead & Cur & Tag & Parked & Calls & Target & ParentLive & Entry & ParentReady & Rows).
assert(ArmLoss:(forall u last,reached body en finish_dispatch u ->has_word u(strlit "child")child ->
has_word u(strlit "kind")(n2w 2) ->evaluate(finish_dispatch,u)=(Some result,last) ->
state_frame last=state_frame z ->saved_exit en u parent prev bs tx msg fence first ->
creation_arm_loss bs pl rows n bo arr tx log buf msg fence first packet address en u child parent prev)).
{ intros u last Visit Ch Kind Dispatch End (Ev & Rc & _).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
assert(NotGood:~Good last).
{ intro Ok;apply Lost;exact(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo last z (eq_sym End) Ok). }
destruct(frame_loop_enter x On)as(w & Enter & Pos & Cl).
pose proof(reached_trans _ _ _ _ _ _ Seen(buffer_prefix_reached head x Trace))as Loop.
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as BodyAt.
pose proof(reached_trans _ _ _ _ _ _ BodyAt(reached_trans _ _ _ _ _ _ At Visit))as Site.
rewrite Start in Site.
destruct(installed_frame_words input ctxt s0 k _ _ u(strlit "evm_empty") D Site (or_introl eq_refl))as(empty & Empty).
refine(creation_arm_loss_at start bs pl rows n bo arr tx log buf msg fence first packet address
en u last result parent prev child empty Mu Ev Rc Kind Ch Empty Visit Before After Flow Dispatch NotGood _ _).
- intros rv E;exists y;exact(conj By(eq_trans(ReturnFrame rv E)(eq_sym End))).
- destruct(finish_dispatch_globals u last _ (proj1 Mu) Dispatch)as(Evr & Cvr).
refine(view_back last z parent prev _ (View parent prev _ _)).
+ intros;rewrite(f_equal memory End:memory last=memory z);reflexivity.
+ unfold active_child;rewrite <-(f_equal globals End:globals last=globals z),Evr;exact Ev.
+ rewrite <-(f_equal globals End:globals last=globals z),Cvr;exact Rc. }
assert(Safe:suspended_clear x msg).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
exact(suspended_before_finish traceCut input ctxt s0 k sys lower Sys Path Unpaired Pairs TimeSys KeyGap
D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive (ex_intro _ depth Meter)
Prior Pl Bo Fit Before After Low Addr x Trace On ltac:(lia)). }
destruct(classic(kind=n2w 2))as[->|Other].
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
destruct(Prior x Trace On ltac:(lia))as(_ & _ & _ & _ & Ready & _).
assert(Matched:gas_cell x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(creation_matches x (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws & item & L & _ & _ & _ & _ & _ & _ & prior & (rn & Data) & Base).
exists prior;split;[now exists rn,L|exact Base]. }
destruct(frame_loop_enter x On)as(w & Enter & Pos & Cl).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Trace))as Loop.
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as BodyAt.
pose proof Bx as OldBoundary.
rewrite Start in Sys,Mstart,Unpaired,Pairs,Nib,Bx.
refine(select_creation_loss start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result Pl Bo OldBoundary H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M ArmLoss _ _).
{ intros sn mid Frame Pre Ret.
destruct(deposit_head x en (set_clock k s0) bs tx msg fence first child rec parent prev message rest
(proj1(proj2 Bx)) H Calls R (proj1 Ready child (proj1 Chain)) Matched Target)as(LocS & MatchS & ExS).
rewrite Start in Ce.
exact(returned_cache kb input ctxt s0 k lower sys head x en sn mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
D Mstart (declaration_base guestAst _ s0 D) Sys (reached_trans _ _ _ _ _ _ BodyAt At)
Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path) OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(creation_handoff input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Mstart (declaration_base guestAst _ s0 D) Sys (reached_trans _ _ _ _ _ _ BodyAt At)
Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path) OrderK
(proj1(proj2 Bx)) H Calls R (proj1 Ready child (proj1 Chain)) Matched Parked Target M Ge Live Fit Low Addr Flow Run).
- exfalso.
destruct(protected_continuation start bs pl rows n bo arr tx log buf msg fence first packet address
x en child rec _ parent prev kind message Bx H Chain Link)as(Act & LinkEn).
assert(Ok:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)
as(u & last & Site & Ev & Rc & Ch & K & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(BadLast:~Good last)by(intro Yes;apply Lost;exact(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo last z (eq_sym End) Yes)).
pose proof(switch_packet_live en u parent prev bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo
Frame Before After ParentLive)as LiveU.
pose proof(resume_log_packet en u child rec parent prev kind message bs pl rows n bo arr tx log buf address msg fence first lo
(Entry Other) Cur LinkEn Act Ev Frame LiveU)as Active.
assert(Vlast:return_view last parent prev).
{ destruct(finish_dispatch_globals u last _ (proj1 Mu) Dispatch)as(Evr & Cvr).
refine(view_back last z parent prev _ (View parent prev _ _)).
- intros;rewrite(f_equal memory End:memory last=memory z);reflexivity.
- unfold active_child;rewrite <-(f_equal globals End:globals last=globals z),Evr;exact Ev.
- rewrite <-(f_equal globals End:globals last=globals z),Cvr;exact Rc. }
destruct(message_arm_loss_at start bs pl rows n bo arr tx log buf msg fence first packet address
en u last result parent prev kind Mu Ev Rc K Other Site Before After Flow Dispatch BadLast
(fun rv E=>ex_intro _ y(conj By(eq_trans(ReturnFrame rv E)(eq_sym End)))) Vlast)
as(p & v & o & Which & ArmSite & Arm & OkArm & Fail).
destruct Fail as[(BadArm & ViewArm)|(-> & Range)].
{
destruct(accounting_loss_at bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop kb
Bx Chain H Before After M Ge (Entry Other) Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm ViewArm Ce Active BadArm Cache)as(Damage & _).
refine(Safe rec parent _ Damage).
exists child,rec,((parent,prev)::rest);split;[exact Chain|now left]. }
apply Range.
exact(finish_output_window head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge (Entry Other) Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
Qed.
End Cleanup.
End QcU6.

Module QcU7.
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
Import QcBA QaBe Qapu QS1 Q0E QbM Qb4 QbB QdL Qac QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma dispatch_history head a b (C G:state 64 F->Prop):
(forall x y,state_frame y=state_frame x ->C x ->G x ->C y /\G y) ->C a ->G a ->Good head ->layout_past head (fun x=>C x /\G x) a b ->
(exists pre,Qb4.driver_prefix head pre /\enters_loop frame_guard pre=true /\
state_frame a=state_frame(dec_clock pre) /\clock b<clock pre /\
forall x,Qb4.driver_prefix head x ->clock pre<=clock x ->(C x /\G x) /\Good x) \/
exists cut,clock b<cut /\
(forall x,Qb4.driver_prefix head x ->cut<=clock x ->C x /\G x) /\
(forall x,Qb4.driver_prefix head x ->cut<clock x ->Good x) /\
log_packet_loss bs pl rows n bo arr tx log buf address msg fence first lo head cut C.
Proof.
intros Move Ca Ga Seed (pre & Prefix & On & Frame & Lt).
pose proof Prefix as Trace.
assert(Path:Qb4.driver_prefix head pre).
{ clear Trace On Frame Lt;induction Prefix as[|x y T IH P Guard Z Run].
- constructor.
- exact(Qb4.prefix_next head x y P Guard Run). }
assert(States:forall x,Qb4.driver_prefix head x ->clock pre<=clock x ->C x /\G x).
{ intros x Visit Earlier;exact(trace_through head _ pre x Prefix Visit (Move a pre (eq_sym Frame) Ca Ga) Earlier). }
pose proof Frame as Entry;pose proof Path as Path0;clear Frame Path Trace.
assert(First:Good pre /\layout_trace head Good pre \/
exists cut,clock pre<=cut /\(forall x,Qb4.driver_prefix head x ->cut<clock x ->Good x) /\
log_packet_loss bs pl rows n bo arr tx log buf address msg fence first lo head cut C).
{ clear States Lt Entry Path0.
induction Prefix as[|x y Trace IH P Guard [Layout State] Run].
- left;split;[exact(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo head (initial_frames head) eq_refl Seed)|constructor].
- destruct(IH Guard)as[(Yes & Earlier)|(cut & Bound & Rest)].
+ pose proof(layout_next head Good x y Earlier P Guard Yes Run)as Through.
destruct(classic(Good y))as[Ok|No];[left;auto|].
right;exists(clock y);split;[lia|split].
* intros z Path Lt;exact(strict_trace_through head Good y z Through Path Lt).
* exists x,y;exact(conj P(conj Guard(conj Run(conj On(conj (N.le_refl _)
(conj Layout(conj (log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl Yes)No))))))).
+ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
right;exists cut;split;[lia|exact Rest]. }
destruct First as[(Yes & Tr)|(cut & Bound & Rest)].
- left;exists pre;refine(conj Path0(conj On(conj Entry(conj Lt _)))).
intros x P Le;exact(conj(States x P Le)(trace_through head Good pre x Tr P Yes Le)).
- right;exists cut;split;[lia|split;[|exact Rest]].
intros z P Earlier;exact(States z P ltac:(lia)).
Qed.
End Head.
End QcU7.

Module QcU8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbCO QaP1 QcaS QcaW QaxX QbHl Qcbr QS1 Qt9 QrB QBX Qb20 QpX QVJ Qapv Qbpc Qrq Q0E QNd QgR Qas QY QT Qav QL1 Qap QbM QaK Qak QeE QaE QpV Qb4 QbB QQ QaS Qa7 QkA QdL QbO Qab Qai Qdy QJ Qaa QN QG Qaz Qgz QdJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Section LogCases.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb (x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma dispatch_readable input ctxt s0 k sys head lower bound cut kb (G:S->Prop) dst:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys driver head ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
reached QG.entry_call start driver head ->lower<=bound ->bound<cut ->past_meter head bound ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall x,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->bound<clock x ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x /\banked_buffer_head start x /\
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)) ->
(forall x,Qb4.driver_prefix head x ->cut<=clock x ->Layout start kb x /\G x) ->
(forall x,Qb4.driver_prefix head x ->cut<=clock x ->Good x) ->
(forall x,G x ->transaction_fields_after_record x tx) ->
(forall v,G v ->message_warm_order v msg) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall v,G v ->exists cell dir floor packet stop,
lo=w2n packet+96 /\w2n msg+176<=w2n packet /\lo<=w2n stop /\
w2n log+journal_bytes<=w2n bo /\w2n bo+88<=w2n arr /\w2n log+journal_bytes<=floor /\
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock v)) ->
(forall v,G v ->record_storage_context (dec_clock v) bs pl rows n bo arr tx log buf address msg fence first) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
(forall p v,reached driver head p v ->FLOOKUP(globals v)evm_key_name=Some(ValWord kb)) ->
gas_cell head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg) ->remaining_links head tx ->
creation_links (dec_clock(initial_frames head)) ->
saved_callers bs tx msg fence first (dec_clock(initial_frames head)) ->
storage_key_order bs tx ->
forall pre,Qb4.driver_prefix head pre ->enters_loop frame_guard pre=true ->cut<=clock pre ->
readable_launcher bs tx msg fence first (dec_clock pre).
Proof.
intros D start U P Sys Path Time Sponge KeyGap At LeBound EarlyClock Credit Before After Past States Earlier Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed Order.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
intros pre TracePre OnPre CutPre;apply NNPP;intro Paid.
destruct(paid_mark_trace bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower bound head kb G dst pre D At Sys Path Time U P Credit LeBound ltac:(lia) Sponge Before KeyGap After ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed TracePre OnPre
(fun z Pz BoundZ=>States z Pz ltac:(lia)) (fun z Pz BoundZ=>Earlier z Pz ltac:(lia)) Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey (path_mapped _ _ _ _ M At)
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia)) Paid Order)as(TraceLoss & Boundary).
refine(paid_launch_between bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb head pre (Layout start kb) G D At Sponge
(fun en PathEn BoundEn=>consumer_arenas start en frame_loop lower M (Qav.declaration_base guestAst _ s0 D) U P eq_refl PathEn ltac:(lia))
(fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia)) TracePre OnPre Paid (path_mapped _ _ _ _ M At) Boundary
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia)) Sys Path U P Time Before After KeyGap Kpl PL StableKey
(fun z Pz BoundZ=>conj (Orders z (proj2(States z Pz ltac:(lia))))
(conj (proj1(proj1(Earlier z Pz ltac:(lia)))) (proj1(States z Pz ltac:(lia))))) SP Nib
(fun z Pz BoundZ=>conj (WarmOrd z (proj2(States z Pz ltac:(lia))))
(Storage z (proj2(States z Pz ltac:(lia))))) _ Order).
apply(launch_loss_at bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower head (clock pre) (Layout start kb) G D U P ltac:(lia) (path_mapped _ _ _ _ M At) At
(fun en PathEn BoundEn=>generic_arenas input ctxt s0 k lower en D U P PathEn ltac:(lia))
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))
(fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia))
(fun z Pz BoundZ=>Earlier z Pz ltac:(lia))).
- intros z Pz GuardZ BoundZ LayoutZ Gz (Separated & Banked & JointZ) OldZ.
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head z Pz))as SL.
destruct(frame_loop_enter z GuardZ)as(wz & EnterZ & PosZ & ClZ).
pose proof(reached_child _ _ _ _ _ _ SL(while_body_run _ _ _ wz EnterZ PosZ ClZ))as SI.
split.
+ exact(reached_launch_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(consumer_arenas start z frame_loop lower M (Qav.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Sys SL) ltac:(lia)) LayoutZ Separated Banked JointZ (Orders z Gz) OldZ
(proj1(proj1(Earlier z Pz ltac:(lia))))).
+ split.
* exact(reached_paid_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(consumer_arenas start z frame_loop lower M (Qav.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Sys SL) ltac:(lia)) LayoutZ Separated Banked JointZ (Orders z Gz) OldZ
(proj1(proj1(Earlier z Pz ltac:(lia)))) (fun h Eq=>proj1(meter_ranges z h (Credit z Pz GuardZ ltac:(lia)) Eq))).
* split.
-- exact(reached_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(consumer_arenas start z frame_loop lower M (Qav.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Sys SL) ltac:(lia)) LayoutZ Separated Banked JointZ (Orders z Gz) OldZ
(proj1(proj1(Earlier z Pz ltac:(lia))))).
-- split.
2:{ intros yy;exact(successful_handler (dec_clock z) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb yy D Sys SI U P Time Sponge
(storage_layout_frame start z (dec_clock z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)
Order Before After). }
exact(getter_bridge_at (dec_clock z) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb D Sys SI U P Time Sponge Order Before After
(storage_layout_frame start z (dec_clock z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)).
- exact TraceLoss.
Qed.
End LogCases.
End QcU8.

Module QbRr.
Import Qcu Qag.
Import Qdm.
Import Qb2p QbjO QamV.
Import QckE QRL.
Import QalS.
Import QaeL.
Import QboV.
Import QMK.
Import Qdd.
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
Import QN QQ QpX Qas QT Qc2 Qlj QeP.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import QaQ QaQV QgR QY QmN QFm QaE QbV2 Qac QJ QUJ QdO QjL Qbf Qg1 Q9l QDI Qah QeI QU QpT Qu4.
Import QbyO Qrq Q0E Qa5U QcyC.
Import QcyF QBX Qatj QFS Qau8 QF6 Qc6 QcY Qr0 QaG QpV.
Import Qaw QbhK.
Import HostMemory.
Import QcaK QVJ Qa8P QaJ0 Qapv QNy QbfQ Qbch.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma suspended_same (s t:S) msg:
state_frame t=state_frame s ->suspended_clear s msg ->suspended_clear t msg.
Proof.
intros Frame Clear r p Edge Bad.
apply(Clear r p(move_edge t s r p(eq_sym Frame)Edge)).
change(suspended_loss(state_frame s)p msg);rewrite <-Frame;exact Bad.
Qed.
Section StorageFinish.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=storage_layout start (F:=HostMemory.HostMemory).
Let Layout := (fun x=>C x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb).
Definition storage_creation_exit (x y:S):Prop:=
forall ep en z result,evaluate(epilogue_call,x)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select x child_arm ep ->
evaluate(child_arm,ep)=(None,y) ->state_frame en=state_frame ep ->reached child_arm ep Qc2.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Qc2.finish_body,en)=(Some result,z) ->
forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->gas_cell en ptr 16=panSem.Word(n2w 2) ->Layout z /\G z.

Lemma storage_saved_parent (x y:S):
readable_launcher bs tx msg fence first x ->suspended_clear x msg ->
storage_creation_exit x y ->
storage_child_exit start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y.
Proof.
intros (_ & _ & Saved & _) Clear Create ep en z result Epi Test At Arm Same Visit Men Ge Ce High Exit Run.
right;split.
- intros child rec parent prev kind message rest Chain Link Kind.
exact(proj1(Saved rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _ ((parent,prev)::rest)
(conj Chain(or_introl eq_refl))))))).
- assert(Flow:(exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)).
{ destruct Exit as[(rv & Eq & _)|(ex & Eq & _)];[left;now exists rv|right;now exists ex]. }
split;[intros ptr Ptr Two;exact(proj1(Create ep en z result Epi Test At Arm Same Visit Flow Run ptr Ptr Two))|].
intros _ (child & rec & parent & prev & rest & Chain & Overlap);exfalso.
apply(Clear rec parent);[exists child,rec,((parent,prev)::rest);exact(conj Chain(or_introl eq_refl))|now left].
Qed.
End StorageFinish.
End QbRr.

Module QcU9.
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
Import Qagp QbHI QbdQ QS1 QbL9 Q1k Q6F Qrq QaXY Q43 Q2B QbWg Qas QY QtP QaW QU Qwf QMv Qnu QamV QZ Qaq QaK Qmd QaE QbC QQ QIf Qcu Qac QN Qw3 Q1d Qacd.
Import QpX Qlj Qby.
Open Scope N_scope.
Local Example tail_registered:forallb(fun k=>call_global_check k(preserves_key k 8)push_address)(builder_index_name true::catalog_opcode_keys)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_result_layout (start s t:S) kb ev rec r bs pl rows n bo arr tx log buf address msg fence first lo (head:S) cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb /\
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow Layout Gs.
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
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal (@globals _ _) End:globals t=globals z),<-G.
refine(full_globals_sound k _ (preserves_key_sound k 8) push_address _ x z _ (proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
split.
2:{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(KeysT:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;rewrite(f_equal (@globals _ _) End:globals t=globals z),<-G;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))tail_registered _ Kk) x z _ (proj1 Mx) Push). }
eapply beacon_heap_transfer;[exact M|exact Dom|exact Be|intros;apply KeysT;now right|apply KeysT;now left| |exact Gs].
intros;rewrite(f_equal (@memory _ _) End:memory t=memory z);apply W;assumption. }
exact(storage_high_frame start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s t
(eq_trans(f_equal (@memaddrs _ _) End)(eq_trans D Dx))
(eq_trans(f_equal (@be _ _) End)(eq_trans B Bx)) K
ltac:(intros;rewrite(f_equal (@memory _ _) End:memory t=memory z);apply W;assumption) Layout).
Qed.

Theorem creation_success_layout (start head u v:S) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:
let builder:=BuilderKeyBuffer buf in
let lo:=w2n packet+96 in
let Good:=fun s:S=>log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
creation_success_ready head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->
evaluate(successful_create_result,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v.
Proof.
intros builder lo Good Before After Mu Fr Low Gap Above Ch Pl Bo
(Gu & Iu & Bank & Cu & Pu & Logs & Fu & ReservedLog & Clear & Capacity) Arm Ok Lu Active.
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold active_child in E,A.
rewrite A in E;injection E as <-;exact Clear. }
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
destruct(success_layout_before_result start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
u c child parent previous Mu Fr Above Ch Iu Cu Pu
Logs Fu Active Lu Succ)
as[Lc|Conflict];[|contradiction].
exact(creation_result_layout start c v kb parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop Before After Mc Fr Low Gap Bc Ic Tail Ok Lc Gc).
Qed.

Lemma creation_success_mid_layout (start head mid u v:S) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:
let lo:=w2n packet+96 in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
state_frame u=state_frame(switch_parent mid parent previous) ->
creation_success_ready head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->
evaluate(successful_create_result,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo ->
storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v.
Proof.
intros lo Before After Mu Fr Low Gap Above Ch Pl Bo Frame Ready Arm Ok Layout Live.
refine(creation_success_layout start head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
Before After Mu Fr Low Gap Above Ch Pl Bo Ready Arm Ok
(storage_switch start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After mid u parent previous Frame Layout) _).
destruct Ready as(_ & Ix & _ & _ & _ & _ & _ & Res & _).
assert(Unique:forall e,active_child u e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as A;unfold active_child in E,A;rewrite A in E;now injection E. }
split;intros ev E;rewrite(Unique ev E);[exact Res|].
exact(switch_packet_live mid u parent previous bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo Frame Before After Live).
Qed.
End QcU9.

Module QcBG.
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
Import QcA QkH QcBE QaCR QbRe QbWY QcU9 QbHI Qacz Qccl QcBF QhR QFm Q5U Q0R QcBD Q44 QNy Q8F Qrq Q0E QaXY QaJ0 Qas QY Qah QjA Qcn Qc2 QqX QpG QamV QaK QaE QbS QEv QQ Qab QJ Qac QaN Qaa QN QG Qcs.
Import Qckx QmN QpX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma select_creation_layout input ctxt s0 k start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:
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
reached QG.entry_call start Qc2.finish_body en ->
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
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb /\beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M D Boot Root Result Cache (sn & mid & u & last & Site & Frame & K & Ch & Ms & Pre &
Gm & Mm & Records & Replay & High & Keys & Choice & At & Child & Kind & Msg &
Shift & Dispatch & End & Mark & Mem & Saved).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root At)as StartU;rewrite Boot in StartU.
destruct(installed_frame_words input ctxt s0 k _ _ u(strlit "evm_empty") D StartU (or_introl eq_refl))as(e0 & Empty0).
pose proof Target as(_ & _ & _ & _ & _ & _ & _ & ParentFrame & _).
assert(Arms:forall t o,evaluate(dispatch_before_release,u)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb /\beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t).
{ intros t o PrefixRun Flow.
destruct(creation_arm_at _ en u t child e0 o At Kind Child Empty0 PrefixRun Flow)
as(p & v & Name & Which & Seen & Run & FrameV).
set(x:=set_var(strlit "empty")(ValWord e0)u)in *.
assert(Eq:state_frame x=state_frame u)by reflexivity.
enough(BothEnd:storage_layout start v bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb /\beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v).
{ exact(conj(storage_layout_frame start v t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After FrameV (proj1 BothEnd))
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v t FrameV (proj2 BothEnd))). }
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
pose proof(rollback_seed start before en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb child rec parent prev message rest
Parked Target sn Before After Layout ParentLive Frame)as Seed.
destruct(deposit_packet head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
start kb en parent en sn mid child message empty (proj1 M) Me
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) en sn Frame Le)
Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre
(storage_layout_frame start en sn bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After Frame Layout) Seed)
as[Returned|(Post & State & Grow)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
destruct(deposit_outcome head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en sn mid child message empty (proj1 M) Me
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) en sn Frame Le)
Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_ & Protect & _)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].

refine(proj1(failed_creation_packet start before en mid x v o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
Bx Prot Safe Caches M Mm Gm Replay (recovery_from_frame en sn mid child Frame Protect) Parked Target High State _
(eq_trans Eq Shift)(saved_exit_frame en u x parent prev bs tx msg fence first Eq Saved) Before After Post _
(path_mapped _ _ _ _ M Seen) Name Run Flow) Pl Bo).
+ intros low Al;apply Grow;rewrite(f_equal globals Frame:globals sn=globals en);exact Al.
+ exact(rollback_packet_exit before en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) child rec parent prev message rest
Parked Target mid High State).
- destruct(Cache sn mid Frame Pre Ret)as(_ & Grow & Reduce & Prefix).
destruct Rest as(Live & Setter & Words).
pose proof Prefix as(ws & item & Old & _ & _ & New).
pose proof(creation_success_parent start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
Bx Prot Safe Caches (ex_intro _ ws(ex_intro _ item(conj Old(proj1 New)))) M Mm Gm Setter Parked Target High Words Grow
(eq_trans Eq Shift)(saved_exit_frame en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_ & _ & _ & _ & Bottom & Room & Ahead & Fr & Gap & _).
subst p.
assert(Both:storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb /\
packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)).
{ apply NNPP;intro Damage;apply Reduce;
exact(deposit_rows_failure start before en mid bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
child rec parent prev message rest Parked Target High Layout ParentLive Prefix Damage). }
refine(creation_success_mid_layout start head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
Before After (path_mapped _ _ _ _ M Seen) Fr ltac:(lia) Gap ltac:(lia) Name Pl Bo (eq_trans Eq Shift) Ready Run Flow (proj1 Both) (proj2 Both)).
} }
enough(BothEnd:storage_layout start last bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb /\beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last).
{ exact(conj(storage_layout_frame start last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (eq_sym End) (proj1 BothEnd))
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last z (eq_sym End) (proj2 BothEnd))). }
change(evaluate(Seq dispatch_before_release cleanup_release,u)=(Some result,last))in Dispatch;
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(dispatch_before_release,u))as[[q|]t]eqn:Body in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Body).
+ exact(Arms last _ Body (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Body Mu)as Mt.
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,u)(proj1 Mu)dispatch_before_release_check None t Body);exact(proj1 Saved). }
destruct(Arms t None Body(or_introl eq_refl))as(Lt & Gt).
split;[|exact(beacon_release head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t last parent _ Mt ParentFrame Ev Dispatch Gt)].
exact(storage_release start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After t last parent _
Mt ParentFrame Ev Dispatch Lt).
Qed.
End QcBG.

Module QcVa.
Import Qcb QcJ.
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
Import QFT QaCR QbQQ Qcnf Qb3i QbWY QaP1 QcBG QccB Qbpl QbRr QFm QaBe QS1 QpX QVJ QmN Qcnh QNy Qrq Q0E QaJ0 QY QT Qav Qap Qbf QaE QQ Qa7 Qab Qai QJ Qac Qaa QN QG QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem finish_creation_storage input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let lo:=w2n packet+96 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys frame_finish_select mid ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
forall y,storage_creation_exit start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb mid y.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr X Cut Gmid L Cmid Bx Rmid Clear Logs
y ep en z result Epi Test ArmPath Arm Same Visit Flow Run ptr Ptr Two.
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
refine(select_creation_layout input ctxt s0 k start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result Pl Bo Bx H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M D eq_refl (reached_trans _ _ _ _ _ _ Sys Here) Flow _ _).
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
End QcVa.

Module QbWZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw QlL Qckr QP9 Qas QY QT QQm QU QDT QnM QpG QZ QaE Qfw QiL QQ QgW Qab Qbd QJ Qac QbK Q1c QbdE QaGm Qhq Qht Qauy QqI QaQ QN Qam Qar QG Qaz QaJ Qad Qd1 Qb0 Qae.
Import Qano QaP0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition protected_regions {F}(s t:state 64 F)bs tx msg fence first:Prop:=
preserves_regions s t bs tx msg fence first /\
forall extra,runtime_tables_owning s bs tx msg fence first extra ->
forall b len x,extra b len ->w2n msg+176<=w2n b ->contained_word b len x ->memory t x=memory s x.

Lemma protected_compose {F}(s u t:state 64 F)bs tx msg fence first:
protected_regions s u bs tx msg fence first ->protected_regions u t bs tx msg fence first ->
protected_regions s t bs tx msg fence first.
Proof.
intros(A & K)(B & L);split;[exact(regions_compose s u t _ _ _ _ _ A B)|].
intros extra Rt b len x O Low Cell;destruct(A extra Rt)as(more & Ru & Inc).
exact(eq_trans (L more Ru b len x (Inc b len O) Low Cell) (K extra Rt b len x O Low Cell)).
Qed.

Lemma protected_frame {F}(s u t:state 64 F)bs tx msg fence first:
state_frame t=state_frame u ->protected_regions s u bs tx msg fence first ->
protected_regions s t bs tx msg fence first.
Proof.
intros E (A & K);split;[exact(regions_frame s u t _ _ _ _ _ E A)|].
intros;rewrite(f_equal (@memory _ _) E:memory t=memory u);eapply K;eassumption.
Qed.

Theorem transient_journal_owned {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->floored_rows s bs pl rows n bo arr tx rowfloor log kbuf address (BuilderKeyBuffer buf) msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 64=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->
((exists value,has_word s(strlit "value")value /\reached QG.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(function_body guestFn_jdel)s /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->protected_regions s t bs tx msg fence first.
Proof.
intros Ms Facts Before After Slot T K Cases;split.
{ exact(transient_journal_regions start s t bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret Ms Facts Before After Slot T K Cases). }
intros extra Rt base len x Item Low Cell.
destruct Facts as(prior & (rn & N & _ & D & _ & R & O & _) & _).
set(owns:=fun b len=>extra b len \/message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len).
assert(Pair:runtime_tables_owning s bs tx msg fence first owns)by exact(combine_runtime_regions s bs tx msg fence first extra _ Rt R).
assert(Old:owns base len)by now left.
assert(Outside:forall hp,heap_ptr_at s hp ->w2n x+8<=w2n hp /\~(w2n log<=w2n x<w2n log+journal_bytes)).
{ intros hp H;destruct Pair as(top & old & fresh & warm & Ptr & _ & _ & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Bounds base len Old);unfold contained_word in Cell;lia. }
assert(Own:owns log journal_bytes)by(right;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame QG.entry_call start s t hp log tab (block_key_address bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
assert(Buf:owns (block_key_address bs) 64)by(right;left;left;unfold withdrawal_block_regions;right;right;right;left;left;left;split;reflexivity).
destruct(undo_tables en fin bs tx msg fence first (Build_record_table 64 52 56 8) tab (block_key_address bs) value rv owns
ltac:(right;left;left;left;auto) ltac:(right;left;right;auto) ltac:(right;right;auto)
(path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10) (transient_undo_key en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)
Se Te Ke Ve Ev)as(_ & Words & _).
rewrite(f_equal (@memory _ _) Ft:memory t=memory fin), (Words base len x Old Cell).
destruct(Outside hp H);apply Jf;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jdel_writer_frame QG.entry_call start s t hp log tab (block_key_address bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ injection Same as Mem Glob.
now rewrite Mem.
+ destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
rewrite(f_equal (@memory _ _) Ft:memory t=memory fin).
refine(eq_trans _ (Jf x (or_introl(proj1(Outside hp H))) (proj2(Outside hp H)))).
refine(proj1(proj2(reserved_linked_delete en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields
(Build_record_table 64 52 56 8) tab rv owns ltac:(intros;now right) Pen ltac:(cbn;auto 10) Se (path_mapped _ _ _ _ Ms AtE) Te Ev _)) base len x Old Cell).
intros _ h q _ ((_ & Field) & _) Ready;change(gas_cell en tx 64=Word(table_address q))in Field;rewrite Se in Field.
assert(q=r)by(apply(reusable_address_unique en h next q r Ready(proj1 Tr));congruence).
subst q;exact(proj2 Tr).
Qed.
End QbWZ.

Module QdrV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QlL Qano QEV QaP0 Qbvx Qas QU QBJ QsQ QpG Qlb QaE QQ Qg9 Qaf Qan Qbo2 QJ QN QG Qaz Qau Q6h.
Import QbWZ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Theorem transient_tail_owned {F}(start u t:state 64 F) f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word u(strlit "k")(block_key_address bs) ->
floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->protected_regions u t bs tx msg fence first.
Proof.
intros args site builder M At Kind Before After Key Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(rows_frame_step u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(protected_frame u z (empty_locals(set_locals(locals u)z)) _ _ _ _ _ eq_refl _).
refine(protected_compose u en z _ _ _ _ _ _ _).
{ split;[|intros;reflexivity]. intros owns R;exists owns;split;[exact(beacon_runtime_frame_only u en _ _ _ _ _ owns eq_refl R)|auto]. }
refine(transient_journal_owned start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _).
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qg9.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
right;exact(conj Visit Body).
Qed.
End QdrV.

Module QdrW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qaw QbP Qbp QaA QlL Qano QEV QaCM Qa0G QaJU QcRu Qdv Qas QY QT QQm QU Qn8 QcP QnM QpG Qlr Qlb QaE QQ Qa7 Qat Qye Qab Qbd Qyb Qg9 QJ Qac Qca2 Qaa QaQ QN Qa9 QG Qaz Qbv Qzn Qad Qae.
Import Qt6.
Import QbWZ QdrV Qam.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Theorem transient_owned {F}(start e t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->protected_regions e t bs tx msg fence first.
Proof.
intros builder P M0 At (Early & _) KeyGap After Sk So Rows Run.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qlb.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
pose proof(returning_storage_key_is_buffer (set_locals ls1(dec_clock e)) z1 (block_key_address bs) v1 C Sk ltac:(pose proof(w2n_lt tx);lia) Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(key_buffer_rows e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W Rows). }
assert(Pair2:protected_regions e x2 bs tx msg fence first).
{ split.
2:{ intros extra Rt b len x Reg Low Cell.
destruct Rt as(_ & _ & _ & _ & _ & _ & _ & _ & TFp & FMp & _).
unfold contained_word in Cell;apply W;lia. }
intros extra Rt.
set(owns:=fun b len=>extra b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning e bs tx msg fence first owns)by exact(combine_runtime_regions e bs tx msg fence first extra _ Rt R).
exists owns;split;[|intros;now left].
assert(G:globals x2=globals e)by exact(eq_trans G2 G1).
refine(reserved_tables_across_buffer e x2 bs tx msg fence first h h owns (block_key_address bs) 64 RO Hp _ Al
(conj(N.le_refl _)Hi) (or_introl Early) ltac:(lia) _ _ _ (eq_trans Dom2 D1) (eq_trans B2 B1) _).
- unfold heap_ptr_at;now rewrite G.
- exists (block_key_address bs),64;split;[|lia]. right;left;left;unfold withdrawal_block_regions;right;right;right;left;left;left;split;reflexivity.
- now rewrite G.
- now rewrite G.
- intros;apply W;lia. }
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
assert(Move:forall x y,state_frame y=state_frame x ->protected_regions e x bs tx msg fence first ->protected_regions e y bs tx msg fence first)
by(intros x y;apply protected_frame).
eapply(Move t2);[reflexivity|].
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(protected_compose e x2 t2 _ _ _ _ _ Pair2 _).
exact(transient_tail_owned start x2 t2 (strlit "jdel") [] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) Before After K2 R2 Ey).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(store_eval_frame _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(heap_next h(n2w 32)));lia. }
set(stop:=heap_next h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(rows_heap_step x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,heap_next;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
refine(protected_compose e x2 t4 _ _ _ _ _ Pair2 _).
refine(protected_compose x2 x5 t4 _ _ _ _ _ _ _).
+ split.
2:{ intros own R0 b len x Reg Low Cell.
destruct R0 as(h0 & _ & _ & _ & Ptr0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Ptr:heap_ptr_at x2 h).
{ unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp. }
unfold heap_ptr_at in Ptr0,Ptr;rewrite Ptr in Ptr0;injection Ptr0 as <-.
specialize(Bounds b len Reg);unfold contained_word in Cell;apply Keep;lia. }
intros owns R0;exists owns;split;[|auto].
refine(owning_heap_frame x2 x5 _ _ _ _ _ owns h stop R0 _).
constructor.
* unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
* unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
* unfold stop,heap_next;apply aligned_align.
* lia.
* apply RestG;discriminate.
* apply RestG;discriminate.
* exact(eq_trans D5 D4').
* exact(eq_trans B5 B4).
* exact Keep.
+ exact(transient_tail_owned start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) Before After K5 R5 Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QdrW.

Module QcVb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qaw Qhp QdV Qbp QlL QaVA QK8 Qa4u QJf QVz QaO4 QEV Qan6 QaP0 Qczb Qbo4 QaEs Qa1U QaRM Qas QY QT QQm QaW Qvo QpG QZ Qaq QKO Qlb QaE Qa4 QlI Qls QQ Qa7 QPe QeK Qye Qab Qbd QeM Qg9 QJ Qag Qmg Qca2 QaL0 Qaa QqI QaQ QN Qqy Qa9 QG Qw3 Qqt Qaz Qbv Qad Qae.
Import QbWZ QdrW Qac Qam.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition protected_watch {F}(h x:state 64 F)bs tx msg fence first ev rec addr:=
protected_regions h x bs tx msg fence first /\cellP x ev rec addr(memory h addr).

Lemma protected_watch_frame {F}(h x y:state 64 F)bs tx msg fence first ev rec addr:
state_frame y=state_frame x ->protected_watch h x bs tx msg fence first ev rec addr ->
protected_watch h y bs tx msg fence first ev rec addr.
Proof.
intros E (R & C);exact(conj(protected_frame h x y _ _ _ _ _ E R)
(cellP_data x y ev rec addr _ (f_equal (@memory_globals _) E) C)).
Qed.


Lemma protected_low {F}(s t:state 64 F)bs tx msg fence first:
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
preserves_regions s t bs tx msg fence first ->protected_regions s t bs tx msg fence first.
Proof.
intros Keep Reg;split;[exact Reg|].
intros owns (hp & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
b len x O Low Cell.
specialize(Bounds b len O);unfold contained_word in Cell;change(w2n hp<=scratchStart)in Bound;apply Keep;lia.
Qed.
Theorem tstore_protected {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(function_body guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
(forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
scratchStart<=w2n rec ->copy_clear ev rec addr ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
protected_watch h t bs tx msg fence first ev rec addr.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
assert(Adr:contained_word tx 72 (tx+n2w 64)%w)by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a (_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold contained_word in Cell;change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\protected_regions h x bs tx msg fence first /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B (Rx & PairX & Slot & Current).
split;[|split].
2:{ refine(protected_compose h x y _ _ _ _ _ PairX _).
apply protected_low;[intros;now rewrite(f_equal fst E:memory y=memory x)|].
intros owns Rt;exists owns;split;[|auto].
apply(runtime_tables_heap_frame x y _ _ _ _ _ owns Rt D B);intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(operand_rows x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
assert(Id:protected_regions h h bs tx msg fence first)by(split;[intros owns Rt;exists owns;auto|intros;reflexivity]).
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t
(conj Rows(conj Id(conj (fun _ _=>eq_refl) Live))) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj (proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ refine(protected_compose h x z _ _ _ _ _ PairX _).
apply protected_low;[exact LowW|].
intros owns Rt;exists owns;split;[|auto].
pose proof Rt as(top & _ & _ & _ & Ptr & A & Lim & _).
refine(owning_heap_frame x z _ _ _ _ _ owns top top Rt _).
constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(packet_stack_writer _ h ev rec addr _ M Fr Gap (proj1 Clear) site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- intros x b ls rt o z At W (vs & A & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(evm_buffer_rows x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ refine(protected_compose h x z _ _ _ _ _ PairX _).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
split.
2:{ intros extra Rt base len a O Above Cell;unfold contained_word in Cell.
destruct Rt as(_ & _ & _ & _ & _ & _ & _ & BTp & TFp & FMp & _).
apply Words;right;lia. }
intros extra Rt.
set(owns:=fun b len=>extra b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning x bs tx msg fence first owns)by exact(combine_runtime_regions x bs tx msg fence first extra _ Rt RM).
exists owns;split;[|intros;now left].
pose proof RO as(top & _ & _ & _ & Ptr & A & Lim & _).
refine(reserved_tables_across_buffer x z bs tx msg fence first top top owns kb 32 RO Ptr _ A
(conj(N.le_refl _)Lim) (or_intror Kgap) ltac:(lia) _ _ _ D B Words).
* unfold heap_ptr_at;now rewrite G.
* exists(n2w 88),(w2n bs+80-88);split;[right;left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
* now rewrite G.
* now rewrite G.
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(high_cell_step x z ev rec addr _ Fr Gap (proj1(proj2(proj2 Clear))) Current
(executing_stack_high_keys x z ev rec Fr Gap ltac:(intros;now rewrite G) High (proj1 Current)) High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(tstore_transient_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(high_cell_step x z ev rec addr _ Fr Gap (proj1(proj2(proj2 Clear))) Current
(executing_stack_high_keys x z ev rec Fr Gap (transient_frame_keys x z args b ls rt o C En Body) High (proj1 Current)) High)as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(Qqy.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qg9.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ refine(protected_compose h x z _ _ _ _ _ PairX _).
refine(protected_compose x en z _ _ _ _ _ _ _).
{ split;[|intros;reflexivity]. intros owns Rt;exists owns;split;[exact(beacon_runtime_frame_only x en _ _ _ _ _ owns eq_refl Rt)|auto]. }
exact(transient_owned start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qg9.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QcVb.

Module QdrX.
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
Import QlL Qano Qiq QcA QQY Q1j QkH QK8 QhR Qu2 Qazz QEV Qrq Qck2 Qa1U QbWZ QcVb Qas QY QT Qah QU QL1 Qee QfH QMJ QBi Qazj QaxS Qvo QAe QpG QaU Qaq Qaso Qts QaE Q7W Qa4 QlI QQ QbO Qye Qab Qai QaO Qcu Qaf QcC QJ Qac Qag Qlj QmR Qaa Q0L QN QEz QeP QG QaF QaJ Qjy Qad Qgz.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem tstore_dispatch_protected input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
copy_clear ev rec addr ->handler_outside ev rec addr ->cellP s ev rec addr(memory s addr) ->
(exists w q,live_cache s w q /\live_cache t w q) /\
protected_regions s t bs tx msg fence first /\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields K0s Kpl PL
(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows) Fetch Call Clear Hand Cell.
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
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcC.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as <-;rename K0s into Key.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
split.
{ exists ws,cache;split;[exact(proj1 Prefix)|].
set(Post:=cache_placed t ws bs /\cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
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
2:{ destruct Result as(_ & Qt & _);exact(proj1(proj2(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl)))). }
refine(placed_rows_dispatch Q KeepQ main sys s t ev rec 93 bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch (path_mapped _ _ _ _ M Site) Fr Gap Lo Before After _ Call).
intros h y r Hit Eq Body Good.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(startup_stack_data s h ev rec (f_equal (@memory_globals _) Eq) Live)as Stack.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(F:forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory h=memory s);exact Floor. }
destruct(tstore_rows start h y bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ev rec kb r
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Stack H Body Good)
as(Ry & Py & Saved & St).
split;[exact Ry|split;[|exact St]].
destruct(tstore_cache start h y bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ev rec kb r ws cache
ltac:(lia) ltac:(lia) Sep (conj (cache_placed_eq s h ws bs Eq Placed) (cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix))
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Stack H Body Good)as(Py0 & Cy).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(cache_placed_slab y t ws bs cache kb pl rows n bo arr tx log builder msg fence first Cy Py0).
intros;apply Words;assert(LimHp:w2n hp<=scratchStart)by exact Top;lia.
-
exact(cache_prefix_data ws cache kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}
set(op:=93).
rename Key into Kbuf.
assert(Byte:List.In op simple_ops)by(unfold op;cbn;auto 9).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry _ sys s t _(proj1 Ms)Path Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys (function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
protected_watch s y bs tx msg fence first ev rec addr).
{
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
destruct(tstore_protected start h y bs pl rows n bo arr tx first log (n2w 0) address buf msg fence first lo items ev rec kb r addr
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Kbuf) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Lo Clear Ch H Body Good)
as(Reg & Cy).
split;[|now rewrite Mem in Cy].
refine(protected_compose s h y _ _ _ _ _ (protected_frame s s h _ _ _ _ _ Eq _) Reg).
split;[intros owns Q;exists owns;auto|intros;reflexivity]. }
clear - en op main BodyCell Ms Dispatch Fetch Call Byte Fr Gap Lo Hand.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->protected_watch s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main sys en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(protected_watch_frame s y z _ _ _ _ _ _ _ _ Fin (BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main sys en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(protected_watch_frame s y z _ _ _ _ _ _ _ _ Fin (BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).

destruct(frame_call_execution s t (n2w op) kk(proj1 Ms)Fetch Call W)as(z & j & WorkDispatch & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Action z _ Run Logic.I)as(Reg & _ & _ & Keep).
split;[exact(protected_frame s z (set_locals(locals s)z) _ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg & Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
split.
+ refine(protected_frame s u t _ _ _ _ _ End _).
refine(protected_compose s z u _ _ _ _ _ Reg _).
destruct(exception_catalog_footprint entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
apply protected_low;[intros;apply Words;lia|].
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(owning_heap_frame z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+ rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End QdrX.

Module QcBH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qa6X QnM Qa9 Qan QeM QeK Qa4 Qaz Qbv Qa7 Qg9 QJ QT QQ QaH QaJ QN QaE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qa0G Qvo Qaq Qlb Qqy.


Import Qan6 QaRM QNL QJf QQo QeY Qmg QaLh Qbp QPe Qls Qag QbC.

Import QHy QiE QhB Qij QdV QZ QKO.


Import Qab QY Qaa QaEs QlI Qqt Qct QgK Qna Qel Qea Qao QaK QiD QdN.
Import ListNotations.
Lemma tstore_place_data {F}(x y:state 64 F) ev rec l:
memory_globals y=memory_globals x ->
placeP x ev rec l /\placed_frame_buffer x ev ->placeP y ev rec l /\placed_frame_buffer y ev.
Proof. intros E (A & B);exact(conj(placeP_data x y ev rec l E A)(buffer_data_transfer x y ev E B)). Qed.

Lemma tstore_place_high {F}(x z:state 64 F) ev rec l:
frame_record ev ->w2n rec+104<=w2n ev ->placeP x ev rec l /\placed_frame_buffer x ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
placeP z ev rec l /\placed_frame_buffer z ev.
Proof.
intros Fr Gap ((Live & Pl & Cell) & Buf) Keys Words.
pose proof(executing_stack_floor x ev rec Live)as Lo.
assert(Same:forall i,i<=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;unfold gas_cell;apply Words;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[exact(executing_stack_high_keys x z ev rec Fr Gap Keys (fun a K=>Words a ltac:(lia)) Live)|split].
+ intros base cap E D;rewrite Same in E,D by lia;exact(Pl base cap E D).
+ now rewrite Same by lia.
- apply(buffer_fields_transfer x z ev);[apply Keys;cbn;tauto|intros i I;apply Same;unfold buffer_offset in I;lia|exact Buf].
Qed.

Theorem tstore_placement {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb l r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
placeP h ev rec l /\placed_frame_buffer h ev ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
placeP t ev rec l /\placed_frame_buffer t ev.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(checked_lexical_exit (function_body guestFn_op_tstore) h (fun x=>placeP x ev rec l /\placed_frame_buffer x ev)
(fun x y H _ _ W=>tstore_place_data x y ev rec l H W) tstore_allowed _ M tstore_checked r t
Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Bank & Meter) En Body Flow.
split;[exact(placement_stack_writer _ h ev rec l M Fr Gap site f args Stack Here x b ls rt o z At Bank En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Bank))as(Ex & Cur & Empty & Sx).
unfold stack_effect in Stack;repeat rewrite orb_true_iff in Stack;destruct Stack as[[Slot|Pop]|Push].
+ exact(slot_buffer x z f args b ls rt ev o Slot Mx Ex En Body Meter).
+ apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
exact(pop_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Body Flow (buffer_data_transfer x _ ev eq_refl Meter)).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args b ls rt (proj1 Mx) En)as(-> & Width).
exact(push_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Sx Width Body Flow (buffer_data_transfer x _ ev eq_refl Meter)).
- intros x b ls rt o z At W (vs & A & L & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in L.
pose proof(arithmetic_reader_sound 8 f Ch vs b ls rt L(set_locals ls(dec_clock x)) z o C Body)as D.
exact(tstore_place_data x z ev rec l D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(tstore_place_high x z ev rec l Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(tstore_place_high x z ev rec l Fr Gap W).
+ exact(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End QcBH.

Module QbW0.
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
Import QsJ QsK QNL QXu QbdP Qas QGa QT Qnp QhS QiE Qap QkY QaU Qmd QaXX Qja Qa4 Qql QqJ QQ QcZ QcW QbO Qab Qai QaO QE9 QJ QmR Qaa QN Qqc QG QaF QhV Qt4 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Import QaEs QBi Qvo QAe Qsc QQo Qaq QaH Qbv Qaz QaE Qa7.

Import Qag Qac Qee Qjy QbfF QcBH QlI Qct Qya Qna QgK Qdo QqU QfH QY QZ.
Theorem tstore_dispatch_placement {F}(s t:state 64 F) ev rec l bs pl rows n bo arr tx log builder msg fence first kb:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->placeP s ev rec l /\placed_frame_buffer s ev ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
placeP t ev rec l /\placed_frame_buffer t ev.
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
placeP z ev rec l /\placed_frame_buffer z ev).
{ intros z r Step Good.
refine(nullary_catalog_dispatch (dispatch_entry s(n2w 93)) z _ _ _
(fun x=>placeP x ev rec l /\placed_frame_buffer x ev) r tstore_route
(nullary_lookup _ _ Fn) eq_refl Ms _ _ Step Good).
- intros x y Eq;exact(tstore_place_data x y ev rec l Eq).
- intros y o Body Flow.
exact(tstore_placement h y bs pl rows n bo arr tx log builder msg fence first ev rec kb l o
Ms Ready (proj1(proj1(proj1(proj1 Live)))) Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }

split.
2:{ refine(proj2(buffered_handler_frame_call s t ev rec _ Fetch Ms Fr Gap (conj(proj1(proj1(proj1 Live)))(proj2 Live)) _ Run)).
intros z r Step Good;destruct(Action z r Step Good)as((St & _) & Buf);exact(conj(proj1 St)Buf). }
set(en:=dispatch_entry s(n2w 93)).
rename Ms into M;rename Run into Call.
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t (n2w 93) kk(proj1 M)Fetch Call W)as(z & j & Cost & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- exact(proj1(Action z _ Run Logic.I)).
- destruct(proj1(Action z _ Run eq_refl))as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End QbW0.

Module Qbd5.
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
Import QlL QcA QFS Qbax QaAp Qh6 QS1 Qt9 QaNq Qamq Qrq Qbpo QbLD Qas QIJ QY QT QL1 Qap QamV QyY QaU QZ Qip QaK QaE QpV QQ QaS QcW QbO Qo6 Qai QJ Qaa QaQ QN QG QaJ Qgz.
Import QaTQ.
Import QawR.
Import Qaq Qam Qij QbWZ QcmZ QqJ QiN QiZ Qhl Qq8 Qqb Ql3 QlI QiE QhB Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Import QlL.
Theorem protected_chain_dispatch {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:
mapped s ->evaluate(frame_dispatch_call,s)=(None,t) ->
nested_frames root stack ((ev,rec)::tail) ->heap_ptr_at s hp ->
xinv ev rec tail l s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
preserves_regions s t bs tx msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,relocated_segment s p b len ->
forall x,contained_word b len x ->memory t x=memory s x) ->
placeP t ev rec l ->observed_equal s t ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros M Run N Hp (Stack & Pack & _) (owns & R & Own) Pass Heap (Exec & Place) Obs Hot.
pose proof Pack as(Act & Tl & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _).
assert(High:forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
{ intros x H;apply Obs;split;[now right|intro E;rewrite E in H;rewrite frame_slot_offset in H by(pose proof(w2n_lt ev);lia);lia]. }
assert(Keep:forall p r,List.In(p,r)((ev,rec)::tail) ->forall x,owned_packet_cell s p x ->memory t x=memory s x).
{ intros p r I x Cell.
assert(Full:full_packet s p r)by exact(tail_full_push s ev rec tail Act Tl p r I).
assert(Pr:frame_record p).
{ destruct I as[E|I];[injection E as <- <-;exact Fr|exact(proj2(nested_records_above _ _ _ _ _ N p r I))]. }
destruct(pair_cells_above s p r hp (full_pair s p r Full) Hp Pr x Cell)as[H|H].
- destruct(packet_heap_reserved s p r hp x (full_pair s p r Full) Pr Hp Cell H)as(b & len & Seg & C).
exact(Heap p r I b len Seg x C).
- destruct I as[E|I].
+ injection E as <- <-;apply Hot;[exact Cell|pose proof(executing_stack_floor s ev rec Stack);lia].
+ destruct(nested_records_above _ _ _ _ _ N p r I)as(A & _);apply High;lia. }
split.
- split;[exact Exec|split;[|exact Place]].
exact(packet_state_precise s t root stack ev rec tail hp N Pack Hp D (dispatch_allocated s t M Run)
(Keep ev rec (or_introl eq_refl)) High (fun p r b len I=>Heap p r (or_intror I) b len)).
- split;[|exact Obs].
destruct(Pass owns R)as(more & T & Add).
exists more;split;[exact T|].
intros p r I b len Seg.
pose proof(relocated_back s t p r b len (tail_full_push s ev rec tail Act Tl p r I)(Keep p r I)Seg)as Old.
destruct(Own p r I b len Old)as(O & B);exact(conj(Add b len O)B).
Qed.

Theorem protected_packet_dispatch {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:
mapped s ->evaluate(frame_dispatch_call,s)=(None,t) ->
nested_frames root stack ((ev,rec)::tail) ->heap_ptr_at s hp ->
xinv ev rec tail l s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
protected_regions s t bs tx msg fence first ->
placeP t ev rec l ->observed_equal s t ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros M Run N Hp Inv Chain (Pass & Safe) Place Obs Hot.
refine(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp
M Run N Hp Inv Chain Pass _ Place Obs Hot).
destruct Chain as(owns & R & Own);intros p r I b len Seg x Cell.
destruct(Own p r I b len Seg)as(A & B).
exact(Safe owns R b len x A B Cell).
Qed.
End Qbd5.

Module QcVc.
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
Import QlL Qano Qiq QcA QQY Q1j QkH QK8 QhR Qu2 Qazz QEV Qrq Qck2 Qa1U QbWZ QcVb Qas QY QT Qah QU QL1 Qee QfH QMJ QBi Qazj QaxS Qvo QAe QpG QaU Qaq Qaso Qts QaE Q7W Qa4 QlI QQ QbO Qye Qab Qai QaO Qcu Qaf QcC QJ Qac Qag Qlj QmR Qaa Q0L QN QEz QeP QG QaF QaJ Qjy Qad Qgz.
Import QZ QdrX QbfF QbW0 Qbd5 Qamq QIJ Qip Qo6 QkY QqJ Qct QcW.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem tstore_packet_post input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->

nested_frames root stack ((ev,rec)::tail) ->len_aligned s ev ->
rj_inv s ev rec tail l bs tx msg fence first s ->placed_frame_buffer s ev ->
rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields K0s Kpl PL Layout Fetch Call N Align (X & C & _) Buf.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(sys_journal_globals input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcC.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as <-;rename K0s into Key.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & HiKey).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).

pose proof X as(Exec & Packet & Place).
destruct(tstore_dispatch_placement s t ev rec l bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap (conj(conj Exec Place)Buf) R Key Low88 ltac:(lia) Before After Journal Cap K0 Order Fetch Call)as(Post & Bt).
destruct(tstore_dispatch_metered s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap (conj Exec Align) R Key Low88 ltac:(lia) Before After Journal Cap K0 Order Fetch Call)as((_ & Obs) & _).
split;[|exact Bt].
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n hp<=scratchStart)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Packet)as Full.
assert(KeepOwned:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
protected_regions s t bs tx msg fence first /\memory t x=memory s x).
{ intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Top x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp x (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Top;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(tstore_dispatch_protected input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x
D M Base Sys Path Time U P After Fr Gap Lo (proj1(proj1 X)) Fields Key Kpl PL Layout Fetch Call
(conj Cls(conj Unt(conj Rx Skip))) Hand Cell)). }

refine(protected_packet_dispatch s t root stack ev rec tail l bs tx msg fence first hp Ms Call N Hp X C _ Post Obs (fun x A H=>proj2(KeepOwned x A H))).
destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
refine(proj1(KeepOwned (ev+n2w 88)%w _ ltac:(rewrite Off by lia;change(scratchStart<=w2n ev)in Pf;lia))).
left;exists tab;split;[exact Name|now left].
Qed.
End QcVc.

Module QcVd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QpU QFS Qt9 QBX QGN QVJ QbmL QbWB QbWD QbWC QbCt Qrq Q0E QgR Qas QY QT Qap QaU Qfs Qbf QbM Qc5 Qaj QaK Qct Qak QeE Qts Qb4 QbB QQ QaS QdL Qab Qai QaO QrG QJ Qac Qaa QN QG QaF Qgz.
Import Qcb0 QcVc QrB QbLD QL1 Qav QEV QaE QaJ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import Ast.
Import ListNotations.

Lemma transient_packet input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
lower<=edge ->edge<clock x ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
transaction_fields_after_record x tx ->metered_head x ->
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cleanup_step (dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 93)) ->
Head y /\banked_buffer_head start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Fields Meter Key Kpl PL Layout NC Pc Fetch.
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


pose proof(declaration_base guestAst _ s0 D)as Base.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in TimeSys;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Fen:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame x en tx Fields);intros;reflexivity. }
pose proof(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof Len as(ws & item & items & _ & _ & _ & _ & _ & _ & Rows).
split.
- refine(tstore_packet_post input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb root stack tail l
D M Base Sys Here Cut U P After Fr Gap Lo (proj1(proj1(proj1 J))) Fen Key Kpl PL Len Fetch Call N _ J Buf).
destruct Meter as(base & credit & (_ & e & r0 & Ev & _ & Align & _) & _).
change(active_child en e)in Ev;unfold active_child in Ev;rewrite E in Ev;injection Ev as <-;exact Align.
- split.
+ exact(tstore_read_site input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Sys Here Cut U P After Fr Gap Lo (proj1(proj1 J)) Fen Rows
(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl (conj Ix0 W0)) Fetch Call).
+ right;intros old Ro.
assert(FloorT:forall tab,gas_cell en tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fen (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
exact(proj1(tstore_dispatch_rows input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first lower first (n2w 0) address lo old
D M Base Sys Here Cut U P After Fr Gap Lo (proj1(proj1(proj1 J))) FloorT Ro Fetch Call)).
Qed.
End QcVd.

Module QcVe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QFS QS1 Qt9 QrB Qbzr QBX Qbzs QVJ QcAw Qrq QgR QT Qap QaU Qfs Qbf QbM Qc5 Qaj QaE Qb4 QbB QaS QdL QbO Qai QaO QeI QJ QN Qsx QG QaF Qgz.
Import Qb3I QbWN QcVd QL1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Theorem boundary_writes_transient start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
(forall x,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
transaction_fields_after_record x tx /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
w2n pl+64<=w2n bs ->
boundary_writes start head cut bs pl rows n bo arr tx log buf address msg fence first lo after_transient ->
boundary_writes start head cut bs pl rows n bo arr tx log buf address msg fence first lo after_self_reads.
Proof.
intros D Eq main Sys Path U P Time Floor Before After Le Prior Credit Snap PL Other x y j Pr On Run Next End Meter Sep Bank W Cases.

pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)93)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(transient_partition _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Fields & kb & Kpl & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in *.
exact(transient_packet input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo
D U P Sys Path Time Floor Before After Pr On Run ltac:(lia) Sep Bank W Le Strict Prior Credit Fields Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End QcVe.

Module QccC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbvN QjL QT Qg1 QU Qe6 Qbf QbM Qb4 QXr QbB QaS QdL QaO QaB Qbkc QJ Qac QN QaF.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).

 
Theorem child_finish_successor {F}(head mid b ep last:state 64 F) rv:
code head=guest_table ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->
evaluate(Qg1.epilogue_call,mid)=(None,ep) ->
evaluate(child_arm,ep)=(None,b) ->
exists z,Qb4.driver_prefix head z /\enters_loop frame_guard z=true /\state_frame z=state_frame b /\clock z=clock b.
Proof.
intros C Drive Hit Done Run Epi Arm.
destruct(reached_finish_selection head mid C Hit)as(x & Past & On & Sel).
set(z:=leave_local (dec_clock x)b(strlit "done")).
assert(Step:evaluate(frame_iteration,dec_clock x)=(None,z)).
{ unfold z.
change frame_iteration with (Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite (evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(frame_step_select,?st)]=>change(evaluate(frame_step_select,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite (proj2 (bool_decide_spec _) eq_refl);reflexivity.
}
assert(Guard:eval z frame_guard=eval x frame_guard).
{ pose proof(framed_h_sound (strlit "go") frame_step_select eq_refl _ _ _ Sel Logic.I)as K.
pose proof(framed_h_sound (strlit "go") Qg1.epilogue_call eq_refl _ _ _ Epi Logic.I)as Ke.
pose proof(framed_h_sound (strlit "go") child_arm eq_refl _ _ _ Arm Logic.I)as Ka.
unfold z;cbn[frame_guard eval];unfold leave_local;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals (dec_clock x))(strlit "done"));rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;
rewrite Ka,Ke,K;cbn[before_selection set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(prefix_next head x z Past On Step)as Next.
exists z;split;[exact Next|split;[|split;reflexivity]].
destruct(source_work_total statement_steps driver head)as(k & Work).
destruct(run_frames_trace _ _ _ _ Drive Work)as(fin & j & Trace & _).
destruct(prefix_trace head fin z j Trace Next)as(cost & Rest).
inversion Rest;subst;try assumption.
destruct(frame_loop_enter x On)as(w & G & Pos & _).
match goal with H:eval _ frame_guard=Some(ValWord(n2w 0)) |- _=>rewrite Guard,G in H;injection H as EqW;contradiction end.
Qed.
End QccC.

Module Qcni.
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
Import QccC QbvN QFm Qatj QBX QpX QmN QgR Qas QjL Qg1 QU Qij Qc2 QpT QUJ Qbf QbM Qb4 QbB QaS QcW QJ Qac QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.

Let Live:=beacon_live (F:=F) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Definition returning_sites (start:state 64 F) (x y:state 64 F):Prop:=
forall ep,evaluate(Qg1.epilogue_call,x)=(None,ep) ->
(G ep ->Live ep ->epilogue_protected x ep ->eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select x child_arm ep ->evaluate(child_arm,ep)=(None,y) ->
banked_buffer_head start y ->
(exists next,Qb4.driver_prefix head next /\enters_loop frame_guard next=true /\
state_frame next=state_frame y /\clock next=clock y /\
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) next) ->
forall en,state_frame en=state_frame ep ->reached child_arm ep Qc2.finish_body en ->G en ->Live en ->epilogue_protected x en ->
(forall z rv,evaluate(Qc2.finish_body,en)=(Some(panSem.Return rv),z) ->state_frame y=state_frame z ->
separated_post head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x en z y) /\
(forall z exn,evaluate(Qc2.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->
finish_push_room en \/separated_post head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x en z y)).

Theorem returning_sites_sound start x y last rv lower:
code head=guest_table ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
reached driver head frame_finish_select x ->has_word x(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,x)=(None,y) ->lower<=clock last ->
(forall pre,Qb4.driver_prefix head pre ->enters_loop frame_guard pre=true ->lower<=clock pre ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre /\banked_buffer_head start pre) ->
returning_sites start x y ->
separated_sites head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y.
Proof.
intros C Run Hit Done Body Time Prefixes Sites ep Epi Ge Le Prot Kind At Arm.
destruct(child_finish_successor head x y ep last rv C Run Hit Done Body Epi Arm)as(z & Trace & On & Eq & T).
pose proof(successor_above_cut head z lower ltac:(rewrite Run;exact Time) Trace On)as Strict.
destruct(Prefixes z Trace On ltac:(lia))as(Sep & Bank).
pose proof(selected_buffer start z y (eq_sym Eq) ltac:(lia) Bank)as By.
split.
- destruct By as(ev & rec & tail & root & stack & X & Nest & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exists ev,rec;exact(conj Fr(conj(executing_stack_floor y ev rec X)(conj Gap(proj1 X)))).
- refine(Sites ep Epi Ge Le Prot Kind At Arm By _).
exists z;auto.
Qed.
End Finish.
End Qcni.

Module Qcnj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaeb QsK QgR Qtk Qby Qd4 QT Qah Qav Qdo Qap QaU QbM QaK Qct QeE QHc Qb4 QbB QQ QaS QbO Qab Qai Qdy QeI QJ QaY Qac Qlj Qaa QN QwS QG Qaqk Qyl Qad Qax Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.


Import QawR QbCA Qatj QBX Qcni QGN Qij QcW QbvN.
Theorem layout_memory_interval input ctxt s0 k sys head s t lower v hp bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->driver_stack_placed s ->read_memory_code s v ->
eval s frame_opcode_fetch=Some(ValWord(n2w v)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
(forall key,List.In key Qaeb.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros D start main M U P Root Path At Time Prefixes H Lim (child & r & Fr & Lo & Gap & E' & R' & _) Kind Fetch Call.
pose proof(declaration_base guestAst _ s0 D)as Base.
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Prefixes)as(Arena & _ & rt & stack & ev & rec & tail & l & _ & (X & _) & _ & Buf).
pose proof(proj1 X)as(E & R & _);unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(memory_read_interval input ctxt s0 k s t v ev rec hp D Site Kind (keccak_ready_at_dispatch start s M Base Site)
Ms Arena X Buf Fetch Fr Lo Gap H Lim Call)as(St & Keys & W).
destruct memory_route_keys as(KT & KF & KA).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|split].
- intros key I;apply in_app_iff in I as[I|[<-|[<-|[]]]].
+ exact(Keys key I).
+ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(frame_dispatch_call,s)(proj1 Ms)KA _ _ Call).
+ exact(run_keeps_key _ _ (proj1 system_account_index_name)(frame_dispatch_call,s)(proj1 Ms)KF _ _ Call).
- split;[exact(run_keeps_key _ _ (proj1 system_keeps_builder_globals)(frame_dispatch_call,s)(proj1 Ms)KT _ _ Call)|].
exact(conj(dispatch_counter_frame s t _ Ms Fetch (memory_route_counter s v Kind) Call)W).
Qed.

Import QmN QpX QFm.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).

Theorem returning_sites_at start x y z:
Qb4.driver_prefix head z ->enters_loop frame_guard z=true ->
state_frame y=state_frame z ->clock y=clock z ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) z ->
banked_buffer_head start z ->
returning_sites head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y ->
separated_sites head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y.
Proof.
intros Trace On Eq T Sep Bank Sites ep Epi Ge Le Prot Kind At Arm.
pose proof(selected_buffer start z y Eq ltac:(lia) Bank)as By.
split.
- destruct By as(ev & rec & tail & root & stack & X & Nest & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exists ev,rec;exact(conj Fr(conj(executing_stack_floor y ev rec X)(conj Gap(proj1 X)))).
- refine(Sites ep Epi Ge Le Prot Kind At Arm By _).
exists z;exact(conj Trace(conj On(conj (eq_sym Eq)(conj (eq_sym T)Sep)))).
Qed.
End Finish.
End Qcnj.

Module QdrY.
Import Qcb QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 Qanj QaGS QlL Qano QjH Qa5S QbHs QR5 QpX QbQF Qjm QbHt QbQK Qbj4 QmN QaVC QEV Qas QY QT Qnp Qap QpG QZ Qak Qmd QaE Qja Qa4 QqJ Qeg QgV QQ QqH Qa7 QcW QjJ Qab Qai Qb9T QJ QaY Qaa QN Qqc QG Qw3 Qgz QdJ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem readable_self_catalog input ctxt s0 k sys h t r lower head root stack ev rec tail l bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first cm target address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Rows:=fun x:state 64 HostMemory=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
readable_key bs tx msg fence first h target ->transaction_fields_after_record h tx ->
let P:=fun s=>G s /\Rows s /\preserves_regions h s bs tx msg fence first /\
rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
exists a b,linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start builder G Rows main body Sys At U V Time Sponge Nib OriginHead Order PL B After O BA LowDir N Lim C Target TK Fields P Live Run End.
assert(Floor:w2n sponge_frontier<=w2n bs)by lia.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(_ & _ & _ & J0 & Ix0 & _).
refine(selfbalance_fee_body body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & _ & _ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Gx & Rows0 & Rec & J & Ix & a & b & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y F Gx)|].
split;[exact(rows_frame_step x y bs pl rows n bo arr tx first log(n2w 0) address builder msg fence first lo items B After F Rows0)|].
split;[exact(regions_frame h x y _ _ _ _ _ F Rec)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(ex_intro _ a(ex_intro _ b(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx (Gx & Rows0 & Rec & J & Ix & a & b & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split;[exact(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y
Mx Dom Byte (fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(stack_phrase_keeps_storage_index stmt x y fuel o Check Mx Call Flow) Words Gx)|].
split;[exact(rows_stack_step stmt x y ev rec fuel o bs pl rows n bo arr tx first log(n2w 0) address builder msg fence first lo items Check Mx Fr St Call Flow B After Rows0)|].
split;[exact(regions_stack stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(ex_intro _ a(ex_intro _ b(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))))).
- intros en z v Site (mid & Fee & Eq) Key (Gx & Rows0 & Rec & J & Ix & a & b & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
destruct TK as[Sep|TK].
{ assert(Mode:lookup_key en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split;[exact(beacon_get_account input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v
D M Sys Visit U V Gx PL B ltac:(lia) O BA LowDir Sponge Nib OriginHead Kp Kb Key Get ltac:(lia))|].
split;[exact(get_account_rows input ctxt s0 k en z v lower bs pl rows n bo arr tx first log(n2w 0) address builder msg fence first lo items
D (reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) Floor B After target Kp Kb Key Rows0)|].
destruct(account_region_frame input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L) Floor target Kp Kb Key)as(Reg & High).
split;[exact(regions_compose h en z _ _ _ _ _ Rec Reg)|].
split;[exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get)as(I & Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame h en tx Fields).
intros spec I;pose proof(tx_record_offsets spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp & _ & _ & _ & _ & _ & Max & _ & Tf & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max.
unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory en=memory mid).
apply(proj2(proj2(stack_phrase_catalog_footprint balance_fee h mid ev rec 2%nat None eq_refl
(path_mapped _ _ _ _ M Root) Fr (proj1(proj1(proj1 J0))) Fee Logic.I))).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(created_key_regions h en bs tx msg fence first target Rec TK)as KeyE.
destruct(created_key_reads en bs tx msg fence first target KeyE (proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(resident_setter_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia) Get)
as(Iz & Linked & _ & Protected & Pass & Marks & Words).
pose proof(protected_chain en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
split.
{ refine(proj1(resident_get_account_live input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target v
D M Sys Visit U V Gx _ PL B After O BA LowDir Sponge Nib OriginHead Kp Kb Key Get ltac:(lia))).
destruct Rows0 as(prior & (rn & State) & Bound);exists prior;split;[exists rn,items;exact State|exact Bound]. }
split;[exact(resident_getter_rows input ctxt s0 k lower sys en z bs pl rows n bo arr tx first log(n2w 0) address builder msg fence first lo items target v
D M Sys Visit U V Rows0 B After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(regions_compose h en z _ _ _ _ _ Rec _);intros owns Own;exists owns;exact(conj(Pass owns Own)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End QdrY.

Module QcVf.
Import QjM.
Import Qcb QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QlL Qano QFS Qbax Qt9 QpX QVJ Qjm QmN Qazz QdrY QEV Qas QY QT Qnp Qap Qq6 QpG QaU QaK Qmd Qts QaE QpV QgV QQ QaS Qab Qai QeI Qcu QJ Qaa QN QG Qgz QdJ.
Import QawR QaLr.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem beacon_readable_self_catalog input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->Live s ->readable_launcher bs tx msg fence first s ->G t /\driver_stack_placed t /\Live t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low Fetch Call Before (prior & (rn & items & State) & Floor) Ready.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(_ & _ & root & stack & ev & rec & tail & l & N & X & C & _).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(proj1 Ready ev E)as(cm & target & Ptr & Tgt & Key & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(Keep:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->G x ->G y).
{ intros x y [Eq|(Mx & Dm & Byte & Keys & Idx)] Words Gx.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx Words Gx). }
assert(Result:floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items /\G t /\startup_stack t ev rec).
2:{ destruct Result as((next & (count & End) & Bound) & Gt & StT).
split;[exact Gt|split;[exists ev,rec;auto|exists next;split;[exists count,items;exact End|exact Bound]]]. }
refine(placed_rows_dispatch G Keep main sys s t ev rec 71 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
(or_introl eq_refl) Hit Fetch Ms Fr Gap Lo B After _ Call).
intros h y result Visit Eq Run Good.
pose proof(f_equal (@memory 64 _) Eq:memory h=memory s)as Mem.
assert(RegH:preserves_regions s h bs tx msg fence first).
{ refine(regions_frame s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:transaction_fields_after_record h tx).
{ apply(transaction_field_floor_frame s h tx (proj2(proj1(proj2 Before))));intros;unfold gas_cell;now rewrite Mem. }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Before)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items B After Eq
(ex_intro _ prior(conj(ex_intro _ rn State)Floor)))as Rh.
pose proof(rj_frame s h h root stack ev rec tail l bs tx msg fence first N Eq
(conj X(conj C(fun addr _=>f_equal(fun st:state 64 HostMemory=>memory st addr)(eq_sym Eq)))))as J.
assert(Id:preserves_regions h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(readable_self_catalog input ctxt s0 k sys h y result lower head root stack ev rec tail l bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first cm target address lo items
D Sys Visit U P Time Sponge Nib OriginHead Order PL B After O BA Low N Lim ltac:(unfold gas_cell;rewrite Mem;exact Ptr)
ltac:(unfold gas_cell;rewrite Mem;exact Tgt) (readable_key_regions bs tx msg fence first s h target RegH Key) FieldsH
(conj Gh(conj Rh(conj Id(conj J(conj(proj2(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix)))
(ex_intro _ a(ex_intro _ b(proj2(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L)))))))))) Run Good)
as(Gy & Ry & _ & Jy & _).
exact(conj Ry(conj Gy(proj1(proj1(proj1 Jy))))).
Qed.
End QcVf.

Module QdrZ.
Import Qcb QcJ.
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
Import Qiq QcA Q0Q Qh6 QbWr QbWs Qace QbWt QbCX QaZv QaAT Qazl Qb3n Qarx QafN QaCS QY QT Qo9 Qap QZ Qbg QaK Qak QbS QQ Qab Qai QJ QaY Qde Qac Qag Qaa QN Qhr QG Qlm.
Import QaFP QbHy QbHz Qcbz QbHA QbhV Qrq QaaH QatU Qas QaE Qad Qae.
Import QcAQ QcAR QcTN QcAS QpX QmN Qa0T QdJ QS1 Qby Qd4 Qah.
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

Lemma paid_child_catalog head cell dir floor packet stop parent sys input ctxt s0 k lower (en t:S) rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys begin_generic en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->
memory_globals en=memory_globals pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(begin_generic,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys pre en bs tx msg fence first ->paid_layout_entry en t rec ->
memaddrs t=memaddrs en ->be t=be en ->
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped pre ->G pre ->active_child origin parent ->log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists q,reached (function_body guestFn_process_unchecked_system_transaction) sys q head) ->input_floor_before start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & Globals) Dt Bt G Mpre Gpre Parent Packet L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).

refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final t
(mapped_preserved _ _ _ _ Run Mi) (eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi))) _ _ _ _).
{ intros;now rewrite(f_equal snd End:globals t=globals final). }
{ now rewrite(f_equal snd End:globals t=globals final). }
{ intros;now rewrite(f_equal fst End:memory t=memory final). }
refine(paid_start_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry final child cr out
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
assert(Gp:G p).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E).
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre entry Mpre
(eq_trans Di Dom) (eq_trans Bi Byte) _ _ _ Gpre).
- intros key I0;rewrite(Keys key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- assert(Check:forallb(Qah.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true)
by(vm_compute;reflexivity).
assert(K:keeps_key(builder_index_name true)after_builder_name begin_generic=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ Check _ _ _ _ (proj1 Me) K At)),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros a Bound;rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(paid_move_catalog pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first head cell dir floor packet stop parent sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(proj2(paid_prologue_catalog pre bs pl rows n bo arr tx log head buf cell dir floor packet stop msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ Before After FP FB (conj Seed Gp) Body Flow TimeP _
(paid_dispatch_catalog pre bs pl rows n bo arr tx log buf msg fence first head cell dir floor packet stop input ctxt s0 k p child sys D Sys HeadPath Visit A Fr Low Front Input PL Before After ltac:(lia) ltac:(lia) BA FB))).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
exact(proj1(Frame site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End QdrZ.

Module Qdr0.
Import Qcb QcJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QK8 QbhQ Qbpf QaxX Q6E Qaru QPO Qb3T Q9W Qjm QU5 QaxE Qaxe Qrq Q0E QaWJ Qas QDk QT Qij Qdo Qap Qaq Qbu QaK Qjp Qct QQI QaE Qa4 QbC Qks QaL QQ Qa7 Qai QeI QJ QaY Qac Qag Qaa QN QG Qaz Qlm Qax Qa6.
Import QpX QbMa QmN Qby Qd4 Qah QcAN QS1 QbHK QdJ.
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

Lemma paid_catalog_exit head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(op=241 \/op=242) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qdo.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n pl+64<=w2n bs ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
(forall pre u en mid val,
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
(exists target,caller_path funds_mark target u(function_body f0)h) ->
memory_globals pre=memory_globals u ->r=Some(panSem.Return val) ->
reached(function_body f0)h begin_generic en ->active_child en ev ->memory_globals en=memory_globals u ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->state_frame t=state_frame mid ->
paid_addresses u en ->Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->G mid) ->
G t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout G SP Nib OriginHead PL FL O BA FB Gs Packet Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre /\operand_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Run Fl;exact(paid_catalog s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target SP Nib OriginHead PL FL O BA FB Gs Packet). }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Closed:forallb(Qah.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true)
by(vm_compute;reflexivity).
assert(Reject:forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->Live ev rec (ev+n2w 112)%w pre ->G pre ->rejection_tail pre t ev ->
G t /\driver_stack_placed t).
{ intros pre result Pre Fl ((Watch & _) & _) L Tail.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split.
{ refine(refund_catalog head pre t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
(mapped_preserved _ _ _ _ Pre Mh) L Path _).
assert(K1:keeps_key(builder_index_name true)after_builder_name(function_body f0)=true)
by(unfold f0;destruct Op as[->| ->];vm_compute;reflexivity).
assert(K2:keeps_key(builder_index_name true)after_builder_name(before_mark funds_mark(function_body f0))=true)
by(unfold f0;destruct Op as[->| ->];vm_compute;reflexivity).
exact(eq_trans(run_keeps_key _ _ Closed (function_body f0,h)(proj1 Mh) K1 _ _ Exec)
(eq_sym(run_keeps_key _ _ Closed (before_mark funds_mark(function_body f0),h)(proj1 Mh) K2 _ _ Pre))). }
exists ev,rec;auto. }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(funds_run h t f0 r ev (fun _=>True) Kind Shape Exec (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L & Q).
destruct(Reject t _ Early eq_refl LiveP (operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t Q)(rejection_tail_same t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & Record & L & Q).
pose proof(operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(rejection_tail pre t ev))as[Tail|No].
{ destruct(Reject pre None Run I LiveP Gpre Tail)as(R & S0);auto. }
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
exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid t Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
End Qdr0.

Module QcVg.
Import QjM.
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
Import QcA QkH QazB QFS QbpC Q8F QhR Qaow QaxX QbpD Qaho Qt9 Qbpe Qu2 Qbj1 QPO Qakw Qace Qcm0 Q9W QbhP QauU Qav1 QVJ QbLR QaAT Qarx QbdV QaBg Q0D Qrq QaFO QNd QEZ Qas QT Qdo Qap QpG QaU Qbg Qdm QaK Qjp Qts QaE QpV QbC Qks QQ QaS QbO Qab Qai QJ QaY Qde Qac Qag Qaa QN Qhr QG Qaz Qlm Qax.
Import QaaH QS1 Qh6.
Import QcbA QaFP.
Import QdrZ Qdr0 Qb3P Qa0T QpX QdJ.
Import QawR QaLr.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem paid_catalog_closed cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=241 \/op=242) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->input_floor_before start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (Target0 & Marks & _)
Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs.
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
refine(launch_catalog_dispatch head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Ms ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(paid_catalog_exit s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X) Layout Init Seed Target SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Root Path) PL ltac:(lia) ltac:(lia) BA FB Gs Good _).
intros pre u en mid value Exec (target & PaidPath) Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Gpre.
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
destruct LayoutPre as(ws & item & labels & Work & PW & Placed & Loc & Prefix & Gap0 & Regions).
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

assert(BaseLow:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in Floor;lia).
assert(Initial:destruct_layout_step s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(paid_layout_opening pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
exact(paid_child_catalog pre bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop ev sys
input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt
(mapped_preserved _ _ _ _ Exec Mh) Gpre E Good L0 PL BO BA FL Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Root Path) (ex_intro _ driver Path) Inp FP FB).
Qed.
End QcVg.

Module QcVh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QK8 QaxX Q6E QPO Q9W QbRg QU5 QaxE Qaxe Qa4z Qrq Q0E QaWJ Qas QT Qij Qdo Qap Qaq QaK Qct QFg QQI QaE QbS Qa4 QVF QbC Qks QaL QQ QcZ QmY Qa7 Qab Qai QeI Qp7 QJ QaY Qac Qag QmM Qaa QN QG Qaz Qlm Qax Qa6.
Import QpX QbMa QmN Qby Qd4 Qah.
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

Lemma quiet_catalog_exit head cell dir floor packet stop input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qdo.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
(forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->G pre) ->
(forall pre en mid,evaluate(started_prefix(function_body f0),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f0)h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->(exists v,r=Some(panSem.Return v)) ->state_frame t=state_frame mid ->G mid) ->
G t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout G Catalog Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(quiet_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Closed:forallb(Qah.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true)
by(vm_compute;reflexivity).
assert(Reject:forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->Live ev rec (ev+n2w 112)%w pre ->Layout pre ->rejection_tail pre t ev ->
G t /\driver_stack_placed t).
{ intros pre result Pre Fl ((Watch & _) & _) L Tail.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split.
{ refine(refund_catalog head pre t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
(mapped_preserved _ _ _ _ Pre Mh) (Catalog pre result Pre Fl) Path _).
assert(K1:keeps_key(builder_index_name true)after_builder_name(function_body f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
assert(K2:keeps_key(builder_index_name true)after_builder_name(started_prefix(function_body f0))=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(eq_trans(run_keeps_key _ _ Closed (function_body f0,h)(proj1 Mh) K1 _ _ Exec)
(eq_sym(run_keeps_key _ _ Closed (started_prefix(function_body f0),h)(proj1 Mh) K2 _ _ Pre))). }
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))QFg.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(checked_call_post op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid t (One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L (Catalog pre None Run I) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E No)as Depth.
exact(proj1(Reject pre None Run I LiveP L (rejection_tail_sound h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:G t /\driver_stack_placed t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(checked_throw op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L);exact(Reject t _ Early eq_refl LiveP L(rejection_tail_same t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre None Run I LiveP L (throw_generic_tail h pre en mid t f0 ev exn Mh Run Data R A (ex_intro _ empty Empty) Ga E F)).
Qed.
End Loss.
End QcVh.

Module Qdr1.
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
Import Qiq Qcb9 Qa0T QaZl QbGO QbP6 QbyD QT QbCl Qah Qlt QaLi Qap Qaq Qbo QaV QaK Qbb0 QCj QaZk Qbr Qlv QbGN QbGM QbGS QbVK QbGP QbP7 QbGR Qb2d Qbvq Qa5O QiV QTS Qyf Qg9 QbGL Qa8F Qaf Qan QJ QbVL QbGQ QBC QCw Qaa QN QaCf QG QmS Qad QbH Qno.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma remaining_cases name: List.In name after_bls ->
name=kzg_root \/ List.In name bn_roots \/ name=p256_root \/ name=recovery_root \/ name=pR \/ name=mR.
Proof.
unfold after_bls,kzg_root,bn_roots,p256_root,recovery_root,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.

 
Import QcmN QAg Qkd.
Theorem fork_interval_word input ctxt s0 k f s head child bs hp a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start (function_body f) s ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached (function_body f) s (function_body guestFn_frame_start) head ->
active_child head child -> frame_record child ->
w2n sponge_frontier<=w2n bs ->installed_key_before start bs ->digit_workspace_before start bs ->
heap_ptr_at head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->precompile_word_at head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Key Digits Ptr High Above Bound.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QaZk.quiet_after_init as(Closed & Init & Static & Delegate & K).
assert(Bad:before_cut tail_marker ProofBatch0085.QaZk.gas_pop ProofBatch0085.QaZk.before_gas (function_body f)=false)
by(destruct Kind as[->| ->];assumption).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & Q & InitAt & Path).
pose proof(reached_selected tail_marker _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(fork_workspace_order input ctxt s0 k st bs D InitAt Key Digits)as(ws & hdr & Dig & Fit & Header & Limit & Rooms).
pose proof(path_code _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:late_rooms head (w2n a)).
{ refine(late_rooms_reached _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(portable_interval_word head hp a (path_code _ _ C _ _ Root)
(ex_intro _ hp (conj Ptr (conj (N.le_refl _) High))) _).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:active_child entry child)by(unfold active_child;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:late_rooms handler (w2n a))by(unfold late_rooms;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply reached_trans;[exact Site|];eapply reached_trans;[exact Reach|].
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit
(call_child site u _ args _ ls rt Here Dispatch)) At). }
assert(Mark:portable_precompile_call p=true).
{ destruct p;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(installed_precompile_caller_workspaces input ctxt s0 k p entry D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:QiV.bodyof(strlit "pre_sha256")=function_body guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_sha_older entry actual als art child _ (w2n hp) M Gsha Enter A Fr Below ltac:(lia) _ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start (function_body guestFn_frame_start) head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(reached_ripe_workspace input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(late_rooms_rmd head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:rmd_globals entry h x pad)by(unfold rmd_globals;rewrite G;exact RG).
assert(B:QiV.bodyof(strlit "pre_ripemd160")=function_body guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_rmd_older entry actual als art child _ (w2n hp) h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:table_writes_separate (QiV.bodyof b2R) handler a).
{ refine(blake_separated entry actual als art child a Code Enter A Fr Below ltac:(lia) HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (QiV.bodyof b2R,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval). }
destruct(after_hash_cases name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n sponge_frontier<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ ws_closed _ _ _ _ Cs (proj2(proj2(proj2 ws_order_checks))) ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,
reached (QiV.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail') z ->
exists ptr,heap_ptr_at z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(kzg_older_checked kzg_contract kzg_in entry actual als art child a (proj1 kzg_check) kzg_fall M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(bn_addmul_apart entry name actual als art child a InBn (proj1 M) Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (QiV.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval).
- exact(p256_older entry actual als art child a ws M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- destruct(initialized_precompile_heap_and_sponge input ctxt s0 k p entry D Caller Mark)as(_ & Layout).
exact(recovery_older entry actual als art child a ws Layout FrontA M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- refine(pairing_older entry actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(initialized_bn_workspaces input ctxt s0 k p entry D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root p entry)
(call_child p entry _ actual _ als art Called Enter)) VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ MemberH) _ _ _ _ Cs (K _ MemberH) ToHead));exact Header. }
refine(modexp_older entry actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros key span v [Eq|[]] V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold apart_span;lia. }
assert(Full:table_writes_separate (QiV.bodyof name) handler a).
{ refine(closed_above entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (QiV.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval).
Qed.

Import Qiq QazB QcTM Qa0T QY QT Qah Qap QZ Qjp Qak QbS QQ Qab Qa8F Qaf QJ QbE Qaa QN QG Qlm Qad.
Lemma fork_startup_word input ctxt s0 k op h en t ev rec tail root stack ws hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call (set_clock k s0) (function_body(opcode_decl op)) h ->
(op=244 \/op=250) ->
reached (function_body(opcode_decl op)) h begin_generic en ->
child_entry en t ev rec tail root stack ->
installed_key_before (set_clock k s0) ws ->digit_workspace_before (set_clock k s0) ws ->w2n sponge_frontier<=w2n ws ->
heap_ptr_at en hp ->w2n hp<=scratchStart ->
forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros D Site Op Path (entry & last & child & cr & cm & out & At & Run & Back & Active & Cur &
Fr & Lo & Gap & _ & _ & Ptr & Q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Low)
Key Digits Front Heap Hi a Above Below.
rewrite(f_equal fst Back:memory t=memory last),<-(Low a ltac:(lia)).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(installed_frame_words input ctxt s0 k _ _ _ (strlit "evm_empty") D Root (or_introl eq_refl))as Empty.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).

assert(Hp:heap_ptr_at entry hp)by(unfold heap_ptr_at;rewrite Keys;[exact Heap|left;reflexivity]).
pose proof(fork_interval_word input ctxt s0 k (opcode_decl op) h entry child ws hp a
D Site Kind Reach Active Fr Front Key Digits Hp Hi Above Below)as Keep.
assert(Link:load_table(memory entry)child 112=cm).
{ unfold load_table;unfold gas_cell in Ptr;rewrite Ptr;reflexivity. }
refine(quiet_start_word_at entry last child cr out a (path_mapped _ _ _ _ M Root)
Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base & Fit & _);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qdr1.

Module Qdr2.
Import Qdr1 QaXR QaFJ QcAP.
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
Import QFS Qbax Qaow QbpD Qt9 QcBk QaS QbO.
Import QmQ QaOc QazB QaOb Qbh6 QSh QbhN Qaho QBX QPO QbdS Qa8N QbHH QbCX Qa8O QbQy Qbkf QVJ QbvF QU5 QaGn QaBg Q3a Qapv Qb3K Q5E Qrq Q0E Qbch QaJ0 QbRc QaBh QaFO QgR Qas QY QT Qdo Qap QaU Qbf Qbg Qdm QaK Qjp Qak Qts QaE QpV QbC Qks QQ QcW Qab Qte Qai Qp7 QJ Qac Qag QmM QMK Qaa QN QG Qaz Qlm Qgz Qax.
Import QbpC QcBl QbCW Qbzi Qbsf QaxX Qh6 QcA QaY Qae Qad.
Import alignment.
Import Parameters.
Import QcVh Qb3P QcmM QcAE Qa0T QcAI QpX QZ.
Import QawR QaLr.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_catalog_push cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=244 \/op=250) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n sponge_frontier<=w2n pl ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
w2n pl+64<=w2n bs ->input_floor_before start pl ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
(forall h pre result,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(started_prefix(function_body(opcode_decl op)),h)=(result,pre) ->
launch_flow result ->G pre) ->G t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (_ & Marks & _)
Layout SP (stop & Hstop & Al & Lim) G PL Input Low O BA FB Pre.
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
refine(launch_catalog_dispatch head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
Ms ltac:(tauto) Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(quiet_catalog_exit s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit
input ctxt s0 k sys lower h y (opcode_decl op) r ev rec kb D Root
(reached_trans _ _ _ _ _ _ Site Hit) U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X) Layout (ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)) (fun pre result=>Pre h pre result Hit Eq) _).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Gpre (value & Result) ReturnFrame.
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
pose proof(launch_builder_keys en mid _ Men Launch)as Keys.
pose proof LayoutPre as(w & q & items & _ & PW & _ & _ & Cache & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:heap_ptr_at mid stop).
{ change(heap_ptr_at(state_frame mid)stop);rewrite <-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(child_heap_growth en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
assert(Keep:forall p,w2n pl<=w2n p ->w2n p+8<=w2n top ->memory mid p=memory pre p).
{ intros p Above Below.
rewrite(f_equal fst Data:memory pre=memory en).
exact(payload_startup input ctxt s0 k op h en mid ev rec tail root stack pl top
D GlobalHit Op Reach Entry Input SP He HighTop p Above Below). }
pose proof Cache as(_ & _ & _ & ptr & _ & _ & _ & (Hptr & _ & _ & AboveTx & _ & _ & _ & FirstTop & _) & _).
unfold heap_ptr_at in Hptr;rewrite Htop in Hptr;injection Hptr as <-.
pose proof(w2n_lt top).
destruct Cache as(_ & _ & _ & hpC & oldC & freshC & warmC & Runtime & _).
refine(runtime_root_world head pre mid top stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
(mapped_preserved _ _ _ _ Prefix(path_mapped _ _ _ _ M GlobalHit)) Htop Hz Al (conj Growth Lim) _ _ _ Before ltac:(lia) Low O BA FB _ _ (ex_intro _ hpC (ex_intro _ oldC (ex_intro _ freshC (ex_intro _ warmC Runtime)))) Gpre).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros;apply Keep;lia.
- intros watcha [watchEarly|(watchSmall & watchBound & watchFront & watchWork & _)].
+ destruct watchEarly as[<-|[<-|[<-|[<-|[]]]]];apply Keep;rewrite frame_slot_offset by lia;lia.
+ destruct(proj1(system_workspace_order input ctxt s0 k sys driver head watcha D Root Path) watchWork)as(Dig & KeyA).
rewrite(f_equal fst Data:memory pre=memory en).
exact(fork_startup_word input ctxt s0 k op h en mid ev rec tail root stack watcha top
D GlobalHit Op Reach Entry KeyA Dig watchFront He HighTop watcha (N.le_refl _) ltac:(lia)).
Qed.
End Qdr2.

Module Qdr3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QK8 QbL6 QbHe Q6E Q8Y QPO Qakw Q9W Qa3c Qat8 QaMD Qa8O QU5 QaGn QaxE Q7m QatT QaSY Q5E Qap3 Qbh7 Qrq Q0E QaKJ Qas QY QT Qky QYw QRU Qdo Qaq Qb5 Qct QaE QlI QbC Qtl Qeg Qks QQ QeK QjJ Qab Qan QJ Qac Qag QmM QN QG QwA Qao Qaf8 QakQ Qax Qa6.
Import QbHK Qa4 QaK QcTQ QmN QpX QVz.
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

Lemma quiet_catalog head cell dir floor packet stop start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached QG.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qdo.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Q:=operand_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\Q x in
w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->
(forall site args x p ls rt v z,mapped x ->placed_frame_buffer x ev ->guest_arenas x ->
executing_stack_state x ev rec ->calls_here site(strlit "extend_memory")args ->reached QG.entry_call start site x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(v,z) ->finish_or_error v ->G x ->G z) ->
(forall args x p ls rt v z,mapped x ->frame_record ev ->active_child x ev ->
root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
setup_key (set_locals ls(dec_clock x)) ev ->G x ->G z) ->
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\(Layout x ->Layout z)) ->
Tables s ->Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
LayoutS Init Safe Price G0 Q0 Layout PL FL O BA FB Gs Expand Warm Lookup Seed.
pose proof(operand_catalog_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(operand_catalog_seed head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>Layout x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 ((Lx & Qx) & T);exact(conj(conj(refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(ShiftQ x z (proj1 D0) Qx))(Move x z D0 T)). }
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
3:{ split;[exact(expand_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2 Lx) CellX (proj1 Lx0))|].
exact(SeedQ z (mapped_preserved _ _ _ _ Body Mx)
(Expand site' args x p ls rt v z Mx Bf Ga (proj1(proj2 Wa0)) Hc Root Enter Body Good (HereQ x (proj2 Lx0)))). }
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
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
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
3:{ split;[exact(warm_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key (proj1 Lx0))|].
exact(SeedQ z (mapped_preserved _ _ _ _ Body Mx)
(Warm args x p ls rt val z Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Enter Body Key (HereQ x (proj2 Lx0)))). }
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
refine(mapped_price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\Layout y) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E D B (Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ split;[|refine(ShiftQ u y _ (proj2 Su))].
2:{ refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
refine(refund_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory u y _) (proj1 Su)).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Mu My Fresh (Lu & Ru & Su);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(fresh_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh (proj1 Su))|
exact(fresh_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop start u y address lo kb Mu My Fresh PL Before ltac:(lia) FL O BA FB (proj1 Su) (proj2 Su))]].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(Pass (conj(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl (proj1 Lx0)) (ShiftQ x en (conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) (proj2 Lx0)))))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(conj(storage_layout_frame start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)(SeedQ h Mh (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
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
End Qdr3.

Module Qdr4.
Import Qcb QcJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9W Qa8O QcAJ QcmC Qaq Qct QbC Qks Qac Qax.
Import QPO QU5 QaGn QbLO Qrq Q0E Qas QT Qky Qdo Qap Qak QaE QGJ QQ Qa7 QjJ Qab Qai Qan QJ QaY QmM Qaa QN QG Qaz Qao.
Import QmN QpX Qdr3 QcAL QcAM QcTR QbHK QdJ.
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

Lemma quiet_catalog_prefix head cell dir floor packet stop input ctxt s0 k sys lower h pre f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qdo.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed SP Nib OriginHead PL O BA Low FB Gs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(quiet_priced_sites s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init (proj1 Seed))as Pricing.
assert(Q:operand_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ refine(proj2(proj2(proj2(quiet_catalog s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop start h pre f0 r ev rec kb Kind (reached_trans _ _ _ _ _ _ Sys Hit) H Exec Flow
Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing PL Low O BA FB Gs _ _ _ Seed)))).
- intros site args x p ls rt v z Map Bf Ga Sx Here Path.
exact(setup_expand_catalog head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site args p ls rt v
(proj1 M) Path Here Map Fr Gap Sx Bf Ga).
- intros args x p ls rt v z.
exact(setup_warm_catalog head x z ev args p ls rt v bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop
Before Low ltac:(lia) ltac:(lia)).
- intros site args x p ls rt v z Sx Handles Here At Enter Run Key.
destruct(record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap Sx Handles Here At Enter Run Key)as(Rec & Pass).
split;[exact Rec|intros (Lay & Cat);split;[exact(Pass Lay)|]].
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Hit At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as Map.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Map)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM & C & Idx).
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.

apply(operand_catalog_seed head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z (mapped_preserved _ _ _ _ Run Map)).
exact(ext_code_catalog_key input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After SP Nib OriginHead PL O BA Low
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl
(operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Cat))
RM C Idx Order Addr Mode Run). }
exact(operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q).
Qed.
End Loss.
End Qdr4.

Module QcVi.
Import QjM.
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
Import QFS Qbax Qaow QbpD Qt9 QcBk QaS QbO.
Import QmQ QaOc QazB QaOb Qbh6 QSh QbhN Qaho QBX QPO QbdS Qa8N QbHH QbCX Qa8O QbQy Qbkf QVJ QbvF QU5 QaGn QaBg Q3a Qapv Qb3K Q5E Qrq Q0E Qbch QaJ0 QbRc QaBh QaFO QgR Qas QY QT Qdo Qap QaU Qbf Qbg Qdm QaK Qjp Qak Qts QaE QpV QbC Qks QQ QcW Qab Qte Qai Qp7 QJ Qac Qag QmM QMK Qaa QN QG Qaz Qlm Qgz Qax.
Import QbpC QcBl QbCW Qbzi Qbsf QaxX Qh6 QcA QaY Qae Qad.
Import alignment.
Import Parameters.
Import QcVh Qb3P QcmM QcAE Qa0T QcAI QpX QZ.
Import Qdr2 Qdr4 QdJ.
Import QawR QaLr.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_catalog_closed cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=244 \/op=250) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n sponge_frontier<=w2n pl ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
w2n pl+64<=w2n bs ->input_floor_before start pl ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
input_nibble_order start pl ->G s ->G t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read
Layout SP Heap G PL Input Low O BA FB Nib Gs.
refine(quiet_catalog_push cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP Heap PL Input Low O BA FB _).
destruct Orders as(_ & Fields);destruct Read as(_ & Marks & _).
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
intros h pre result Hit Eq Run Flow.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
exact(quiet_catalog_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet limit input ctxt s0 k sys lower h pre (opcode_decl op) result ev rec kb D Root
(reached_trans _ _ _ _ _ _ Site Hit) U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X) Layout (ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)) SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Root Path) PL O BA Low FB Gs).
Qed.
End QcVi.

Module QcVj.
Import Qcb QcJ.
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
Import Qa3e Qbzj QbmZ Qa0N QbjY Qac1 QbvV QbjZ QjH QbmY Qa7g QbdT Qbkg Qbzk QbC7 Qbj0 Qbh8 QbpB QaaH Qaho Qahp QbC8 Qbce Qjm QaxE Qrq Qas QY QT QU Qav Qi0 Qdo QnM Qap QaU QZ QbL Qaq Qdm QaK Qjp QaE Qa4 QauG QbU QbC QQ Qa7 QcW QbO Qab Qai QeI QJ Qac Qaa QN Qhr QG Qaz Qku.
Import QpX Qccd Qcce QcAW QcmP Qccf Qccg QcmQ QcmR Qcch QcAX QbMa Qah Qby Qd4 QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_catalog_warm head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->creation_open_catalog_case head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_catalog_case head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold creation_catalog_case.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs (tail & root & stack & Chain & Nest) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit) Gpre.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(creation_sender_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP)as Fresh.
pose proof(creation_sender_catalog s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh0.
assert(Closed:forallb(Qah.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true)
by(vm_compute;reflexivity).
assert(Ck:keeps_key(builder_index_name true)after_builder_name(creation_body second)=true)
by(destruct second;vm_compute;reflexivity).
assert(Index:forall q v,reached(creation_body second)h q v ->
FLOOKUP(globals y)(builder_index_name true)=FLOOKUP(globals v)(builder_index_name true)).
{ intros q v Reach;exact(eq_trans(run_keeps_key _ _ Closed (creation_body second,h) (proj1 Mh0) Ck _ _ Run)
(eq_sym(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1 Mh0) Ck Reach)))). }
pose proof(reached_trans _ _ _ _ _ _ At0 Post)as ToPost.
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(insufficient_refund_path _ _ ev rec o Mp Fr Sep (proj1(proj2(proj1(proj1 LivePost)))) Flow Tail)as[(Refund & Steps)|Warm].
- assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St & Back).
split;[exact(refund_catalog head _ y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
Mp Gpost Back (Index _ _ ToPost))|].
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
pose proof(reach_alive_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(reach_warm_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey (Transfer ca Safe) LivePost Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Fresh Warm ltac:(lia) ltac:(lia) Gpost) PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead)as Alive.
destruct(reach_deploy_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v & Lv & Sv & Gv & ToV & Rec & Handles & Reject & Path & _)|Deploy].
{ assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St & Back).
split;[exact(refund_catalog head v y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
(path_mapped _ _ _ _ Mp ToV) Gv Back (Index _ _ (reached_trans _ _ _ _ _ _ ToPost ToV)))|].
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
pose proof(reach_checks_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead)as Checks.
pose proof(reach_collision_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks PL ltac:(lia) BA ltac:(lia) FB SP Nib OriginHead)as Collision.
pose proof(reach_nonce_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(reach_catalog_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site (reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)
as(hit & entry & after & stop & sender & Gaft & _ & LiveU & Band & Slots & Held & Tables & St & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(collision_refund after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(collision_refund_path after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y after stop ev rec r Me Fr Sep F Out (eq_trans Exit Final) Rf Pf)as(Sy & Back).
split;[exact(refund_catalog head after y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
Ma Gaft Back (Index _ _ (reached_trans _ _ _ _ _ _ ToPost NextA)))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log (BuilderKeyBuffer buf) RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->gas_cell after ev i=gas_cell entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(creation_exit_run _ _ _ _ _ _ _ Out Body (eq_trans Exit Final))
(reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA)) RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step Gaft).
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
End QcVj.

Module QcVk.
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
Import QccC QbvN QFm Qatj QBX QpX QmN QgR Qas QjL Qg1 QU Qij Qc2 QpT QUJ Qbf QbM Qb4 QbB QaS QcW QJ Qac QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qcni QVJ QbyO Qasr Q8G Qc6 Qdm QaK QY.
Import QbRr Qrq.
Section Finish.
Local Abbreviation F:=HostMemory.HostMemory.
Context (head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.

Let Live:=beacon_live (F:=F) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Definition returning_creation_sites (start:state 64 F) (x y:state 64 F):Prop:=
forall ep,evaluate(Qg1.epilogue_call,x)=(None,ep) ->
(G ep ->Live ep ->epilogue_protected x ep ->eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select x child_arm ep ->evaluate(child_arm,ep)=(None,y) ->
banked_buffer_head start y ->
(exists next,Qb4.driver_prefix head next /\enters_loop frame_guard next=true /\
state_frame next=state_frame y /\clock next=clock y /\
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) next) ->
forall en,state_frame en=state_frame ep ->reached child_arm ep Qc2.finish_body en ->G en ->Live en ->epilogue_protected x en ->
forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell en rec 16=panSem.Word(n2w 2) ->
(forall z rv,evaluate(Qc2.finish_body,en)=(Some(panSem.Return rv),z) ->state_frame y=state_frame z ->
(G z /\live_post bs pl rows n bo arr tx log buf msg fence first packet address en z)) /\
(forall z exn,evaluate(Qc2.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->
finish_push_room en \/(G z /\live_post bs pl rows n bo arr tx log buf msg fence first packet address en z))).


Lemma creation_sites_sound start x y:
readable_launcher bs tx msg fence first x ->
beacon_reads x bs tx msg ->(forall ev,active_child x ev ->child_message_links x ev msg) ->
returning_creation_sites start x y ->
returning_sites head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y.
Proof.
intros (_ & _ & Saved & _) Reads Links Sites ep Epi Ge Le Prot Kind At Arm By Next en Eq Hit Gen Len Pen.
specialize(Sites ep Epi Ge Le Prot Kind At Arm By Next en Eq Hit Gen Len Pen).
assert(Parent:parent_fields bs tx msg fence first x).
{ refine(conj Reads(conj Links _)).
intros child rec parent prev kind message rest Chain Link Ty.
exact(proj1(Saved rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _ ((parent,prev)::rest)%list(conj Chain(or_introl eq_refl))))))). }
split.
- intros z rv R Z;right;right;split;[exact Parent|].
intros rec K V;exact(proj1(Sites rec K V) z rv R Z).
- intros z exn R;destruct(classic(finish_push_room en))as[Room|No];[now left|].
right;right;right;split;[exact Parent|].
intros rec K V;destruct(proj2(Sites rec K V) z exn R)as[Room|Post];[contradiction|exact Post].
Qed.

Lemma creation_sites_of_storage start kb x y:
storage_creation_exit start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y ->
returning_creation_sites start x y.
Proof.
intros Exit ep Epi Ge Le Prot Kind At Arm By Next en Eq Hit Gen Len Pen rec K V.
specialize(Exit ep en).
assert(Post:forall z result,((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
evaluate(Qc2.finish_body,en)=(Some result,z) ->G z /\Live z).
{ intros z result Flow Run.
destruct(Exit z result Epi Kind At Arm Eq Hit Flow Run rec K V)as((ws & item & items & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Floor) & Gz).
split;[exact Gz|exists prior;split;[exists rn,items;exact State|exact Floor]]. }
split.
- intros z rv R Z;destruct(Post z _ (or_introl(ex_intro _ rv eq_refl)) R)as(A & B);exact(conj A(or_introl B)).
- intros z exn R;destruct(Post z _ (or_intror(ex_intro _ exn eq_refl)) R)as(A & B);right;exact(conj A(or_introl B)).
Qed.

Lemma returning_sites_of_prefix start x y:
(forall z, Qb4.driver_prefix head z ->enters_loop frame_guard z=true ->G z /\Live z) ->
returning_sites head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y.
Proof.
intros Prefix ep Epi Ge Le Prot Kind At Arm By (z & Trace & On & Eq & _) en Same Hit Gen Len Pen.
destruct(Prefix z Trace On)as(Gz & Lz).
assert(Post:G y /\Live y).
{ exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z y (eq_sym Eq) Gz)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) z y (eq_sym Eq) Lz)). }
split;[intros;now left|intros;right;now left].
Qed.
End Finish.
End QcVk.

Module QcVl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QFS QaZA QWV QWr QS1 Qt9 QrB Qbzr QnJ QWu QT Qap QbM QaE Qb4 QbB QaS QdL QbO Qai QJ Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Theorem packet_successor start head bs pl rows n bo arr tx log buf address msg fence first lo lower input ctxt s0 k sys cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n sponge_frontier<=w2n bs ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
(forall x,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo) ->
packet_at_cut start head cut bs pl rows n bo arr tx log buf address msg fence first lo ->
packet_writer_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Decl Equal main Sys Path TimeSys U P After Before KeyGap Sponge Le EarlierAt Past Good Pack.
pose proof(packet_at_cut_sound start head cut bs pl rows n bo arr tx log buf address msg fence first lo Good Pack)as Packet.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
- intros x y j Prefix On Eval Active Time Head Bank Work Pending.
destruct(N.eq_dec(clock y)cut)as[Eq|Gt].
2:{ destruct(EarlierAt y (Qb4.prefix_next head x y Prefix On Eval) Active ltac:(lia))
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
Qed.
End QcVl.

Module QcBI.
Import Qt6.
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
Import Qaw QaGo QaEu Qati QpX Qdd QmN QEV QaCM QaN5 Qas Qwj Qf8 Qc6 QY QT Qvq Qqf QcP Qsc QsQ Qxe QpG Qaq QaE Qzx QQ Qa7 QgW Qat QaB Qac QbE Qhu QaH QN Qar Qaz Qbv Qzn QaJ Qph QaX Qau.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

 
Import QPf.
Lemma storage_warm_packet {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a b prior kbuf address lo items v:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
216<=w2n bs ->mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G c ->R c ->evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
packet_reservations c t bs tx msg fence first sel.
Proof.
intros builder G R Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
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
assert(Ge:G e).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(rows_frame_step z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(gas_cell e msg 160=Word(table_address b))in Field.
pose proof Ge as(_ & (WarmOrder & _) & _).
pose proof(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
assert(Q:supported_set_key(table_address b)(array_order(table_arrays_at b))(array_capacity(table_arrays_at b))
(block_key_address bs)hp(table_bytes b)).
{ destruct WarmOrder as(A & B).
unfold load_table in B;unfold gas_cell in Field;rewrite Field in B.
change(w2n(load_table(memory e)msg 152)+88<=w2n(table_address b))in B.
left;left;rewrite Wb0;lia. }
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
assert(Pre:preserves_reservations c e bs tx msg fence first).
{ refine(buffer_reservations c e (n2w 88) bs pl rows n bo arr tx log builder msg fence first Rx
(N.le_refl 88) _ Order G1 D1 B1 (fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(packet_reservations_trans c e _ bs tx msg fence first sel (packet_reservations_low c e _ _ _ _ _ _ Pre _) _).
{ intros ptr LoP _;apply U1;right;lia. }
refine(packet_reservations_trans e u2 _ bs tx msg fence first sel _ (packet_reservations_frame u2 _ bs tx msg fence first sel Final)).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations e bs tx msg fence first base X Re RX)as Tables.

assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(warm_set_owned e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables
(or_intror Field) Tb2 Hp Q T K V Run2)as(Post & Keep & _).
split;[exact(runtime_table_restriction u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc (or_intror Hit) Cell).
Qed.
End QcBI.

Module Qdr5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaGo QVz QpX Qdd QaCL QmN QaZn QaDk QEV Qan6 Qbsg Qas QT QaW Qqf QsQ Qvo QpG QZ Qaq Qlb QaE Qeg QQ Qa7 Qa8 Qab QhI Qan QJ QN Qa9 Qaz Qbv Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Import QPf QcBI.
Theorem sload_prelude_packet {F} sel(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site f args ->before_storage_calls f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
G x ->R x ->
packet_reservations x y bs tx msg fence first sel.
Proof.
intros builder G R M Links Ev Fr Kb K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold before_storage_calls in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
apply(packet_reservations_trans x c y bs tx msg fence first sel (packet_reservations_frame x c bs tx msg fence first sel eq_refl)).
exact(storage_warm_packet sel head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a' b' prior kbuf address lo items v ltac:(lia) Mx Fr Ex Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Run). }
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
- pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame c y v(block_key_address bs)C Sx ltac:(pose proof(w2n_lt log);lia) Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En Qvo.charge_lookup)as ->.
destruct(charge_gas_frame c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with (w2n heap_limit) in Start.
intros u H;apply W;intros ->;rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(packet_reservations_low x y bs tx msg fence first sel _ _).
2:{ intros u High End;pose proof RM as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
destruct W as[Heap|[Key|Block]];[apply Heap;exact End|apply Key;right;lia|apply Block;right;lia]. }
refine(buffer_reservations x y kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _).
intros u End A H;destruct W as[Heap|[Key|Block]];auto.
Qed.
End Qdr5.

Module Qcnk.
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
Import asm.
Import Qaw QaGo QaCN QQY QkH QaEu QaZh QaNl QbhD Qati QpX QaOZ Qbat QaaG Qdd QmN QaKD QEV QbmA QaPS QaCM QaQS Qa62 QbCQ Qaj3 QaJU QaO3 Qas QY QT Qvq QU Qba QjZ QcP Qsc Qoa QnM QsQ Qap QpG Qaq Qlb QaE QxD QQ Qa7 Qab Qbd Qcu QJ Qac Qhu Qarl QN Qam Qar Qa9 Qaz Qbv Qzn QE2 QasJ Qad Qb0 Qau Q6h Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qdp Qaw QfB QaNl QaXV QpX Qbat Qdd QmN Qa62 QaO3 Qas QY QT QU QjZ QpG QaE QQ Qa7 Qtp Qac Qhu QN Qar Qaz QE2 QaJ Qad Qbe QaR Qb0.
Import QPf.
Theorem readable_storage_block_packet {F} sel(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->readable_block s bs key ->
G s ->R s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
packet_reservations s t bs tx msg fence first sel.
Proof.
intros builder G R M After Ready Before Rows K Run X Rx.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(join_reservations s bs tx msg fence first base X RM Rx)as Tables.

assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).


pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
destruct(readable_block_target s bs key hp H A Ready)as(tab & Slot & Target).
destruct(returning_block_mark s t bs tab result (proj1 M) Bsg Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en bs 72=Word tab)by(change(gas_cell(state_frame en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & Rq & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj Rq(conj(truncate_row_frame s en h r Entry Row)Q)). }
destruct(mark_tables en fin bs tx msg fence first tab key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (linked_mark_support en O tab key TargetE) T Key V Body)as(Final & Protected & _).
pose proof(runtime_tables_frame fin t bs tx msg fence first O Exit Final)as Own.
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun b len P=>or_intror P) Own)|].
intros ptr size loc Hit _ _ Cell.
rewrite(f_equal (@memory _ _) Exit:memory t=memory fin),<-(f_equal (@memory _ _) Entry:memory en=memory s).
exact(Protected ptr size loc (or_intror Hit) Cell).
Qed.

Theorem storage_mark_packet {F} sel(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
G s ->R s ->has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
packet_reservations s t bs tx msg fence first sel.
Proof.
intros builder G R M After Order Before Rows K Run X Rx.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(join_reservations s bs tx msg fence first base X RM Rx)as Tables.

assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(tab:=table_address item).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx tab key (proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 24=Word tab)by(change(gas_cell(state_frame en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:mark_slot en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:supported_mark en O tab key).
{ exact(storage_mark_support head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE (or_introl(or_introl Reg)) Order). }
destruct(mark_tables en fin bs tx msg fence first tab key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) Mark Q T Key V Body)as(Final & Protected & _).
pose proof(runtime_tables_frame fin t bs tx msg fence first O Exit Final)as Own.
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun b len P=>or_intror P) Own)|].
intros ptr size loc Hit _ _ Cell.
rewrite(f_equal (@memory _ _) Exit:memory t=memory fin),<-(f_equal (@memory _ _) Entry:memory en=memory s).
exact(Protected ptr size loc (or_intror Hit) Cell).
Qed.
End Qcnk.

Module Qdr6.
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
Import asm.
Import Qaw QaGo QaCN QQY QkH QaEu QaZh QaNl QbhD Qati QpX QaOZ Qbat QaaG Qdd QmN QaKD QEV QbmA QaPS QaCM QaQS Qa62 QbCQ Qaj3 QaJU QaO3 Qas QY QT Qvq QU Qba QjZ QcP Qsc Qoa QnM QsQ Qap QpG Qaq Qlb QaE QxD QQ Qa7 Qab Qbd Qcu QJ Qac Qhu Qarl QN Qam Qar Qa9 Qaz Qbv Qzn QE2 QasJ Qad Qb0 Qau Q6h Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import QPf Qcnk Qa7c.
Theorem readable_storage_prefix_packet {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n sponge_frontier<=w2n pl ->mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
packet_reservations c mid bs tx msg fence first sel /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
assert(Pre:preserves_reservations c x1 bs tx msg fence first).
{ pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
refine(buffer_reservations c x1 (n2w 88) bs pl rows n bo arr tx log builder msg fence first Rc0
(N.le_refl 88) _ Order G1 D1 B1 (fun a _ _ W=>U1 a W)).
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia. }
refine(packet_reservations_trans c x1 mid bs tx msg fence first sel (packet_reservations_low c x1 _ _ _ _ _ _ Pre _) _).
{ intros a Lo _;apply U1;right;pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _);lia. }
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
refine(storage_mark_packet sel head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _ (bind_same _ _ _) Mark).
apply(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).

- split.
+ destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
+ split.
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
* pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
* refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _ (bind_same _ _ _) Mark).
apply(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End Qdr6.

Module QcBJ.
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
Import QpX Qasr QaEr QbrS Qa3 Qas QT Qav QbGF QaHm QG5 Qap QpG Qak QaE QQ Qcb Qab Qai QRI QJ QhW Qcg Qaa QN Qam QG QaKB QaeH QaJ Qad.
Import QY QZ Qavh.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QcA QaNm Qde Qar QaQ QjM QdJ.

 
Theorem witness_packet_word input ctxt s0 k sys s t bs pl tx msg fence first ws item lower ret
(X:word 64->N->Prop) owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->input_nibble_order start pl ->
witness_cache_after_workspaces start ws ->live_cache s ws item ->apart_from X item ->
runtime_tables_owning s bs tx msg fence first owns ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
forall b len x,X b len ->owns b len ->w2n msg+176<=w2n b ->contained_word b len x ->memory t x=memory s x.
Proof.
intros D start Sys At U P SP PL Order Work (hp & H & _ & Limit & _ & Ready) Gap
(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
Run Time b len x Region Own Above Cell.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark s D Sys At)as Eq.
pose proof(Order nib Nib)as Low.
pose proof Cell as(L & _).
refine(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp x lower X D Sys At U P H Limit
(eq_trans Eq Nib) ltac:(lia) ltac:(lia) _ _ Run Time).
- exists b,len;exact(conj Region(conj Cell(Bounds b len Own))).
- refine(cache_sites_from_owned_storage input ctxt s0 k sys s hp ws item lower X D Sys At U P H Limit Work Ready Gap _).
rewrite Run;exact Time.
Qed.
End QcBJ.

Module QcBK.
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
Import QQY QkH QpX QaaG Qa7c Qa7b Qdd QmN QEV Q0D Qaj3 Qa63 QaEr QbHo Qas QT QU Qap QpG QaE QjM QQ Qa7 Qab Qai QRI QfE QJ Qde Qac Qaa QN Qa9 QG Qaz QaNm Qbv QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import QPf Qcnk Qdr6 QcBJ Qar.
Theorem readable_storage_read_packet {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n sponge_frontier<=w2n pl ->mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->
(forall before last,reached read_storage_body c after_storage_mark before ->has_word before(strlit "addr")addr ->
cache_prefix before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->packet_reservations before last bs tx msg fence first sel) ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->packet_reservations c t bs tx msg fence first sel.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(readable_storage_prefix_packet sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid & last & L & End & Close & Prefix & A & Km & Cm & Gm & Rm).
apply(packet_reservations_trans c mid t bs tx msg fence first sel Prefix).
refine(packet_reservations_trans mid last t bs tx msg fence first sel _ (packet_reservations_frame last t bs tx msg fence first sel Close)).
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(storage_read_split read_storage_body c mid last addr v Visit (proj1(path_mapped _ _ _ _ M Visit)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(packet_reservations_frame mid last bs tx msg fence first sel Frame).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame mid mark bs addr Entry Km) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(packet_reservations_trans mid mark last bs tx msg fence first sel (packet_reservations_frame mid mark bs tx msg fence first sel Entry)).
apply(packet_reservations_trans mark marked last bs tx msg fence first sel
(readable_storage_block_packet sel head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame mid mark bs addr Entry Km) Gk Rk K Write)).
apply(packet_reservations_trans marked before last bs tx msg fence first sel (packet_reservations_frame marked before bs tx msg fence first sel Next)).
refine(packet_reservations_trans before done_ last bs tx msg fence first sel _ (packet_reservations_frame done_ last bs tx msg fence first sel Exit)).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(cache_frame_eq mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(readable_block_frame mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
apply(Witness before done_ AtWitness Ab (cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gb Rb Read).
assert(Bound:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.

Theorem readable_get_storage_packet sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys read_storage_body c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->apart_from sel item ->packet_reservations c t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Apart.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(readable_storage_read_packet sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
Sponge (path_mapped _ _ _ _ Map Root) Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
intros X RX;split.
2:{ intros b len x Own I High Cell.
exact(witness_packet_word input ctxt s0 k sys before last bs pl tx msg fence first ws item lower v sel X D Sys Visit U P Sponge PL Order Work (proj1 Cb) Apart RX Read End b len x I Own High Cell). }
refine(storage_witness_reservations input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) _ Read End X RX).
- destruct KeyOrd;lia.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QcBK.

Module QcVm.
Import QaJT Q8F QjM.
Import Qcb QcJ Qar QaEr.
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
Import Qhp QdV Qbp QaGo QaRP QQY QkH QaEu Qapd QJf QQo QVz QaO4 QpX QAg QaaG QbLK Qby9 Qdd QmN Qazz QaZn QaIK QaFM QbWm Qbo5 QEV Q0D Qan6 Qa1U QaTP QaTO QaSU QaTN Qke Qas QY QT Qah QaW QU QL1 QiE Qij QMJ Qazj QaxS Qap QpG QaU Qaq Qts QaE Q7W Qa4 Qeg QQ QcZ Qa7 QPe QeK Qye Qab Qai QeM Qcu Qaf QcC Qan QJ QaY Qde Qag QaL0 Qaa Q0L QqI QN Qa9 QeP QG Qw3 Qaz Qbv Qad QdJ Qae.
Import QPf Qdr5 QcBK Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Theorem sload_get_packet sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->apart_from sel cache ->
G h ->R h ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->packet_reservations x t bs tx msg fence first sel /\G t /\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Apart Gh Rh At Here En Run Time.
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
split.
apply(packet_reservations_trans x c t bs tx msg fence first sel (packet_reservations_frame x c bs tx msg fence first sel eq_refl)).
exact(readable_get_storage_packet sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time Apart).
exact(readable_beacon_get_storage input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep HeadNib InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
Qed.

Local Example stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sload_packet_exit sel input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
storage_cache_gap bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->apart_from (storage_input_prefix pl) cache ->apart_from sel cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->aligned_stack h ev rec ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
packet_reservations h t bs tx msg fence first sel /\R t /\bank_words h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib InputGap Apart Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia) All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y=>packet_reservations h y bs tx msg fence first sel).
set(Q:=fun y=>LiveCache y /\G y /\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte (Hx & Gx & Rx).
split.
{ intros X RX;destruct(Hx X RX)as(RXx & Frame).
split;[|intros;rewrite(f_equal fst Eq:memory y=memory x);eapply Frame;eassumption].
refine(runtime_tables_heap_frame x y bs tx msg fence first X RXx Dom Byte _ _).
- intros;now rewrite(f_equal snd Eq:globals y=globals x).
- intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:operand_heap x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2(proj2 Post))Bank)). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move sload_allowed _ M sload_checked r t
(conj (packet_reservations_frame h h bs tx msg fence first sel eq_refl) (conj Gh Rh)) Run _).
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
split.
{ refine(packet_reservations_trans h x z bs tx msg fence first sel LiveX _).
refine(packet_reservations_low x z bs tx msg fence first sel _ (fun u _ H=>LowW u H)).
intros X Tx.
pose proof Tx as(hp & _ & _ & _ & Hp & A & Lim & _).
refine(owning_heap_frame x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
split.
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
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
apply(packet_reservations_trans h x z bs tx msg fence first sel LiveX).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(packet_reservations_low x z bs tx msg fence first sel _ _).
2:{ intros u High ExHi;apply Words;right;lia. }
refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia) Order Gl Dom Byte _).
intros u _ I _;exact(Words u I).
- apply bool_decide_spec in Ch.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(sload_get_packet sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Apart Gh Rh Visit Here En Body ltac:(lia))as(Keep & Rest).
exact(conj(packet_reservations_trans h x z bs tx msg fence first sel LiveX Keep) Rest).
+ assert(Allowed:before_storage_calls f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(readable_sload_prelude_call head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx)as(_ & Gz & Rz & W & _ & Cp).
split;[|exact(conj Gz Rz)].
apply(packet_reservations_trans h x z bs tx msg fence first sel LiveX).
exact(sload_prelude_packet sel head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx).
Qed.

Theorem sload_dispatch_packet sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
storage_cache_gap bs pl bo tx log msg fence items cache ->cache_locations pl bs msg cache ->apart_from sel cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
packet_reservations s t bs tx msg fence first sel.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Apart Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcC.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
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
set(Post:=packet_reservations s t bs tx msg fence first sel).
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
destruct(sload_packet_exit sel input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep OriginHead InputGap Apart Gh Rh Gap Stack Frames Eval Good End)
as(Reserve & Ry & Bank).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words.
refine(packet_reservations_trans s h t bs tx msg fence first sel (packet_reservations_frame s h _ _ _ _ _ _ Eq) _).
refine(packet_reservations_trans h y t bs tx msg fence first sel Reserve _).
refine(packet_reservations_low y t bs tx msg fence first sel _ (fun u _ H=>Words u H)).
intros X RyX.

pose proof RyX as(top & _ & _ & _ & H & A & Lim & _).
refine(owning_heap_frame y t bs tx msg fence first X top top RyX _).
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim).
Qed.
End QcVm.

Module Qdr7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QlL QbCV QaTQ QaAp QS1 QQo QaNq Qamq QpX QaaG QVJ QbQM QbLL QbdN QOm Qby2 QbmF Q0D Qrq Qas QT QL1 QiN Qap Qq6 QamV QyY QdT QaU QaK QaE QpV QQ QcW Qo6 Qai QJ Qhl QaQ QN QG Qaz QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Import Qab Qaa QbRa Qbd5 QcVm QaJ0 Qdm QlI QqJ QiZ.
Theorem sload_packet_post input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
readable_launcher bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
current_chain s ev rec tail ->suspended_clear s msg ->placeP t ev rec l ->
rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target ((Res & Pack) & Clear & Capacity) Layout Chain Susp Place.
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & SlotSafe & Account).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.

destruct(initialized_sload_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)
as((_ & Obs) & _).
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls & Hand & Unt & Rx & Watch).
exact(initialized_sload_cell input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch). }
pose proof(chain_cache_gap s ev rec tail bs pl tx msg fence first ws cache Chain C (proj1 Prefix) Loc (Clear ev E) Susp)as CacheGap.
refine(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site)) Call N Hp X C _ _ Place Obs Keep).
- intros O0 R0;exists O0;split;[|auto].
exact(readable_sload_dispatch_reservations input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache initial cm target D M Base Sys Site Time U P Sponge Nib (or_intror Early) PL KeyGap After O BA Low
Fr Gap Align L Key (or_introl SlotSafe) Ptr Cell Account
Work Prefix Sep0 Loc Rows0 Before Fetch Call O0 R0).
- intros p q I base len Seg x CellX.
destruct C as(owns & Rt & Protect).
destruct(Protect p q I base len Seg)as(Hit & Above).
exact(proj2(sload_dispatch_packet (relocated_segment s p) input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache initial cm target D M Base Sys Site Time U P Sponge Nib HeadPath (or_intror Early) PL KeyGap After O BA Low
Fr Gap Align L Key (or_introl SlotSafe) Ptr Cell Account
Work Prefix Sep0 Loc (CacheGap p q I) Rows0 Before Fetch Call owns Rt) base len x Hit Seg Above CellX).
Qed.
End Qdr7.

Module Qcnl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QdV Qbp QJf QNL QQo Qbb1 QaDk QaQS Qbar Qaj3 Qan6 QaEs QHy QaLh QY QT Qah QaW QiE Qij Qsc QaXS QsQ QZ Qaq QKO Qlb Qa4 Qls Qeg QQ Qa7 QPe QeK QgC QeM Qan QJ QeY Qmg QN Qa9 Qaz Qbv Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qa6X QnM Qa9 Qan QeM QeK Qa4 Qaz Qbv Qa7 Qg9 QJ QT QQ QaH QaJ QN QaE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qa0G Qvo Qaq Qlb Qqy.


Import Qan6 QaRM QNL QJf QQo QeY Qmg QaLh Qbp QPe Qls Qag QbC.

Import QHy QiE QhB Qij QdV QZ QKO.


Import Qab QY Qaa QaEs QlI Qqt Qct QgK Qna Qel Qea Qao QaK QiD QdN.
Import ListNotations.
Import QaFM QcBH.
Lemma sload_place_record {F}(x z:state 64 F) ev rec l:
frame_record ev ->w2n rec+104<=w2n ev ->placeP x ev rec l /\placed_frame_buffer x ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,w2n rec<=w2n a ->memory z a=memory x a) ->
placeP z ev rec l /\placed_frame_buffer z ev.
Proof.
intros Fr Gap ((Live & Pl & Cell) & Buf) Keys Words.
pose proof(executing_stack_floor x ev rec Live)as Lo.
assert(Same:forall i,i<=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;unfold gas_cell;apply Words;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[exact(executing_stack_high_keys x z ev rec Fr Gap Keys (fun a K=>Words a ltac:(lia)) Live)|split].
+ intros base cap E D;rewrite Same in E,D by lia;exact(Pl base cap E D).
+ now rewrite Same by lia.
- apply(buffer_fields_transfer x z ev);[apply Keys;cbn;tauto|intros i I;apply Same;unfold buffer_offset in I;lia|exact Buf].
Qed.

Local Transparent guest_table.
Local Lemma storage_lookup_body:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Theorem sload_placement {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 l r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
aligned_stack h ev rec ->placeP h ev rec l /\placed_frame_buffer h ev ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
placeP t ev rec l /\placed_frame_buffer t ev.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Align Live Run Good.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames Align Run Good)as(_ & _ & Sites).
pose proof(All _ _ (reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(block_key_address bs)+52<=scratchStart)by(destruct Order;lia).
refine(checked_lexical_exit (function_body guestFn_op_sload) h (fun x=>placeP x ev rec l /\placed_frame_buffer x ev)
(fun x y H _ _ W=>tstore_place_data x y ev rec l H W) sload_allowed _ M sload_checked r t
Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Bank & Meter) En Body Flow.
split;[exact(placement_stack_writer _ h ev rec l M Fr Gap site f args Stack Here x b ls rt o z At Bank En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Bank))as(Ex & Cur & Empty & Sx).
unfold stack_effect in Stack;repeat rewrite orb_true_iff in Stack;destruct Stack as[[Slot|Pop]|Push].
+ exact(slot_buffer x z f args b ls rt ev o Slot Mx Ex En Body Meter).
+ apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
exact(pop_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Body Flow (buffer_data_transfer x _ ev eq_refl Meter)).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args b ls rt (proj1 Mx) En)as(-> & Width).
exact(push_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Sx Width Body Flow (buffer_data_transfer x _ ev eq_refl Meter)).
- intros x b ls rt o z At W (vs & A & L & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in L.
pose proof(arithmetic_reader_sound 8 f Ch vs b ls rt L(set_locals ls(dec_clock x)) z o C Body)as D.
exact(tstore_place_data x z ev rec l D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(storage_key_around guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(tstore_place_high x z ev rec l Fr Gap W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
apply(tstore_place_high x z ev rec l Fr Gap W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+ destruct(sload_site h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
apply(tstore_place_high x z ev rec l Fr Gap W).
-- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
-- exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(Sites site x At))as H.
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(storage_returns_scratch (set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(sload_place_record x z ev rec l Fr Gap W).
-- exact(read_frame_keys (set_locals ls(dec_clock x)) z _ C Body Scratch).
-- exact(storage_read_high (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first (w2n rec) v
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W)))
(read_frames_from_world (set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first (w2n rec)
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W))) H) Body).
Qed.
End Qcnl.

Module Qdr8.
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
Import QsJ QNL QQo QXu QRv QaIK QaTP QaSU Qij QaTO Qa1S QaTN QaFM QaDk QT Qah QhS QL1 QiE QMJ Qazj QaxS QkY QaU Qaq Qaso Qts Q7W Qa4 Qql Qeg QQ Qa7 QbO Qab Qaf QcC QJ Qaa Q0L QN QG QhV Qaz Qt4 Qbv.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Example sload_route:exists cost,dispatch_route(n2w 84)dispatcher=Some(cost,Some(nullary_leaf(strlit "op_sload"))).
Proof. vm_compute;eexists;reflexivity. Qed.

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
Import QsJ QsK QNL QXu QbdP Qas QGa QT Qnp QhS QiE Qap QkY QaU Qmd QaXX Qja Qa4 Qql QqJ QQ QcZ QcW QbO Qab Qai QaO QE9 QJ QmR Qaa QN Qqc QG QaF QhV Qt4 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Import QaEs QBi Qvo QAe Qsc QQo Qaq QaH Qbv Qaz QaE Qa7.

Import Qag Qac Qee Qjy QbfF QcBH QlI Qct Qya Qna QgK Qdo QqU QfH QY QZ.
Import Qcnl QOm.
Theorem sload_dispatch_placement {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first kb a b l:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
let h:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 84)))in
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
placeP s ev rec l /\placed_frame_buffer s ev ->placeP t ev rec l /\placed_frame_buffer t ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Order h All Frames Fetch Run Init.
assert(Fn:FLOOKUP guest_table(strlit "op_sload")=Some([],(function_body guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(n2w 84))=(r,z) ->finish_or_error r ->
placeP z ev rec l /\placed_frame_buffer z ev).
{ intros z r Step Good.
refine(nullary_catalog_dispatch (dispatch_entry s(n2w 84)) z _ _ _
(fun x=>placeP x ev rec l /\placed_frame_buffer x ev) r sload_route
(nullary_lookup _ _ Fn) eq_refl Ms _ _ Step Good).
- intros x y Eq;exact(tstore_place_data x y ev rec l Eq).
- intros y o Body Flow.
exact(sload_placement h y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b l o
Ms Ready (proj1(proj1(proj1 Live))) Fr Gap Kb Lo Hi All Order Frames Live Init Body Flow). }
split.
2:{ refine(proj2(buffered_handler_frame_call s t ev rec _ Fetch Ms Fr Gap (conj(proj1(proj1(proj1 Init)))(proj2 Init)) _ Run)).
intros z r Step Good;destruct(Action z r Step Good)as((St & _) & Buf);exact(conj(proj1 St)Buf). }
set(en:=dispatch_entry s(n2w 84)).
rename Ms into M;rename Run into Call.
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t (n2w 84) kk(proj1 M)Fetch Call W)as(z & j & Cost & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- exact(proj1(Action z _ Run Logic.I)).
- destruct(proj1(Action z _ Run eq_refl))as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Import Qai QaY Q8Q.

Import QkH QVH QaRP QaCL Qde Qac Qa9 Qan.
Import QcA Qam.
Theorem initialized_sload_placement input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
placeP s ev rec l /\placed_frame_buffer s ev ->placeP t ev rec l /\placed_frame_buffer t ev.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Run Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcC.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & _ & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "op_sload")=Some([],(function_body guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(local_nullary_body main sys s t _ _ _ sload_route Fn Path Fetch Ms Run)as Body.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 84)))).
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(get_from_cache_head start h bs pl rows n bo arr tx log builder msg fence first ev kb a b
Ms Ready (proj1(proj1(proj1 Live))) Fr Key ltac:(change sourceBase with 2701131776 in Low;lia) Hi (proj2(All _ _ Path)) Order Head)as Entry.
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
refine(sload_dispatch_placement s t ev rec bs pl rows n bo arr tx log builder msg fence first kb a b l
Ms Fr Gap Live R Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi Order _ Frames Fetch Run Init).
intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))).
Qed.
End Qdr8.

Module Qdr9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QlL QbCV QaTQ QaAp QS1 QQo QaNq Qamq QpX QaaG QVJ QbQM QbLL QbdN QOm Qby2 QbmF Q0D Qrq Qas QT QL1 QiN Qap Qq6 QamV QyY QdT QaU QaK QaE QpV QQ QcW Qo6 Qai QJ Qhl QaQ QN QG Qaz QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Import Qaa QbRa Qbd5 QcVm QaJ0 Qdm QlI QqJ QiZ.
Import QpG Qdr7 Qct Qdr8 Qab.
Theorem sload_packet_ready input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
readable_launcher bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
current_chain s ev rec tail ->suspended_clear s msg ->placed_frame_buffer s ev ->
(rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev) /\
forall items,floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
exists kept,floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo kept /\
forall q,List.In q kept ->List.In q items.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint
Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target Pack Layout Chain Susp Buf.
pose proof Joint as(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & SlotSafe & Account).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.

destruct(initialized_sload_placement input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower l
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call
(conj(conj(proj1 X)(proj2(proj2 X)))Buf))as(Place & BufT).
split.
- split;[|exact BufT].
exact(sload_packet_post input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target Pack Layout Chain Susp Place).
- intros old Rold.
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial old Rows0 Rold)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
destruct(readable_sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib HeadPath (or_intror Early) PL KeyGap After O BA Low
Fr Gap Align L Key (or_introl SlotSafe) Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(_ & _ & RowsT & _).
exists items;exact(conj RowsT(fun q I=>proj2(Both q I))).
Qed.
End Qdr9.

Module Qdsa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QpU QFS Qt9 QBX QGN QVJ QbmL QbWB QbWD QbWC QbCt Qrq Q0E QgR Qas QY QT Qap QaU Qfs Qbf QbM Qc5 Qaj QaK Qct Qak QeE Qts Qb4 QbB QQ QaS QdL Qab Qai QaO QrG QJ Qac Qaa QN QG QaF Qgz.
Import Qcb0 QcVc QrB QbLD QL1 Qav QEV QaE QaJ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import Ast.
Import ListNotations.

Import Qte Qaz Qdr9 QcTm QpX QmN QS1 QaBe QrB QVJ QaJ0 QbRr QpV QdJ.
Lemma sload_packet_iteration input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
lower<=edge ->edge<clock x ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
readable_launcher bs tx msg fence first x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
(1<clock x -> suspended_clear x msg) ->metered_head x ->
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cleanup_step (dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 84)) ->
Head y /\banked_buffer_head start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_ & _ & Joint).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(shrinking_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(Nonzero:clock en<>0).
{ intro Zero;pose proof Call as E.
rewrite evaluate_eqn in E;cbn [frame_dispatch_call evaluate_body extra.OPT_MMAP] in E;rewrite Fetch in E.
change (extra.OPT_MMAP (eval en) []) with (@Some (list(panSem.v 64)) []) in E.
cbn [option.OPTION_BIND] in E.
lazymatch type of E with context [lookup_code ?c ?f ?vs]=>destruct(lookup_code c f vs)as[[? [? ?]]|];[rewrite Zero in E|];discriminate E end. }
change(clock x-1<>0)in Nonzero;specialize(Clear ltac:(lia)).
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
destruct(sload_packet_ready input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Here TimeSys N (proj1 J) (proj1(proj2 J)) (proj1(meter_ranges x en Meter eq_refl)) Je
SP Nib (ex_intro _ driver Path) PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key Ready
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)
Len (conj(proj1 Cs)(conj(proj1(proj2 Cs))(spill_chain_memory (dec_clock x) en ev rec ((ev,rec)::tail) eq_refl (proj2(proj2 Cs))))) (suspended_same x en msg eq_refl Clear) Buf)as(Post & Rows).
split;[exact Post|split;[|now right]].
refine(sload_head_reads input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path FromHead TimeSys _ Je SP Nib PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key ltac:(lia) Ready Len).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
Qed.
End Qdsa.

Module Qdsb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QFS QS1 Qt9 QrB Qbzr QBX Qbzs QVJ QcAw Qrq QgR QT Qap QaU Qfs Qbf QbM Qc5 Qaj QaE Qb4 QbB QaS QdL QbO Qai QaO QeI QJ QN Qsx QG QaF Qgz.
Import Qb3I QbWN QcVd QL1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Import Qdsa QcmB QpX QaJ0 QmN QdJ Qaz QaBe.
Theorem boundary_writes_sload start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
(forall x,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo /\
(1<clock x -> suspended_clear x msg) /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
w2n pl+64<=w2n bs ->
boundary_writes start head cut bs pl rows n bo arr tx log buf address msg fence first lo after_sload_reads ->
boundary_writes start head cut bs pl rows n bo arr tx log buf address msg fence first lo after_transient.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After Le Prior Credit Snap PL Other x y j Pr On Run Next End Meter Sep Bank W Cases.

pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)84)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(sload_partition _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx & Targets & Pack & Clear & kb & Kpl & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in *.
exact(sload_packet_iteration input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop
D U P Sys Path Time Floor Nib O BA Low Gap Before After Pr On Run ltac:(lia) Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Qdsb.

Module Qdsc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbG5 QBX QauH Qbb5 QGN QbWD QgR Qas Qnp QhB Qi0 Qdo QiN QaU Qfs Qbf QbM Qc5 Qaj Qdm QaK Qct Qak QeE QqJ Qb4 QbB QQ QaS QcW QdL Qab Qai QaO QGx QrG QJ Qac Qag QMK Qhl Qaa QN QG QaF QbD.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.

 
Lemma growing_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection(dec_clock x))pc in
(forall root stack ev rec tail l u,
current_chain (dec_clock x) ev rec tail ->
reached QG.entry_call start frame_dispatch_call en ->
nested_frames root stack ((ev,rec)::tail) ->
rj_inv en ev rec tail l bs tx msg fence first en ->placed_frame_buffer en ev ->
evaluate(frame_dispatch_call,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u /\placed_frame_buffer u ev) /\
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first u /\
(tail_separated en tail bs pl rows n bo arr tx log buf address msg fence first lo ->
tail_separated u tail bs pl rows n bo arr tx log buf address msg fence first lo)) ->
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
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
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
apply Rows.
exact(tail_separated_frame (dec_clock x) en tail bs pl rows n bo arr tx log buf address msg fence first lo
eq_refl (proj2(proj2 Live) ev rec tail Cs)).
Qed.
End Qdsc.

Module Qa3j.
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
Import Qaw QPf Qdd QSj QT QU Qap Qak QGw QQ QcZ Qtp Qp6 QNi Qab Qai QJ Qhu Qpr Qaa QFE QaH QaQ QFu QN Qam QG QsX.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem optional_packet sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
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
destruct(tri_optional_account_tables (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as(Post & Own & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I) Own)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
apply Keep;split;[unfold contained_word in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)].
Qed.

Theorem resident_packet sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88)as(Post & Own & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I) Own)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
apply Keep;split;[unfold contained_word in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)].
Qed.
End Qa3j.

Module QcVn.

Import Qcb QcJ.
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
Import QjH QbvG QbLx Qati Qa3j QPf QpX Qdd QmN QaHn QEV QaL5 Qas QT QU Qap QpG QaE QQ QcZ Qtp Qp6 QSA Qab Qai QJ QhW Qac Qaa QN QG Qxh QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem sstore_packet_selection sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx target ->account_block_key s bs target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\packet_reservations s en bs tx msg fence first sel /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map (Qaa.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
destruct(beacon_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qaa.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:packet_reservations s after bs tx msg fence first sel).
{ apply(packet_reservations_trans s account after bs tx msg fence first sel (packet_reservations_frame s account bs tx msg fence first sel Entry)).
exact(optional_packet sel input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ (Qaa.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target (account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))). }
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
split;[exact(packet_reservations_trans s after x bs tx msg fence first sel Save (packet_reservations_frame after x bs tx msg fence first sel E))|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem created_packet_selection sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
created_key s bs tx msg fence first target ->read_indexes s bs tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\packet_reservations s en bs tx msg fence first sel /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map (Qaa.reached_trans _ _ _ _ _ _ Sys Path))as M.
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
D Map Sys (Qaa.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:packet_reservations s after bs tx msg fence first sel).
{ apply(packet_reservations_trans s account after bs tx msg fence first sel (packet_reservations_frame s account bs tx msg fence first sel Entry)).
exact(resident_packet sel input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ (Qaa.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target Phase
Block Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))). }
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
split;[exact(packet_reservations_trans s after x bs tx msg fence first sel Save (packet_reservations_frame after x bs tx msg fence first sel E))|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
End QcVn.

Module QbW1.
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
Import Qaw QbfG Qa4I QbCR Qa1X Qa29 QaHn QU QC6 QEY QpG QaE QaPP QQ QbK QaH QaQ QN Qam Qar Qxh Qad.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

 
Theorem selected_packet_words {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
forall b len x,X b len ->segment_apart b len log journal_bytes ->contained_word b len x ->
memory t x=memory s x.
Proof.
intros RX Away M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(reserved_before_write s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr & Bounds).
set(owns:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(mixed_miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & _).
intros b len x Part;exact(Keep b len x (or_intror Part)).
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
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
intros b len x Part;exact(Keep b len x (or_intror Part)).
Qed.
End QbW1.

Module QcVo.
Import Qcb QcJ.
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
Import QjH Qcbc QcVn QpX QbW1 QbHi Qas QT QU Qap QpG Qrg QaE QQ Qtp Qp6 Qai QJ QhW QaQ QN Qam Qar QG QaJ QaR QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem set_storage_located_packet input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->separated_block_account_key bs target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
runtime_tables_owning y bs tx msg fence first X ->(forall q,List.In q L ->apart_from X q) ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
forall b len x,X b len ->w2n msg+176<=w2n b ->contained_word b len x ->memory z x=memory y x.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target /\account_block_key y bs target).
{ destruct Position as[Early|Hi].
- exact(located_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(sstore_packet_selection X input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(located_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
destruct(Save X RY)as(RX & Keep).
intros b len x Part High Cell.
pose proof RY as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
rewrite(f_equal (@memory _ _) Frame:memory z=memory fin),<-(Keep b len x Part Part High Cell).
exact(selected_packet_words en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v X
RX Sep Me We Selected A K T (fun _=>Query) Update b len x Part ltac:(right;lia) Cell).
Qed.

Theorem created_storage_packet input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->created_key y bs tx msg fence first target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
runtime_tables_owning y bs tx msg fence first X ->(forall q,List.In q L ->apart_from X q) ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
forall b len x,X b len ->w2n msg+176<=w2n b ->contained_word b len x ->memory z x=memory y x.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
destruct(created_packet_selection X input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Position Iy Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(created_key_row en bs tx msg fence first target (Build_record_table 32 20 24 8) hp outer
(created_key_keep y en bs tx msg fence first target (fun O H=>proj1(Save O H)) Position) ltac:(cbn[tx_rows List.In];tauto) eq_refl
(proj2 Slot) Ptr (proj1 Ro))as Query.
destruct(Save X RY)as(RX & Keep).
intros b len x Part High Cell.
pose proof RY as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
rewrite(f_equal (@memory _ _) Frame:memory z=memory fin),<-(Keep b len x Part Part High Cell).
exact(selected_packet_words en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v X
RX Sep Me We Selected A K T (fun _=>(or_intror(or_introl(or_intror Query)))) Update b len x Part ltac:(right;lia) Cell).
Qed.
End QcVo.

Module QcVp.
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
Import QQY QkH Qa5R QPf QpX QaaG Qa7c Qa7b QmN QEV Q0D Qcnk QbHo QcBJ Qas QT QU Qap QpG QaE QjM QQ Qa7 Qab Qai QRI QfE QJ Qde Qac Qaa QN Qar QG Qaz QaNm Qbv QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation original:=(function_body guestFn_get_storage_original).
Theorem original_read_packet {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->
(forall before last,reached original c after_storage_mark before ->has_word before(strlit "addr")addr ->
cache_prefix before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->packet_reservations before last bs tx msg fence first sel) ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->packet_reservations c t bs tx msg fence first sel.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(packet_reservations_frame c t bs tx msg fence first sel Frame).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(packet_reservations_trans c mark t bs tx msg fence first sel (packet_reservations_frame c mark bs tx msg fence first sel Entry)).
apply(packet_reservations_trans mark marked t bs tx msg fence first sel
(readable_storage_block_packet sel head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame c mark bs addr Entry Key) Gk Rk K Write)).
apply(packet_reservations_trans marked before t bs tx msg fence first sel (packet_reservations_frame marked before bs tx msg fence first sel Next)).
refine(packet_reservations_trans before done_ t bs tx msg fence first sel _ (packet_reservations_frame done_ t bs tx msg fence first sel Exit)).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(cache_frame_eq c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
apply(Witness before done_ AtWitness Ab (cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem original_packet sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->apart_from sel item ->packet_reservations c t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Apart.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(original_read_packet sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root) Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
intros X RX;split.
2:{ intros b len x Own I High Cell.
exact(witness_packet_word input ctxt s0 k sys before last bs pl tx msg fence first ws item lower v sel X D Sys Visit U P Sponge PL Order Work (proj1 Cb) Apart RX Read End b len x I Own High Cell). }
refine(storage_witness_reservations input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) _ Read End X RX).
- destruct KeyOrd;lia.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QcVp.

Module QcVq.
Import QaJT.
Import Qcb QcJ Qar QaEr.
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
Import QQY QkH QcBK QhR Qapd QcVp Qu2 QPf QpX QaaG Qbsh Qa8S Qby9 QmN Q8F Qayh QaMB QaRQ Qcas QEV Q0D Qke Qas QY QT QU Qap QpG Qaq QaE Qeg QQ Qa7 Qab Qai Qan QJ Qde Qac Qaa QaQ QN Qar Qa9 QG Qaz Qbv Qad QdJ Qae.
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

Theorem store_original_packet sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(apart_from sel cache ->packet_reservations x t bs tx msg fence first sel).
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
- intros Apart.
apply(packet_reservations_trans x c t bs tx msg fence first sel (packet_reservations_frame x c bs tx msg fence first sel eq_refl)).
exact(original_packet sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time Apart).
Qed.
Theorem store_current_packet sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
runtime_tables_owning h bs tx msg fence first sel ->apart_from sel cache ->
(G t /\R t) /\packet_reservations x t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Own Away.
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
destruct Own as(base & _ & _ & _ & Hbase & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FitX).
assert(Apart:apart_from sel next).
{ refine(First base _ sel Away FitX).
intros u0 Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sstore_witness_floor h u0 base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Original Path))as(top & Pt & Growth & _).
exists top;auto.
}
apply(packet_reservations_trans x c t bs tx msg fence first sel (packet_reservations_frame x c bs tx msg fence first sel eq_refl)).
exact(readable_get_storage_packet sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time Apart). }
Qed.
End QcVq.

Module QcVr.
Import QaJT.
Import Qcb QcJ.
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
Import QkH QaEu QjH QhR Qapd QbHu Qati QPf QpX QaCl Qbd1 Qavh QaaG Qbsi Qa8S Qdd QmN Qa3f QbQG Qa61 Q8F Qayh QaN7 QaDp QaO6 QEV Q0D QcBI QcmA QcVq QcAu Qas QY QT Qqf Qcn QsQ Qap QpG Qaq Qlb Qrg QaE Qa4 QHP Qeg QQ Qa7 Qab Qai Qan QJ Qde Qaa QaQ QN Qam Qar Qa9 QG Qaz Qbv QdJ Qae.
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

Theorem store_body_packet sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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

runtime_tables_owning h bs tx msg fence first sel ->apart_from sel cache ->
sel base len ->w2n msg+176<=w2n base ->contained_word base len loc ->
G h ->R h items ->
let Live:=fun u=>G u /\pinned_reads origin u bs tx msg /\memory u loc=memory h loc /\pending_reservations h u bs pl rows n bo arr tx log builder msg fence first in
pinned_reads origin h bs tx msg ->
(forall site args x p ls rt v z,lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
Live x ->QJ.entry_call x(strlit "set_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->memory t loc=memory h loc.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Part High CellX Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
pose proof Own as(top0 & _ & _ & _ & _ & _ & Hi0 & _ & TF0 & FM0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds base len Part)as(_ & _ & End0).
destruct CellX as[Lx Hx].
change(w2n top0<=scratchStart)in Hi0.
assert(Done:Live t);[|exact(proj1(proj2(proj2 Done)))].
refine(sstore_flow h t ev Live r lower M Ev Fr _ _ (conj Gh(conj Ih(conj eq_refl(fun _ _ RX=>RX)))) Run Good Time).
- intros x y Mx Op (Gx & Ix & Mem & Pre).
pose proof(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
assert(My:memory y loc=memory h loc)by(rewrite(proj2(proj2(proj2 Op)) loc ltac:(lia));exact Mem).
refine(conj Gy(conj _ (conj My (pending_operand h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia) Order Op Pre)))).
destruct Op as(_ & Dm & B & W).
pose proof(RM x Gx)as(hp & _ & _ & _ & H & _ & Lim & _).
refine(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first (RM x Gx)(RM y Gy)
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp (RM x Gx)(RM y Gy) H Dm B _)) Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here (Gx & Ix & Mem & Pre) En Body Bound.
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
split.
{ rewrite <-Mem;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(stack_cells_high ev loc Fr Bad)as LL;change(scratchStart<=w2n loc)in LL;lia.
- apply W;right;lia.
- apply W;right;lia. }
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
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(runtime_warm_reads origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML Order (RM e Ge)
(proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix) Body). }
pose proof(storage_warm_packet sel head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia) Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low Ge
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body)as Wp.
assert(Next:packet_reservations x z bs tx msg fence first sel)
by exact(packet_reservations_trans x e z bs tx msg fence first sel (packet_reservations_frame x e bs tx msg fence first sel eq_refl) Wp).
split.
{ rewrite <-Mem;exact(proj2(Next sel (Pre (RM x Gx) sel Own)) base len loc Part Part High (conj Lx Hx)). }
intros _ X RX;exact(proj1(Next X (Pre (RM x Gx) X RX))).
+ destruct(readable_saved_original_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx & Step).
destruct(store_original_packet sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as(_ & Next).
destruct(store_original_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz & _) & Keep). refine(conj Gz(conj (Keep Ix) (conj _ _))).
* rewrite <-Mem;exact(proj2(Next Away sel (Pre Rx sel Own)) base len loc Part Part High (conj Lx Hx)).
* intros _;exact(preserve_reservations_trans h x z bs tx msg fence first (Pre Rx) Step).
+ pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:readable_block x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(created_key_reads x bs tx msg fence first target (created_key_keep h x bs tx msg fence first target (Pre (RM x Gx)) Created) Index))
as(hq & item & Pq & Sq & Rq & Wq & Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(located_readable_key x bs pl rows n bo arr tx log builder msg fence first target (RM x Gx) Index Pos). }
destruct(store_current_packet sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Own Away)as(_ & Next).
destruct(store_current_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz & _) & Iz).
refine(conj Gz(conj Iz (conj _ _))).
* rewrite <-Mem;exact(proj2(Next sel (Pre (RM x Gx) sel Own)) base len loc Part Part High (conj Lx Hx)).
* intros _ X RX;exact(proj1(Next X (Pre (RM x Gx) X RX))).
+ exact(Write site args x p ls rt v z At Here (conj Gx(conj Ix(conj Mem Pre))) En Body Bound).
Qed.
End QcVr.

Module QcVs.
Import Qcb QcJ.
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
Import QkH QjH QcAv QbvG QbvH QhR QcAt Qapd QbHu Qati QpX Qavh QaaG Qdd QmN QclR QcVo Q8F QaTS QaJl QEV Q0D QcVr QNd Qke Qas QY QT Qap QpG Qaq Qrg QaE Qa4 Qeg QQ Qa7 Qab Qai QJ Qde QhW Qaa QaH QaQ QN Qam Qar Qa9 QG Qaz Qbv QdJ Qae.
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

Theorem sstore_body_word sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
runtime_tables_owning h bs tx msg fence first sel ->apart_from sel cache ->
(forall q,List.In q items ->apart_from sel q) ->lo<=w2n stop ->
sel base len ->w2n msg+176<=w2n base ->contained_word base len loc ->
G h ->R h items ->
pinned_reads origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->memory t loc=memory h loc.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Own Away Apart Packet Part High CellX Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(store_body_packet sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia) BA ltac:(lia) All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Part High CellX Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here (Gx & Pins & Mem & Pre) En Body Bound.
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
refine(conj Gz(conj Iz (conj _ _))).
{ rewrite <-Mem.
pose proof(preserve_reservations_frame x y bs tx msg fence first eq_refl sel (Pre (RM x Gx) sel Own))as RY.
destruct Position as[Position|Pos].
- exact(created_storage_packet input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v sel
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy
(created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (RM x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position)
Addr KeyArg RY Apart Kpl Older Above Packet Body Bound base len loc Part High CellX).
- exact(set_storage_located_packet input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v sel
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos
Addr KeyArg RY Apart Kpl Older Above Packet Body Bound base len loc Part High CellX). }
intro Rt;refine(preserve_reservations_trans h x z bs tx msg fence first (Pre (RM x Gx)) _).
exact(preserve_reservations_trans x y z bs tx msg fence first (preserve_reservations_frame x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End QcVs.

Module Qdsd.
Import QjM Qcb QcJ.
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
Import QQY QkH QFT QjH QaLm QhR QQo Qu2 QpX Qavh Qasr QaaG Qjm Qdd QmN Q8F QEV Q0D QcVs QNd Qas QY QT Qah QL1 Qij QMJ Qazj QaxS Qap QpG QaU QZ Qaq Qts Qrg QaE Qja Q7W Qeg QQ Qab Qai Qaf QcC QJ QaY Qde Qag Qaa Q0L QaQ QN Qam Qar Qa9 QG Qaz Qbv QdJ.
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

Theorem sstore_dispatch_word sel base len watch ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first s ev ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n tx+72<=w2n address ->remaining_links s tx ->w2n msg+176<=lo ->beacon_reads s bs tx msg ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->
cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
runtime_tables_owning s bs tx msg fence first sel ->apart_from sel cache ->
(forall q,List.In q items ->apart_from sel q) ->lo<=w2n stop ->
sel base len ->w2n msg+176<=w2n base ->contained_word base len watch ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
memory t watch=memory s watch.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Work PW Placed Location Prefix Sep Rows Own Away Apart Packet Part High CellX Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcC.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as <-.
pose proof Loc as(pm0 & addr0 & P0 & C0 & K0 & L0).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))
as(cm & target & Ptr & Cell & Safe & Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
pose proof(executing_stack_floor s ev rec(proj1 Live))as Lrec.
pose proof Own as(top & _ & _ & _ & _ & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds base len Part)as(_ & _ & Less).
pose proof(proj2 CellX)as EndWord.
change(w2n top<=scratchStart)in Hi.
refine(proj2(simple2_word_dispatch 85 (or_introl eq_refl) main sys s t ev rec watch (proj1(proj1 Live)) Path Fetch Ms Fr Gap _ _ Run)).
{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];subst watch;rewrite frame_slot_offset in EndWord by lia;lia. }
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
assert(Mode:created_key h bs tx msg fence first target \/Qrg.separated_block_account_key bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(created_key_keep s h bs tx msg fence first target (preserve_reservations_frame s h bs tx msg fence first Eq) Created). }
rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s).
exact(sstore_body_word sel base len watch s input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF
(fun p u A=>Sk p u(lreach_reached _ _ _ _ A)) Safe Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep Mode PW (cache_placed_eq s h ws bs Eq Placed) Location Hm
(preserve_reservations_frame s h bs tx msg fence first Eq sel Own) Away Apart Packet Part High CellX
HereG
(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia) After Eq Rows)
(pinned_frame s s h bs tx msg Eq (conj Reads(fun _ _=>eq_refl))) Older Above Eval Good End).
Qed.
End Qdsd.
