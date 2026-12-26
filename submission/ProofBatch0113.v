From Candidate Require Import ProofBatch0101 ProofBatch0102 ProofBatch0079 ProofBatch0094 ProofBatch0091 ProofBatch0100 ProofBatch0099 ProofBatch0097 ProofBatch0089 ProofBatch0053 ProofBatch0000 ProofBatch0033 ProofBatch0013 ProofBatch0014 ProofBatch0054 ProofBatch0001 ProofBatch0082 ProofBatch0080 ProofBatch0084 ProofBatch0004 ProofBatch0023 ProofBatch0039 ProofBatch0003 ProofBatch0002 ProofBatch0077 ProofBatch0006 ProofBatch0026 ProofBatch0024 ProofBatch0046 ProofBatch0044 ProofBatch0075 ProofBatch0057 ProofBatch0083 ProofBatch0066 ProofBatch0081 ProofBatch0022 ProofBatch0095 ProofBatch0011 ProofBatch0109 ProofBatch0036 ProofBatch0034 ProofBatch0007 ProofBatch0025 ProofBatch0108 ProofBatch0021 ProofBatch0062 ProofBatch0056 ProofBatch0063 ProofBatch0035 ProofBatch0019 ProofBatch0072 ProofBatch0032 ProofBatch0061 ProofBatch0055 ProofBatch0096 ProofBatch0010 ProofBatch0043 ProofBatch0112 ProofBatch0088 ProofBatch0092 ProofBatch0098 ProofBatch0107 ProofBatch0103 ProofBatch0018 ProofBatch0045 ProofBatch0012 ProofBatch0058 ProofBatch0071 ProofBatch0078 ProofBatch0064 ProofBatch0028 ProofBatch0009 ProofBatch0073 ProofBatch0076 ProofBatch0087 ProofBatch0070 ProofBatch0040 ProofBatch0085 ProofBatch0086 ProofBatch0059 ProofBatch0093 ProofBatch0067 ProofBatch0110 ProofBatch0105 ProofBatch0106 ProofBatch0104 ProofBatch0111 ProofBatch0069 ProofBatch0005 ProofBatch0074 ProofBatch0051 ProofBatch0060 ProofBatch0038 ProofBatch0068 ProofBatch0052 ProofBatch0029 ProofBatch0037 ProofBatch0047.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.

Module Qz2b00.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2565 Qz2589 Qz1a44 Qz21b4 Qz21b1 Qz21b3 Qz2064 Qz2063 Qz24c9 Qz24cf Qz2430 Qz230d Qz24f0 Qz24ed Qz2312 Qz1f41 Qz21ae Qz25e3 Qz25c0 Qz25e2 Qz1f55 Qzd62 Qz3 Qz436 Qz1bf Qz1c5 Qz1c2 Qzd8a Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz1c9a Qz17 Qz90 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d.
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
End Qz2b00.

Module Qz2b01.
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
Import Qz25bd Qz25c5 Qz25c7 Qz25cf Qz25c6 Qz1979 Qz21b4 Qz21b3 Qz1a55 Qz2430 Qz1a6b Qz1f41 Qz25c0 Qz25e5 Qz25ce Qzdb Qz34d Qz1c5 Qz31c Qzd57 Qz17 Qz2ff Qz5.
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
Local Abbreviation body:=(Qz34d.finish_body).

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
End Qz2b01.

Module Qz2b02.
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
Import Qz25bd Qz25c5 Qz25c8 Qz2469 Qz25d3 Qz1979 Qz21b4 Qz21b3 Qz1a55 Qz245e Qz2430 Qz1a6b Qz25cb Qz2304 Qz1f41 Qz25c0 Qz25e5 Qz25ce Qz2b01 Qzdb Qz34d Qz46 Qz1c5 Qz31c Qzd57 Qz17 Qz2ff Qz5.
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
Local Abbreviation body:=(Qz34d.finish_body).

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
End Qz2b02.

Module Qz2b03.
Import Qz9e3 Qz891.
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
Import Qz21e4 Qz25bd Qz25c5 Qz2313 Qz2532 Qz1979 Qz21b4 Qz21b1 Qz21b3 Qz25e1 Qz1a55 Qz2430 Qz25cb Qz1f41 Qz25e5 Qz2b02 Qzdb Qz3 Qz436 Qz46 Qz1c5 Qzd57 Qz17 Qzdfe Qz90 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem no_successful_pop_loss input ctxt s0 k lower sys head pre t
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let lo:=w2n packet+96 in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->
reached main sys frame_iteration (dec_clock pre) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2b03.

Module Qz2b04.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qzf61 Qz1c53 Qz253f Qz2061 Qz242f Qz230d Qz230e Qz25c0 Qz25bf Qzdb Qz13d2 Qz13cd Qz46 Qz1b09 Qz2e3 Qzd8a Qz13a3 Qz1c99 Qz1b90 Qz2cd Qz2db Qz1b08.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A pop may modify the resumed parent. Every still parked edge lies
   strictly above it, including the log and deletion-table headers. *)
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
End Qz2b04.

Module Qz2b05.
Import Qz9e3 Qz891.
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
Import Qz21e4 Qz2219 Qz25bd Qz2216 Qz2313 Qz2532 Qz1979 Qz2064 Qz1a55 Qz2430 Qz1a6b Qz2531 Qz246c Qz1f41 Qz25c0 Qz25bf Qz2b04 Qz2218 Qz3 Qz436 Qz1c5 Qzd57 Qz17 Qzdfe Qz90 Qz2ff Qz1c3f Qz60f Qz1911 Qz7e Qz50 Qz5 Qz1d Qz162 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem suspended_pop_cache input ctxt s0 k lower sys head pre t
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let lo:=w2n packet+96 in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->
reached main sys frame_iteration (dec_clock pre) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2b05.

Module Qz2b06.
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
Import Qz2464 Qz21ea Qz293a Qz2466 Qz2467 Qz2463 Qz1979 Qz1a55 Qz1f41 Qz21af Qzd62 Qzdb Qz3 Qz1 Qz1a6f Qz2462 Qz48c Qz486 Qz44f Qz34d Qze5 Qzd8a Qz324 Qzd57 Qz17 Qz7e Qz50 Qz5.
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
End Qz2b06.

Module Qz2b07.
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
Import Qz1b12 Qz1cba Qz2329 Qz21b3 Qz2896 Qz2891 Qz2895 Qz28a1 Qz2894 Qz246c Qz24f2 Qz21af Qzd62 Qzdb Qz2a5 Qz46 Qze5 Qzd8a Qz11f8 Qzd57 Qz45f Qz17 Qzef9 Qz50 Qz5 Qz13e9 Qz2328 Qz162.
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
End Qz2b07.

Module Qz2b08.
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
Import Qz2b07 Qz28ab Qz21b2 Qz21b3 Qz289b Qz2892 Qz28a3 Qz28a8 Qz2894 Qz246c Qz24f2 Qz1f41 Qz1f4d Qz1f4e Qzd62 Qz485 Qz1 Qz120d Qz488 Qz2bc Qze5 Qzd8a Qzd57 Qz17 Qz5 Qz1ad9 Qz2328 Qz162.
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

Import Qz2300 Qz2016 Qz47a Qz21af Qz50.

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
End Qz2b08.

Module Qz2b09.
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
Import Qzd6b Qz1cba Qz2464 Qz293b Qz1924 Qz21b1 Qz1a59 Qzd62 Qz2016 Qz1f52 Qze5 Qzd57 Qz260 Qz17 Qz50 Qz1684 Qz1a51 Qzf0b Qz5 Qz67b Qz162.
Open Scope N_scope.
Import alignment.

Local Opaque evaluate guest_table.

(* Freeze the parent's allocations at p while the child changes state. *)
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
state_frame e=state_frame x ->witer Qz260.journal_guard Qz260.journal_body e w ->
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
End Qz2b09.

Module Qz2b0a.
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
Import Qz2463 Qz295e Qz245e Qz2468 Qz2b09 Qz2304 Qz1f41 Qzd62 Qz2016 Qzd8a Qzd57 Qz50 Qz5.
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
End Qz2b0a.

Module Qz2b0b.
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
Import Qz2464 Qz2b06 Qz21eb Qz21ea Qz293a Qz2466 Qz2467 Qz2463 Qz1979 Qz1a55 Qz2b09 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz1a6f Qz2462 Qz48c Qz486 Qz44f Qz34d Qze5 Qzd8a Qz324 Qzd57 Qz17 Qz7e Qz50 Qz40a Qz5.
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
End Qz2b0b.

Module Qz2b0c.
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
Import Qz1cba Qz25bd Qz24fc Qz28ab Qz2463 Qz21b1 Qz21b3 Qz1a55 Qz245e Qz2014 Qz2465 Qz2468 Qz1a6b Qz28a2 Qz25cb Qz28a6 Qz28a3 Qz2894 Qz2b09 Qz245d Qz246c Qz24f2 Qz2304 Qz1f41 Qz21af Qz25bf Qz2300 Qz13e7 Qzd62 Qzdb Qz1 Qz2016 Qz46 Qzd8a Qz113c Qz11f8 Qzd57 Qz1ad0 Qz17 Qz1208 Qz47a Qz47f Qzef9 Qz50 Qz40a Qz13e8 Qzf0b Qz5 Qze5f Qz1197.
Import Qz22fa.
Import Qz1f4b.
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
End Qz2b0c.

Module Qz2b0d.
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
Import Qz1219 Qz21e4 Qz2463 Qz1979 Qz252e Qz1a55 Qz245e Qz242d Qz1a59 Qz1a6b Qz245d Qz2304 Qz24ff Qz244b Qz1f55 Qzdb Qz3 Qz1 Qz34d Qz151 Qz436 Qz46 Qzd8a Qzd57 Qz17 Qz47a Qzdfe Qz60f Qz7e Qz50 Qz843 Qz5 Qz1d Qz1830 Qz4b.
Import Qz44f.
Import Qz2af3 Qz2aef Qz2894 Qz21b4 Qz21b3 Qz47f Qz488 Qz2ff.
Import Qz1cba Qz1f40 Qz1f39 Qz1cc4 Qzd62.
Import Qz2b06 Qz1f41 Qz21ae Qz2469.
Import Qz28ab Qz25bd Qz25bf Qz40a.
Import Qz2b08 Qz2016.
Import Qz2953 Qz295e Qz1a85.
Import Qz2b0a Qz2b0b Qz2b0c Qz2468 Qz2467.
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
End Qz2b0d.

Module Qz2b0e.

Import Qz9e3 Qz891.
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
Import Qz1219 Qz1cba Qz1ef2 Qz1cc4 Qz25de Qz2951 Qz252d Qz2467 Qz1f40 Qz1979 Qz20fd Qz1a55 Qz245e Qz2014 Qz242d Qz1a6b Qz2304 Qz24ff Qz244a Qz1f39 Qz1f41 Qzd62 Qzdb Qz3 Qz2f5 Qz44f Qz34d Qz436 Qzd8a Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz9ae Qz1830.
Import Qz40a.
Import Qz2953 Qz1a85.
Import Qz295b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem returned_cache kb input ctxt s0 k lower sys head before s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2b0e.

Module Qz2b0f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz1cba Qz239d Qz239c Qz238c Qz2851 Qz20b7 Qz2372 Qz2388 Qz2063 Qz225a Qz2256 Qz2374 Qz2852 Qz2604 Qz238d Qz238e Qz2853 Qz2430 Qz2438 Qz2322 Qz232f Qz2248 Qz2397 Qz230d Qz2854 Qz224f Qz1f41 Qz21ae Qz25e3 Qz25bf Qz2855 Qz2387 Qz2398 Qz1f55 Qzd62 Qzdb Qz3 Qz13ce Qz436 Qz1bf Qz1c5 Qzdf8 Qz2e3 Qzd8a Qz473 Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz45f Qzf42 Qz17 Qz13a3 Qz2ff Qz1c3f Qz60f Qzf54 Qz7e Qz50 Qz51 Qz255 Qz1c99 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz1175 Qz5f.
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
Qzf42.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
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
(eq_trans(Qzdf8.reached_byte_order _ _ _ _ R)(eq_sym Byte)))as EnCache.
exact(quiet_cache_stable input ctxt s0 k op h en mid ev rec tail root stack ws item (dec_clock x) pl bs
D (reached_trans _ _ _ _ _ _ Sys Hit) Op R Entry Front (proj1 Prefix) EnCache Cache).
Qed.
End Setup.
End Qz2b0f.

Module Qz2b10.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1cb6 Qz2319 Qz2318 Qz231d Qz2063 Qz231c Qz2438 Qz223d Qz25be Qz230d Qz25e3 Qz25e4 Qz3 Qz2f5 Qz1bf Qzdf8 Qzd8a Qz473 Qz1c39 Qz1c3b Qz191 Qz17 Qz971 Qz90 Qz2ff Qzf54 Qz7e Qz50 Qz51 Qz255 Qz5 Qz96d Qz5f.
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
assert(Cut:prefix_target started_mark [] body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts body))Qz1c39.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(checked_recipient_post op body h t value eq_refl Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & R & Call & Recipient & Qg & One & Fp & Mp & Tail & End).

exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Qg _))))).
pose proof(Setup _ Pre)as Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(readable_prefix_ready_data bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qzdf8.reached_byte_order _ _ _ _ R)(eq_sym B)) Ready)as New.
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
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (Qz1c39.after_started,post)(proj1 Mp) eq_refl _ _ Tail).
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
assert(Cut:prefix_target started_mark [] body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts body))Qz1c39.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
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
(eq_trans(Qzdf8.reached_byte_order _ _ _ _ R)(eq_sym B)) Ready)as New.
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
End Qz2b10.

Module Qz2b11.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2851 Qz231f Qz2063 Qz2b10 Qz2b0f Qz2438 Qz25be Qz230d Qz25e3 Qz25c0 Qz25bf Qz3 Qz1c5 Qzdf8 Qz473 Qz17 Qz90 Qz2ff Qz7e Qz50 Qz51 Qz255 Qz1a3 Qz5 Qz96d Qz5f.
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
(eq_trans(Qzdf8.reached_byte_order _ _ _ _ R)(eq_sym B))). }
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
End Qz2b11.

Module Qz2b12.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz23a7 Qz2063 Qz23a5 Qz225a Qz232e Qz21c1 Qz23a4 Qz2430 Qz2441 Qz2438 Qz243f Qz2248 Qz2397 Qz1f41 Qz21ae Qz25e3 Qz25bf Qz2855 Qz2398 Qz1f55 Qzd62 Qz1ca3 Qzdb Qz3 Qz436 Qz1bf Qz1c5 Qz248 Qzd8a Qz473 Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz45f Qzf42 Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1c99 Qz1a3 Qz5 Qz1d Qz9ec Qz1175 Qz5f.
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
Qzf42.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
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
End Qz2b12.

Module Qz2b13.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1cb6 Qz23c8 Qz2319 Qz2851 Qz231f Qz2318 Qz2063 Qz2b12 Qz23cd Qz2b10 Qz2438 Qz25be Qz230d Qz25c0 Qz25bf Qz25e4 Qz1ca3 Qz3 Qz2f5 Qz1bf Qz1c5 Qzdf8 Qz248 Qzd8a Qz473 Qz1ca9 Qz1ca5 Qz1ca6 Qz45f Qz191 Qz17 Qz90 Qz2ff Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz96d Qz5f.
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
End Qz2b13.

Module Qz2b14.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz1cba Qz239c Qz2851 Qz231f Qz21b1 Qz2388 Qz23a7 Qz2063 Qz23a5 Qz225a Qz232e Qz2b13 Qz21c1 Qz2866 Qz23a4 Qz2852 Qz2432 Qz243b Qz2430 Qz2616 Qz2441 Qz2444 Qz243e Qz243d Qz243f Qz2322 Qz2248 Qz25be Qz230d Qz2854 Qz1f41 Qz21ae Qz25e3 Qz25c0 Qz25ce Qz2387 Qz2398 Qz1f42 Qz1f55 Qzd62 Qzdb Qz3 Qz13ce Qz436 Qz1bf Qz1c5 Qzdf8 Qz2e3 Qzd8a Qz473 Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz45f Qzf42 Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz1175 Qz5f.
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
Qzf42.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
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
End Qz2b14.

Module Qz2b15.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qz225a Qz242f Qz2322 Qz1f41 Qz25c0 Qz25bf Qz2387 Qz13cd Qz13ce Qz2e3 Qzd8a Qz1c99 Qz2cd Qz2db.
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
End Qz2b15.

Module Qz2b16.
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

Import Qz1cb6 Qz2362 Qz235d Qz2319 Qz2318 Qz2063 Qz25be Qz230d Qz25bf Qz25e4 Qz2f5 Qz13ce Qz1bf Qze5 Qzd8a Qz45f Qz17 Qz50 Qz5.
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
End Qz2b16.

Module Qz2b17.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz232b Qz22b1 Qz25a3 Qz225a Qz242d Qz1f41 Qz2608 Qz1f42 Qzd62 Qz3 Qz1eb6 Qz1 Qz1bf Qze5 Qz1baa Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz1a3 Qz5 Qz1d.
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
reached Qz1d.entry_call start frame_dispatch_call d ->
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
reached Qz1d.entry_call start frame_dispatch_call d ->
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
End Qz2b17.

Module Qz2b18.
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
Import Qzf61 Qz2851 Qz21b3 Qz225a Qz2852 Qz2616 Qz242f Qz2322 Qz230e Qz1f41 Qz25bf Qz2387 Qz13cd Qz13ce Qz46 Qz2e3 Qzd8a Qz13a3 Qz1c99 Qz2cd Qz2db Qz1b08.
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
End Qz2b18.

Module Qz2b19.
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
Import Qz2341 Qz2344 Qz2342 Qz259e Qz25a2 Qz259f Qz2343 Qz2318 Qz225a Qzd62 Qzdb Qz1 Qze5 Qz1c32 Qzd57 Qz17 Qz2ff Qz7e Qz1a3 Qz5.
Import Qz25a1.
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
End Qz2b19.

Module Qz2b1a.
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
Import Qz1cb6 Qz23f4 Qz2341 Qz234e Qz235c Qz232c Qz2344 Qz232b Qz2327 Qz2361 Qz2324 Qz2362 Qz2382 Qz235d Qz232a Qz2326 Qz2384 Qz2330 Qz2b15 Qz2b16 Qz2386 Qz2851 Qz231f Qz2318 Qz21b3 Qz2b17 Qz2b18 Qz2063 Qz225a Qz235f Qz2447 Qz244d Qz2435 Qz2430 Qz244f Qz242f Qz242d Qz2322 Qz25be Qz230d Qz1f41 Qz25c0 Qz25bf Qzd62 Qzdb Qz3 Qz2f5 Qz1 Qz1cad Qz437 Qz13ce Qz16f4 Qz436 Qz1bf Qz46 Qz1c5 Qz2b2 Qze5 Qzd8a Qz22 Qzd57 Qz1c94 Qz400 Qz1cab Qz191 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz843 Qzf83 Qz1c99 Qz1a3 Qz5 Qz1d Qz162 Qz4b.
Import Qz25a3 Qz25b1 Qz259e Qz25a2 Qz2b19.
Import Qz25a1.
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
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2b1a.

Module Qz2b1b.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qzf61 Qz2564 Qz2851 Qz21b3 Qz2852 Qz2616 Qz242f Qzdb Qz230e Qz1f41 Qz25bf Qz13cd Qz13ce Qz2e3 Qzd8a Qz13a3 Qz1c99 Qz2cd Qz2db Qz1b08.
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
End Qz2b1b.

Module Qz2b1c.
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
Import Qz235d Qz25b6 Qz25b1 Qz2b1b Qz2851 Qz231f Qz21b3 Qz242f Qz25be Qz230d Qz1f41 Qz25c0 Qz25bf Qzd62 Qz3 Qz436 Qz1bf Qz1c5 Qz1c2 Qz22 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz1c99 Qz1a3 Qz5 Qz1d Qz9ec.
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
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2b1c.

Module Qz2b1d.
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
Import Qz1cb6 Qz239f Qz235d Qz2621 Qz2404 Qz241d Qz25b1 Qz241e Qz241f Qz286b Qz286d Qz241c Qz2437 Qz21b3 Qz2451 Qz243e Qz243d Qz242f Qz242d Qz1a59 Qz25d4 Qz1f41 Qz25bf Qzd59 Qzd62 Qzdb Qz3 Qz2f5 Qz436 Qz150 Qz1bf Qz46 Qz2b2 Qzdf8 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz51 Qz1c99 Qz1a3 Qz5 Qz1d Qz9ec Qz162 Qz1c8 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem parked_success_clear input ctxt s0 k sys d (s h t:S) second r lower kb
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
End Qz2b1d.

Module Qz2b1e.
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
Import Qz235d Qz2b1d Qz25b1 Qz2b1b Qz2851 Qz231f Qz21b3 Qz242f Qz25be Qz230d Qz1f41 Qz25c0 Qz25bf Qzd62 Qz3 Qz436 Qz1bf Qz1c5 Qz1c2 Qz22 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz1c99 Qz1a3 Qz5 Qz1d Qz9ec.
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
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2b1e.

Module Qz2b1f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2327 Qz2324 Qz235d Qz2851 Qz231f Qz2447 Qz2435 Qz2430 Qz242f Qz25be Qz230d Qz1f41 Qz25c0 Qz25bf Qz2855 Qz1843 Qz1cad Qz1bf Qz1c5 Qz2b2 Qzd8a Qz17 Qz90 Qz2ff Qz7e Qz50 Qz51 Qz1c99 Qz5.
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
End Qz2b1f.

Module Qz2b20.
Import Qzea5.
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
Import Qz25bd Qz2aef Qz245e Qz21e4 Qz2313 Qz245d Qz2aed Qz20ba Qz21b3 Qz1a55 Qz1a59 Qz1a6b Qz1f41 Qzdb Qz34d Qz150 Qz1c5 Qz1c6 Qz2e3 Qzd57 Qzf43 Qzf Qz17 Qz7e Qz5.
Import Qz2af3 Qz1cba Qz2f0 Qz2af5 Qz1 Qz47a Qz50 Qz21b4 Qz2af2 Qz151 Qz47d Qz2be.
Import Qz2430 Qz242f Qz2304 Qz230d.
Import Qz25c7 Qz204f Qz1979 Qz31c.
Import Qz2883 Qz2053 Qz47f Qz487.
Import Qz25c6 Qz2018 Qz2016 Qzd6b Qzd62.
Import Qz2300.
Import Qz21b2 Qz2af6.
Import Qz2894 Qz28b0 Qz352 Qzd8a.
Import Qz2af7 Qz25be.
Import Qz25bf Qz84d.
Import Qz25c0.
Import Qz2af8 Qz2312 Qz2ff Qz2a3 Qz1a3 Qz1d Qz24d7 Qz2c4 Qz13c1 Qz10 Qzc.
Import Qz25e7 Qz2af9 Qz24db Qzd2f Qz5f Qz160b.
Import Qz2afa Qz24dc Qz436 Qz2097.
Import Qz3 Qz25e3 Qz24e4 Qz60f Qz9ec.
Import Qz2afb Qz2afc Qz24e8.
Import Qz2afd Qz24ea Qz1830 Qz437.
Import Qz2afe Qz24ec.
Import Qz2aff Qz24ed.
Import Qz2064 Qz2063 Qz21ae Qz24f1 Qz2b00 Qz24f0 Qz250 Qz22f6.
Import Qz25e4 Qz2216 Qz231f Qz2851.
Import Qz25e5 Qz25ce Qz2b02 Qz2b03.
Import Qz2b05 Qzdfe.
Import Qz2b0d Qz242d.
Import Qz2aee Qz2b0e.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz473 Qz96d Qz2b0f Qz2b11 Qz2b12 Qz2b13 Qz2b14 Qz1c99 Qz25e3 Qz2b1a Qz2b1c Qz2b1e Qz2b1f Qz2435 Qz2447 Qz2245 Qz63b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qz34d.finish_body).

Local Abbreviation Valid:=(fun x:S=>Layout x /\G x /\Good x /\Boundary x /\
readable_launcher bs tx msg fence first x /\guest_arenas x /\metered_head x /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb)).

Lemma suspended_before_finish traceCut input ctxt s0 k sys lower:
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n(block_key_address bs)+64<=w2n log ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1d.entry_call start driver head ->mapped head ->mapped start ->digit_workspace_before start pl ->w2n pl+64<=w2n bs ->w2n sponge_frontier<=w2n pl ->w2n kb+128<=w2n pl ->
input_nibble_order start pl ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
storage_key_order bs tx ->lo<=w2n stop ->0<traceCut ->(exists depth,reflected_potential 1 head=Some depth) ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->traceCut<clock x ->Valid x) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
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
assert(AtA:reached Qz1d.entry_call start frame_iteration(dec_clock a))
by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl)).
pose proof(path_mapped _ _ _ _ Mh (buffer_prefix_reached head a P))as Ma.
rewrite Start in AtA,ReservedHead,La,Sep,Bank,Mstart,Digits,Sys,Unpaired,Pairs,Nib.
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head a P))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
enough(Pending:saved_pending(dec_clock a)b j saved_destruct_left).
{ destruct(saved_boundary _ _ _ Pending)as[Finish|Launch].
- exfalso;pose proof(Qz2216.continuing_cleanup (dec_clock a) b j Ma I N Finish)as Clean.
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
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n(block_key_address bs)+64<=w2n log ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1d.entry_call start driver head ->mapped head ->mapped start ->digit_workspace_before start pl ->w2n pl+64<=w2n bs ->w2n sponge_frontier<=w2n pl ->w2n kb+128<=w2n pl ->
input_nibble_order start pl ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
storage_key_order bs tx ->lo<=w2n stop ->0<traceCut ->cut<=traceCut ->(exists depth,reflected_potential 1 head=Some depth) ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->traceCut<clock x ->Valid x) ->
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
End Qz2b20.

Module Qz2b21.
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
Import Qz2ae8 Qz21b4 Qz21b6 Qz21b3 Qz21ae Qz1c6 Qzf43 Qzf Qz2c4 Qz50 Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma dispatch_history head a b (C G:state 64 F->Prop):
(forall x y,state_frame y=state_frame x ->C x ->G x ->C y /\G y) ->C a ->G a ->Good head ->layout_past head (fun x=>C x /\G x) a b ->
(exists pre,Qzf43.driver_prefix head pre /\enters_loop frame_guard pre=true /\
state_frame a=state_frame(dec_clock pre) /\clock b<clock pre /\
forall x,Qzf43.driver_prefix head x ->clock pre<=clock x ->(C x /\G x) /\Good x) \/
exists cut,clock b<cut /\
(forall x,Qzf43.driver_prefix head x ->cut<=clock x ->C x /\G x) /\
(forall x,Qzf43.driver_prefix head x ->cut<clock x ->Good x) /\
log_packet_loss bs pl rows n bo arr tx log buf address msg fence first lo head cut C.
Proof.
intros Move Ca Ga Seed (pre & Prefix & On & Frame & Lt).
pose proof Prefix as Trace.
assert(Path:Qzf43.driver_prefix head pre).
{ clear Trace On Frame Lt;induction Prefix as[|x y T IH P Guard Z Run].
- constructor.
- exact(Qzf43.prefix_next head x y P Guard Run). }
assert(States:forall x,Qzf43.driver_prefix head x ->clock pre<=clock x ->C x /\G x).
{ intros x Visit Earlier;exact(trace_through head _ pre x Prefix Visit (Move a pre (eq_sym Frame) Ca Ga) Earlier). }
pose proof Frame as Entry;pose proof Path as Path0;clear Frame Path Trace.
assert(First:Good pre /\layout_trace head Good pre \/
exists cut,clock pre<=cut /\(forall x,Qzf43.driver_prefix head x ->cut<clock x ->Good x) /\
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
End Qz2b21.

Module Qz2b22.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz23f6 Qz2313 Qz23c7 Qz242c Qz2245 Qz23d3 Qz25bc Qz21b3 Qz20fe Qz2097 Qz2063 Qz23da Qz1a55 Qz2430 Qz230d Qz22f5 Qz1f41 Qz21ae Qz1f42 Qz1f55 Qzd62 Qzdb Qz3 Qz437 Qz160b Qz436 Qz1c6 Qzd8a Qz22 Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf Qz17 Qz2a3 Qzdfe Qz19a2 Qz2c4 Qz90 Qz2ff Qz60f Qz62f Qz7e Qz1a3 Qz5 Qz1d Qz9ec Qz1175 Qz1830.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys driver head ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
reached Qz1d.entry_call start driver head ->lower<=bound ->bound<cut ->past_meter head bound ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->bound<clock x ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x /\banked_buffer_head start x /\
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)) ->
(forall x,Qzf43.driver_prefix head x ->cut<=clock x ->Layout start kb x /\G x) ->
(forall x,Qzf43.driver_prefix head x ->cut<=clock x ->Good x) ->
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
forall pre,Qzf43.driver_prefix head pre ->enters_loop frame_guard pre=true ->cut<=clock pre ->
readable_launcher bs tx msg fence first (dec_clock pre).
Proof.
intros D start U P Sys Path Time Sponge KeyGap At LeBound EarlyClock Credit Before After Past States Earlier Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed Order.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
intros pre TracePre OnPre CutPre;apply NNPP;intro Paid.
destruct(paid_mark_trace bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower bound head kb G dst pre D At Sys Path Time U P Credit LeBound ltac:(lia) Sponge Before KeyGap After ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed TracePre OnPre
(fun z Pz BoundZ=>States z Pz ltac:(lia)) (fun z Pz BoundZ=>Earlier z Pz ltac:(lia)) Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey (path_mapped _ _ _ _ M At)
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia)) Paid Order)as(TraceLoss & Boundary).
refine(paid_launch_between bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb head pre (Layout start kb) G D At Sponge
(fun en PathEn BoundEn=>consumer_arenas start en frame_loop lower M (Qz437.declaration_base guestAst _ s0 D) U P eq_refl PathEn ltac:(lia))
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
(consumer_arenas start z frame_loop lower M (Qz437.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Sys SL) ltac:(lia)) LayoutZ Separated Banked JointZ (Orders z Gz) OldZ
(proj1(proj1(Earlier z Pz ltac:(lia))))).
+ split.
* exact(reached_paid_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(consumer_arenas start z frame_loop lower M (Qz437.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Sys SL) ltac:(lia)) LayoutZ Separated Banked JointZ (Orders z Gz) OldZ
(proj1(proj1(Earlier z Pz ltac:(lia)))) (fun h Eq=>proj1(meter_ranges z h (Credit z Pz GuardZ ltac:(lia)) Eq))).
* split.
-- exact(reached_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(consumer_arenas start z frame_loop lower M (Qz437.declaration_base guestAst _ s0 D) U P eq_refl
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
End Qz2b22.

Module Qz2b23.
Import Qzef9 Qz51.
Import Qz2e3.
Import Qz2017 Qz2018 Qz2016.
Import Qz201f Qz195b.
Import Qz1a7d.
Import Qz1924.
Import Qz1a57.
Import Qz1c99.
Import Qz1a59.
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
Import Qz5 Qz17 Qz1a55 Qzd62 Qz3 Qz34d Qz13e8 Qze5f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qzf0b Qz204f Qz1f55 Qzdb Qz1a6b Qz1979 Qzd57 Qz2054 Qz50 Qz7e Qz2048 Qz12c7 Qz454 Qz1c5 Qz455 Qz1972 Qz2c3 Qz2f5 Qz1911 Qz1 Qz44c Qz25f.
Import Qz205e Qz1f41 Qz21ae Qz22f7 Qz22f8.
Import Qz2302 Qz2063 Qz2064 Qz20b5 Qz197c Qz1f4f Qzf0a Qz150 Qz1218 Qz39b Qz1ad0.
Import Qzd6b Qz21b0.
Import HostMemory.
Import Qz2303 Qz2430 Qz242f Qz25bf Qz230d Qz2304 Qz25be Qz25e3.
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
evaluate(child_arm,ep)=(None,y) ->state_frame en=state_frame ep ->reached child_arm ep Qz34d.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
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
End Qz2b23.

Module Qz2b24.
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
Import Qz2329 Qz28ab Qz21b2 Qz21b3 Qz28a3 Qz246c Qz24f2 Qz1f41 Qz21af Qz1f4d Qz1f4e Qz2300 Qzd62 Qzdb Qz485 Qz2a5 Qz1 Qz120d Qz488 Qz2bc Qz2016 Qz46 Qze5 Qzd8a Qz11f8 Qzd57 Qz45f Qz17 Qz47a Qzef9 Qz50 Qz5 Qz13e9 Qz1ad9 Qz2328.
Import Qz1a55 Qz13e8 Qz13e7.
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
End Qz2b24.

Module Qz2b25.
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
Import Qz1cba Qz1cc4 Qz2b0b Qz25bd Qz2880 Qz2aef Qz2b24 Qz28ab Qz2467 Qz295e Qz2b0c Qz1f40 Qz1979 Qz245e Qz2468 Qz2b0a Qz245d Qz2304 Qz1f39 Qz1f41 Qz21ae Qz21af Qz25bf Qzd62 Qzdb Qz2f5 Qz44f Qz352 Qz34d Qz2be Qz1a85 Qz2016 Qzd8a Qzd57 Qz2f0 Qz47d Qz17 Qz2ff Qz7e Qz50 Qz40a Qz1a3 Qz5 Qz1d Qz131.
Import Qz1f4c Qz1a6b Qz1a55.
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
reached Qz1d.entry_call start Qz34d.finish_body en ->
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
End Qz2b25.

Module Qz2b26.
Import Qz9e3 Qz891.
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
Import Qz21e4 Qz25bd Qz25c5 Qz2aec Qz25c8 Qz2aef Qz2313 Qz2b25 Qz2aee Qz2532 Qz2b23 Qz1979 Qz21b4 Qz21b3 Qz1a55 Qz2430 Qz1a6b Qz2b0e Qz2304 Qz1f41 Qz21ae Qz25bf Qzdb Qz3 Qz437 Qz436 Qz1c5 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem finish_creation_storage input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let lo:=w2n packet+96 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys frame_finish_select mid ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2b26.

Module Qz2b27.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz21c2 Qz1f02 Qz1a5b Qzd62 Qzdb Qz3 Qz1bf9 Qz1 Qz171c Qz16f4 Qz1a85 Qz46 Qzd57 Qzdd9 Qz260 Qz17 Qzded Qz2ff Qzd63 Qz7e Qz50 Qzefa Qz18a1 Qz1a4c Qz1e7c Qzddf Qz15f0 Qz11a1 Qz1a51 Qzf0b Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz6b0 Qz162 Qze55 Qze1d Qz4b.
Import Qz21c4 Qz22ef.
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
((exists value,has_word s(strlit "value")value /\reached Qz1d.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached Qz1d.entry_call start(function_body guestFn_jdel)s /\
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
destruct(returning_jset_writer_frame Qz1d.entry_call start s t hp log tab (block_key_address bs)value ret M H Lim Fit J Cap T K V At Run)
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
destruct(returning_jdel_writer_frame Qz1d.entry_call start s t hp log tab (block_key_address bs)rn ret M H Lim Fit J Cap T K N At Run)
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
End Qz2b27.

Module Qz2b28.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz21c2 Qz21c4 Qz1d6e Qz22ef Qz1f0d Qzd62 Qz1 Qz16f2 Qz1710 Qz1a85 Qz1688 Qzd57 Qz17 Qz1242 Qz19d Qz31f Qz1e82 Qz7e Qz5 Qz1d Qz9ec Qz8c Qz12b9.
Import Qz2b27.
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
mapped start ->reached Qz1d.entry_call start site u ->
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
assert(En:Qz7e.entry_call u f args b ls rt).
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
pose proof(reached_child _ _ _ _ _ _ At(Qz1242.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
right;exact(conj Visit Body).
Qed.
End Qz2b28.

Module Qz2b29.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd6b Qz2f9 Qz464 Qz2a0 Qz21c2 Qz21c4 Qz1d6e Qz1f0f Qz1d96 Qz1cc0 Qz2479 Qz101c Qzd62 Qzdb Qz3 Qz1bf9 Qz1 Qz16db Qz17e Qz16f4 Qz1a85 Qz16e9 Qz1688 Qzd57 Qz17 Qzdfe Qz63 Qz1aab Qz2ff Qzd63 Qz1647 Qz1242 Qz7e Qz50 Qz247a Qz1a3 Qzf0b Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz170f Qz162 Qz4b.
Import Qz16ea.
Import Qz2b27 Qz2b28 Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Theorem transient_owned {F}(start e t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start transient_body e ->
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
pose proof(Qz1688.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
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
End Qz2b29.

Module Qz2b2a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd6b Qzedd Qzed7 Qz464 Qz21c2 Qz224b Qz21c5 Qz1f13 Qz1d80 Qz1d6f Qz1f11 Qz1d6e Qz1d95 Qz22ef Qz247b Qz1f10 Qz1d98 Qz1f34 Qz1d97 Qzd62 Qzdb Qz3 Qz1bf9 Qz2a5 Qz16f5 Qz1a85 Qz46 Qze5 Qz1cb1 Qz1688 Qzd57 Qz45b Qz1bed Qz1017 Qz17 Qzdfe Qz1bdc Qz944 Qz1aab Qz2ff Qzd63 Qz945 Qz1242 Qz7e Qz51 Qz1233 Qz247a Qz1950 Qz1a3 Qz1a51 Qzf0b Qz5 Qz13ac Qz100d Qz1d Qz13e9 Qz1b14 Qz9ec Qz6b7 Qz162 Qz4b.
Import Qz2b27 Qz2b29 Qz50 Qz67b.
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
mapped start ->reached Qz1d.entry_call start(function_body guestFn_op_tstore)h ->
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
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1242.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ refine(protected_compose h x z _ _ _ _ _ PairX _).
refine(protected_compose x en z _ _ _ _ _ _ _).
{ split;[|intros;reflexivity]. intros owns Rt;exists owns;split;[exact(beacon_runtime_frame_only x en _ _ _ _ _ owns eq_refl Rt)|auto]. }
exact(transient_owned start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1242.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qz2b2a.

Module Qz2b2b.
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
Import Qz21c2 Qz21c4 Qz1cb6 Qz1cba Qz1ef2 Qz1ef1 Qz1cc4 Qz21c5 Qz1f40 Qz20fd Qz1ef3 Qz1d6e Qz1f41 Qz2174 Qz1f34 Qz2b27 Qz2b2a Qzd62 Qzdb Qz3 Qz2f5 Qz1 Qz160b Qz2df Qz2da Qz16f9 Qz1704 Qz1700 Qz16fe Qz16f5 Qz16ff Qz1a85 Qz1bf Qze5 Qz1703 Qz1ba9 Qzd57 Qz160d Qz45b Qz1bed Qz17 Qz90 Qz1aab Qz2ff Qz60f Qz10 Qzef9 Qz19d Qz996 Qz7e Qz50 Qz51 Qz13e8 Qz1919 Qz1a3 Qz160c Qz5 Qz1cd2 Qze5f Qz1d Qzc Qz6b0 Qzed0 Qz162 Qz1175.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem tstore_dispatch_protected input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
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
End Qz2b2b.

Module Qz2b2c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1cbe Qz16f4 Qz100d Qz31f Qz945 Qz944 Qz45b Qz9ec Qz6b7 Qzdfe Qz1242 Qz7e Qz3 Qz17 Qzd6c Qz6b0 Qz5 Qzd57.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1d96 Qz16f5 Qze5 Qz1688 Qz13ac.


Import Qz1d95 Qz1d97 Qz1d7f Qz1d80 Qz1d7c Qz466 Qz1233 Qz1ba1 Qz464 Qz1bdc Qz1017 Qz51 Qz45f.

Import Qz1be5 Qz1403 Qz13d2 Qz13d6 Qzed7 Qz46 Qz1cb1.


Import Qz2ff Qzdb Qz1a3 Qz1d98 Qz1bed Qz1b14 Qz113c Qz1197 Qz11a8 Qzdff Qzed6 Qz1a2 Qzd8a Qz4f4 Qzedb.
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
End Qz2b2c.

Module Qz2b2d.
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
Import Qz1be6 Qz20c9 Qz1d7f Qz20ab Qz20ca Qzd62 Qz1bea Qz3 Qz1cad Qz126 Qz1403 Qz436 Qzfad Qz1bf Qz11f8 Qz20cb Qz1192 Qz45b Qz13ff Qz1c9a Qz17 Qz946 Qz13a3 Qz90 Qz2ff Qz60f Qz10 Qz45e Qz7e Qz1919 Qz1a3 Qz5 Qz1d6a Qz1d Qzc Qz2d4 Qz18fe Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Import Qz1d98 Qz1704 Qz16f5 Qz16ff Qz16f6 Qz1d7c Qze5 Qzd6c Qz6b7 Qz9ec Qzd57 Qzdfe.

Import Qz51 Qz50 Qz2df Qzed0 Qz20d8 Qz2b2c Qz1bed Qz113c Qz11aa Qz11a8 Qz1197 Qz13ce Qz13cb Qz2da Qzdb Qz46.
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
End Qz2b2d.

Module Qz2b2e.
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
Import Qz21c2 Qz1cba Qz20b5 Qz2104 Qz2247 Qz21b1 Qz21b3 Qz20fe Qz2089 Qz223c Qz1f41 Qz25c2 Qz2214 Qzd62 Qz1bf6 Qzdb Qz3 Qz160b Qz436 Qz2016 Qz1f52 Qz1bf Qz46 Qz1b09 Qzd8a Qzd57 Qz1ad0 Qz17 Qz2a3 Qz13a3 Qz90 Qz1b00 Qz60f Qz7e Qz1a3 Qzf0b Qz5 Qz1d Qz6b0 Qz1175.
Import Qz1f53.
Import Qz2100.
Import Qze5 Qz67b Qz13d6 Qz2b27 Qz29a3 Qz1c9a Qz1b19 Qz1b0a Qz1b90 Qz1b10 Qz1b03 Qz1b08 Qz1bed Qz1403 Qz13d2 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Import Qz21c2.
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
End Qz2b2e.

Module Qz2b2f.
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
Import Qz21c2 Qz21c4 Qz1cb6 Qz1cba Qz1ef2 Qz1ef1 Qz1cc4 Qz21c5 Qz1f40 Qz20fd Qz1ef3 Qz1d6e Qz1f41 Qz2174 Qz1f34 Qz2b27 Qz2b2a Qzd62 Qzdb Qz3 Qz2f5 Qz1 Qz160b Qz2df Qz2da Qz16f9 Qz1704 Qz1700 Qz16fe Qz16f5 Qz16ff Qz1a85 Qz1bf Qze5 Qz1703 Qz1ba9 Qzd57 Qz160d Qz45b Qz1bed Qz17 Qz90 Qz1aab Qz2ff Qz60f Qz10 Qzef9 Qz19d Qz996 Qz7e Qz50 Qz51 Qz13e8 Qz1919 Qz1a3 Qz160c Qz5 Qz1cd2 Qze5f Qz1d Qzc Qz6b0 Qzed0 Qz162 Qz1175.
Import Qz46 Qz2b2b Qz20d8 Qz2b2d Qz2b2e Qz223c Qz1bf6 Qz1b09 Qz1b00 Qzfad Qz1c9a Qz113c Qz13a3.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem tstore_packet_post input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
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
End Qz2b2f.

Module Qz2b30.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz20b5 Qz20fe Qz2063 Qz2068 Qz2430 Qz253d Qz2725 Qz2727 Qz2726 Qz20c7 Qz1f41 Qz21ae Qz1f55 Qzd62 Qzdb Qz3 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd8a Qz113c Qz22 Qz13c1 Qz1ba9 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz60f Qz10 Qz1be8 Qz7e Qz50 Qz1a3 Qz5 Qz1d Qzc Qz1175.
Import Qz2802 Qz2b2f Qz2097 Qz2214 Qz160b Qz437 Qz1d6e Qzd57 Qz6b0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import Ast.
Import ListNotations.

Lemma transient_packet input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo:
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
End Qz2b30.

Module Qz2b31.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20b5 Qz21b3 Qz20fe Qz2097 Qz27f6 Qz2063 Qz27f8 Qz2430 Qz282b Qz1f41 Qz1f55 Qz3 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd57 Qzf43 Qzf Qz2a3 Qz2c4 Qz90 Qz60f Qz10 Qz1911 Qz7e Qz5 Qz190e Qz1d Qzc Qz1175.
Import Qz282c Qz2803 Qz2b30 Qz160b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Theorem boundary_writes_transient start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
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
End Qz2b31.

Module Qz2b32.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz26b2 Qz454 Qz3 Qz455 Qz1 Qz1c1 Qz1c5 Qz1c6 Qzf43 Qz1c29 Qzf Qz2a3 Qz2c4 Qz10 Qz3c Qz26b3 Qz7e Qz50 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).

(* A returning child leaves the loop flag intact even when finish_child
   takes the caught exception path. The complete driver trace therefore
   supplies the next live iteration, including its stack and reservations. *)
Theorem child_finish_successor {F}(head mid b ep last:state 64 F) rv:
code head=guest_table ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->
evaluate(Qz455.epilogue_call,mid)=(None,ep) ->
evaluate(child_arm,ep)=(None,b) ->
exists z,Qzf43.driver_prefix head z /\enters_loop frame_guard z=true /\state_frame z=state_frame b /\clock z=clock b.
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
pose proof(framed_h_sound (strlit "go") Qz455.epilogue_call eq_refl _ _ _ Epi Logic.I)as Ke.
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
End Qz2b32.

Module Qz2b33.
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
Import Qz2b32 Qz26b2 Qz1979 Qz2064 Qz2063 Qz1a55 Qz1a6b Qz1f55 Qzd62 Qz454 Qz455 Qz1 Qz13d6 Qz34d Qz44c Qz2048 Qz1c5 Qz1c6 Qzf43 Qzf Qz2a3 Qz13a3 Qz7e Qz50 Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.

Let Live:=beacon_live (F:=F) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Definition returning_sites (start:state 64 F) (x y:state 64 F):Prop:=
forall ep,evaluate(Qz455.epilogue_call,x)=(None,ep) ->
(G ep ->Live ep ->epilogue_protected x ep ->eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select x child_arm ep ->evaluate(child_arm,ep)=(None,y) ->
banked_buffer_head start y ->
(exists next,Qzf43.driver_prefix head next /\enters_loop frame_guard next=true /\
state_frame next=state_frame y /\clock next=clock y /\
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) next) ->
forall en,state_frame en=state_frame ep ->reached child_arm ep Qz34d.finish_body en ->G en ->Live en ->epilogue_protected x en ->
(forall z rv,evaluate(Qz34d.finish_body,en)=(Some(panSem.Return rv),z) ->state_frame y=state_frame z ->
separated_post head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x en z y) /\
(forall z exn,evaluate(Qz34d.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->
finish_push_room en \/separated_post head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x en z y)).

Theorem returning_sites_sound start x y last rv lower:
code head=guest_table ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
reached driver head frame_finish_select x ->has_word x(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,x)=(None,y) ->lower<=clock last ->
(forall pre,Qzf43.driver_prefix head pre ->enters_loop frame_guard pre=true ->lower<=clock pre ->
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
End Qz2b33.

Module Qz2b34.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1925 Qz20c9 Qz1f55 Qz1427 Qz13e7 Qz13e5 Qz3 Qz2f5 Qz437 Qz13ce Qz436 Qz1bf Qz1c6 Qzd8a Qz113c Qz13c1 Qz2069 Qzf43 Qzf Qz17 Qz2a3 Qz90 Qz2ff Qz60f Qz62f Qz1911 Qz7e Qz9ff Qz50 Qz13e8 Qz1a3 Qz5 Qz166d Qz1d Qz1d5b Qz1a33 Qz162 Qz5f Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.


Import Qz2100 Qz217e Qz2064 Qz2063 Qz2b33 Qz2068 Qz13d6 Qz13a3 Qz26b2.
Theorem layout_memory_interval input ctxt s0 k sys head s t lower v hp bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->driver_stack_placed s ->read_memory_code s v ->
eval s frame_opcode_fetch=Some(ValWord(n2w v)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
(forall key,List.In key Qz1925.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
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

Import Qz1a6b Qz1a55 Qz1979.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).

Theorem returning_sites_at start x y z:
Qzf43.driver_prefix head z ->enters_loop frame_guard z=true ->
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
End Qz2b34.

Module Qz2b35.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1cd0 Qz1cce Qz21c2 Qz21c4 Qz22b1 Qz2186 Qz250f Qz225b Qz1a55 Qz247f Qz242d Qz253b Qz2517 Qz244c Qz1a6b Qz2480 Qz1d6e Qzd62 Qzdb Qz3 Qz1cad Qz436 Qz1a85 Qz46 Qz22 Qz11f8 Qzd57 Qz1192 Qz45b Qz1c9a Qzf1e Qzf23 Qz17 Qz19b1 Qzdfe Qz13a3 Qz11d3 Qz2ff Qz60f Qz1986 Qz7e Qz9ff Qz1a3 Qz5 Qz1d6a Qz1d Qz13e9 Qz1175 Qz1830.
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
reached Qz1d.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2b35.

Module Qz2b36.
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
Import Qz21c2 Qz21c4 Qz20b5 Qz2104 Qz20fe Qz1a55 Qz2430 Qz242d Qz1a6b Qz1ef3 Qz2b35 Qz1d6e Qzd62 Qzdb Qz3 Qz1cad Qz436 Qz191e Qz1a85 Qz1bf Qzd8a Qz11f8 Qz1ba9 Qzd57 Qz1ad0 Qzf23 Qz17 Qz2a3 Qz2ff Qz60f Qz1911 Qzef9 Qz7e Qz1a3 Qz5 Qz1d Qz1175 Qz1830.
Import Qz2100 Qz25ef.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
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
End Qz2b36.

Module Qz2b37.
Import Qz9e3 Qz891.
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
Import Qz1cb6 Qz1cba Qz239f Qz21b1 Qz2600 Qz2602 Qz23e2 Qz2603 Qz2604 Qz2445 Qz2444 Qz243e Qz260c Qz243d Qz25d4 Qz25ce Qzdb Qz3 Qz13ae Qz436 Qz46 Qzdf8 Qzd8a Qz22 Qz2f0 Qz17 Qz2ff Qz60f Qz7e Qz9ff Qz12f9 Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz96d.
Import Qz260f Qz2610 Qz2611 Qz2613 Qz2614 Qz260d Qz1f41 Qz2565 Qz2566 Qzd62 Qzd57 Qz162 Qz4b.
Import Qz28f9 Qz28fa Qz28ca Qz28fc Qz1a55 Qz1a6b Qz28b7 Qz1830 Qz21b3 Qz13e7 Qz13e5 Qz2f5.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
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
- assert(Check:forallb(Qz2f5.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true)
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
End Qz2b37.

Module Qz2b38.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz23c8 Qz23ca Qz2245 Qz2316 Qz1f44 Qz225a Qz2980 Qz21c1 Qz242d Qz2322 Qz25f2 Qz223e Qz1f41 Qz21ae Qz2244 Qzd62 Qz1ca3 Qz3 Qz13d6 Qz13ce Qz436 Qze5 Qz248 Qzd8a Qz473 Qz113c Qz1c32 Qzd57 Qz45b Qz45f Qzf42 Qz191 Qz17 Qzdfe Qz60f Qz1911 Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz5f Qz64.
Import Qz1a55 Qz28c4 Qz1a6b Qz13e7 Qz13e5 Qz2f5 Qz28d8 Qz21b3 Qz28d1 Qz1830.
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
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(op=241 \/op=242) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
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
assert(Closed:forallb(Qz2f5.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true)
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
End Qz2b38.

Module Qz2b39.
Import Qzea5.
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
Import Qz1cba Qz1cc4 Qz239c Qz20b5 Qz28e6 Qz1f39 Qz1f40 Qz1a44 Qz2245 Qz28e7 Qz2388 Qz20fe Qz23a7 Qz20fd Qz23a5 Qz225a Qz232e Qz23e2 Qz29b7 Qz21c1 Qz23a4 Qz2432 Qz243b Qz2430 Qz2616 Qz2444 Qz243d Qz243f Qz2248 Qz1f1f Qz1f41 Qz2398 Qz1f42 Qz2157 Qzd62 Qz3 Qz13ce Qz436 Qz1a85 Qz1bf Qzdf8 Qz2e3 Qzd8a Qz473 Qz1ba9 Qzd57 Qz1ad0 Qz45f Qzf42 Qz17 Qz2a3 Qz90 Qz2ff Qz60f Qz7e Qz9ff Qz12f9 Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz96d Qz5f.
Import Qz2565 Qz21b3 Qz21b1.
Import Qz2615 Qz260f.
Import Qz2b37 Qz2b38 Qz2909 Qz28b7 Qz1a55 Qz1830.
Import Qz2100 Qz25ef.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem paid_catalog_closed cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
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
End Qz2b39.

Module Qz2b3a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz2245 Qz2316 Qz225a Qz21c1 Qz28c3 Qz2322 Qz25f2 Qz223e Qz223d Qz1f41 Qz21ae Qz2244 Qzd62 Qz3 Qz13d6 Qz13ce Qz436 Qze5 Qzd8a Qz113c Qz1c39 Qz1c32 Qzd57 Qz2f0 Qz45b Qz1c3b Qz45f Qzf42 Qz191 Qz17 Qz946 Qz971 Qzdfe Qz2ff Qz60f Qz1911 Qzf54 Qz7e Qz9ff Qz50 Qz51 Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz5f Qz64.
Import Qz1a55 Qz28c4 Qz1a6b Qz13e7 Qz13e5 Qz2f5.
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
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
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
assert(Closed:forallb(Qz2f5.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true)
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
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))Qz1c39.after_started))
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
End Qz2b3a.

Module Qz2b3b.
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
Import Qz1cb6 Qz28bd Qz28b7 Qz1cff Qz1d0f Qz1d0a Qz1b77 Qz3 Qz1d02 Qz2f5 Qz169c Qz1cf6 Qz436 Qze5 Qz2b8 Qz46b Qzd8a Qz1d25 Qz169a Qz1cfb Qz99b Qz1698 Qz1d09 Qz1d08 Qz1d24 Qz1d10 Qz1d12 Qz1d1c Qz1d1d Qz1d27 Qz1cf5 Qz1cf1 Qz13a5 Qz1b6f Qz16af Qz1242 Qz1d03 Qz1cec Qz19d Qz31f Qz7e Qz1d13 Qz1d16 Qz16be Qz16bf Qz1a3 Qz5 Qz1cfc Qz1d Qz1244 Qz162 Qz2b7 Qz169f.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma remaining_cases name: List.In name after_bls ->
name=kzg_root \/ List.In name bn_roots \/ name=p256_root \/ name=recovery_root \/ name=pR \/ name=mR.
Proof.
unfold after_bls,kzg_root,bn_roots,p256_root,recovery_root,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.

(* This proof uses only the opcode's initialized prefix. The protected
   word may belong to any of the live tables, including their arrays. *)
Import Qz28f4 Qz1a48 Qzd2f.
Theorem fork_interval_word input ctxt s0 k f s head child bs hp a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body f) s ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached (function_body f) s (function_body guestFn_frame_start) head ->
active_child head child -> frame_record child ->
w2n sponge_frontier<=w2n bs ->installed_key_before start bs ->digit_workspace_before start bs ->
heap_ptr_at head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->precompile_word_at head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Key Digits Ptr High Above Bound.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0084.Qz1cfb.quiet_after_init as(Closed & Init & Static & Delegate & K).
assert(Bad:before_cut tail_marker ProofBatch0084.Qz1cfb.gas_pop ProofBatch0084.Qz1cfb.before_gas (function_body f)=false)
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
assert(Caller:reached Qz1d.entry_call start p entry).
{ eapply reached_trans;[exact Site|];eapply reached_trans;[exact Reach|].
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit
(call_child site u _ args _ ls rt Here Dispatch)) At). }
assert(Mark:portable_precompile_call p=true).
{ destruct p;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(installed_precompile_caller_workspaces input ctxt s0 k p entry D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qz13a5.bodyof(strlit "pre_sha256")=function_body guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_sha_older entry actual als art child _ (w2n hp) M Gsha Enter A Fr Below ltac:(lia) _ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached Qz1d.entry_call start (function_body guestFn_frame_start) head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(reached_ripe_workspace input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(late_rooms_rmd head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:rmd_globals entry h x pad)by(unfold rmd_globals;rewrite G;exact RG).
assert(B:Qz13a5.bodyof(strlit "pre_ripemd160")=function_body guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_rmd_older entry actual als art child _ (w2n hp) h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:table_writes_separate (Qz13a5.bodyof b2R) handler a).
{ refine(blake_separated entry actual als art child a Code Enter A Fr Below ltac:(lia) HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof b2R,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval). }
destruct(after_hash_cases name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n sponge_frontier<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ ws_closed _ _ _ _ Cs (proj2(proj2(proj2 ws_order_checks))) ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,
reached (Qz13a5.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail') z ->
exists ptr,heap_ptr_at z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(kzg_older_checked kzg_contract kzg_in entry actual als art child a (proj1 kzg_check) kzg_fall M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(bn_addmul_apart entry name actual als art child a InBn (proj1 M) Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof name,handler)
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
assert(Full:table_writes_separate (Qz13a5.bodyof name) handler a).
{ refine(closed_above entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval).
Qed.

Import Qz1cb6 Qz239c Qz28be Qz28b7 Qzdb Qz3 Qz2f5 Qz436 Qz46 Qz473 Qz22 Qz2f0 Qz17 Qz2ff Qz1cec Qz19d Qz7e Qz843 Qz1a3 Qz5 Qz1d Qz96d Qz162.
Lemma fork_startup_word input ctxt s0 k op h en t ev rec tail root stack ws hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) (function_body(opcode_decl op)) h ->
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
End Qz2b3b.

Module Qz2b3c.
Import Qz2b3b Qz1a49 Qz1a4a Qz28f7.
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
Import Qz20b5 Qz2104 Qz1a44 Qz28e7 Qz20fe Qz2a20 Qz2a3 Qz90.
Import Qzf61 Qz239d Qz239c Qz238c Qz2851 Qz20b7 Qz2372 Qz2388 Qz2063 Qz225a Qz2256 Qz2374 Qz2852 Qz2604 Qz238d Qz238e Qz2853 Qz2430 Qz2438 Qz2322 Qz232f Qz2248 Qz2397 Qz230d Qz2854 Qz224f Qz1f41 Qz21ae Qz25e3 Qz25bf Qz2855 Qz2387 Qz2398 Qz1f55 Qzd62 Qzdb Qz3 Qz13ce Qz436 Qz1bf Qz1c5 Qzdf8 Qz2e3 Qzd8a Qz473 Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz45f Qzf42 Qz17 Qz13a3 Qz2ff Qz1c3f Qz60f Qzf54 Qz7e Qz50 Qz51 Qz255 Qz1c99 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz1175 Qz5f.
Import Qz28e6 Qz2a21 Qz25f1 Qz25fb Qz23d4 Qz2245 Qz21b1 Qz1cba Qz9ff Qz4b Qz162.
Import alignment.
Import Parameters.
Import Qz2b3a Qz2909 Qz28d0 Qz28b8 Qz28b7 Qz28bf Qz1a55 Qz46.
Import Qz2100 Qz25ef.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_catalog_push cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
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
End Qz2b3c.

Module Qz2b3d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz285a Qz2241 Qz2316 Qz21c8 Qz225a Qz232e Qz21c1 Qz2251 Qz236d Qz2255 Qz238d Qz2322 Qz232f Qz25f2 Qz21c6 Qz223f Qz2240 Qz224f Qz21c7 Qz285e Qz1f41 Qz21ae Qz224e Qzd62 Qzdb Qz3 Qz1569 Qzf91 Qzf8d Qz13ce Qze5 Qz2bf Qz113c Qzd57 Qz1bed Qz45f Qz1f24 Qzf1e Qzf42 Qz17 Qz944 Qz11d3 Qz2ff Qz31f Qz7e Qz50 Qz51 Qz255 Qz5 Qz1d Qzf70 Qz1a2 Qz2077 Qz2075 Qz5f Qz64.
Import Qz28d1 Qz45b Qzd8a Qz28d2 Qz1a6b Qz1a55 Qz1d6f.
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
reached Qz1d.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Q:=operand_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\Q x in
w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->
(forall site args x p ls rt v z,mapped x ->placed_frame_buffer x ev ->guest_arenas x ->
executing_stack_state x ev rec ->calls_here site(strlit "extend_memory")args ->reached Qz1d.entry_call start site x ->
Qz7e.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(v,z) ->finish_or_error v ->G x ->G z) ->
(forall args x p ls rt v z,mapped x ->frame_record ev ->active_child x ev ->
root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
Qz7e.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
setup_key (set_locals ls(dec_clock x)) ev ->G x ->G z) ->
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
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
Live ev rec a y ->Qz7e.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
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
End Qz2b3d.

Module Qz2b3e.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c1 Qz238d Qz28c2 Qz285b Qze5 Qz113c Qz45f Qzf42 Qz50 Qz5f.
Import Qz225a Qz2322 Qz232f Qz25ed Qz1f41 Qz21ae Qzd62 Qz3 Qz1569 Qz13ce Qz436 Qz22 Qzd57 Qz11da Qz17 Qzdfe Qz11d3 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz1a2.
Import Qz1a6b Qz1a55 Qz2b3d Qz28d3 Qz28d4 Qz28d5 Qz28d1 Qz1830.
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
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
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
End Qz2b3e.

Module Qz2b3f.
Import Qzea5.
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
Import Qz20b5 Qz2104 Qz1a44 Qz28e7 Qz20fe Qz2a20 Qz2a3 Qz90.
Import Qzf61 Qz239d Qz239c Qz238c Qz2851 Qz20b7 Qz2372 Qz2388 Qz2063 Qz225a Qz2256 Qz2374 Qz2852 Qz2604 Qz238d Qz238e Qz2853 Qz2430 Qz2438 Qz2322 Qz232f Qz2248 Qz2397 Qz230d Qz2854 Qz224f Qz1f41 Qz21ae Qz25e3 Qz25bf Qz2855 Qz2387 Qz2398 Qz1f55 Qzd62 Qzdb Qz3 Qz13ce Qz436 Qz1bf Qz1c5 Qzdf8 Qz2e3 Qzd8a Qz473 Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz45f Qzf42 Qz17 Qz13a3 Qz2ff Qz1c3f Qz60f Qzf54 Qz7e Qz50 Qz51 Qz255 Qz1c99 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz1175 Qz5f.
Import Qz28e6 Qz2a21 Qz25f1 Qz25fb Qz23d4 Qz2245 Qz21b1 Qz1cba Qz9ff Qz4b Qz162.
Import alignment.
Import Parameters.
Import Qz2b3a Qz2909 Qz28d0 Qz28b8 Qz28b7 Qz28bf Qz1a55 Qz46.
Import Qz2b3c Qz2b3e Qz1830.
Import Qz2100 Qz25ef.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_catalog_closed cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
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
End Qz2b3f.

Module Qz2b40.
Import Qz9e3 Qz891.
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
Import Qz23f4 Qz261a Qz28e3 Qz2361 Qz2382 Qz235d Qz28e8 Qz2384 Qz22b1 Qz28df Qz28e0 Qz2405 Qz28e9 Qz261b Qz28ea Qz2386 Qz28de Qz28e2 Qz2565 Qz2388 Qz23ef Qz28ed Qz244d Qz242d Qz25f2 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz437 Qz13cd Qz13ce Qz16f4 Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qz2e3 Qzd8a Qz473 Qzd57 Qz45b Qz1c94 Qz400 Qz45f Qz17 Qzdfe Qz13a3 Qz90 Qz2ff Qz60f Qz1911 Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz2db.
Import Qz1a55 Qz2904 Qz290a Qz290b Qz290c Qz290e Qz290f Qz2911 Qz2912 Qz2913 Qz2916 Qz28c4 Qz2f5 Qz13e7 Qz13e5 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_catalog_warm head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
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
assert(Closed:forallb(Qz2f5.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true)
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
End Qz2b40.

Module Qz2b41.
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
Import Qz2b32 Qz26b2 Qz1979 Qz2064 Qz2063 Qz1a55 Qz1a6b Qz1f55 Qzd62 Qz454 Qz455 Qz1 Qz13d6 Qz34d Qz44c Qz2048 Qz1c5 Qz1c6 Qzf43 Qzf Qz2a3 Qz13a3 Qz7e Qz50 Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz2b33 Qz2430 Qz205e Qz1a68 Qz2014 Qzf0a Qz2e3 Qzd8a Qzdb.
Import Qz2b23 Qz1f41.
Section Finish.
Local Abbreviation F:=HostMemory.HostMemory.
Context (head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.

Let Live:=beacon_live (F:=F) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Definition returning_creation_sites (start:state 64 F) (x y:state 64 F):Prop:=
forall ep,evaluate(Qz455.epilogue_call,x)=(None,ep) ->
(G ep ->Live ep ->epilogue_protected x ep ->eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select x child_arm ep ->evaluate(child_arm,ep)=(None,y) ->
banked_buffer_head start y ->
(exists next,Qzf43.driver_prefix head next /\enters_loop frame_guard next=true /\
state_frame next=state_frame y /\clock next=clock y /\
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) next) ->
forall en,state_frame en=state_frame ep ->reached child_arm ep Qz34d.finish_body en ->G en ->Live en ->epilogue_protected x en ->
forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell en rec 16=panSem.Word(n2w 2) ->
(forall z rv,evaluate(Qz34d.finish_body,en)=(Some(panSem.Return rv),z) ->state_frame y=state_frame z ->
(G z /\live_post bs pl rows n bo arr tx log buf msg fence first packet address en z)) /\
(forall z exn,evaluate(Qz34d.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->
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
evaluate(Qz34d.finish_body,en)=(Some result,z) ->G z /\Live z).
{ intros z result Flow Run.
destruct(Exit z result Epi Kind At Arm Eq Hit Flow Run rec K V)as((ws & item & items & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Floor) & Gz).
split;[exact Gz|exists prior;split;[exists rn,items;exact State|exact Floor]]. }
split.
- intros z rv R Z;destruct(Post z _ (or_introl(ex_intro _ rv eq_refl)) R)as(A & B);exact(conj A(or_introl B)).
- intros z exn R;destruct(Post z _ (or_intror(ex_intro _ exn eq_refl)) R)as(A & B);right;exact(conj A(or_introl B)).
Qed.

Lemma returning_sites_of_prefix start x y:
(forall z, Qzf43.driver_prefix head z ->enters_loop frame_guard z=true ->G z /\Live z) ->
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
End Qz2b41.

Module Qz2b42.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20b5 Qz2733 Qz272b Qz20bc Qz21b3 Qz20fe Qz2097 Qz27f6 Qz2094 Qz2729 Qz3 Qz436 Qz1c6 Qzd57 Qzf43 Qzf Qz2a3 Qz2c4 Qz90 Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Theorem packet_successor start head bs pl rows n bo arr tx log buf address msg fence first lo lower input ctxt s0 k sys cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n sponge_frontier<=w2n bs ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo) ->
packet_at_cut start head cut bs pl rows n bo arr tx log buf address msg fence first lo ->
packet_writer_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Decl Equal main Sys Path TimeSys U P After Before KeyGap Sponge Le EarlierAt Past Good Pack.
pose proof(packet_at_cut_sound start head cut bs pl rows n bo arr tx log buf address msg fence first lo Good Pack)as Packet.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
- intros x y j Prefix On Eval Active Time Head Bank Work Pending.
destruct(N.eq_dec(clock y)cut)as[Eq|Gt].
2:{ destruct(EarlierAt y (Qzf43.prefix_next head x y Prefix On Eval) Active ltac:(lia))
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
End Qz2b42.

Module Qz2b43.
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
Import Qzd6b Qz2485 Qz1efd Qz1efc Qz1a55 Qz1a59 Qz1a6b Qz1d6e Qz1f0f Qz1f16 Qzd62 Qz170d Qzefc Qzf0a Qzdb Qz3 Qz16f3 Qzf16 Qz17e Qz16f6 Qz1710 Qz16f8 Qz1a85 Qze5 Qzd57 Qzf1d Qz17 Qzdfe Qzded Qz63 Qz3c Qz50 Qz843 Qz18bb Qzd6c Qz5 Qz9fd Qz9ec Qz6b7 Qz170f Qz6b0 Qzf80 Qz9f7 Qz8c.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* On a storage access the selected table is the second warm row.
   The 52-byte temporary key lies below the journal and the message. *)
Import Qz29a7.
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
End Qz2b43.

Module Qz2b44.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2485 Qz1d6f Qz1a55 Qz1a59 Qz1d93 Qz1a6b Qz1f12 Qz1d94 Qz1d6e Qz1d95 Qz248b Qzd62 Qz3 Qz2a5 Qzf16 Qz1710 Qz16f5 Qz1a85 Qz46 Qze5 Qz1688 Qzd57 Qzf1e Qz17 Qzdfe Qza4 Qz2ff Qz1a6 Qz31f Qz7e Qz5 Qz100d Qz9ec Qz6b7 Qz4b.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz29a7 Qz2b43.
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
Qz7e.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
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
{ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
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
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame c y v(block_key_address bs)C Sx ltac:(pose proof(w2n_lt log);lia) Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Qz16f5.charge_lookup)as ->.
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
End Qz2b44.

Module Qz2b45.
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
Import Qzd6b Qz2485 Qz1f1b Qz1ef2 Qz1cc4 Qz1efd Qz1a80 Qz1ef5 Qz1a92 Qz1efc Qz1a55 Qz1a87 Qz1ef7 Qz248f Qz1a59 Qz1a6b Qz1f23 Qz1d6e Qz1f20 Qz1f22 Qz1f0f Qz1cc1 Qz1f21 Qz2486 Qz1cc2 Qz1cc0 Qz1ef9 Qzd62 Qzdb Qz3 Qz16f3 Qz1 Qz159 Qz994 Qz17e Qz16f6 Qz1713 Qz16f4 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qzd57 Qz1f2a Qz17 Qzdfe Qz2ff Qzd63 Qzef9 Qz7e Qz50 Qz18bb Qz1a52 Qz5 Qz67b Qz9fd Qz100d Qz9ec Qz6b7 Qz170f Qz179f Qz1ad8 Qz162 Qze1d Qz8c Qz12b9 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz993 Qzd6b Qzdf9 Qz1ef5 Qz1ef6 Qz1a55 Qz1ef7 Qz1a59 Qz1a6b Qz1f21 Qz1ef9 Qzd62 Qzdb Qz3 Qz1 Qz994 Qz1a85 Qzd57 Qz17 Qzdfe Qz1aa8 Qz50 Qz18bb Qz5 Qz9fd Qz9ec Qz179f Qz6b0 Qz162 Qzd66 Qz889 Qze1d.
Import Qz29a7.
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
End Qz2b45.

Module Qz2b46.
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
Import Qzd6b Qz2485 Qz1f1b Qz1ef2 Qz1cc4 Qz1efd Qz1a80 Qz1ef5 Qz1a92 Qz1efc Qz1a55 Qz1a87 Qz1ef7 Qz248f Qz1a59 Qz1a6b Qz1f23 Qz1d6e Qz1f20 Qz1f22 Qz1f0f Qz1cc1 Qz1f21 Qz2486 Qz1cc2 Qz1cc0 Qz1ef9 Qzd62 Qzdb Qz3 Qz16f3 Qz1 Qz159 Qz994 Qz17e Qz16f6 Qz1713 Qz16f4 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qzd57 Qz1f2a Qz17 Qzdfe Qz2ff Qzd63 Qzef9 Qz7e Qz50 Qz18bb Qz1a52 Qz5 Qz67b Qz9fd Qz100d Qz9ec Qz6b7 Qz170f Qz179f Qz1ad8 Qz162 Qze1d Qz8c Qz12b9 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz29a7 Qz2b45 Qz2495.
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
End Qz2b46.

Module Qz2b47.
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
Import Qz1cba Qz1f31 Qz12f9 Qz9fd Qzf0b Qzea5 Qz1830.

(* The witness reader may grow the live cache. Only the original arrays
   require an exclusion proof for a word below the old heap cursor. *)
Theorem witness_packet_word input ctxt s0 k sys s t bs pl tx msg fence first ws item lower ret
(X:word 64->N->Prop) owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2b47.

Module Qz2b48.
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
Import Qz1ef2 Qz1cc4 Qz1a55 Qz248f Qz2495 Qz2490 Qz1a59 Qz1a6b Qz1d6e Qz1f1f Qz1cc2 Qz1f2c Qz1aa1 Qz2488 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qzea5 Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz63b Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz1f31 Qz6b7 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz29a7 Qz2b45 Qz2b46 Qz2b47 Qz9fd.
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
End Qz2b48.

Module Qz2b49.
Import Qz1aa2 Qz1f39 Qzea5.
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
Import Qz29a7 Qz2b44 Qz2b48 Qz9fd.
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
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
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
End Qz2b49.

Module Qz2b4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz21c2 Qz253f Qz1f53 Qz2247 Qz21b3 Qz1d7c Qz2089 Qz223c Qz1a55 Qz248f Qz2430 Qz2541 Qz2497 Qz1f58 Qz20cd Qz22bd Qz22be Qz1f1f Qz1f41 Qzd62 Qz3 Qz160b Qz1b19 Qz436 Qz191e Qz2016 Qz1f52 Qzd91 Qz1bf Qzd8a Qzd57 Qz1ad0 Qz17 Qz13a3 Qz1b00 Qz60f Qz7e Qz1b90 Qzf0b Qz5 Qz1d Qz9ec Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Import Qz2ff Qz1a3 Qz282e Qz2b2e Qz2b49 Qz25bf Qz2e3 Qz1bed Qz1c9a Qz1b0a.
Theorem sload_packet_post input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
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
End Qz2b4a.

Module Qz2b4b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qzed7 Qz464 Qz1d80 Qz1d7f Qz1d7c Qz1d86 Qz1d94 Qz1cc1 Qz1d87 Qz1cc2 Qz1d95 Qz1d98 Qz1be5 Qz1ba1 Qzdb Qz3 Qz2f5 Qz2a5 Qz1403 Qz13d6 Qz16f6 Qz1a9d Qz1710 Qz46 Qze5 Qz1cb1 Qz1688 Qz45b Qz1017 Qzf1e Qz17 Qzdfe Qz1bdc Qz944 Qz390 Qz945 Qz31f Qz7e Qz466 Qz1233 Qz5 Qz100d Qz9ec Qz6b7 Qz4b.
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
Import Qz1cbe Qz16f4 Qz100d Qz31f Qz945 Qz944 Qz45b Qz9ec Qz6b7 Qzdfe Qz1242 Qz7e Qz3 Qz17 Qzd6c Qz6b0 Qz5 Qzd57.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1d96 Qz16f5 Qze5 Qz1688 Qz13ac.


Import Qz1d95 Qz1d97 Qz1d7f Qz1d80 Qz1d7c Qz466 Qz1233 Qz1ba1 Qz464 Qz1bdc Qz1017 Qz51 Qz45f.

Import Qz1be5 Qz1403 Qz13d2 Qz13d6 Qzed7 Qz46 Qz1cb1.


Import Qz2ff Qzdb Qz1a3 Qz1d98 Qz1bed Qz1b14 Qz113c Qz1197 Qz11a8 Qzdff Qzed6 Qz1a2 Qzd8a Qz4f4 Qzedb.
Import ListNotations.
Import Qz1d99 Qz2b2c.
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
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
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
* pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
apply(tstore_place_high x z ev rec l Fr Gap W).
-- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
-- exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(Sites site x At))as H.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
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
End Qz2b4b.

Module Qz2b4c.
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
Import Qz1be6 Qz1d7f Qz1d7c Qz20ab Qz20cc Qz1eea Qz1ee9 Qz1da1 Qz13d6 Qz1da0 Qz1d88 Qz1d9f Qz1d99 Qz1d94 Qz3 Qz2f5 Qz126 Qz160b Qz1403 Qz16f9 Qz1700 Qz16fe Qzfad Qz1bf Qze5 Qz1703 Qz1ba9 Qz160d Qz45b Qz13ff Qzf1e Qz17 Qzdfe Qz90 Qz2ff Qz19d Qz996 Qz7e Qz1a3 Qz160c Qz5 Qz1d Qz2d4 Qz9ec Qz18fe Qz6b7.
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
Import Qz1be6 Qz20c9 Qz1d7f Qz20ab Qz20ca Qzd62 Qz1bea Qz3 Qz1cad Qz126 Qz1403 Qz436 Qzfad Qz1bf Qz11f8 Qz20cb Qz1192 Qz45b Qz13ff Qz1c9a Qz17 Qz946 Qz13a3 Qz90 Qz2ff Qz60f Qz10 Qz45e Qz7e Qz1919 Qz1a3 Qz5 Qz1d6a Qz1d Qzc Qz2d4 Qz18fe Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Import Qz1d98 Qz1704 Qz16f5 Qz16ff Qz16f6 Qz1d7c Qze5 Qzd6c Qz6b7 Qz9ec Qzd57 Qzdfe.

Import Qz51 Qz50 Qz2df Qzed0 Qz20d8 Qz2b2c Qz1bed Qz113c Qz11aa Qz11a8 Qz1197 Qz13ce Qz13cb Qz2da Qzdb Qz46.
Import Qz2b4b Qz20cd.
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
Import Qz60f Qz9ff Qz119b.

Import Qz1cc4 Qz1cc3 Qz1eed Qz1d93 Qz12f9 Qz50 Qz100d Qz31f.
Import Qz1cba Qz67b.
Theorem initialized_sload_placement input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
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
End Qz2b4c.

Module Qz2b4d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz21c2 Qz253f Qz1f53 Qz2247 Qz21b3 Qz1d7c Qz2089 Qz223c Qz1a55 Qz248f Qz2430 Qz2541 Qz2497 Qz1f58 Qz20cd Qz22bd Qz22be Qz1f1f Qz1f41 Qzd62 Qz3 Qz160b Qz1b19 Qz436 Qz191e Qz2016 Qz1f52 Qzd91 Qz1bf Qzd8a Qzd57 Qz1ad0 Qz17 Qz13a3 Qz1b00 Qz60f Qz7e Qz1b90 Qzf0b Qz5 Qz1d Qz9ec Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Import Qz1a3 Qz282e Qz2b2e Qz2b49 Qz25bf Qz2e3 Qz1bed Qz1c9a Qz1b0a.
Import Qz1a85 Qz2b4a Qz113c Qz2b4c Qz2ff.
Theorem sload_packet_ready input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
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
End Qz2b4d.

Module Qz2b4e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz20b5 Qz20fe Qz2063 Qz2068 Qz2430 Qz253d Qz2725 Qz2727 Qz2726 Qz20c7 Qz1f41 Qz21ae Qz1f55 Qzd62 Qzdb Qz3 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd8a Qz113c Qz22 Qz13c1 Qz1ba9 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz60f Qz10 Qz1be8 Qz7e Qz50 Qz1a3 Qz5 Qz1d Qzc Qz1175.
Import Qz2802 Qz2b2f Qz2097 Qz2214 Qz160b Qz437 Qz1d6e Qzd57 Qz6b0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import Ast.
Import ListNotations.

Import Qz1c3f Qz9ec Qz2b4d Qz2816 Qz1a55 Qz1a6b Qz21b3 Qz21b4 Qz2097 Qz2430 Qz25bf Qz2b23 Qz1ad0 Qz1830.
Lemma sload_packet_iteration input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(block_key_address bs)+64<=w2n log ->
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
End Qz2b4e.

Module Qz2b4f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20b5 Qz21b3 Qz20fe Qz2097 Qz27f6 Qz2063 Qz27f8 Qz2430 Qz282b Qz1f41 Qz1f55 Qz3 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd57 Qzf43 Qzf Qz2a3 Qz2c4 Qz90 Qz60f Qz10 Qz1911 Qz7e Qz5 Qz190e Qz1d Qzc Qz1175.
Import Qz282c Qz2803 Qz2b30 Qz160b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Import Qz2b4e Qz2817 Qz1a55 Qz25bf Qz1a6b Qz1830 Qz9ec Qz21b4.
Theorem boundary_writes_sload start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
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
End Qz2b4f.

Module Qz2b50.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2088 Qz2063 Qz2061 Qz205f Qz2068 Qz2727 Qz1f55 Qzd62 Qz1cad Qz13d2 Qz13cd Qz13ce Qz1b19 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qzd8a Qz113c Qz22 Qz13c1 Qz1c9a Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz2c4 Qz2ff Qz60f Qz10 Qz1c30 Qz1be8 Qz7e Qz50 Qz51 Qz1c99 Qz1b90 Qz1a3 Qz5 Qz1d Qzc Qz2cd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.

(* A storage update may allocate an inner table. Preserve separation for
   each suspended caller directly, allowing a different row set on exit. *)
Lemma growing_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection(dec_clock x))pc in
(forall root stack ev rec tail l u,
current_chain (dec_clock x) ev rec tail ->
reached Qz1d.entry_call start frame_dispatch_call en ->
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
assert(Iter:reached Qz1d.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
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
End Qz2b50.

Module Qz2b51.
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
Import Qzd6b Qz29a7 Qz1a59 Qz233a Qz3 Qz1 Qz436 Qz22 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz7e Qz18bb Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem optional_packet sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2b51.

Module Qz2b52.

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
Import Qz22b1 Qz249f Qz212e Qz1efc Qz2b51 Qz29a7 Qz1a55 Qz1a59 Qz1a6b Qz2122 Qz1d6e Qz2110 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qz7e Qz115a Qz50 Qz1a3 Qz5 Qz1d Qz1605 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem sstore_packet_selection sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(Save:packet_reservations s after bs tx msg fence first sel).
{ apply(packet_reservations_trans s account after bs tx msg fence first sel (packet_reservations_frame s account bs tx msg fence first sel Entry)).
exact(optional_packet sel input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path) At)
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
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(Save:packet_reservations s after bs tx msg fence first sel).
{ apply(packet_reservations_trans s account after bs tx msg fence first sel (packet_reservations_frame s account bs tx msg fence first sel Entry)).
exact(resident_packet sel input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path) At)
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
End Qz2b52.

Module Qz2b53.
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
Import Qzd6b Qz2119 Qz254e Qz249c Qz2127 Qz2126 Qz2122 Qz1 Qz1718 Qz1721 Qz1a85 Qzd57 Qz1611 Qz17 Qzefa Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz1605 Qz162.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

(* The journal can change. Every disjoint owned range is frozen, even
   on an outer miss followed by publication of the new inner table. *)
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
End Qz2b53.

Module Qz2b54.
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
Import Qz22b1 Qz255a Qz2b52 Qz1a55 Qz2b53 Qz22b4 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qz1ebf Qzd57 Qz17 Qz1aa8 Qz1aa4 Qz60f Qz7e Qz115a Qzf0b Qz5 Qz67b Qz9fd Qz1d Qz6b0 Qz889 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem set_storage_located_packet input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
mapped start ->reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2b54.

Module Qz2b55.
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
Import Qz1ef2 Qz1cc4 Qz20dd Qz29a7 Qz1a55 Qz248f Qz2495 Qz2490 Qz1a6b Qz1d6e Qz1f1f Qz2b45 Qz2488 Qz2b47 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qzea5 Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz63b Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz9fd Qz1d Qz9ec Qz1f31 Qz6b7 Qz1830.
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
End Qz2b55.

Module Qz2b56.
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
Import Qz1ef2 Qz1cc4 Qz2b48 Qz1f40 Qz2292 Qz2b55 Qz20fd Qz29a7 Qz1a55 Qz248f Qz2499 Qz249a Qz2496 Qz1a6b Qz1f39 Qz2132 Qz2133 Qz213a Qz215e Qz1d6e Qz1f1f Qz109f Qzd62 Qzdb Qz3 Qz1 Qz436 Qz1a85 Qze5 Qzd57 Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz1a3 Qzf0b Qz5 Qz9fd Qz100d Qz1d Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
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
End Qz2b56.

Module Qz2b57.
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
Import Qz1cc4 Qz1efd Qz22b1 Qz1f40 Qz2292 Qz255b Qz1efc Qz29a7 Qz1a55 Qz2702 Qz27fa Qz2704 Qz248f Qz24a1 Qz249a Qz1a59 Qz1a6b Qz24a3 Qz24a6 Qz1f15 Qz1f39 Qz2132 Qz2135 Qz214a Qz2136 Qz1d6e Qz1f1f Qz2b43 Qz2804 Qz2b56 Qz2810 Qzd62 Qzdb Qz3 Qzf16 Qz352 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qz1ebf Qzd57 Qz45b Qz1c2b Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz1a3 Qzf0b Qz5 Qz67b Qz9fd Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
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

runtime_tables_owning h bs tx msg fence first sel ->apart_from sel cache ->
sel base len ->w2n msg+176<=w2n base ->contained_word base len loc ->
G h ->R h items ->
let Live:=fun u=>G u /\pinned_reads origin u bs tx msg /\memory u loc=memory h loc /\pending_reservations h u bs pl rows n bo arr tx log builder msg fence first in
pinned_reads origin h bs tx msg ->
(forall site args x p ls rt v z,lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
Live x ->Qz7e.entry_call x(strlit "set_storage")args p ls rt ->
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
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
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
End Qz2b57.

Module Qz2b58.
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
Import Qz1cc4 Qz22b1 Qz2812 Qz249f Qz24a4 Qz1f40 Qz280e Qz2292 Qz255b Qz1efc Qz1a55 Qz2704 Qz248f Qz1a59 Qz1a6b Qz24b1 Qz2b54 Qz1f39 Qz22a1 Qz2161 Qz1d6e Qz1f1f Qz2b57 Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz436 Qz1a85 Qze5 Qz1ebf Qzd57 Qz45b Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz12f9 Qz115a Qz1a3 Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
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
End Qz2b58.

Module Qz2b59.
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
Import Qz1ef2 Qz1cc4 Qz21e4 Qz22b1 Qz2217 Qz1f40 Qz1d7c Qz20fd Qz1a55 Qz2704 Qz1a68 Qz248f Qz242d Qz1a59 Qz1a6b Qz1f39 Qz1d6e Qz1f1f Qz2b58 Qz1f42 Qzd62 Qzdb Qz3 Qz2f5 Qz160b Qz13d6 Qz16f9 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qz46 Qze5 Qz1ba9 Qz1ebf Qzd57 Qz1192 Qz160d Qzf1e Qz17 Qz2ff Qz60f Qz19d Qz996 Qz7e Qz9ff Qz12f9 Qz51 Qz1a3 Qz160c Qzf0b Qz5 Qz67b Qz9fd Qz100d Qz1d Qz9ec Qz6b7 Qz1830.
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
assert(Mode:created_key h bs tx msg fence first target \/Qz1ebf.separated_block_account_key bs target).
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
End Qz2b59.

Module Qz2b5a.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz24a7 Qz1d7c Qz1a55 Qz2b2e Qz2430 Qz24b5 Qz1f41 Qz2841 Qz1f42 Qzd62 Qz3 Qz160b Qz1b19 Qz436 Qz191e Qzd91 Qz1bf Qzd8a Qz113c Qzd57 Qz1ad0 Qz1c9a Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz115a Qz1b90 Qz1b0a Qz1a3 Qzd6c Qz5 Qz67b Qz1d Qz9ec Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.

Theorem store_packet_post input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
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
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,relocated_segment s p b len ->
forall x,contained_word b len x ->memory t x=memory s x) ->
rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables Heap.
destruct(store_dispatch_placement input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf)
as(Obs & Place & Buffer & Hot).
pose proof Joint as(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }

pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _).
split;[|exact Buffer].
refine(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site)) Call N Hp X C _ Heap Place Obs Hot).
intros owns Init;exists owns;split;[|auto].
destruct(proj1 Target ev E)as(pm & addr & Ptr & Cell & [K|K] & Where).
- refine(proj1(saved_store_reservations input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL Fr Gap Align L (proj1 Ix) _ Before KeyGap After ltac:(lia) BA ltac:(lia) Older Marks Key Layout Fetch Call) Tables owns Init).
exists pm,addr;auto.
- refine(proj1(created_store_reservations input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L (proj1 Ix) _ Before KeyGap After ltac:(lia) BA ltac:(lia) Older Marks Key Layout Fetch Call) Tables owns Init).
exists pm,addr;auto.
Qed.
End Qz2b5a.

Module Qz2b5b.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf61 BBCopy Qz282e Qz2549 Qz255d Qz2316 Qz1d7c Qz2089 Qz2061 Qz1a55 Qz248f Qz2430 Qz254c Qz1f58 Qz230d Qz228a Qz1f1f Qz1f41 Qz1f42 Qzd62 Qz3 Qz160b Qz13d2 Qz1b19 Qz436 Qz191e Qz2016 Qz1f52 Qzd91 Qz1bf Qz46 Qz2e3 Qzd8a Qzd57 Qz1ad0 Qz17 Qz13a3 Qz60f Qz7e Qz115a Qz1b90 Qz5 Qz1d Qz9ec Qz1b08 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.

Theorem store_tail_rows input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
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
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
current_chain s ev rec tail ->
tail_separated s tail bs pl rows n bo arr tx log buf address msg fence first lo ->
observed_equal s t ev rec ->
tail_separated t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Chain Old Obs.
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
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

intros p prev I.
destruct(saved_parent_index p prev rec tail I)as(ch & J).
assert(Edge:parked_edge s ch p)by(exists ev,rec,tail;exact(conj Chain J)).
pose proof(proj2(proj2(proj1(proj1(proj2(proj2 Target)) ch p Edge))))as LogP.
assert(Single:reserved_chain s bs tx msg fence first [(p,prev)]).
{ destruct C as(owns & Rt & All);exists owns;split;[exact Rt|].
intros q r [Eq|Bad];[injection Eq as <- <-;exact(All p prev (or_intror I))|contradiction]. }
pose proof(reserve_active_packet s bs tx msg fence first p prev [] Single LogP)as RX.
destruct(nested_records_above _ _ _ _ _ N p prev I)as(AboveP & Fp).
assert(Hi:above_active_frame s t ev).
{ pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
intros x Xhi;apply Obs;split;[right;exact Xhi|].
intro Ex;subst x;rewrite frame_slot_offset in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(parked_allocations_high s t ev p prev Hi Fp AboveP (proj1(proj2(proj1(proj2 X)))p prev I))as Back.
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:sstore_word ev (ev+n2w 112)%w).
{ intros i Im Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in Im;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(packet_live_rows s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Old p prev I))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J0 Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J0 as[Y|[Y|[Y|[Y|[Y|[Y|[Y|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }

destruct Position as[K0|K0].
- destruct(located_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s p) items ws cache (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q H=>Safe q(proj2(Both q H))) Off112 ltac:(lia) Lev)
as(_ & RT & advanced & RowsT & Apart).
apply(packet_from_rows t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT).
intros q Hit base len c width Alloc;exact(Apart q Hit base len c width (Back base len Alloc)).
- destruct(created_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s p) items ws cache (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q H=>Safe q(proj2(Both q H))) Off112 ltac:(lia) Lev)
as(_ & RT & advanced & RowsT & Apart).
apply(packet_from_rows t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT).
intros q Hit base len c width Alloc;exact(Apart q Hit base len c width (Back base len Alloc)).
Qed.
End Qz2b5b.

Module Qz2b5c.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz282e Qz21b3 Qz1d7c Qz2061 Qz1a55 Qz2014 Qz2430 Qz1f58 Qz1f1f Qz1f41 Qz2b59 Qz2b5a Qz2b5b Qz25bf Qz1f42 Qzd62 Qz3 Qz160b Qz1b19 Qz436 Qz191e Qz2016 Qzd91 Qz1bf Qz2e3 Qzd8a Qz113c Qzd57 Qz1ad0 Qz1c9a Qz17 Qz13a3 Qz60f Qz7e Qz115a Qz18bb Qz1b90 Qz1b0a Qzd6c Qz5 Qz1d Qz9ec Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.

Theorem store_packet_ready input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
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
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
current_chain s ev rec tail ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
suspended_clear s msg ->
tail_separated s tail bs pl rows n bo arr tx log buf address msg fence first lo ->
(rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev) /\
tail_separated t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables Chain ((Res & Pack) & Clear & _) Susp OldTail.
assert(Post:rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev).
2:{ split;[exact Post|].
exact(store_tail_rows input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Chain OldTail (proj2(proj2(proj1 Post)))). }
refine(store_packet_post input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables _).
pose proof Joint as(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }

destruct Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
intros p prev I base len Seg watch CellX.
pose proof(chain_cache_gap s ev rec tail bs pl tx msg fence first ws cache Chain C (proj1 Prefix) Loc (Clear ev E) Susp p prev I)as Away.
destruct C as(owns & Rt & Protect).
pose proof(runtime_table_restriction s bs tx msg fence first owns (relocated_segment s p)
(fun u v H=>proj1(Protect p prev I u v H)) Rt)as RX.
assert(Old:packet_live s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
{ destruct I as[Eq|InTail];[injection Eq as <- <-;exact(Pack ev E)|exact(OldTail p prev InTail)]. }
destruct(packet_live_rows s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Old)as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros b0 l0 c width J0 Seg0;apply(Sep0 b0 l0 c width);[|exact Seg0].
destruct J0 as[Y|[Y|[Y|[Y|[Y|[Y|[Y|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }

refine(sstore_dispatch_word (relocated_segment s p) base len watch ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L (proj1 Ix) (proj1 Target ev E) Before KeyGap After O BA Low Older Marks Above
(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint) Key Work PW Placed Loc Prefix Sep Rows RX Away _ Packet Seg
(proj2(Protect p prev I base len Seg)) CellX Fetch Call).
intros q J u v c width H;exact(Safe q (proj2(Both q J)) u v c width (or_introl H)).
Qed.
End Qz2b5c.

Module Qz2b5d.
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
Import Qz20b5 Qz2b23 Qz2b50 Qz21b4 Qz21b3 Qz20fe Qz2097 Qz2063 Qz2061 Qz1a55 Qz2068 Qz2430 Qz1a6b Qz1f41 Qz21ae Qz2815 Qz2b5c Qz25bf Qz1f55 Qzd62 Qz3 Qz437 Qz160b Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz22 Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz1c3f Qz60f Qz10 Qz1be8 Qz7e Qz1a3 Qz5 Qz1d Qzc Qz9ec Qz1830.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import Ast.
Import ListNotations.

Lemma store_packet_iteration input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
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
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 85)) ->
Head y /\banked_buffer_head start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Older Above Packet Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(Prior x Past On Strict)as(_ & _ & Joint).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(growing_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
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

assert(HeadU:read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first u).
{ refine(sstore_head_reads input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path FromHead TimeSys _ Je SP Nib PL Before After O BA Low Older Above Packet KeyGap Kpl Fetch Call Ge Key ltac:(lia) Ready Len).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))). }
assert(Old:tail_separated en tail bs pl rows n bo arr tx log buf address msg fence first lo)
by exact(tail_separated_frame (dec_clock x) en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl (proj2(proj2 Live) ev rec tail Cs)).
destruct(store_packet_ready input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Here TimeSys N (proj1 J) (proj1(proj2 J)) (proj1(meter_ranges x en Meter eq_refl)) Je
SP Nib OriginHead (ex_intro _ driver Path) PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key (proj1(proj2 Ready)) (proj2(proj2(proj1(proj1 Je))))
Older Above Packet Ready Len Buf (proj1(proj1(proj1 HeadU)))
(conj(proj1 Cs)(conj(proj1(proj2 Cs))(spill_chain_memory (dec_clock x) en ev rec ((ev,rec)::tail) eq_refl (proj2(proj2 Cs)))))
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)
(suspended_same x en msg eq_refl Clear) Old)as(Post & Rows).
exact(conj Post(conj HeadU(fun _=>Rows))).
Qed.
End Qz2b5d.

Module Qz2b5e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20b5 Qz21b3 Qz20fe Qz1a55 Qz2430 Qz2b4f Qz1f41 Qz2b5d Qz2818 Qz25bf Qz2803 Qz282c Qz3 Qz160b Qz436 Qz1c6 Qzd57 Qzf43 Qzf Qz2a3 Qz2c4 Qz90 Qz60f Qz7e Qz5 Qz1d Qz9ec Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Theorem boundary_writes_storage start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo /\
(1<clock x -> suspended_clear x msg) /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
w2n pl+64<=w2n bs ->
boundary_writes start head cut bs pl rows n bo arr tx log buf address msg fence first lo after_store_reads ->
boundary_writes start head cut bs pl rows n bo arr tx log buf address msg fence first lo after_transient.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After Older Above Packet Le Prior Credit Snap PL Other.
refine(boundary_writes_sload start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop
D Eq Sys Path U P Time Floor Nib ltac:(lia) BA ltac:(lia) Gap Before After Le Prior Credit Snap PL _).
intros x y j Pr On Run Next End Meter Sep Bank W Cases.

pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)85)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(store_partition _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx & Targets & Pack & Clear & kb & Kpl & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in *.
exact(store_packet_iteration input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop
D U P Sys Path Time Floor Nib O BA Low Gap Before After Older Above Packet Pr On Run ltac:(lia) Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Qz2b5e.

Module Qz2b5f.
Import Qz436.
Import Qz11fa.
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
Import Qz67b Qz162 Qz46 Qz9fd Qz1d Qz17 Qz7e Qz1.
Open Scope N_scope.
Import Qzf0b Qz1554 Qzc30 Qzd66 Qz6b5.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qz436.
Import Qz9fd Qzc30 Qz67b Qz162.
Import Qz9f7 Qz1 Qz17 Qz7e.
Import Qzdea Qzf0b Qz6b5 Qzd66 Qz6b3.
Import Base.
Import words alignment.
Import Qz1 Qz46 Qz17 Qz7e Qz67b Qz162.
Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qz9f7 Qzf0b.

Import Qz1554.
Import Qz11fa.
Import Qz269a Qz19ae.
Import Qz1553.
Import Qz29e4 Qz5f4 Qz1ad Qz60f.
Import Qz1552 Qz1a42 Qz155e Qz29e6 Qz26ae Qz13e7.
Theorem beacon_publish_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first (owns:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
w2n msg+176<=w2n packet ->owns packet bytes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h,heap_ptr_at s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
rows_at_base s bs arr ->rows_at_base t bs arr.
Proof.
intros Runtime (hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & _) After Own Dom Byte WriteAll R0.
pose proof Runtime as(h & os & fs & ws & Ptr & Al & Max & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tr & Warm & Gr & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,lookup_layout_cell bs tx msg ((os++fs)++ws) a ->memory t a=memory s a).
{ intros a [BB|[TT|[Msg| (r & b & size & I & Seg & Cell)]]];apply Write;unfold contained_word in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b size Seg)as(_ & _ & End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold segment_apart in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->instance_ready t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
exact(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0).
Qed.

Theorem beacon_publish_runtime {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
w2n msg+176<=w2n packet ->owns packet bytes ->96<=bytes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M (T & C & S) After Own Len D B Keep Keys St.
pose proof T as(h & os & fs & ws & H & _ & _ & Bs & Tx & Fence & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit).
pose proof(Limit packet bytes Own)as(_ & _ & End).
pose proof(w2n_lt h).
assert(Hp:forall p,heap_ptr_at s p ->heap_ptr_at t p)by(intros p P;unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact P).
split.
- apply(publish_runtime_tables s t bs tx msg fence first owns packet bytes T Own Len ltac:(lia) ltac:(lia) After ltac:(lia));try assumption;apply Keys;cbn;tauto.
- split.
+ apply(packet_frame_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)h h msg fence first owns packet bytes M C H(Hp h H)(N.le_refl _)T Own After ltac:(lia));try assumption;try(apply Keys;cbn;tauto).
intros a _ Apart;apply Keep;intros i I E;subst a;rewrite frame_slot_offset in Apart by lia;lia.
+ apply(beacon_storage_keep s t bs tx buf arr msg fence first owns T S D B Hp St).
intros p P a _ A;apply Keep;intros i I E;subst a.
destruct A as[Early|(b & len & Cell & Away)].
* rewrite frame_slot_offset in Early by lia;lia.
* specialize(Away packet bytes Own);unfold segment_apart in Away;unfold contained_word in Cell;rewrite frame_slot_offset in Cell by lia;lia.
Qed.
End Qz2b5f.

Module Qz2b60.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz1cc4 Qz1f40 Qz2640 Qz2692 Qz25eb Qz2693 Qz26ac Qz1f39 Qzd62 Qz3 Qz2f5 Qzd68 Qz1a01 Qz46 Qz17 Qz26ae Qz155e Qz19d Qz7e Qz4b9 Qzf0b Qz67b Qz9ae Qz5f5 Qz162 Qz9f7.
Open Scope N_scope.

Import lemmas.
Import list.
Import extra.
Import Qz26be Qz26af Qzefa Qz9fa Qz211a Qz9fd Qz50 Qz1cba.

Lemma scan_data_unique {F}(s:state 64 F)ws bs pl msg X Y item q:
scan_cache_data s ws bs pl msg X item ->scan_cache_data s ws bs pl msg Y q ->q=item.
Proof.
intros(_ & _ & (_ & P) & _ & _ & (top & B' & W' & S' & T') & _)
(_ & _ & (_ & Slot) & _ & _ & (stop & B & W & S & T) & _).
refine(reusable_address_unique s stop top q item
(conj B(conj W(conj S(fresh_contents_reusable _ _ _ _ _ _ T))))
(conj B'(conj W'(conj S'(fresh_contents_reusable _ _ _ _ _ _ T')))) _).
congruence.
Qed.

Definition scan_row_seed {F}(b:state 64 F)bs pl msg sources :=
forall ws item X,FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->
scan_cache_data b ws bs pl msg X item ->
forall p k,scan_high_arrays msg item p k ->
forall q l,storage_iterator_segments sources q l ->segment_apart q l p k.

Lemma published_row_seed {F}(s t b:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet sources:
scan_exit_cache s bs pl rows n bo arr tx log buf msg fence first packet ->
(forall r,List.In r sources ->table_bytes r=32 ->cache_safe_row s r) ->
88<=w2n pl ->w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
state_frame b=state_frame t ->scan_row_seed b bs pl msg sources.
Proof.
intros(ws & item & kb & PW & (Live & _) & Placed & Loc & Gap) Rows Low Bound Fit D Byte Keep Name Frame.
pose proof Live as(h & Ptr & _ & _ & _ & W & Slot & Width & Older & Ready).
assert(Data:scan_cache_data s ws bs pl msg (scan_high_arrays msg item) item).
{ exact(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj(ex_intro _ h Ready)(conj Loc(fun _ _ J=>J)))))))). }
change(scan_row_seed(state_frame b) bs pl msg sources);rewrite Frame.
change(scan_row_seed t bs pl msg sources).
intros w q X Key At p k High u l (r & I & Size & Seg).
rewrite Name,W in Key;injection Key as <-.
assert(Next:scan_cache_data t ws bs pl msg (scan_high_arrays msg item) item).
{ refine(scan_cache_data_kept s t ws bs pl msg _ item Low D Byte _ _ Data).
- intros c len a J C;apply Keep;intros i Lt E;subst a.
pose proof(Gap c len J)as Apart;unfold contained_word in C;unfold segment_apart in Apart.
rewrite frame_slot_offset in C by lia;lia.
- intros a _ E;apply Keep;intros i Lt Eq;subst a;rewrite frame_slot_offset in E by lia;lia. }
pose proof(scan_data_unique t ws bs pl msg _ _ item q Next At)as Eq;subst q.
exact(Rows r I Size ws item Live u l p k Seg(proj1 High)).
Qed.
End Qz2b60.

Module Qz2b61.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz14be Qz1430 Qz10a8 Qz67b Qz14f3 Qz14ef.
Open Scope N_scope.

(* Two catalogs may reserve differently sized regions for the same
   list. Retain just the subregions covered on both sides. *)
Definition common_zones (z y:list_zones):list_zones :=
fun ad k b len=>covers_list_region(z ad k)b len /\covers_list_region(y ad k)b len.

Lemma cover_smaller (z:word 64->N->Prop)b n m:
covers_list_region z b n ->m<=n ->covers_list_region z b m.
Proof. intros(p & l & H & A & B) L;exists p,l;split;[exact H|lia]. Qed.

Lemma cover_self (z:word 64->N->Prop)b n:
z b n ->covers_list_region z b n.
Proof. intros H;exists b,n;split;[exact H|lia]. Qed.

Lemma resident_common {F}(s:state 64 F) z y ad k off width:
resident_account_list s(z ad k)ad off width ->
resident_account_list s(y ad k)ad off width ->
resident_account_list s(common_zones z y ad k)ad off width.
Proof.
intros(l & d & n & c & A & W & B & C & D & E & G & H & L & R)
(l' & d' & n' & c' & A' & W' & B' & C' & D' & E' & G' & H' & L' & R').
rewrite A in A';injection A' as <-.
pose proof(proj1 W')as J;rewrite(proj1 W)in J;injection J as <-.
assert(Header:covers_list_region(common_zones z y ad k)l 24)
by(apply cover_self;exact(conj L L')).
destruct(N.le_ge_cases c c')as[U|U].
- exists l,d,n,c;do 9(split;[assumption|]).
apply cover_self;split;[exact R|exact(cover_smaller _ _ _ _ R' (N.mul_le_mono_r _ _ width U))].
- exists l,d,n',c';do 9(split;[assumption|]).
apply cover_self;split;[exact(cover_smaller _ _ _ _ R (N.mul_le_mono_r _ _ width U))|exact R'].
Qed.

Definition joined_parts (a b:word 64->N->Prop) p k:=a p k \/b p k.
Definition shared_records (r t:word 64->Prop) ad:=r ad /\t ad.

Lemma common_lists {F}(s:state 64 F)hp a b r t z y:
account_list_catalog s hp a r z ->account_list_catalog s hp b t y ->
account_list_catalog s hp (joined_parts a b)(shared_records r t)(common_zones z y).
Proof.
intros [L R C D E H] [L' R' C' D' E' H'];constructor.
- intros ad [A B] k;exact(resident_common s z y ad k _ _ (L ad A k)(L' ad B k)).
- intros ad [A B];destruct(R ad A)as(p & l & S & U).
exists p,l;split;[now left|exact U].
- intros ad k p n [A B] [(q & l & S & U & V) _].
destruct(C ad k q l A S)as(w & m & T & X & Y);exists w,m;split;[now left|lia].
- intros ad peer k p n [A _] [B _] [(q & l & S & U & V) _].
destruct(D ad peer k q l A B S);unfold segment_apart;lia.
- intros ad peer k j [A _] [B _] N0 p n q m [(u & i & S & X & Y) _] [(v & l & T & U & V) _].
destruct(E ad peer k j A B N0 u i v l S T);unfold segment_apart;lia.
- intros ad k p n [A _] [(q & l & S & U & V) _];pose proof(H ad k q l A S);lia.
Qed.

Lemma common_protected a b r t z y p n:
catalog_protected_region a r z p n \/catalog_protected_region b t y p n ->
catalog_protected_region(joined_parts a b)(shared_records r t)(common_zones z y)p n.
Proof.
intros [((q & m & Q & X) & D & E)|((q & m & Q & X) & D & E)].
- split;[exists q,m;split;[now left|exact X]|split].
+ intros ad [A _];exact(D ad A).
+ intros ad k u l [A _] [(v & i & S & U & V) _].
destruct(E ad k v i A S);unfold segment_apart;lia.
- split;[exists q,m;split;[now right|exact X]|split].
+ intros ad [_ A];exact(D ad A).
+ intros ad k u l [_ A] [_ (v & i & S & U & V)].
destruct(E ad k v i A S);unfold segment_apart;lia.
Qed.
End Qz2b61.

Module Qz2b62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz2b61 Qz14be Qz1428 Qz192b Qz186 Qz17c Qz67d Qz696 Qz68e Qz681 Qz67a Qz5c5 Qz5bb.
Open Scope N_scope.

Lemma layout_unique {F}(s:state 64 F)(hp:word 64) tab k n o pos cap nx k' n' o' pos' cap' nx':
insertion_table_layout s tab k n o pos 20 24 cap ->
node_header s tab(n2w 0)nx cap 24 ->w2n o+(cap+1)*8<=w2n hp ->
insertion_table_layout s tab k' n' o' pos' 20 24 cap' ->
node_header s tab(n2w 0)nx' cap' 24 ->w2n o'+(cap'+1)*8<=w2n hp ->
k=k' /\n=n' /\o=o' /\cap=cap'.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & K & N0 & _ & O) H B
(_ & _ & _ & _ & _ & _ & _ & K' & N' & _ & O') H' B'.
refine(conj(slot_value_eq _ _ _ _ _ K K')(conj(slot_value_eq _ _ _ _ _ N0 N')(conj(slot_value_eq _ _ _ _ _ O O')_))).
pose proof(w2n_lt hp);apply small_n2w_inj;[lia|lia|].
exact(slot_value_eq s tab 80 _ _ (H 80 _ (or_intror(or_intror(or_introl eq_refl))))
(H' 80 _ (or_intror(or_intror(or_introl eq_refl))))).
Qed.

Lemma common_index {F}(s:state 64 F)hp tab a b (r t:word 64->Prop):
builder_index s hp tab 20 24 a(fun _ ad=>r ad) ->
builder_index s hp tab 20 24 b(fun _ ad=>t ad) ->
builder_index s hp tab 20 24(joined_parts a b)(fun _ ad=>shared_records r t ad).
Proof.
intros[(k & n & o & h & L & H & R & J & K & N0 & O & B & S)|
((k & n & o & h & pos & nx & S & ((L & H) & U) & D & E & J & K & N0 & O & B) & T)]
[(q & m & w & i & L' & H' & R' & J' & Q & M & W & B' & S')|
((q & m & w & i & pos' & nx' & S' & ((L' & H') & U') & D' & E' & J' & Q & M & W & B') & T')];
destruct(layout_unique s hp tab _ _ _ _ _ _ _ _ _ _ _ _ L H B L' H' B')as(Ek & En & Eo & Ec);
subst q m w.
- left;exists k,n,o,h;do 8(split;[assumption|]).
intros u l [A|A];[exact(S u l A)|rewrite Ec;exact(S' u l A)].
- left;exists k,n,o,h;do 8(split;[assumption|]).
intros u l [A|A];[exact(S u l A)|rewrite Ec;exact(S' u l A)].
- left;exists k,n,o,i;do 8(split;[assumption|]).
intros u l [A|A];[rewrite <-Ec;exact(S u l A)|exact(S' u l A)].
- right;split.
+ exists k,n,o,h,pos,nx;split.
* intros u l [A|A];[exact(S u l A)|rewrite Ec;exact(S' u l A)].
* split;[exact(conj(conj L H)U)|];do 6(split;[assumption|]);exact B.
+ destruct T as(ns & next & A & C & Values),T' as(ns' & next' & A' & C' & Values').
pose proof(slot_value_eq _ _ _ _ _ A A')as Eq;subst ns'.
pose proof(slot_value_eq _ _ _ _ _ C C')as Eq;subst next'.
exists ns,next;split;[exact A|split;[exact C|]].
intros j v Valid Link Value u Agree;split.
* apply(Values j v Valid Link Value u);intros b0 len x P;apply Agree;now left.
* apply(Values' j v Valid Link Value u);intros b0 len x P;apply Agree;now right.
Qed.

Lemma common_directory {F}(s:state 64 F)hp tab a b r t z y:
catalog_directory s hp tab a r z ->catalog_directory s hp tab b t y ->
catalog_directory s hp tab(joined_parts a b)(shared_records r t)(common_zones z y).
Proof.
intros(H & N0 & L & B & I & C)(_ & _ & _ & B' & I' & C').
refine(conj H(conj N0(conj L(conj _(conj(common_index s hp tab a b r t I I')
(common_lists s hp a b r t z y C C')))))).
intros p n [A|A];[exact(B p n A)|exact(B' p n A)].
Qed.
End Qz2b62.

Module Qz2b63.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz2b61 Qz2b62 Qz14be Qz1a27 Qz19b6 Qz162 Qz14f3 Qz67b Qz14f1 Qz154e Qz1759 Qz14e9.
Open Scope N_scope.

(* Join two existential catalog witnesses at the same state. The storage
   side retains its registry, the other supplies additional protected ranges. *)
Lemma common_scan {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X
(extra:word 64->N->Prop):
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(indexed_storage_scan_ownership X s dir packet) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ ps rs zs=>forall p l,extra p l ->catalog_protected_region ps rs zs p l) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun h ps rs zs=>indexed_storage_scan_ownership X s dir packet h ps rs zs /\
forall p l,extra p l ->catalog_protected_region ps rs zs p l).
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & A & D & B & Y & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Warm) & (origin & registry & regions & Inv & Ac & Private) & ix & Ix & Size & Rd & Prot) & IX)
(_ & h & b & t & y & _ & _ & _ & H & Dir & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & More) & _).
assert(h=hp)by(unfold heap_ptr_at in A,H;rewrite A in H;now injection H);subst h.
pose proof(common_directory s hp dir parts b records t zones y D Dir)as Joint.
pose proof(common_protected parts b records t zones y)as Both.
assert(Ret:forall p l,catalog_protected_region parts records zones p l ->
catalog_protected_region(joined_parts parts b)(shared_records records t)(common_zones zones y)p l).
{ intros p l P;apply Both;now left. }
split;[exact T|exists hp,(joined_parts parts b),(shared_records records t),(common_zones zones y),old,fresh,index].
do 18(split;[shelve|]);exact IX.
Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Floor as(L & M & N0);split;[exact L|split].
+ intros ad [R _];exact(M ad R).
+ intros ad k p l [R _] [(q & i & Z & U & V) _];pose proof(N0 ad k q i R Z);lia.
- destruct Regions as(Bs & Tr & Cell & Buf & Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[exact(Ret _ _ Packet)|]|split;[split|]].
+ destruct Warm as(M & warm & Rows & Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R & P);split;[exact R|intros p len S;exact(Ret _ _ (P p len S))].
+ exists origin,registry,regions;split;[exact Inv|split;[exact Ac|]].
intros p len Owned;destruct(Private p len Owned)as(Rec & Cat);split.
* intros ad [R _];exact(Rec ad R).
* intros q m (ad & k & [R _] & (u & i & Z & U & V) & _).
destruct(Cat u i(ex_intro _ ad(ex_intro _ k(conj R Z))));unfold segment_apart;lia.
+ exists ix;split;[exact Ix|split;[exact Size|split;[exact Rd|]]].
intros p l S;exact(Ret _ _ (Prot p l S)).
+ intros p l S;apply Both;right;exact(More p l S).
Qed.
End Qz2b63.

Module Qz2b64.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2692 Qz25eb Qz2691 Qz13e7 Qzd62 Qz14f3 Qzd68 Qz2673 Qz1a3f Qz1a27 Qz19b6 Qzf0b Qz67b Qz9fd Qz162.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qz2b63 Qz26f2 Qz2640 Qz1a22 Qz211a Qz26a7 Qz18b3 Qz26aa.

(* At storage entry the storage index is still below the builder buffer.
   Account-index relocation is handled by the explicit separation in
   source_carry. Use the same catalog for the registry and cache. *)
Lemma scan_high_seed {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64) X sources item len0 segs:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
source_carry b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 segs ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(indexed_storage_scan_ownership X s dir packet) ->
named_storage_index_span s dir buf ->w2n buf+64<=w2n tx ->
(forall p k,scan_high_arrays msg item p k ->segs p k) ->
(forall p k,segs p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0) ->
(forall p k,scan_high_arrays msg item p k ->forall q l,storage_iterator_segments sources q l ->segment_apart q l p k) ->
scan_high_obligations s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns (Slab & Runtime & _ & Kai) Reg Span Hi Incl Inside Peer.
split.
- intros p k High;split.
+ intros q l [I|(h & ix & Pt & Name & R & S)].
* exact(Peer p k High q l I).
* pose proof(proj2(Span h ix Pt Name R q l S)).
pose proof(proj1(Inside p k(Incl p k High))).
destruct Runtime as(_ & _ & _ & _ & _ & _ & _ & _ & TX & _).
left;lia.
+ intros h ix Pt Name R q l S.
destruct(Kai h ix Pt R Name p k q l (or_introl(Incl p k High)) S);[now right|now left].
- split.
+ exact(runtime_subset s bs tx msg fence first _ _ Runtime (fun p k H=>or_intror(Incl p k H))).
+ apply(common_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _ Reg).
destruct Slab as(T & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & (Heat & Protect) & IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact IX].
intros p k High;destruct(Inside p k(Incl p k High))as(Low & Upper).
exact(protected_inside_region _ _ _ _ _ _ _ Protect Low Upper).
Qed.
End Qz2b64.

Module Qz2b65.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2692 Qz25eb Qz2691 Qz13e7 Qzd62 Qz14f3 Qzd68 Qz2673 Qz1a3f Qz1a27 Qz19b6 Qzf0b Qz67b Qz9fd Qz162.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qz2b63 Qz26f2 Qz2640 Qz1a22 Qz211a Qz26a7 Qz18b3 Qz26aa.

Import Qz2b60 Qz2b64 Qz2693 Qz26ab Qz2694 Qz1654 Qz19bb.

Definition protected_payload {F}(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources :=
88<=w2n pl /\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
scan_cache_data s ws bs pl msg X item /\
scan_high_obligations s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.




Lemma protected_entry {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64) X sources item len0 segs ws seed:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
source_carry b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 segs ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(indexed_storage_scan_ownership X s dir packet) ->
named_storage_index_span s dir buf ->w2n buf+64<=w2n tx ->
(forall p k,scan_high_arrays msg item p k ->segs p k) ->
(forall p k,segs p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0) ->
scan_row_seed b bs pl msg sources ->
88<=w2n pl ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
scan_cache_data b ws bs pl msg seed item ->(forall p l,seed p l ->X p l) ->
memaddrs s=memaddrs b ->be s=be b ->index_scan_observations b s tx (scan_input_words pl bs) ->
protected_payload s s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Src Reg Span Hi Incl Inside Peer Low W W' Data Ext Dom Byte (_ & Keep).
split;[exact Low|exists ws,item;split;[exact W'|split]].
- pose proof Data as(_ & _ & _ & _ & _ & _ & _ & InX).
refine(scan_data_extend s ws bs pl msg (scan_high_arrays msg item) X item _
(fun p l J _=>Ext p l(InX p l J))).
refine(scan_data_above_payload b s ws bs pl msg _ item Low Dom Byte _
(fun a A E=>Keep a(conj A E))(scan_data_extend b ws bs pl msg seed _ item Data(fun p l J _=>J))).
intros p k a J;exact(proj1(proj2(proj2 Src))p k a(Incl p k J)).
- exact(scan_high_seed b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item len0 segs
Src Reg Span Hi Incl Inside (Peer ws item seed W Data)).
Qed.
End Qz2b65.

Module Qz2b66.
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
Import Qz14be Qz13e7 Qz1428 Qz14e8 Qz14f3 Qz1550 Qz14e7 Qz154f Qz14e6 Qz17 Qz67b Qz9fd Qz162 Qz9f7.
Open Scope N_scope.


(* Minimize the directory once, so that independently obtained frames
   for different protected intervals all apply to the same witness. *)
Definition necessary_record {F}(s:state 64 F) hp tab (v:word 64):=
forall ps rs zs,catalog_directory s hp tab ps rs zs ->rs v.

Lemma minimize_directory {F}(s:state 64 F) hp tab parts records zones:
catalog_directory s hp tab parts records zones ->
catalog_directory s hp tab parts (necessary_record s hp tab) zones.
Proof.
intros D;pose proof D as(H & N0 & L & B & Index & Lists).
assert(Sub:forall v,necessary_record s hp tab v ->records v)by(intros v R;exact(R _ _ _ D)).
refine(conj H(conj N0(conj L(conj B(conj _ _))))).
- destruct Index as[E|(Live & ns & nx & Nodes & Next & Values)];[now left|right;split;[exact Live|]].
exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v Range Tag Val t Agree ps rs zs (_ & _ & _ & _ & Alt & _).
destruct Alt as[(ks & ms & ord & half & _ & Header & _)|(_ & ms & mx & M & X & Entries)].
+ pose proof(proj2(Header 64 (n2w 1) (or_intror(or_introl eq_refl))))as One.
rewrite (proj2 Next) in One;injection One as ->.
change(0<w2n i<1)in Range;lia.
+ pose proof(proj2 M)as N;rewrite(proj2 Nodes)in N;injection N as <-.
pose proof(proj2 X)as P;rewrite(proj2 Next)in P;injection P as <-.
exact(Entries i v Range Tag Val s (fun _ _ _ _ _=>eq_refl)).

- destruct Lists as[A C D0 E G I];constructor.
+ intros v R;exact(A v (Sub v R)).
+ intros v R;exact(C v (Sub v R)).
+ intros v k b len R;exact(D0 v k b len (Sub v R)).
+ intros v q k b len R Q;exact(E v q k b len (Sub v R)(Sub q Q)).
+ intros v q k j R Q;exact(G v q k j (Sub v R)(Sub q Q)).
+ intros v k b len R;exact(I v k b len (Sub v R)).
Qed.

Lemma necessary_piece {F}(s:state 64 F)hp tab a b t z y p n:
catalog_directory s hp tab b t y ->
directory_read_piece s hp tab a (necessary_record s hp tab) z p n ->
directory_read_piece s hp tab b t y p n.
Proof.
intros D [Piece|[(R & E)|(ad & k & R & Slot & E)]].
- exact(directory_read_piece_origin s s hp hp tab b a t y D
ltac:(intros;reflexivity) p n (or_introl Piece)).
- right;left;exact(conj (R _ _ _ D) E).
- right;right;exists ad,k;exact(conj (R _ _ _ D)(conj Slot E)).
Qed.
End Qz2b66.

Module Qz2b67.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qz154f Qz14e7 Qz14be Qz9fd Qz67b Qz9f7 Qz13e7 Qzefa Qz1444.

Import Qz1430 Qz1431 Qz10a8 Qzdb Qz46 Qz4b.
Open Scope N_scope.

(* Track the storage covered by each published list. Only the record
   slot and the three header words have to be preserved. *)
Definition resident_reads {F}(s:state 64 F)(records:word 64->Prop)(region:word 64->N->Prop):=
forall ad,records ad ->forall k,resident_account_list s region ad(account_list_offset k)(account_list_width k).

Lemma resident_reads_frame {F}(s t:state 64 F)hp tab parts records zones area:
resident_reads s records area ->
(forall b len,directory_read_piece s hp tab parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
resident_reads t records area.
Proof.
intros Lists Same;intros ad A k;destruct(Lists ad A k)as(l & d & n & cap & Slot & Words & Used & Cap & Width & Order & Before & Span & Head & Buf).
assert(Field:gas_cell t ad(account_list_offset k)=Word l).
{ unfold gas_cell;rewrite(Same ad 40(or_intror(or_introl(conj A eq_refl))));[exact Slot|unfold contained_word].
assert(O:account_list_offset k<=32)by(destruct k;cbn;lia);rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia. }
assert(Header:forall off,off<=16 ->gas_cell t l off=gas_cell s l off).
{ intros off O;unfold gas_cell;apply(Same l 24);[right;right;exists ad,k;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt d);lia);lia]. }
exists l,d,n,cap;split;[exact Field|split;[unfold vector_words;rewrite !Header by lia;exact Words|]].
exact(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))).
Qed.


(* The same frame transports an address ceiling, a separation predicate,
   or a conjunction of both. No monotonicity of the predicate is needed. *)
Definition catalog_reads_within {F}(s:state 64 F)hp directory segments records zones (region:word 64->N->Prop) :=
(forall b len,directory_read_piece s hp directory segments records zones b len ->region b len) /\
(forall item,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address item)) ->
instance_ready s hp item ->forall b len,instance_segments item b len ->region b len) /\resident_reads s records region.

Lemma catalog_reads_within_frame {F}(s t:state 64 F)hp top directory segments more records zones region index:
catalog_directory s hp directory segments records zones ->
catalog_reads_within s hp directory segments records zones region ->
(forall b len,directory_read_piece s hp directory segments records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
instance_ready s hp index ->instance_ready t top index ->
catalog_reads_within t top directory more records zones region.
Proof.
intros Dir (Directory & Index & Lists) Keep Global Same Old New;split.
- intros b len Piece;apply Directory.
exact(directory_read_piece_origin s t hp top directory segments more records zones Dir Keep b len Piece).
- split;[|exact(resident_reads_frame s t hp directory segments records zones region Lists Keep)].
intros item Name Ready b len Piece.
assert(At:table_address item=table_address index).
{ rewrite Same,Global in Name;now injection Name. }
pose proof(reusable_address_unique t top top item index
(fresh_instance_is_reusable t top item Ready)(fresh_instance_is_reusable t top index New)At)as ->.
exact(Index index Global Old b len Piece).
Qed.

Import Qz1550 Qz154e Qz14f2 Qz14e9 Qz14be Qz151c Qzd62 Qz162 Qz50 Qz14e3 Qz151e.

Definition withdrawal_catalog_within {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell /\
catalog_reads_within s hp directory segments records zones region.

Lemma withdrawal_catalog_within_forget {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor region ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & _).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.

Lemma withdrawal_catalog_within_same_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:
state_frame t=state_frame s ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor region ->
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor region.
Proof.
intros Same (hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
exists hp,segments,records,zones;split.
- exact(catalog_directory_same_frame s t hp directory segments records zones Same Dir).
- split.
+ change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+ split.
* exact(separated_builder_index_same_frame s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)buf segments records zones Same Ix).
* split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(catalog_reads_within(state_frame t)hp directory segments records zones region).
now rewrite Same.
Qed.
End Qz2b67.

Module Qz2b68.
Import Qz14e3.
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
Import Qz14be Qz13e7 Qz1428 Qz14e8 Qz14f3 Qz1550 Qz14e7 Qz154f Qz14e6 Qz17 Qz67b Qz9fd Qz162 Qz9f7.
Import Qz2b66 Qz2b67 Qz50.
Open Scope N_scope.

(* The merge may replace a directory witness or grow the heap. This
   relation tracks just the list regions of records still in the index. *)
Definition resident_area {F}(s:state 64 F) tab area:=
exists hp ps rs zs,catalog_directory s hp tab ps rs zs /\resident_reads s rs area.

Definition carries_residents {F}(s t:state 64 F)tab:=
forall area,resident_area s tab area ->resident_area t tab area.

Lemma carries_frame {F}(s t:state 64 F)tab:
state_frame t=state_frame s ->carries_residents s t tab.
Proof.
intros E area (hp & ps & rs & zs & Dir & R).
exists hp,ps,rs,zs;split;[exact(catalog_directory_same_frame s t hp tab ps rs zs E Dir)|].
change(resident_reads(state_frame t)rs area);now rewrite E.
Qed.

Lemma carries_step {F}(s t:state 64 F)hp top tab ps rs zs:
catalog_directory s hp tab ps rs zs ->
mapped s ->memaddrs t=memaddrs s ->be t=be s ->heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall p n,directory_read_piece s hp tab ps rs zs p n ->
forall x,contained_word p n x ->memory t x=memory s x) ->
carries_residents s t tab.
Proof.
intros Dir M Dom Byte Ptr Grow Name Same area (h & a & r & z & D & Lists).
pose proof(proj1 D)as H;unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as <-.
set(required:=necessary_record s hp tab).
assert(Keep:forall p n,directory_read_piece s hp tab ps required zs p n ->
forall x,contained_word p n x ->memory t x=memory s x).
{ intros p n P;exact(Same p n(necessary_piece s hp tab ps ps rs zs zs p n Dir P)). }
exists top,ps,required,zs;split.
- exact(catalog_directory_piece_frame s t hp top tab ps ps required zs
(minimize_directory s hp tab ps rs zs Dir) M Dom Byte Ptr Grow (or_introl eq_refl) Name Keep).
- refine(resident_reads_frame s t hp tab ps required zs area _ Keep).
intros ad A k;exact(Lists ad (A _ _ _ D) k).
Qed.
End Qz2b68.

Module Qz2b69.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.

Import Qz2b68 Qz50.
Theorem mixed_union_carries {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached Qz1d.entry_call initial union_body s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
carries_residents s t directory.
Proof.
intros regular owns M At (h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & DirGap & IndexGap)
Bin Tin Sizes D S Dst Src Run.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre (post++fresh)item r))as Incl.
destruct(mixed_union_preserves_directory initial s t hp extended item peers other directory parts records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(carries_step s t hp top directory parts records zones Dir (path_mapped _ _ _ _ M At)
Dom Byte P (proj1 Span) (eq_trans(proj1(proj2 FinalDir))(eq_sym(proj1(proj2 Dir))))
(fun p n J x C=>ReadCells p n x J C)).
Qed.

Theorem direct_union_carries {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet) in
mapped initial ->reached Qz1d.entry_call initial (union_field_call off)s ->List.In off [24;8;40;16;48] ->
Inv s ->evaluate(union_field_call off,s)=(None,t) ->carries_residents s t dir.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(matched_withdrawal_rows off Off)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[account_index_table]))by(apply in_or_app;auto).
destruct(row_binding_member s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(row_binding_member s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(direct_union_return s t off bs tx (table_address source)(table_address target)(path_code _ _ (proj1 M) _ _ At)
Bs Ts DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
pose proof(growing_runtime_catalog_frame s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:gas_cell en bs(record_offset br)=Word(table_address target))
by(change(gas_cell(state_frame en)bs(record_offset br)=Word(table_address target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:gas_cell en tx(record_offset tr)=Word(table_address source))
by(change(gas_cell(state_frame en)tx(record_offset tr)=Word(table_address source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
intros area R.
apply(carries_frame end_ t dir Exit area).
exact(mixed_union_carries initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body area
(carries_frame s en dir Entry area R)).
Qed.
End Qz2b69.

Module Qz2b6a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz2b61 Qz2b62 Qz14be Qz14e7 Qz154f Qz14e8 Qz14e6 Qz67b Qz17 Qz162.
Open Scope N_scope.

(* The directory can have many valid catalogs. Intersect record names
   before using an older read bound from a different catalog. *)
Lemma common_piece {F}(s:state 64 F)hp tab a b r t z y p n:
catalog_directory s hp tab b t y ->
directory_read_piece s hp tab (joined_parts a b) (shared_records r t) (common_zones z y) p n ->
directory_read_piece s hp tab b t y p n.
Proof.
intros D [Piece|[([_ R] & E)|(ad & k & [_ R] & Slot & E)]].
- exact(directory_read_piece_origin s s hp hp tab b (joined_parts a b) t y D
ltac:(intros;reflexivity) p n (or_introl Piece)).
- right;left;exact(conj R E).
- right;right;exists ad,k;auto.
Qed.

Definition old_directory {F}(s:state 64 F)tab limit:=
exists hp parts records zones,catalog_directory s hp tab parts records zones /\
forall p n,directory_read_piece s hp tab parts records zones p n ->w2n p+n<=limit.

Lemma old_directory_seed {F}(s:state 64 F)hp tab parts records zones:
catalog_directory s hp tab parts records zones ->old_directory s tab(w2n hp).
Proof.
intro Dir;exists hp,parts,records,zones;split;[exact Dir|].
intros p n P;exact(proj2(proj2(directory_piece_bounds s hp tab parts records zones Dir p n P))).
Qed.

Lemma old_directory_keep {F}(s t:state 64 F)hp top tab limit:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->contained_word p n x ->memory t x=memory s x) ->
old_directory s tab limit ->old_directory t tab limit.
Proof.
intros M H Stop Grow Dom Byte Key Keep(h & a & r & z & D & Low).
assert(h=hp)by(destruct D as(P & _);unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst h.
assert(Read:forall p n,directory_read_piece s hp tab a r z p n ->
forall x,contained_word p n x ->memory t x=memory s x).
{ intros p n P x X;destruct(directory_piece_bounds s hp tab a r z D p n P)as(L & N & _).
exact(Keep p n x L N (Low p n P) X). }
exists top,a,r,z;split.
- exact(catalog_directory_piece_frame s t hp top tab a a r z D M Dom Byte Stop Grow(or_introl eq_refl)Key Read).
- intros p n P;exact(Low p n(directory_read_piece_origin s t hp top tab a a r z D Read p n P)).
Qed.
End Qz2b6a.

Module Qz2b6b.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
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
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554.
Import Qz2a2a Qz2b6a Qz2b61 Qz2b62 Qz14f3.
Theorem old_catalog_read_frame {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp packet bytes limit:
old_directory s dir limit ->mapped s ->heap_ptr_at s hp ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
exists parts records zones old fresh index,
let members:=old++fresh in
let reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
catalog_directory s hp dir parts records zones /\
(forall p n,directory_read_piece s hp dir parts records zones p n ->w2n p+n<=limit) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
reusable_instance_group s hp reg members /\FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) /\instance_ready s hp index /\
forall (t:state 64 F) top,heap_ptr_at t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,inner_catalog_piece s hp bs tx dir parts records zones members index b len ->contained_word b len a ->memory t a=memory s a) ->
runtime_catalog_apart_from_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros (h2 & b & t0 & y & D2 & Low2) M Ptr Before TxEnd (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & DirAway & IndexAway).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(h2=hp)by(destruct D2 as(A2 & _);unfold heap_ptr_at in A2;rewrite Ptr in A2;now injection A2);subst h2.
assert(Joined:exists parts records zones,
catalog_directory s hp dir parts records zones /\
(forall p n,directory_read_piece s hp dir parts records zones p n ->w2n p+n<=limit) /\
(forall r,List.In r(old++fresh) ->catalog_separates_table parts records zones r) /\
catalog_separates_table parts records zones index /\catalog_address_floor dir records zones floor /\
withdrawal_scan_regions parts records zones bs tx buf cell /\
(forall p n,directory_read_piece s hp dir parts records zones p n ->segment_apart p n packet bytes)).
{ pose proof(common_protected parts b records t0 zones y)as Both.
assert(Ret:forall p l,catalog_protected_region parts records zones p l ->
catalog_protected_region(joined_parts parts b)(shared_records records t0)(common_zones zones y)p l).
{ intros p l P;apply Both;now left. }
exists (joined_parts parts b),(shared_records records t0),(common_zones zones y).
split;[exact(common_directory s hp dir parts b records t0 zones y Dir D2)|].
split;[intros p n0 P;exact(Low2 p n0(common_piece s hp dir parts b records t0 zones y p n0 D2 P))|].
split;[intros r I p len S;apply Ret;exact(Sep r I p len S)|].
split;[intros p len S;apply Ret;exact(Safe p len S)|].
split.
- destruct Floor as(L & M0 & N0);split;[exact L|split].
+ intros ad [R _];exact(M0 ad R).
+ intros ad k p l [R _] [(q & i & Z & U & V) _];pose proof(N0 ad k q i R Z);lia.
- split.
+ destruct Regions as(Bs & Tr & Cell & Buf & Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
+ intros p n0 P;apply DirAway.
destruct P as[Piece|[([R _] & E)|(ad & k & [R _] & Slot & E)]].
* exact(directory_read_piece_origin s s hp hp dir parts (joined_parts parts b) records zones Dir
ltac:(intros;reflexivity) p n0 (or_introl Piece)).
* right;left;exact(conj R E).
* right;right;exists ad,k;auto. }
clear Dir D2 Low2 Sep Safe Floor Regions DirAway parts records zones b t0 y.
destruct Joined as(parts & records & zones & Dir & Ceiling & Sep & Safe & Floor & Regions & DirAway).
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
exists parts,records,zones,old,fresh,index;cbn zeta;split;[exact Dir|split;[exact Ceiling|]]. refine((conj B(conj T(conj Group(conj Name(conj Ready _)))))).
intros t top Stop Grow Accounts K Dom Byte Write.
assert(BsRead:forall a,contained_word bs 80 a ->memory t a=memory s a)by(intros;apply(Write bs 80);[left;auto|assumption]).
assert(TxRead:forall a,contained_word tx 72 a ->memory t a=memory s a)by(intros;apply(Write tx 72);[right;left;auto|assumption]).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a)
by(intros r I b len a Seg W;apply(Write b len);[right;right;left;exists r;auto|exact W]).
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a)
by(intros b len Part a W;apply(Write b len);[right;right;right;left;exact Part|exact W]).
assert(Ix:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Wd;apply(Write b len);[right;right;right;right;exact Seg|exact Wd]. }
pose proof(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact BsRead]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact TxRead]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply TxRead;unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[intros b len Q;apply DirAway;exact(directory_read_piece_origin s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.
End Qz2b6b.

Module Qz2b6c.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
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

Import Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz14f1 Qz154f.
Import Qz1554.
Import Qz2a2a Qz1758 Qz2a2d Qz15bd Qz1553 Qzdea Qz11fa Qzd68 Qz1599.
Import Qz2a2e Qz2b6a Qz2b6b.
Theorem old_merge_snapshot {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src limit:
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
old_directory s dir limit ->mapped s ->Inv s ->merge_record_cells s bs tx dst src ->
exists hp old fresh warm parts records zones ix,
let members:=(old++fresh)++warm in let reads:=inner_merge_reads s hp owns members dir parts records zones ix in
heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\catalog_directory s hp dir parts records zones /\
(forall p n,directory_read_piece s hp dir parts records zones p n ->w2n p+n<=limit) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\reusable_instance_group s hp owns members /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) /\instance_ready s hp ix /\
(forall b len,reads b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
forall (t:state 64 F) top,heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b len a,reads b len ->contained_word b len a ->memory t a=memory s a) ->
(Inv t /\merge_record_cells t bs tx dst src) /\forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv LowDir Map [G C] (Ds & Ss).
pose proof G as(hp & os & fs & ws & H & A & Fit & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
destruct(runtime_group_snapshot s bs tx msg fence first hp owns G H)as(old & fresh & warm & B & T & Warm & RG & Runtime).
destruct(old_catalog_read_frame s bs pl rows n bo arr tx log buf cell dir floor hp packet bytes limit LowDir Map H ltac:(lia)ltac:(lia) C)
as(parts & records & zones & os' & fs' & ix & Dir & Low & CB & CT & CG & Name & Ready & Catalog).
assert(O:os'=old).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ CB B);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fs'=fresh).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ CT T);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os' fs';exists hp,old,fresh,warm,parts,records,zones,ix;cbn zeta.
refine(conj H(conj A(conj Fit(conj Dir(conj Low(conj B(conj T(conj Warm(conj RG(conj Name(conj Ready(conj _ _)))))))))))).
- intros b len [[Owned|(r & I & Seg)]|[Piece|Ix]].
+ exact(Bounds b len Owned).
+ destruct(proj1(proj1 RG r I))as(Base & Width & Wide & Live);exact(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg).
+ exact(directory_piece_bounds s hp dir parts records zones Dir b len Piece).
+ destruct Ready as(Base & Width & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Ix).
- intros t top P Al Span Globals Dom Byte Keep.
assert(Out:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Wd;exact(Keep b len a(or_introl(or_introl O))Wd)).
assert(BO:owns bs 80)by(left;left;left;left;auto).
assert(TO:owns tx 72)by(left;left;right;auto).
assert(Next:Inv t).
{ split.
- apply(Runtime t top P Al Span (Globals _ ltac:(cbn;tauto))(Globals (strlit "ts")ltac:(cbn;tauto)) Dom Byte).
intros a [B0|[T0|[M0|(r & b & len & I & Seg & Wd)]]].
+ exact(Out bs 80 a BO B0).
+ exact(Out tx 72 a TO T0).
+ apply(Out fence(w2n first-w2n fence)a);[left;right;auto|unfold contained_word in *;lia].
+ exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj I Seg))))Wd).
- apply(Catalog t top P(proj1 Span)(Globals (strlit "bal_accounts")ltac:(cbn;tauto))(Globals (builder_index_name false)ltac:(cbn;tauto))Dom Byte).
intros b len a [(-> & ->)|[(-> & ->)|[(r & I & Seg)|[Piece|Ix]]]] Wd.
+ exact(Out bs 80 a BO Wd).
+ exact(Out tx 72 a TO Wd).
+ exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj(in_or_app _ _ _(or_introl I)) Seg))))Wd).
+ exact(Keep b len a(or_intror(or_introl Piece))Wd).
+ exact(Keep b len a(or_intror(or_intror Ix))Wd). }
split;[split;[exact Next|split;unfold gas_cell;[rewrite(Out bs 80 _ BO);[exact Ds|]|rewrite(Out tx 72 _ TO);[exact Ss|]];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|].
assert(PO:withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(BB:withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl PO))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl BB)))).
intros a Field;apply(early_catalog_fields_from_region_frame s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Field].
intros b len x R Wd;exact(Out b len x(or_introl(or_introl(or_introl R)))Wd).
Qed.
End Qz2b6c.

Module Qz2b6d.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1434 Qz9fd Qzd65 Qz67e Qz665 Qz65e Qz9f7 Qz67b Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz162 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz15c1 Qz15c2 Qzd6c Qz15b9.
Import Qz15c3 Qze97 Qz1657.
Section Older.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(dst:table_instance)(rows:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached Qz1d.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")(table_address src).
Hypothesis Dst:has_word start(strlit "dst")(table_address dst).
Hypothesis Peer:List.In src rows.
Hypothesis Width:table_bytes src=table_bytes dst.
Hypothesis Unique:forall q,List.In q rows ->table_address dst<>table_address q.
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.


(* Only the destination is mutated. In particular a protected interval may
   contain the source, or overlap a read-only part of it. *)
Definition older_union_state (s:state 64 F):=
block_union_state start hp owns dst rows s /\
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(table_address dst) ->
contained_word b len x ->memory s x=memory start x.

Lemma older_union_setter s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->
older_union_state(state_frame s) ->older_union_state(state_frame t).
Proof.
intros At Run (Inv & Same);split.
- exact(block_union_setter initial start hp owns dst rows src M Root Src Dst Peer Width Unique Bounds s t rv At Run Inv).
- destruct Inv as(h & a & H & A & (Low & Hi) & Origin & Strong & Group & Keep).
apply(reusable_rows_same_frame (state_frame s)s h owns _ eq_refl)in Group.
pose proof(proj1(proj1 Group src (or_intror Peer)))as Ready.
pose proof(reusable_group_member_source_view s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(classified_union_operands initial start s (table_address src)(table_address dst) _ (proj1 M) Root Src Dst At Rows)
as(key & value & T & K & V & Fit & Query).
intros b len x B L End Cell.
set(r:=replace_arrays dst a)in *.
change(instance_ready s h r)in Strong.
pose proof Strong as(Base & _ & Str & Cont).
pose proof(table_contents_segments _ _ _ _ _ _ Cont Base Str (table_address r) 88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Limit).
change(w2n b+len<=w2n(table_address r))in End.
transitivity(memory s x);[|exact(Same b len x B L End Cell)].
refine(instance_setter_observes_segment s t h r key value rv b len Strong
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At)) H Hi T K V B L ltac:(lia) _ Run x Cell).
intros c n Seg;left;exact(N.le_trans _ _ _ End(ready_segments_above s h r Strong c n Seg)).
Qed.

Theorem union_older_words t rv:
heap_ptr_at start hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_ready start hp dst ->reusable_instance_group start hp owns(dst::rows) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(table_address dst) ->
contained_word b len x ->memory t x=memory start x.
Proof.
intros H A Hi Strong G Run.
assert(Seed:older_union_state(state_frame start)).
{ split;[|intros;reflexivity].
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[left;destruct dst;reflexivity|split;[destruct dst;exact Strong|split;[|intros;reflexivity]]]]]].
destruct dst;exact(reusable_rows_same_frame start (state_frame start) hp owns _ eq_refl G). }
exact(proj2(union_iteration_return start older_union_state (path_code _ _ (proj1 M) _ _ Root) older_union_setter t rv Run Seed)).
Qed.
End Older.
End Qz2b6d.

Module Qz2b6e.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1434 Qz9fd Qzd65 Qz67e Qz665 Qz65e Qz9f7 Qz67b Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz162 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz15c1 Qz15c2 Qzd6c Qz15b9.
Import Qz19b1 Qz1716.
Import Classical.
Import panProps.
Import Qz2b6d.
Theorem inner_union_older_step {F}(initial s en fin t:state 64 F) hp owns bs ts arr old o1 dst o2 src rv:
mapped initial ->reached Qz1d.entry_call initial union_body en ->
state_frame en=state_frame s ->state_frame t=state_frame fin ->
has_word en(strlit "src")(table_address src) ->has_word en(strlit "dst")(table_address dst) ->
List.In src(old++o1++o2) ->table_bytes src=table_bytes dst ->instance_ready s hp dst ->
top_state s hp owns bs ts arr old(o1++dst::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(table_address dst) ->
contained_word b len x ->memory t x=memory s x.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT) Eu.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Fen;exact H).
assert(ReadyDst:instance_ready en hp dst)by(change(instance_ready(state_frame en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:reusable_instance_group en hp owns(dst::rows)).
{ apply(reusable_rows_same_frame s en hp owns _ Fen);exact(group_same s hp owns _ _ InEq Grp). }
assert(Unique:forall q,List.In q rows ->table_address dst<>table_address q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
intros b len x B L End Cell.
change(memory(state_frame t)x=memory(state_frame s)x);rewrite Ft,<-Fen.
exact(union_older_words initial en hp owns dst rows src M Root Src Dst Peer Width Unique Bounds
fin rv Hen Ah Hi ReadyDst GrpE Eu b len x B L End Cell).
Qed.
End Qz2b6e.

Module Qz2b6f.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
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

Import Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz14f1 Qz154f.
Import Qz1554.
Import Qz2a2a Qz1758 Qz2a2d Qz15bd Qz1553 Qzdea Qz11fa Qzd68 Qz1599.
Import Qz2b6a Qz2b6b.
Import Qz2f5 Qz2a2e Qz15c3 Qz15c7 Qz15c0 Qz15bf.
Local Abbreviation body:=(function_body guestFn_htab_union_into).
Import Qz2b6c Qz2b6e Qz19b1 Qz1a89.
Definition old_sides {F}(s:state 64 F) tx msg (owns:word 64->N->Prop) limit:=
(forall b len,owns b len ->w2n b+len<=limit) /\
(forall hp fresh warm,
List.Forall2(represents_block_row s tx)tx_rows fresh ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
(forall r,List.In r(fresh++warm) ->reusable_instance_ready s hp r) ->
forall r,List.In r(fresh++warm) ->forall b len,instance_segments r b len ->w2n b+len<=limit) /\
(forall hp ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b len,instance_segments ix b len ->w2n b+len<=limit).

Theorem old_union_catalog {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit
hp regions old o1 dst o2 src rv:
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped initial ->reached Qz1d.entry_call initial body s ->
has_word s(strlit "src")(table_address src) ->has_word s(strlit "dst")(table_address dst) ->
List.In src(old++o1++o2) ->table_bytes src=table_bytes dst ->instance_ready s hp dst ->
top_state s hp regions bs tx arr old(o1++dst::o2) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
limit<=w2n(table_address dst) ->
old_sides s tx msg owns limit ->old_directory s dir limit ->
Inv s ->merge_record_cells s bs tx bw ow ->
(Inv t /\merge_record_cells t bs tx bw ow) /\forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv M At S D Peer Width Ready Top Run Age (Own & Side & Index) OldDir Live Cells.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(old_merge_snapshot s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit OldDir Ms Live Cells)
as(h & os & fs & ws & parts & records & zones & ix & H & A & Fit & Dir & Low & B & T & W & Group & Name & Ix & Bounds & Restore).
pose proof Top as(Ptr & _ & _ & _ & _ & Bind & _ & _ & G & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(os=old).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Bind);intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl I)))). }
subst os.
assert(R:forall r,List.In r(fs++ws) ->reusable_instance_ready s hp r).
{ intros r I;refine(proj1(proj1 Group r _));rewrite <-List.app_assoc;apply in_or_app;right;exact I. }
pose proof(inner_union_older_step initial s s t t hp regions bs tx arr old o1 dst o2 src rv
M At eq_refl eq_refl S D Peer Width Ready Top Run)as Older.
destruct(inner_union_step initial s s t t hp regions bs tx arr old o1 dst o2 src rv
M At eq_refl eq_refl S D Peer Width Ready Top Run)as(top & a & Grow & (P & Al & Max & _) & _ & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(Restore t top P Al (conj Grow Max) _ Dom Byte _).
- intros k InK;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct InK as[<-|[<-|[<-|[<-|[]]]]].
+ exact(direct_union_global_frame s t rv C Run _ (or_introl eq_refl)).
+ exact(direct_union_global_frame s t rv C Run _ (or_intror(or_introl eq_refl))).
+ exact(run_keeps_key _ _ (proj1 union_preserves_directory_name)(body,s) C (proj2 union_preserves_directory_name) _ _ Run).
+ exact(run_keeps_key _ _ (proj1 union_preserves_builder_index)(body,s) C (proj2 union_preserves_builder_index) _ _ Run).
- intros b len x Read Cell.
destruct(Bounds b len Read)as(L & Size & _).
destruct Read as[[O|(r & I & Seg)]|[Piece|Seg]].
+ exact(Older b len x L Size (N.le_trans _ _ _ (Own b len O) Age) Cell).
+ rewrite <-List.app_assoc in I;apply in_app_or in I as[I|I].
* exact(Keep b len x(or_intror(ex_intro _ r(conj(in_or_app _ _ _(or_introl I))Seg)))Cell).
* exact(Older b len x L Size (N.le_trans _ _ _ (Side hp fs ws T W R r I b len Seg) Age) Cell).
+ exact(Older b len x L Size (N.le_trans _ _ _ (Low b len Piece) Age) Cell).
+ exact(Older b len x L Size (N.le_trans _ _ _ (Index hp ix Name Ix b len Seg) Age) Cell).
Qed.
End Qz2b6f.

Module Qz2b70.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qz26a7 Qz1a20 Qz2b6f Qz9f7 Qz67b Qz9fd Qz13e7 Qz162 Qzc2d.
Open Scope N_scope.

Lemma account_index_origin_step {F}(s t:state 64 F) hp top ix:
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
instance_ready s hp ix ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len a,instance_segments ix b len ->contained_word b len a ->memory t a=memory s a) ->
builder_index_origin s t.
Proof.
intros H P Grow Ready Name Dom Byte Key Keep.
refine(same_index_origin s t hp top ix H Ready Name P _ (eq_trans Key Name)).
destruct Ready as(Base & Width & Wide & Live).
exact(conj Base(conj Width(conj Wide(table_contents_frame s t hp top _ _ _ (table_lanes ix) _ Live Grow Width eq_refl Dom Byte Keep)))).
Qed.

Lemma old_side_account_origin {F}(s t:state 64 F) tx msg owns limit hp top ix:
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
old_sides s tx msg owns limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->contained_word p n x ->memory t x=memory s x) ->
builder_index_origin s t.
Proof.
intros H P Grow Name Ready (_ & _ & Index) Dom Byte Key Keep.
refine(account_index_origin_step s t hp top ix H P Grow Ready Name Dom Byte Key _).
intros b n x B;pose proof Ready as(Base & _ & Wide & Live).
destruct(table_contents_segments _ _ _ _ _ _ Live Base Wide b n B)as(L & Size & _).
exact(Keep b n x L Size (Index hp ix Name Ready b n B)).
Qed.
End Qz2b70.

Module Qz2b71.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.

Import Qz2b68 Qz50.
Import Qz2b70 Qz1a20 Qz2f5.
Theorem mixed_union_account_origin {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached Qz1d.entry_call initial union_body s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
builder_index_origin s t.
Proof.
intros regular owns M At (h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & DirGap & IndexGap)
Bin Tin Sizes D S Dst Src Run.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre (post++fresh)item r))as Incl.
destruct(mixed_union_preserves_directory initial s t hp extended item peers other directory parts records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(account_index_origin_step s t hp top index H P (proj1 Span) IndexReady IndexName Dom Byte
(run_keeps_key _ _ (proj1 union_preserves_builder_index)(union_body,s)(path_code _ _ (proj1 M) _ _ At)
(proj2 union_preserves_builder_index) _ _ Run) _).
intros b n0 a Seg Cell;exact(Keep b n0 a (or_introl(or_intror Seg)) Cell).
Qed.

Theorem direct_union_account_origin {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet) in
mapped initial ->reached Qz1d.entry_call initial (union_field_call off)s ->List.In off [24;8;40;16;48] ->
Inv s ->evaluate(union_field_call off,s)=(None,t) ->builder_index_origin s t.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(matched_withdrawal_rows off Off)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[account_index_table]))by(apply in_or_app;auto).
destruct(row_binding_member s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(row_binding_member s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(direct_union_return s t off bs tx (table_address source)(table_address target)(path_code _ _ (proj1 M) _ _ At)
Bs Ts DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
pose proof(growing_runtime_catalog_frame s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:gas_cell en bs(record_offset br)=Word(table_address target))
by(change(gas_cell(state_frame en)bs(record_offset br)=Word(table_address target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:gas_cell en tx(record_offset tr)=Word(table_address source))
by(change(gas_cell(state_frame en)tx(record_offset tr)=Word(table_address source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
refine(builder_index_origin_trans s en t (builder_index_origin_frame s en Entry)
(builder_index_origin_trans en end_ t _ (builder_index_origin_frame end_ t Exit))).
exact(mixed_union_account_origin initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body).
Qed.
End Qz2b71.

Module Qz2b72.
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
Import Qz14be Qz13e7 Qz1428 Qz14e8 Qz14f3 Qz1550 Qz14e7 Qz154f Qz1757 Qz17 Qz67b Qz9fd Qz162 Qz9f7.
Open Scope N_scope.

(* Only values actually stored at allocated terminals must be in both sets. *)
Lemma history_builder_meet {F}(s:state 64 F) hp tab parts records more others:
builder_index s hp tab 20 24 parts(fun _ v=>records v) ->
builder_index s hp tab 20 24 more(fun _ v=>others v) ->
builder_index s hp tab 20 24 parts(fun _ v=>records v /\ others v).
Proof.
intros [E|(Live & ns & nx & Nodes & Next & Values)] Alt;[now left|right;split;[exact Live|]].
exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v Range Tag Val t Agree;split;[exact(Values i v Range Tag Val t Agree)|].
destruct Alt as[(ks & ms & ord & half & _ & Header & _)|(_ & ms & mx & M & X & Entries)].
- pose proof(proj2(Header 64 (n2w 1) (or_intror(or_introl eq_refl))))as One.
rewrite (proj2 Next) in One;injection One as ->.
change(0<w2n i<1)in Range;lia.
- pose proof(proj2 M)as N;rewrite(proj2 Nodes)in N;injection N as <-.
pose proof(proj2 X)as P;rewrite(proj2 Next)in P;injection P as <-.
exact(Entries i v Range Tag Val s (fun _ _ _ _ _=>eq_refl)).
Qed.

Lemma history_directory_meet {F}(s:state 64 F) hp tab parts records zones more others zs:
catalog_directory s hp tab parts records zones ->
catalog_directory s hp tab more others zs ->
catalog_directory s hp tab parts (fun v=>records v /\others v) zones.
Proof.
intros(H & N & L & B & Index & Lists)(_ & _ & _ & _ & Alt & _).
refine(conj H(conj N(conj L(conj B(conj (history_builder_meet s hp tab parts records more others Index Alt) _))))).
destruct Lists as[A C D E G I];constructor.
- intros v [R _];exact(A v R).
- intros v [R _];exact(C v R).
- intros v k b len [R _];exact(D v k b len R).
- intros v q k b len [R _][Q _];exact(E v q k b len R Q).
- intros v q k j [R _][Q _];exact(G v q k j R Q).
- intros v k b len [R _];exact(I v k b len R).
Qed.

Lemma history_protected_meet parts records (others:word 64->Prop) zones b len:
catalog_protected_region parts records zones b len ->
catalog_protected_region parts (fun v=>records v /\others v) zones b len.
Proof.
intros(C & A & B);split;[exact C|split].
- intros ad [P _];exact(A ad P).
- intros ad k q n [P _];exact(B ad k q n P).
Qed.

Definition history_read_limit {F}(s:state 64 F) dir ceiling:=
exists hp parts records zones,catalog_directory s hp dir parts records zones /\
catalog_reads_before s hp dir parts records zones ceiling.

Theorem history_catalog_meet {F}(s:state 64 F) bs pl rows n bo arr tx log buf cell dir floor packet bytes lo ceiling:
runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
history_read_limit s dir lo ->lo<=ceiling ->
packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>catalog_protected_region parts records zones packet bytes /\
catalog_reads_before s hp dir parts records zones ceiling).
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IX)
(top & more & others & zs & Alt & Pieces & Idx) Le.
assert(E:top=hp)by(pose proof(proj1 Alt)as A;unfold heap_ptr_at in A,H;rewrite H in A;now injection A).
subst top.
pose proof(history_protected_meet parts records others zones)as Shrink.
exists hp,parts,(fun v=>records v /\others v),zones,old,fresh,index.
split;[exact H|split;[exact(history_directory_meet s hp dir parts records zones more others zs Dir Alt)|]].
split;[exact B|split;[exact T|split;[exact Group|split;[exact Strong|split]]]].
- intros r I b len P;exact(Shrink b len (Sep r I b len P)).
- split;[exact Name|split;[exact Width|split;[exact Start|split;[exact Ready|split;[exact Apart|split;[exact Scratch|split]]]]]].
+ intros b len P;exact(Shrink b len (Safe b len P)).
+ split.
* destruct Floor as(L & R & Z);split;[exact L|split].
-- intros ad [A _];exact(R ad A).
-- intros ad k b len [A _];exact(Z ad k b len A).
* split;[exact Bound|split].
-- destruct Regions as(C & D & E & G & I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ D)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
-- split;[split;[exact(Shrink _ _ Packet)|split]|exact IX].
++ intros b len P;apply N.le_trans with lo;[apply Pieces|exact Le].
apply(directory_read_piece_origin s s hp hp dir more parts others zs Alt (fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] & L)|(ad & k & [_ A] & V & L)]].
** now left.
** right;left;auto.
** right;right;exists ad,k;auto.
++ intros r A R b len P;exact(N.le_trans _ _ _ (Idx r A R b len P)Le).
Qed.

(* Only the directory, account and list headers, and the account index
   need to be framed. Block and transaction rows may change independently. *)
Definition history_frozen {F}(s:state 64 F) dir ceiling parts records zones index:=
exists hp,catalog_directory s hp dir parts records zones /\
catalog_reads_before s hp dir parts records zones ceiling /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) /\
instance_ready s hp index.

Lemma history_frozen_limit {F}(s:state 64 F) dir ceiling parts records zones index:
history_frozen s dir ceiling parts records zones index -> history_read_limit s dir ceiling.
Proof.
intros(hp & D & B & _);exists hp,parts,records,zones;auto.
Qed.

Lemma history_frozen_step {F}(s t:state 64 F) dir ceiling parts records zones index hp top:
history_frozen s dir ceiling parts records zones index ->mapped s ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
history_frozen t dir ceiling parts records zones index.
Proof.
intros(h & Dir & Reads & Name & Ready) M H Pt Grow Dom Byte Ac Id Keep.
pose proof(proj1 Dir)as A;unfold heap_ptr_at in A,H;rewrite H in A;injection A as <-.
assert(New:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len (or_intror Seg) a Inside). }
exists top;split.
- refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Pt Grow (or_introl eq_refl) Ac _).
intros b len P;exact(Keep b len (or_introl P)).
- split;[|rewrite Id;auto].
refine(catalog_reads_before_frame s t hp top dir parts parts records zones ceiling index Dir Reads _ Name Id Ready New).
intros b len P;exact(Keep b len (or_introl P)).
Qed.
End Qz2b72.

Module Qz2b73.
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
Import Qz14be Qz13e7 Qz1428 Qz14e8 Qz14f3 Qz1550 Qz14e7 Qz154f Qz1757 Qz17 Qz67b Qz9fd Qz162 Qz9f7.
Import Qz2b72 Qz1551 Qz154e Qz14f7 Qzcff Qz9b5 Qz996 Qz7e Qz19d Qz1d Qz2ff Qz60f Qz1a3 Qz2f5 Qz1443 Qzd6a Qzd62 Qz46 Qz50 Qz5 Qz3 Qz4b.
Import Qz2b67.
Import Qz1430 Qz1431.
Open Scope N_scope.

Definition history_reads_within {F}(s:state 64 F)dir area:=
exists hp ps rs zs,catalog_directory s hp dir ps rs zs /\catalog_reads_within s hp dir ps rs zs area.

Definition history_read_seed {F}(s:state 64 F)(plan:word 64->word 64->N->Prop):=
forall hp dir,heap_ptr_at s hp ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->
history_reads_within s dir(plan hp).

Definition heap_reads (hp b:word 64) len:=w2n b+len<=w2n hp.

Lemma heap_read_seed {F}(s:state 64 F)bo arr pl rows n bs cell:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->history_read_seed s heap_reads.
Proof.
intros(_ & _ & _ & h & tab & ps & rs & zs & buf & lo & D & _) hp dir H Name.
destruct D as(P & N & Rest);unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
rewrite Name in N;injection N as <-.
exists hp,ps,rs,zs;split;[exact(conj H(conj Name Rest))|].
destruct(catalog_reads_before_frontier s hp dir ps rs zs(w2n hp)(conj H(conj Name Rest))(N.le_refl _))as(B & I).
refine(conj B(conj I _)).
destruct Rest as(_ & _ & _ & [Lists _ _ _ _ Limit]).
intros ad A k;exact(resident_list_enlarge s (zs ad k) (heap_reads hp) ad _ _
(fun p n Z=>Limit ad k p n A Z) (Lists ad A k)).
Qed.
Local Opaque evaluate guest_table guestAst.

Lemma history_scan_region {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor area:
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
history_reads_within s dir area ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell dir floor area.
Proof.
intros(hp & parts & records & zones & Dir & (old & fresh & B & T & Group & Sep) & Ix & Floor & Bound & Regions)
(top & more & others & zs & Alt & Pieces & Idx & Lists).
assert(E:top=hp)by(pose proof(proj1 Alt)as A;unfold heap_ptr_at in A;rewrite (proj1 Dir) in A;now injection A).
subst top.
pose proof(history_protected_meet parts records others zones)as Shrink.
exists hp,parts,(fun v=>records v /\others v),zones.
split;[exact(history_directory_meet s hp dir parts records zones more others zs Dir Alt)|].
split.
- exists old,fresh;split;[exact B|split;[exact T|split;[exact Group|]]].
intros r I b len P;exact(Shrink b len (Sep r I b len P)).
- split.
+ intros h xs ys H X Y G.
destruct(Ix h xs ys H X Y G)as(r & Name & Width & Start & Ready & Apart & Scratch & Safe).
exists r;split;[exact Name|split;[exact Width|split;[exact Start|split;[exact Ready|split;[exact Apart|split;[exact Scratch|]]]]]].
intros b len P;exact(Shrink b len (Safe b len P)).
+ split.
* destruct Floor as(L & R & Z);split;[exact L|split].
-- intros ad [A _];exact(R ad A).
-- intros ad k b len [A _];exact(Z ad k b len A).
* split;[exact Bound|split].
-- destruct Regions as(C & D & E & G & I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ D)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
-- split;[|exact(conj Idx (fun ad R k=>Lists ad (proj2 R) k))].
intros b len P;apply Pieces.
apply(directory_read_piece_origin s s hp hp dir more parts others zs Alt (fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] & L)|(ad & k & [_ A] & V & L)]].
++ now left.
++ right;left;auto.
++ right;right;exists ad,k;auto.
Qed.


Theorem history_fresh_catalog {F}(start s t:state 64 F)lower bs pl rows n bo arr tx log buf cell dir floor plan:
history_read_seed s plan ->mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock s ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->
active_block_transaction_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor ->
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell dir floor (plan tx).
Proof.
intros SeedArea M B At U P Time Run (_ & _ & Ix & hp & tab & parts & records & zones & buf0 & lo & Dir & _)
(top & old & fresh & Pt & _ & _ & _ & Room & _ & T & _) Scan.
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)
as(base & H & Ts & _ & Dom & Byte & Keep).
rewrite T in Ts;injection Ts as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Keys:forall key,List.In key decoder_catalog_globals ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key In;pose proof checked_fresh_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys key In);apply Bool.andb_true_iff in Keys as(C & K).
exact(run_keeps_key _ _ C (Qz996.fresh_tx_call,s)(proj1 Ms)K _ _ Run). }
pose proof(Keys(strlit "bal_accounts")ltac:(unfold decoder_catalog_globals;cbn;tauto))as Ac.
pose proof(Keys(builder_index_name false)ltac:(unfold decoder_catalog_globals;cbn;tauto))as Id.
apply(history_scan_region t bs pl rows n bo arr tx log buf cell dir floor _ Scan).
destruct Scan as(_ & _ & _ & _ & (_ & Name & _) & _).
rewrite Ac,(proj1(proj2 Dir))in Name;injection Name as <-.
destruct Ix as(h & _ & _ & _ & r & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Index & _ & _ & Ready & _).
pose proof(proj1 Dir)as A;unfold heap_ptr_at in A,Ptr;rewrite H in A,Ptr;injection A as <-;injection Ptr as <-.
destruct(SeedArea tx tab H (proj1(proj2 Dir)))as(h0 & ps & rs & zs & Alt & Within).
pose proof(proj1 Alt)as A0;unfold heap_ptr_at in A0;rewrite H in A0;injection A0 as <-.
assert(Seed:history_frozen s tab (w2n tx) ps rs zs r).
{ exists tx;exact(conj Alt(conj(catalog_reads_before_frontier _ _ _ _ _ _ _ Alt (N.le_refl _))(conj Index Ready))). }
assert(Frame:forall b len,directory_read_piece s tx tab ps rs zs b len \/instance_segments r b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len [Piece|Seg] a Cell;unfold contained_word in Cell.
- destruct(directory_piece_bounds _ _ _ _ _ _ Alt b len Piece)as(L & _ & End);apply Keep;lia.
- destruct Ready as(L & _ & Wide & Content).
destruct(table_contents_segments _ _ _ _ _ _ Content L Wide b len Seg)as(Lb & _ & End);apply Keep;lia. }
destruct(history_frozen_step s t tab _ ps rs zs r tx top Seed Ms H Pt ltac:(lia) Dom Byte Ac Id Frame)
as(final & Done & _ & _ & New).
exists final,ps,rs,zs;split;[exact Done|].
exact(catalog_reads_within_frame s t tx final tab ps ps rs zs _ r Alt Within
(fun b len J=>Frame b len(or_introl J)) Index Id Ready New).
Qed.
End Qz2b73.

Module Qz2b74.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz2b61 Qz2b62 Qz14be Qz14e7 Qz154f Qz14e8 Qz14e6 Qz67b Qz17 Qz162.
Open Scope N_scope.

(* The directory can have many valid catalogs. Intersect record names
   before using an older read bound from a different catalog. *)
Import Qz2b6a Qz2b68 Qz50.

Definition traced_directory {F}(origin s:state 64 F) tab limit:=
old_directory s tab limit /\carries_residents origin s tab.

Lemma traced_directory_seed {F}(s t:state 64 F)hp tab parts records zones:
state_frame t=state_frame s ->catalog_directory t hp tab parts records zones ->
traced_directory s t tab(w2n hp).
Proof.
intros Same Dir;exact(conj(old_directory_seed _ _ _ _ _ _ Dir)(carries_frame s t tab Same)).
Qed.

Lemma traced_directory_keep {F}(origin s t:state 64 F)hp top tab limit:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->contained_word p n x ->memory t x=memory s x) ->
traced_directory origin s tab limit ->traced_directory origin t tab limit.
Proof.
intros M H Stop Grow Dom Byte Key Keep (Old & Carry).
split;[exact(old_directory_keep s t hp top tab limit M H Stop Grow Dom Byte Key Keep Old)|].
destruct Old as(h & a & r & z & D & Low).
assert(h=hp)by(destruct D as(P & _);unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst h.
assert(Read:forall p n,directory_read_piece s hp tab a r z p n ->
forall x,contained_word p n x ->memory t x=memory s x).
{ intros p n P x X;destruct(directory_piece_bounds s hp tab a r z D p n P)as(L & N & _).
exact(Keep p n x L N (Low p n P) X). }
intros area R;exact(carries_step s t hp top tab a r z D M Dom Byte Stop Grow Key Read area(Carry area R)).
Qed.
End Qz2b74.

Module Qz2b75.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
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

Import Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz14f1 Qz154f.
Import Qz1554.
Import Qz2a2a Qz1758 Qz2a2d Qz15bd Qz1553 Qzdea Qz11fa Qzd68 Qz1599.
Import Qz2b6a Qz2b6b.
Import Qz2f5 Qz2a2e Qz15c3 Qz15c7 Qz15c0 Qz15bf.
Local Abbreviation body:=(function_body guestFn_htab_union_into).
Import Qz2b6c Qz2b6e Qz19b1 Qz1a89.
Import Qz2b6f Qzd78 Qz1444 Qzefa.
Lemma sides_intro {F}(s:state 64 F)tx msg (owns:word 64->N->Prop) limit hp fs ws ix:
(forall b len,owns b len ->w2n b+len<=limit) ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
List.Forall2(represents_block_row s msg)message_access_rows ws ->
(forall r,List.In r(fs++ws) ->reusable_instance_ready s hp r) ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
reusable_instance_ready s hp ix ->
(forall r,List.In r(ix::fs++ws) ->forall b len,instance_segments r b len ->w2n b+len<=limit) ->
old_sides s tx msg owns limit.
Proof.
intros O T W R Name Ready Low;split;[exact O|split].
- intros top f w T' W' R'.
assert(f=fs).
{ apply(reusable_bound_rows_agree s top hp tx _ _ _ T' T);intros q I;
[apply R'|apply R];apply in_or_app;now left. }
assert(w=ws).
{ apply(reusable_bound_rows_agree s top hp msg _ _ _ W' W);intros q I;
[apply R'|apply R];apply in_or_app;now right. }
subst f w;intros r I;exact(Low r(or_intror I)).
- intros top q N Q;rewrite Name in N;injection N as Eq.
pose proof(reusable_address_unique s hp top ix q Ready(fresh_instance_is_reusable s top q Q)Eq)as E.
subst q;exact(Low ix(or_introl eq_refl)).
Qed.

Lemma sides_seed {F}(s:state 64 F)bs tx msg fence first owns hp ix:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
old_sides s tx msg owns(w2n hp).
Proof.
intros(h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & W & G & _ & Bounds) Ptr Name Ready.
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(R:forall r,List.In r(fs++ws) ->reusable_instance_ready s hp r).
{ intros r I;refine(proj1(proj1 G r _));rewrite <-List.app_assoc;apply in_or_app;right;exact I. }
pose proof(fresh_instance_is_reusable s hp ix Ready)as Ix.
apply(sides_intro s tx msg owns _ hp fs ws ix (fun b len O=>proj2(proj2(Bounds b len O))) T W R Name Ix).
intros r I b len Seg.
assert(Y:reusable_instance_ready s hp r)by(destruct I as[<-|I];[exact Ix|exact(R r I)]).
destruct Y as(Base & _ & Wide & Live);exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg))).
Qed.

Lemma sides_keep {F}(s t:state 64 F)bs tx msg fence first owns limit hp ix:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
owns tx 72 ->owns fence(w2n first-w2n fence) ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
old_sides s tx msg owns limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->contained_word p n x ->memory t x=memory s x) ->
old_sides t tx msg owns limit.
Proof.
intros(h & os & fs & ws & H & _ & _ & _ & TF & FM & MF & End & _ & _ & _ & T & W & G & _ & Bounds)
Ptr TX FN Name Ready (O & S & Idx) Dom Byte Key Keep.
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(R:forall r,List.In r(fs++ws) ->reusable_instance_ready s hp r).
{ intros r I;refine(proj1(proj1 G r _));rewrite <-List.app_assoc;apply in_or_app;right;exact I. }
assert(Low:forall r,List.In r(ix::fs++ws) ->forall b len,instance_segments r b len ->w2n b+len<=limit).
{ intros r [<-|I];[exact(Idx hp ix Name Ready)|exact(S hp fs ws T W R r I)]. }
assert(Post:forall r,List.In r(ix::fs++ws) ->reusable_instance_ready t hp r).
{ intros r I;assert(Y:reusable_instance_ready s hp r)
by(destruct I as[<-|I];[exact(fresh_instance_is_reusable s hp ix Ready)|exact(R r I)]).
destruct Y as(Base & Width & Wide & Live);refine(conj Base(conj Width(conj Wide _))).
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r) _ Live (N.le_refl _) Width eq_refl Dom Byte).
intros b len x Seg Cell;destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(B & L & _).
exact(Keep b len x B L (Low r I b len Seg) Cell). }
pose proof(w2n_lt hp);destruct(Bounds tx 72 TX)as(B & _).
refine(sides_intro t tx msg owns limit hp fs ws ix O _ _ (fun r I=>Post r(or_intror I))
(eq_trans Key Name)(Post ix(or_introl eq_refl))Low).
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[exact tx_record_offsets| |exact T].
split;[exact Dom|intros x Cell;exact(Keep tx 72 x B ltac:(lia)(O tx 72 TX) Cell)].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(lia));[| |exact W].
+ intros r [<-|[<-|[]]];cbn;lia.
+ split;[exact Dom|intros x Cell].
pose proof(O _ _ FN);exact(Keep msg 176 x ltac:(lia) ltac:(lia) ltac:(lia) Cell).
Qed.
End Qz2b75.

Module Qz2b76.
Import Qz1a20 Qz2b70 Qz26a7.
Import Qz2b74 Qz2b68.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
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

Import Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz14f1 Qz154f.
Import Qz1554.
Import Qz2a2a Qz1758 Qz2a2d Qz15bd Qz1553 Qzdea Qz11fa Qzd68 Qz1599.
Import Qz2b6a Qz2b6b.
Import Qz2f5 Qz2a2e Qz15c3 Qz15c7 Qz15c0 Qz15bf.
Local Abbreviation body:=(function_body guestFn_htab_union_into).
Import Qz2b6c Qz2b6e Qz19b1 Qz1a89.
Import Qz2b6f Qz2b75 Qz1a8f Qz1a8e Qz696.

Definition merge_more {F}(origin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(s:state 64 F):=
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes s /\
merge_record_cells s bs tx bw ow /\(old_sides s tx msg owns limit /\builder_index_origin origin s) /\traced_directory origin s dir limit /\
(forall hp,heap_ptr_at s hp ->limit<=w2n hp) /\
owned_terminal_table s bw(n2w 20*n2w 8)%w(fun v=>limit<=w2n v) /\
(forall a,system_early_catalog_cells pl bo a ->memory s a=memory origin a).

Theorem merge_more_union {F}(initial origin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit
(x s t:state 64 F)hp regions old o1 dst o2 src rv:
let More:=merge_more origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit in
mapped initial ->reached Qz1d.entry_call initial body s ->state_frame s=state_frame x ->
has_word s(strlit "src")(table_address src) ->has_word s(strlit "dst")(table_address dst) ->
List.In src(old++o1++o2) ->table_bytes src=table_bytes dst ->instance_ready x hp dst ->
top_state x hp regions bs tx arr old(o1++dst::o2) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
limit<=w2n(table_address dst) ->More(state_frame x) ->More(state_frame t).
Proof.
intros More M At Frame S D Peer Width ReadyX TopX Run Age Before.
rewrite <-Frame in Before.
destruct Before as(Live0 & Cells & (Side0 & Orig0) & OldDir0 & Floor & Values & Early).
pose proof(path_mapped _ _ _ _ M At)as MapS.
pose proof TopX as(Hx & _).
assert(Ptr0:heap_ptr_at s hp)by(change(heap_ptr_at(state_frame s)hp);rewrite Frame;exact Hx).
pose proof(growing_runtime_catalog_frame (state_frame s) s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live0)as Live.
pose proof(traced_directory_keep origin (state_frame s) s hp hp dir limit MapS Ptr0 Ptr0 (N.le_refl _) eq_refl eq_refl eq_refl
ltac:(intros;reflexivity) OldDir0)as OldDir.
pose proof Live0 as(G0 & h0 & _ & _ & _ & _ & _ & ix0 & H0 & _ & _ & _ & _ & _ & _ & Name0 & _ & _ & Ix0 & _).
pose proof(sides_keep (state_frame s) s bs tx msg fence first _ limit h0 ix0 G0 H0
ltac:(left;left;right;auto) ltac:(left;right;auto) Name0 Ix0 Side0 eq_refl eq_refl eq_refl
ltac:(intros;reflexivity))as Side.
change(owned_terminal_table s bw(n2w 20*n2w 8)%w(fun v=>limit<=w2n v))in Values.
pose proof(top_state_same_frame x s hp regions bs tx arr old(o1++dst::o2)(eq_sym Frame)TopX)as Top.
assert(Ready:instance_ready s hp dst).
{ change(instance_ready(state_frame s)hp dst);rewrite Frame;exact ReadyX. }
destruct(old_union_catalog initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit
hp regions old o1 dst o2 src rv M At S D Peer Width Ready Top Run Age Side (proj1 OldDir) Live Cells)as((LiveT & CellsT) & Same).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Top as(Ptr & _).
pose proof(inner_union_older_step initial s s t t hp regions bs tx arr old o1 dst o2 src rv
M At eq_refl eq_refl S D Peer Width Ready Top Run)as Older.
assert(Low:forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->contained_word p n x ->memory t x=memory s x).
{ intros p n0 a L N U;exact(Older p n0 a L N(N.le_trans _ _ _ U Age)). }
destruct(inner_union_step initial s s t t hp regions bs tx arr old o1 dst o2 src rv
M At eq_refl eq_refl S D Peer Width Ready Top Run)as(top & a & Grow & (P & Al & Max & _) & _ & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj1 Ms)as C.
split;[exact(growing_runtime_catalog_frame t (state_frame t) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl LiveT)|split;[exact CellsT|split]].
- destruct Live as(G & h & parts & records & zones & os & fs & ix & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ix & _).
split.
2:{ refine(builder_index_origin_trans origin (state_frame s) (state_frame t) Orig0
(builder_index_origin_trans (state_frame s) s (state_frame t) (builder_index_origin_frame _ _ eq_refl) _)).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H);subst h.
exact(old_side_account_origin s (state_frame t) tx msg _ limit hp top ix Ptr P Grow Name Ix Side Dom Byte
(run_keeps_key _ _ (proj1 union_preserves_builder_index)(body,s) C (proj2 union_preserves_builder_index) _ _ Run) Low). }
exact(sides_keep s (state_frame t) bs tx msg fence first _ limit h ix G H
ltac:(left;left;right;auto) ltac:(left;right;auto) Name Ix Side Dom Byte
(run_keeps_key _ _ (proj1 union_preserves_builder_index)(body,s) C (proj2 union_preserves_builder_index) _ _ Run) Low).
- split;[exact(traced_directory_keep origin s (state_frame t) hp top dir limit Ms Ptr P Grow Dom Byte
(run_keeps_key _ _ (proj1 union_preserves_directory_name)(body,s) C (proj2 union_preserves_directory_name) _ _ Run) Low OldDir)|].
split;[|split].
+ intros q Q;change(heap_ptr_at t q)in Q;unfold heap_ptr_at in Q,P;rewrite P in Q;injection Q as <-;exact(N.le_trans _ _ _ (Floor hp Ptr) Grow).
+ destruct(bouter_row s hp regions bs tx arr old(o1++dst::o2)bw Top(proj1 Cells))as(rb & I & Addr & Sz & Rb).
rewrite <-Addr in Values|-*.
apply(owned_terminal_segment_frame s t hp rb _ _ Rb Values Dom).
intros p len y Seg;exact(Keep p len y(or_intror(ex_intro _ rb(conj(in_or_app _ _ _(or_introl I))Seg)))).
+ intros y Y;exact(eq_trans(Same y Y)(Early y Y)).
Qed.
End Qz2b76.

Module Qz2b77.
Import Qz1a20 Qz2b70 Qz26a7.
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
Import Qz14be Qz13e7 Qz1428 Qz14e8 Qz14f3 Qz1550 Qz14e7 Qz154f Qz1757 Qz17 Qz67b Qz9fd Qz162 Qz9f7.
Import Qz2b72 Qz1551 Qz154e Qz14f7 Qzcff Qz9b5 Qz996 Qz7e Qz19d Qz1d Qz2ff Qz60f Qz1a3 Qz2f5 Qz1443 Qzd6a Qzd62 Qz46 Qz50 Qz5 Qz3 Qz4b.
Import Qz2b67.
Import Qz1430 Qz1431.
Open Scope N_scope.

Import Qz2b73 Qz2b66 Qz2b68 Qz2b76 Qz2b6f Qz2b6a Qz2b74 Qz2a2d Qz696 Qzdb Qzd6b Qzd68.

Definition prior_frontier {F}(s:state 64 F)bs dir (bound:word 64):=
history_reads_within s dir (heap_reads bound) /\
exists bw,gas_cell s bs 32=panSem.Word bw /\
owned_terminal_table s bw(n2w 20*n2w 8)%w(fun v=>w2n bound<=w2n v).

(* The first merge starts with no block inners. The companion keeps
   the directory, account index and resident vector buffers below the
   initial heap pointer, and publishes only values above that pointer. *)
Theorem prior_frontier_of_merge {F}(origin s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow bound ps rs zs:
catalog_directory origin bound dir ps rs zs ->
merge_more origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow (w2n bound) s ->
w2n tx+72<=w2n bound /\prior_frontier s bs dir bound.
Proof.
intros D (_ & (Slot & _) & ((Below & _ & Index) & _) & ((top & parts & records & zones & Alt & Read) & Carry) & _ & Term & _).
split;[apply Below;left;left;right;auto|].
split;[|exists bw;auto].
assert(Seed:resident_area origin dir (heap_reads bound)).
{ exists bound,ps,rs,zs;split;[exact D|].
destruct D as(_ & _ & _ & _ & _ & [Lists _ _ _ _ Limit]).
intros ad A k;exact(resident_list_enlarge origin (zs ad k) (heap_reads bound) ad _ _
(fun p n Z=>Limit ad k p n A Z) (Lists ad A k)). }
destruct(Carry _ Seed)as(h & more & others & extra & Later & Live).
assert(h=top)by(pose proof(proj1 Alt)as P;pose proof(proj1 Later)as H;unfold heap_ptr_at in H,P;rewrite H in P;now injection P).
subst h.
exists top,more,(necessary_record s top dir),extra.
split;[exact(minimize_directory _ _ _ _ _ _ Later)|].
split;[intros c l J;exact(Read c l (necessary_piece _ _ _ _ _ _ _ _ _ _ Alt J))|].
split;[exact(Index top)|].
intros ad A;exact(Live ad (A _ _ _ Later)).
Qed.
End Qz2b77.

Module Qz2b78.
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
Import Qzdb Qz3 Qz1 Qz687 Qz689 Qz685 Qz68d Qz17 Qz686 Qz15d6 Qz19b1 Qz196 Qz19d Qz7e Qz50 Qz659 Qz5 Qz9fd Qz1d Qz1a8e Qz1a8d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).


Definition miss_companion {F}(initial:state 64 F) owns bs ts arr o b (More:state 64 F->Prop):=
forall u2 v2 r2 flag key src,reached Qz1d.entry_call initial select_and_union u2 ->
FLOOKUP(locals u2)(strlit "bouter")=Some b ->
FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->
eval u2 select_inner=Some(ValWord(n2w 1)) ->
evaluate(select_and_union,u2)=(r2,v2) ->normal_control r2 ->
typed_arm_inv owns bs ts arr o b key src(state_frame u2) ->More(state_frame u2) ->More(state_frame v2).

Theorem hit_companion {F}(initial:state 64 F) owns bs ts arr o b (More:state 64 F->Prop) (lower:N):
mapped initial ->miss_companion initial owns bs ts arr o b More ->
(forall x bw,More(state_frame x) ->b=ValWord bw ->gas_cell x bs 32=panSem.Word bw ->
outer_values x bw (fun v=>lower<=w2n v)) ->
(forall x en fin h old o1 q o2 qs rv,
reached Qz1d.entry_call initial union_body en ->state_frame en=state_frame x ->
has_word en(strlit "src")(table_address qs) ->has_word en(strlit "dst")(table_address q) ->
List.In qs(old++o1++o2) ->table_bytes qs=table_bytes q ->instance_ready x h q ->
top_state x h owns bs ts arr old(o1++q::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
lower<=w2n(table_address q) ->More(state_frame x) ->More(state_frame fin)) ->
forall u v r flag key src,reached Qz1d.entry_call initial get_outer_entry u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(get_outer_entry,u)=(r,v) ->normal_control r ->
typed_arm_inv owns bs ts arr o b key src(state_frame u) ->More(state_frame u) ->More(state_frame v).
Proof.
intros M Miss Floor Hit u v r flag key src R Lo Lb Ls Nf E N Arm Given.
pose proof(path_code _ _ (proj1 M) _ _ R)as C.
pose proof R as R0;unfold get_outer_entry in R0,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock u=?0)eqn:Cl;[injection E as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:Qz7e.entry_call u(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]pc ls sh)by(exists vs;auto).
destruct(get_arguments u pc ls sh C Entry)as(-> & bw' & key' & Lbw & Ek & Lt & Lk).
rewrite fix_clock_evaluate in E.
set(eg:=set_locals ls(dec_clock u))in *.
destruct(evaluate(get_body,eg))as[res g0]eqn:Run.
destruct res as[[| | | |m| |]|];try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
pose proof(continuation_run(strlit "m")(Comb[One;One])_ _ get_inner_cont u _ _ _ m g0 Entry Run S1 S2)as Step1.
destruct(shaped_pair m S1)as(f & val & ->).
set(u1:=set_var(strlit "m")(panSem.RStruct[ValWord f;ValWord val])(set_locals(locals u)g0))in *.
destruct(evaluate(get_inner_cont,u1))as[r1 z]eqn:Cont;injection E as <- <-.
assert(Ru1:reached Qz1d.entry_call initial get_inner_cont u1)by exact(reached_child _ _ _ _ _ _ R0 Step1).
assert(Fg:state_frame g0=state_frame eg)by exact(get_return_frame eg g0 _ C Run).
set(u2:=set_var(strlit "binner")(ValWord(n2w 0))u1).
assert(Ru2:reached Qz1d.entry_call initial select_and_union u2)
by(eapply reached_child;[exact Ru1|exact(dec_run(strlit "binner")One(panLang.Const(n2w 0))select_and_union u1(ValWord(n2w 0))eq_refl eq_refl)]).
unfold get_inner_cont in Cont;rewrite evaluate_eqn in Cont;cbn[evaluate_body eval]in Cont.
rewrite(proj2(bool_decide_spec _)eq_refl)in Cont.
change(set_locals(locals u1|+(strlit "binner",ValWord(n2w 0)))u1)with u2 in Cont.
change(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm
(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))
(Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]))with select_and_union in Cont.
destruct(evaluate(select_and_union,u2))as[r2 z2]eqn:Body;injection Cont as <- <-.
change(More(state_frame z2)).
assert(Lu2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals u2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold u2,u1;rewrite flookup_set_other by congruence;rewrite flookup_set_other by congruence;reflexivity. }
assert(Mloc:FLOOKUP(locals u2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold u2;rewrite flookup_set_other by discriminate;apply flookup_set_same. }
assert(G:eval u2 select_inner=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0))).
{ unfold select_inner;cbn[eval];rewrite Mloc;reflexivity. }
destruct(word_cmp Equal f(n2w 0))eqn:Fz.
{ (* miss *)
assert(Back:state_frame u=state_frame u2)by(change(state_frame u=state_frame g0);rewrite Fg;reflexivity).
rewrite Back in Given;apply(Miss u2 z2 r2 flag key src Ru2);[rewrite Lu2 by discriminate;exact Lb|rewrite Lu2 by discriminate;exact Ls|exact G|exact Body|exact N| |exact Given].
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & Rest);exists x0,h,old,others,Src,bw,ow;split;[|exact Rest].
rewrite Fx;change(state_frame u=state_frame g0);rewrite Fg;reflexivity. }
pose proof Body as Body0;unfold select_and_union in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If select_inner fresh_publication existing_inner,u2))as[ri zi]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br.
cbn[ValWord]in Br;rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Br;cbn[negb]in Br.
unfold existing_inner in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body eval]in Br;rewrite Mloc in Br.
replace(if 1 <? list.LENGTH[ValWord f;ValWord val]then Some(list.EL 1[ValWord f;ValWord val])else None)with(Some(ValWord val))in Br by reflexivity.
assert(Valid:is_valid_value u2 Local(strlit "binner")(ValWord val)=true).
{ unfold is_valid_value;change(match FLOOKUP(locals u2)(strlit "binner")with Some w=>bool_decide(shape_of(ValWord val)=shape_of w)|None=>false end=true).
unfold u2;rewrite flookup_set_same;apply(proj2(bool_decide_spec _));reflexivity. }
rewrite Valid in Br;injection Br as <- <-.
set(u3:=set_var(strlit "binner")(ValWord val)u2)in Body.
assert(Ru3:reached Qz1d.entry_call initial inner_union_call u3)
by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ u2 u3 Br0)]).
assert(C3:code u3=guest_table)by exact(path_code _ _ (proj1 M) _ _ Ru3).
unfold inner_union_call in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval u3)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code u3)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(clock u3=?0)eqn:Cl2;[injection Body as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Entry2:Qz7e.entry_call u3(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)
by(exists vs2;auto).
destruct(union_arguments u3 pc2 ls2 sh2 C3 Entry2)as(-> & dw & sw & Ldw & Esw & Ld & Lsr).
rewrite ?fix_clock_evaluate in Body.
set(en2:=set_locals ls2(dec_clock u3))in *.
destruct(evaluate(union_body,en2))as[res2 fin]eqn:Run2.
destruct res2 as[[| | | |rv| |]|];try solve[injection Body as <- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as <- <-;exact(False_ind _ N)|injection Body as <- <-].
change(More(state_frame fin)).
assert(Ren:reached Qz1d.entry_call initial union_body en2)
by(eapply reached_child;[exact Ru3|exact(called_run _ _ _ u3 _ _ _ Entry2)]).
assert(Fu3:state_frame u3=state_frame u)by(change(state_frame g0=state_frame u);rewrite Fg;reflexivity).
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & T & Eb & Cb & Eo & Co & SrcP & Own & Iv & Lnk & Psrc & Krow).
assert(Fx0:state_frame en2=state_frame x0)by(rewrite Fx;change(state_frame u3=state_frame u);exact Fu3).
assert(Ebw:bw'=bw)by(rewrite Lb,Eb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>resident_member x0 h others v /\~Src v /\v<>ow)in Own.
destruct(bouter_row x0 h owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
assert(Ov:outer_values x0 bw P).
{ pose proof(owned_outer_values x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Own). }
assert(Oven:outer_values eg bw P)by(apply(outer_values_same_frame x0 eg bw P);[rewrite Fx;reflexivity|exact Ov]).
assert(F1:f=n2w 1).
{ destruct(lookup_return_value eg g0 _ Run)as[E0|(st & vl & _ & _ & E1)].
- injection E0 as -> _;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as -> _;reflexivity. }
subst f.
destruct(outer_hit_owned eg g0 bw key' val P C Lt Lk Oven Run)as((q & Iq & Aq & Bq & Rq) & NSrc & Nw).
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
destruct(List.in_split q others Iq)as(o1 & o2 & Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[I|[<-|I]];[left;exact I|exfalso;apply NSrc;rewrite <-Aq,Aqs;exact Psrc|right;exact I]. }
assert(Edw:dw=val).
{ unfold u3 in Ldw;rewrite flookup_set_same in Ldw;injection Ldw as ->;reflexivity. }
assert(Es3:eval u3(RField 2(Var Local(strlit "s")))=Some(ValWord src)).
{ cbn[eval];unfold u3;rewrite flookup_set_other by discriminate;rewrite Lu2 by discriminate;rewrite Ls;reflexivity. }
assert(Esw':sw=src)by(rewrite Es3 in Esw;injection Esw as ->;reflexivity).
assert(HS:has_word en2(strlit "src")(table_address qs))by(unfold has_word;rewrite Aqs,<-Esw';exact Lsr).
assert(HD:has_word en2(strlit "dst")(table_address q))by(unfold has_word;rewrite Aq,<-Edw;exact Ld).
rewrite Eoth in T.
assert(Start:More(state_frame x0))by(now rewrite Fx).
pose proof(outer_values_same_frame x0 eg bw _ ltac:(rewrite Fx;reflexivity) (Floor x0 bw Start Eb Cb))as Age.
pose proof(outer_hit_owned eg g0 bw key' val _ C Lt Lk Age Run)as Older.
exact(Hit x0 en2 fin h old o1 q o2 qs rv Ren Fx0 HS HD Peer ltac:(now rewrite Bqs,Bq)
Rq T Run2 ltac:(now rewrite Aq) Start).
Qed.
End Qz2b78.

Module Qz2b79.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186 Qzdb.
Import lemmas.
Import Qz1a8a Qz1a8b Qz1a8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz696 Qz68e Qz5c5 Qz5bb Qz17c.
Import Qze15 Qze54 Qz161.
Import Qz663 Qz15ce Qz15d9 Qz15d6 Qz659 Qz65a Qz52 Qz50 Qz68d Qz19b1.
Import Qz1a8d Qz1654.
(* The caller can thread additional memory facts through the concrete
   storage scan without re-proving the htab_item and empty-item cases. *)
Theorem typed_iteration_companion {F}(root:prog 64)(start:state 64 F) owns bs ts arr o b (P:state 64 F->Prop):
code start=guest_table ->
(forall u v r flag key src,reached root start get_outer_entry u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(get_outer_entry,u)=(r,v) ->normal_control r ->
typed_arm_inv owns bs ts arr o b key src(state_frame u) ->P(state_frame u) ->
P(state_frame v) /\typed_frame_inv owns bs ts arr o b(state_frame v) /\owns_kept owns(state_frame u)(state_frame v)) ->
forall s t r,reached root start storage_body s ->
FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->
evaluate(storage_body,s)=(r,t) ->normal_control r ->
typed_frame_inv owns bs ts arr o b(state_frame s) ->P(state_frame s) ->
P(state_frame t) /\typed_frame_inv owns bs ts arr o b(state_frame t) /\owns_kept owns(state_frame s)(state_frame t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv More.
rewrite storage_body_iteration in R,E.
pose proof(path_code _ _ C0 _ _ R)as C.
unfold merge_iteration in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:Qz7e.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(merge_item_arguments s pc ls sh C Entry)as(-> & aw & idx & Ho & Lt & Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(function_body guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(merge_item_tail,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Same:state_frame u0=state_frame en)
by exact(read_only_observation(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))
_ Qz1a8c.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in *.
assert(Fu:state_frame u=state_frame s)by(change(state_frame u0=state_frame s);rewrite Same;reflexivity).
assert(Ru:reached root start merge_item_tail u)
by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',state_frame z'=state_frame u ->typed_frame_inv owns bs ts arr o b(state_frame z')).
{ intros z' Fz;apply(typed_frame_closed _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
change(P(state_frame z) /\typed_frame_inv owns bs ts arr o b(state_frame z) /\owns_kept owns(state_frame s)(state_frame z)).
destruct(tail_cases u z r' Tail N)as[Fz|(w & r1 & z1 & G & Nz & Arm1 & N1 & Fz)];
[refine(conj _ (conj (Back z Fz) _));rewrite Fz,Fu;[exact More|unfold owns_kept;intros;reflexivity]|].
destruct Inv as(x0 & Fx & h & old & others & Src & bw & ow & Tx & Eb & Cb & Eo & Co & SrcP & Ov & Iv & Lnk).
assert(Ea:aw=ow)by(unfold has_word in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(frame_memory x0 en(eq_trans Fx eq_refl))as(Dm & Mm).
destruct(tx_outer_member x0 h owns bs ts arr old others ow Tx Co)as(q & _ & Aq & Rq).
destruct(ready_key_slots x0 h q Rq)as(keys & stride & K & S);rewrite Aq in K,S.
assert(Ien:item_values en ow Src)by exact(item_values_frame x0 en ow Src Dm Mm Iv).
destruct(item_result_key en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)
as[->|(key & src & -> & Psrc & Krow)].
- exfalso;apply Nz;cbn[merge_item_guard eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as <-;reflexivity.
- assert(Rg:reached root start get_outer_entry u).
{ assert(Hb:bool_decide(w=n2w 0)=false)
by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))
(branch_run _ get_outer_entry panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)
by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(P(state_frame z) /\typed_frame_inv owns bs ts arr o b(state_frame z) /\owns_kept owns(state_frame s)(state_frame z));rewrite Fz,<-Fu.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |
exact Qz1a8c.one_nonzero|exact Arm1|exact N1| |rewrite Fu;exact More].
+ cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(frame_memory en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx & Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(row_key_same en x0 _ _ Dx Mx Krow)].
Qed.
End Qz2b79.

Module Qz2b7a.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz184e Qz9f7 Qz680.
Import Qz14fd Qz5f5 Qz184f Qz5f6.
Import Qz51 Qz52 Qz19ad.
Import Qz19ae Qz1444 Qzefa Qz66d Qz67b Qzc30 Qz6b5 Qz9ec Qz183 Qz4b Qz46 Qz6b0 Qz9fd Qz19a4 Qz1822 Qz1 Qz7e Qz8c Qz65a Qz659 Qz5f7.
Import alignment.
Import Qz19af Qz15c1 Qz15c3 Qzd6c.
Import Qz464 Qz19ad Qz19ae.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e.
Import Qz65f Qz664.
Import Qzdb Qz183.

Import Qz684 Qz654 Qz1b.
Import Qz69c Qz67b Qz66d Qz68d.
Import Qz685.
Import Qz98f Qz69b Qz991 Qz65d Qz653 Qz6ae Qz54c Qz7f Qz1c1.
Import Qz18c.
Import Qz19b0 Qz992 Qzd66 Qz15b9 Qz1716 Qz889 Qz2f5 Qz99a Qz9e5 Qz19af Qzc2d Qz9f7 Qz9fd Qz6b5 Qz6b0 Qz4be Qz7e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19b1 Qz1a89 Qz1a8b Qz1a8c Qz1a8d Qz1a8a.
Import Qz15d9 Qz15d6 Qz686 Qz687 Qz685 Qz68d Qz659 Qz196 Qz15d2 Qz15d1 Qz689.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Qz1a8e Qz1a8f Qz696 Qze15 Qz516.

Import Qz1a90.

Import Qz1a91 Qz2aa1 Qz2aa2 Qz1654.
Import Qz2b79.
Theorem merge_loop_companion {F}(initial x y z:state 64 F) h owns bs ts arr old others Src bw ow ret (P:state 64 F->Prop):
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
reached(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state y h owns bs ts arr old others ->seed_facts y h old others Src bs ts bw ow ->
P(state_frame y) ->
let o:=ValWord ow in let b:=ValWord bw in
(forall u v r flag key src,reached Qz1d.entry_call initial get_outer_entry u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(get_outer_entry,u)=(r,v) ->normal_control r ->
typed_arm_inv owns bs ts arr o b key src(state_frame u) ->P(state_frame u) ->
P(state_frame v)) ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->P(state_frame z).
Proof.
intros M At Ry Ty(Cb & Co & SrcP & Own & Iv & Lnk) Init o0 b0 Arm Run.
pose proof(path_code _ _ (proj1 M) _ _ At)as Cx.
destruct storage_declarations as(_ & Eo & Eb).
destruct(storage_loop_located _ x y z(fun o b st=>P st /\typed_frame_inv owns bs ts arr o b st)ret Cx Ry)
as(o & b & Final & _);[|exact Run|].
- intros o b Ro Rb.
destruct(load_word y _ o ltac:(rewrite <-Eo;exact Ro))as(ow2 & ->).
destruct(load_word y _ b ltac:(rewrite <-Eb;exact Rb))as(bw2 & ->).
pose proof Ty as(_ & _ & _ & Gb & Gt & _).
pose proof(state_cell_value y _ bs bw2 Gb ltac:(rewrite <-Eb;exact Rb))as Cb2.
pose proof(state_cell_value y _ ts ow2 Gt ltac:(rewrite <-Eo;exact Ro))as Co2.
rewrite Cb in Cb2;injection Cb2 as <-;rewrite Co in Co2;injection Co2 as <-.
split.
+ split;[exact Init|]. exists y;split;[reflexivity|].
exists h,old,others,Src,bw,ow;exact(conj Ty(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk)))))))).
+ intros s t r Rs Lo Lb E N (Prior & Inv).
destruct(typed_iteration_companion _ x owns bs ts arr (ValWord ow) (ValWord bw) P Cx
(fun u v r' flag key src Ru L1 L2 L3 Nf Eval Nr Rg Old=>
let Site:=reached_trans _ _ _ _ _ _ At Ru in
conj (Arm u v r' flag key src Site L1 L2 L3 Nf Eval Nr Rg Old)
(lookup_arm_words initial owns bs ts arr _ _ M(miss_arm initial owns bs ts arr _ _ M)
u v r' flag key src Site L1 L2 L3 Nf Eval Nr Rg))
s t r Rs Lo Lb E N Inv Prior)as(End & Next & _).
exact(conj End Next).
- exact Final.
Qed.
End Qz2b7a.

Module Qz2b7b.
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
Import Qzdb Qz3 Qz2f5 Qz1 Qz685 Qz15ce Qz15cf Qz99a Qze15 Qz17 Qz2b78 Qz15d1 Qz686 Qz15d2 Qz19b1 Qz2ff Qz19d Qz7e Qz50 Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1d Qz1a8e Qz1a8c Qz1a8d Qz1a8f Qz6b0 Qz162.
Import Qz696.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Permutation.


Local Abbreviation set_body:=(function_body guestFn_htab_set).
Theorem miss_companion_step {F}(initial:state 64 F) owns bs ts arr o b (More:state 64 F->Prop) (lower:N):
mapped initial ->
(forall u w en fin h bw ow key rv,
mapped u ->More(state_frame u) ->b=ValWord bw ->o=ValWord ow ->
heap_ptr_at u h ->gas_cell u bs 32=panSem.Word bw ->gas_cell u ts 32=panSem.Word ow ->
evaluate(allocate_merge_inner,u)=(None,w) ->state_frame en=state_frame w ->
indexed_row_key w ow key ->
has_word en(strlit "t")bw ->has_word en(strlit "key")key ->has_word en(strlit "value")h ->
evaluate(set_body,en)=(Some(panSem.Return rv),fin) ->
(forall Pred:word 64->Prop,owned_terminal_table u bw(n2w 20*n2w 8)%w Pred ->Pred h ->
owned_terminal_table fin bw(n2w 20*n2w 8)%w Pred) ->
lower<=w2n h /\More(state_frame fin)) ->
(forall x en fin h old o1 q o2 qs rv,
reached Qz1d.entry_call initial union_body en ->state_frame en=state_frame x ->
has_word en(strlit "src")(table_address qs) ->has_word en(strlit "dst")(table_address q) ->
List.In qs(old++o1++o2) ->table_bytes qs=table_bytes q ->instance_ready x h q ->
top_state x h owns bs ts arr old(o1++q::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
lower<=w2n(table_address q) ->More(state_frame x) ->More(state_frame fin)) ->
miss_companion initial owns bs ts arr o b More.
Proof.
intros M Publish Hit u2 v2 r2 flag key src Ru2 Lb Ls G Body N Arm Given.
pose proof(path_code _ _ (proj1 M) _ _ Ru2)as C2.
assert(Hb:bool_decide(@n2w 64 1=n2w 0)=false)
by(destruct(bool_decide(@n2w 64 1=n2w 0))eqn:X;[apply bool_decide_spec in X;exfalso;exact(Qz1a8c.one_nonzero X)|reflexivity]).
unfold select_and_union in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If select_inner fresh_publication existing_inner,u2))as[ri w2]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br;cbn[ValWord]in Br;rewrite Hb in Br;cbn[negb]in Br.
rewrite miss_names in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(allocate_merge_inner,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|].
{ exfalso;injection Br as E1 E2;subst ri w2;injection Body as E3 E4;subst r2 v2.
pose proof(call_normal_none u2 w1 _ _ _ _ Ba N)as X;discriminate X. }
destruct ri as[ri|].
{ exfalso;injection Body as E3 E4;subst r2 v2.
pose proof(call_normal_none w1 w2 _ _ _ _ Br N)as X;discriminate X. }
assert(Rif:reached Qz1d.entry_call initial(If select_inner fresh_publication existing_inner)u2)
by(eapply reached_child;[exact Ru2|apply seq_left_run]).
assert(Rfresh:reached Qz1d.entry_call initial fresh_publication u2).
{ pose proof(reached_child _ _ _ _ _ _ Rif(branch_run _ fresh_publication existing_inner u2(n2w 1)G))as Rb.
exact Rb. }
rewrite miss_names in Rfresh.
assert(Ralloc:reached Qz1d.entry_call initial allocate_merge_inner u2)by(eapply reached_child;[exact Rfresh|apply seq_left_run]).
assert(Rpub:reached Qz1d.entry_call initial publish_merge_inner w1)by(eapply reached_child;[exact Rfresh|exact(seq_right_run _ _ _ _ Ba)]).
assert(Runion:reached Qz1d.entry_call initial inner_union_call w2)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ _ _ Br0)]).
pose proof(path_mapped _ _ _ _ M Ru2)as M2.
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & T & Eb & Cb & Eo & Co & SrcP & Own & Iv & Lnk & Psrc & Krow).
assert(Fx2:state_frame x0=state_frame u2)by(rewrite Fx;reflexivity).
destruct(frame_memory x0 u2 Fx2)as(Dm2 & Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(top_state_same_frame x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)
as(top1 & dst & G1 & T1 & Lbin & Adst & Bdst & Rdst & Ne1 & Below1 & Loc1 & Dom1 & Byte1).
pose proof T as(H0 & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).
(* x0 to w1: everything below h is kept *)
assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->instance_segments q c n ->contained_word c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq & _ & Wq & Cq).
destruct(reusable_table_contents_segments x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_ & _ & Up);unfold contained_word in Cw;lia. }
destruct(bouter_row x0 h owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & Bqt & _)).
assert(Aqt:table_address qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:reusable_instance_ready x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->instance_segments q c n ->contained_word c n a ->memory w1 a=memory x0 a)
by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
(* the publication call *)
pose proof(mapped_preserved _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=guest_table)by exact(proj1 Mw1).
unfold publish_merge_inner in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:Qz7e.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)
by(exists vs;auto).
destruct(set_arguments w1 pc ls sh Cw1 Es)as(-> & tw & kw & vw & Ltw & Ekw & Lvw & Lt & Lk & Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in *.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as <-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre & post & Eold).
set(P:=fun v=>resident_member x0 h others v /\~Src v /\v<>ow)in Own.
set(Q:=fun v=>resident_member w1 top1(dst::others)v /\~Src v /\v<>ow).
assert(Own1:owned_terminal_table w1(table_address rb)(n2w 20*n2w 8)%w Q).
{ apply(owned_mono w1 _ _ P Q);[|apply(owned_terminal_segment_frame x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(ready_member_kept x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q & Iq & Aq & _) & _);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:indexed_row_key w1(table_address qt)key)by(apply(indexed_row_key_frame x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:linked_or_empty w1 rb)by exact(linked_segment_frame x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(publish_step w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb
(or_intror Iqt)Bqt Key1 ltac:(unfold has_word;rewrite Arb;exact Lt)Lk Lv Rs)
as(stop & new & Gs & T2 & Lnk2 & Own2 & Keep2 & Dom2 & Byte2).
(* the union into the fresh inner table *)
set(w2:=set_locals(locals w1)fs)in *.
assert(Cw2:code w2=guest_table)by exact(path_code _ _ (proj1 M) _ _ Runion).
unfold inner_union_call in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval w2)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code w2)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(clock w2=?0)eqn:Cl2;[injection Body as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Eu:Qz7e.entry_call w2(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)
by(exists vs2;auto).
destruct(union_arguments w2 pc2 ls2 sh2 Cw2 Eu)as(-> & dw & sw & Ldw & Esw & Ld & Lsr).
rewrite ?fix_clock_evaluate in Body.
set(eu:=set_locals ls2(dec_clock w2))in *.
destruct(evaluate(union_body,eu))as[res2 fu]eqn:Ru.
destruct res2 as[[| | | |rv2| |]|];try solve[injection Body as <- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as <- <-;exact(False_ind _ N)|injection Body as <- <-].
change(More(state_frame fu)).
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
assert(Esw':sw=src)by(change(eval w1(RField 2(Var Local(strlit "s")))=Some(ValWord sw))in Esw;cbn[eval]in Esw;rewrite Ls1 in Esw;injection Esw as ->;reflexivity).
subst dw sw.
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
assert(Ren:reached Qz1d.entry_call initial union_body eu)by(eapply reached_child;[exact Runion|exact(called_run _ _ _ w2 _ _ _ Eu)]).
set(old':=pre++replace_arrays rb new::post).
assert(InRows2:forall q,List.In q others ->List.In q(pre++post++dst::others))
by(intros q I;rewrite !List.in_app_iff;cbn[List.In];tauto).
assert(ReadyD:instance_ready fs stop dst).
{ apply(ready_member_kept w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
assert(Values:forall Pred:word 64->Prop,owned_terminal_table u2 bw(n2w 20*n2w 8)%w Pred ->Pred h ->
owned_terminal_table fs bw(n2w 20*n2w 8)%w Pred).
{ intros Pred V0 Vh.
assert(Old:owned_terminal_table x0 bw(n2w 20*n2w 8)%w Pred).
{ change(owned_terminal_table(state_frame x0)bw(n2w 20*n2w 8)%w Pred);rewrite Fx2;exact V0. }
assert(Before:owned_terminal_table w1(table_address rb)(n2w 20*n2w 8)%w Pred).
{ apply(owned_terminal_segment_frame x0 w1 h rb _ Pred Rrb);[rewrite Arb;exact Old|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]. }
destruct(publish_step w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Pred Mw1 eq_refl T1 Lnk1 Before Vh Brb
(or_intror Iqt)Bqt Key1 ltac:(unfold has_word;rewrite Arb;exact Lt)Lk Lv Rs)
as(_ & _ & _ & _ & _ & After & _).
rewrite Arb in After;exact After. }
rewrite Aqt in Key1.
destruct(Publish u2 w1 es fs h bw ow key rv M2 Given Eb Eo
ltac:(change(heap_ptr_at(state_frame u2)h);rewrite <-Fx2;exact H0)
ltac:(change(gas_cell(state_frame u2)bs 32=panSem.Word bw);rewrite <-Fx2;exact Cb)
ltac:(change(gas_cell(state_frame u2)ts 32=panSem.Word ow);rewrite <-Fx2;exact Co)
Ba eq_refl Key1 Lt Lk Lv Rs Values)as(Age & Next).
exact(Hit fs eu fu stop old' [] dst others qs rv2 Ren eq_refl
ltac:(unfold has_word;rewrite Aqs;exact Lsr)ltac:(unfold has_word;rewrite Adst;exact Ld)
ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Ru
ltac:(now rewrite Adst) Next).
Qed.
End Qz2b7b.

Module Qz2b7c.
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
Import Qzdb Qz3 Qz1 Qz992 Qz15ce Qz68d Qz17 Qz2b78 Qz15d1 Qz2b7a Qz2b7b Qz19b1 Qz7e Qz50 Qz5 Qz9fd Qz1d Qz1a91 Qz162.
Import Qz696.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Local Abbreviation set_body:=(function_body guestFn_htab_set).
Theorem merge_companion_steps {F}(initial x y z:state 64 F) h owns bs ts arr old others Src bw ow ret (More:state 64 F->Prop) (lower:N):
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
reached(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state y h owns bs ts arr old others ->seed_facts y h old others Src bs ts bw ow ->
More(state_frame y) ->
let o:=ValWord ow in let b:=ValWord bw in
(forall x bw,More(state_frame x) ->b=ValWord bw ->gas_cell x bs 32=panSem.Word bw ->
outer_values x bw (fun v=>lower<=w2n v)) ->
(forall u w en fin h bw ow key rv,
mapped u ->More(state_frame u) ->b=ValWord bw ->o=ValWord ow ->
heap_ptr_at u h ->gas_cell u bs 32=panSem.Word bw ->gas_cell u ts 32=panSem.Word ow ->
evaluate(allocate_merge_inner,u)=(None,w) ->state_frame en=state_frame w ->
indexed_row_key w ow key ->
has_word en(strlit "t")bw ->has_word en(strlit "key")key ->has_word en(strlit "value")h ->
evaluate(set_body,en)=(Some(panSem.Return rv),fin) ->
(forall Pred:word 64->Prop,owned_terminal_table u bw(n2w 20*n2w 8)%w Pred ->Pred h ->
owned_terminal_table fin bw(n2w 20*n2w 8)%w Pred) ->
lower<=w2n h /\More(state_frame fin)) ->
(forall x en fin h old o1 q o2 qs rv,
reached Qz1d.entry_call initial union_body en ->state_frame en=state_frame x ->
has_word en(strlit "src")(table_address qs) ->has_word en(strlit "dst")(table_address q) ->
List.In qs(old++o1++o2) ->table_bytes qs=table_bytes q ->instance_ready x h q ->
top_state x h owns bs ts arr old(o1++q::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
lower<=w2n(table_address q) ->More(state_frame x) ->More(state_frame fin)) ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->More(state_frame z).
Proof.
intros M At Ry Top Seed Init o b Floor Publish Hit Run.
exact(merge_loop_companion initial x y z h owns bs ts arr old others Src bw ow ret More M At Ry Top Seed Init
(hit_companion initial owns bs ts arr o b More lower M
(miss_companion_step initial owns bs ts arr o b More lower M Publish Hit) Floor Hit) Run).
Qed.
End Qz2b7c.

Module Qz2b7d.
Import Qz1a20 Qz2b70 Qz26a7.
Import Qz2b74 Qz2b68.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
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

Import Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz14f1 Qz154f.
Import Qz1554.
Import Qz2a2a Qz1758 Qz2a2d Qz15bd Qz1553 Qzdea Qz11fa Qzd68 Qz1599.
Import Qz2b6a Qz2b6b.
Import Qz2f5 Qz2a2e Qz15c3 Qz15c7 Qz15c0 Qz15bf.
Local Abbreviation body:=(function_body guestFn_htab_union_into).
Import Qz2b6c Qz2b6e Qz19b1 Qz1a89.
Import Qz2b6f Qz2b75 Qz1a8f Qz1a8e Qz696.

Import Qz2b76 Qz2b7c Qz1a91 Qz2a9e Qz1a8d Qz15bb Qz68d Qz15ce Qz15d1 Qz992 Qz161.
Local Abbreviation set_body:=(function_body guestFn_htab_set).

Lemma merge_more_floor {F}(origin s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:
merge_more origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit s ->
outer_values s bw(fun v=>limit<=w2n v).
Proof.
intros((_ & h & parts & records & zones & os & fs & ix & H & _ & B & _ & _ & Strong & _) & (Slot & _) & _ & _ & _ & Values & _).
destruct(lookup_mixed_catalog_row s bs _ _ (Build_record_table 32 20 24 32) B
ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto))as(rb & I & (_ & Addr) & Width & _).
change(gas_cell s bs 32=panSem.Word(table_address rb))in Addr;rewrite Slot in Addr;injection Addr as ->.
change(table_bytes rb=20)in Width.
apply(owned_outer_values s h rb);[exact(Strong rb(in_or_app _ _ _(or_introl I))(or_introl I))|].
rewrite Width;exact Values.
Qed.

(* A new block starts with an empty storage directory. Every installed
   inner table therefore comes from an allocation above the input array. *)
Import Qz2b77 Qz14e3.
Definition merge_target_floor {F}(s:state 64 F)bs (arr:word 64):=
(exists bw,gas_cell s bs 32=panSem.Word bw /\
owned_terminal_table s bw(n2w 20*n2w 8)%w(fun v=>w2n arr+128<=w2n v)) /\
exists bound dir,prior_frontier s bs dir bound /\
forall hp,heap_ptr_at s hp ->w2n bound<=w2n hp.

Theorem merge_old_loop {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
h regions old others Src bw ow ret:
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
let More:=merge_more y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h) in
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
reached(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state y h regions bs tx arr old others ->seed_facts y h old others Src bs tx bw ow ->
Inv y ->root_known_empty y bw ->
(forall u w en fin new bw0 ow0 key rv,
mapped u ->More(state_frame u) ->bw=bw0 ->ow=ow0 ->
heap_ptr_at u new ->gas_cell u bs 32=panSem.Word bw0 ->gas_cell u tx 32=panSem.Word ow0 ->
evaluate(allocate_merge_inner,u)=(None,w) ->state_frame en=state_frame w ->
indexed_row_key w ow0 key ->
has_word en(strlit "t")bw0 ->has_word en(strlit "key")key ->has_word en(strlit "value")new ->
evaluate(set_body,en)=(Some(panSem.Return rv),fin) ->
(forall Pred:word 64->Prop,owned_terminal_table u bw0(n2w 20*n2w 8)%w Pred ->Pred new ->
owned_terminal_table fin bw0(n2w 20*n2w 8)%w Pred) ->
w2n h<=w2n new /\More(state_frame fin)) ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->
prior_frontier z bs dir h /\(forall top,heap_ptr_at z top ->w2n h<=w2n top) /\merge_target_floor z bs arr /\Inv z /\carries_residents y z dir /\builder_index_origin y z /\forall a,system_early_catalog_cells pl bo a ->memory z a=memory y a.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Publish Run.
pose proof Top as(Ptr & _).
pose proof Seed as(Cb & Co & _).
assert(Init:More(state_frame y)).
{ pose proof(growing_runtime_catalog_frame y (state_frame y) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as Ly.
destruct(bouter_row y h regions bs tx arr old others bw Top Cb)as(rb & I & Addr & Sz & Rb).
split;[exact Ly|split;[exact(conj Cb Co)|]].
destruct Ly as(G & hp & parts & records & zones & os & fs & ix & H & Dir & _ & _ & _ & _ & _ & Name & _ & _ & Ix & _).
assert(hp=h)by(change(heap_ptr_at y hp)in H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H);subst hp.
split;[exact(conj(sides_seed _ _ _ _ _ _ _ h ix G H Name Ix)(builder_index_origin_frame y (state_frame y) eq_refl))|].
split;[exact(traced_directory_seed y (state_frame y) _ _ _ _ _ eq_refl Dir)|split].
- intros q Q;unfold heap_ptr_at in Q,H;rewrite H in Q;injection Q as <-;lia.
- split;[|intros;reflexivity].
rewrite <-Addr in Empty|-*;exact(proj1(empty_block_registry y h rb _ _ Rb Empty)). }
assert(End:More(state_frame z)).
{ refine(merge_companion_steps initial x y z h regions bs tx arr old others Src bw ow ret More (w2n h)
M At Ry Top Seed Init _ _ _ Run).
- intros w v V E _;injection E as <-.
exact(merge_more_floor y (state_frame w) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ V).
- intros u w en fin new b o key rv Mu U B O;injection B as <-;injection O as <-.
exact(Publish u w en fin new bw ow key rv Mu U eq_refl eq_refl).
- intros st en fin hp os o1 dst o2 src rv.
exact(merge_more_union initial y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ st en fin hp regions os o1 dst o2 src rv M). }
assert(Front:prior_frontier z bs dir h).
{ pose proof Live as(_ & hp & parts & records & zones & _ & _ & _ & H & Dir & _).
assert(hp=h)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H).
subst hp;destruct(prior_frontier_of_merge y (state_frame z) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow h parts records zones Dir End)as(_ & (m & ps & rs & zs & D & Read) & Target).
split;[exists m,ps,rs,zs;exact(conj(catalog_directory_same_frame (state_frame z) z m dir ps rs zs eq_refl D)Read)|exact Target]. }
destruct End as(Final & (Tab & _) & (_ & Trace) & (_ & Carry) & Limit & Term & Keep).
split;[exact Front|split;[exact Limit|split]].
{ split;[|exists h,dir;exact(conj Front Limit)].
exists bw;split;[exact Tab|].
pose proof Top as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & _).
destruct Term as(nodes & next & N1 & N2 & Terms).
exists nodes,next;split;[exact N1|split;[exact N2|]].
intros i v It Leaf Link;exact(N.le_trans _ _ _ Bound (Terms i v It Leaf Link)). }
exact(conj(growing_runtime_catalog_frame (state_frame z) z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)(conj (fun area R=>carries_frame (state_frame z) z dir eq_refl area (Carry area R)) (conj(builder_index_origin_trans y (state_frame z) z Trace (builder_index_origin_frame _ _ eq_refl))Keep))).
Qed.
End Qz2b7d.

Module Qz2b7e.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz184e Qz9f7 Qz680.
Import Qz14fd Qz5f5 Qz184f Qz5f6.
Import Qz51 Qz52 Qz19ad.
Import Qz19ae Qz1444 Qzefa Qz66d Qz67b Qzc30 Qz6b5 Qz9ec Qz183 Qz4b Qz46 Qz6b0 Qz9fd Qz19a4 Qz1822 Qz1 Qz7e Qz8c Qz65a Qz659 Qz5f7.
Import alignment.
Import Qz19af Qz15c1 Qz15c3 Qzd6c.
Import Qz464 Qz19ad Qz19ae.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e.
Import Qz65f Qz664.
Import Qzdb Qz183.

Import Qz684 Qz654 Qz1b.
Import Qz69c Qz67b Qz66d Qz68d.
Import Qz685.
Import Qz98f Qz69b Qz991 Qz65d Qz653 Qz6ae Qz54c Qz7f Qz1c1.
Import Qz18c.
Import Qz19b0 Qz992 Qzd66 Qz15b9 Qz1716 Qz889 Qz2f5 Qz99a Qz9e5 Qz19af Qzc2d Qz9f7 Qz9fd Qz6b5 Qz6b0 Qz4be Qz7e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19b1 Qz1a89 Qz1a8b Qz1a8c Qz1a8d Qz1a8a.
Import Qz15d9 Qz15d6 Qz686 Qz687 Qz685 Qz68d Qz659 Qz196 Qz15d2 Qz15d1 Qz689.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Qz1a8e Qz1a8f Qz696 Qze15 Qz516.

Import Qz1a90.

Import Qz1a91 Qz161.
Theorem seed_empty_step {F}(initial s t:state 64 F) hp owns bs ts arr old others off bspec tspec Src bw ow:
mapped initial ->reached Qz1d.entry_call initial(direct_union off)s ->
List.In bspec(block_rows++[account_index_table]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->
top_state s hp owns bs ts arr old others ->seed_facts s hp old others Src bs ts bw ow ->
root_known_empty s bw ->evaluate(direct_union off,s)=(None,t) ->
exists h old',w2n hp<=w2n h /\top_state t h owns bs ts arr old' others /\seed_facts t h old' others Src bs ts bw ow /\root_known_empty t bw.
Proof.
intros M At Ib Ob It Ot Wd Off T(Cb & Co & SrcP & Own & Iv & Lnk) Empty Run.
destruct(top_union_step_frame initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)
as(h & pre & dst & post & a & Eold & Sdst & G & T2 & Keep & Dom & Byte).
pose proof T as(H & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).
assert(NDold:List.NoDup(map table_address old))by(rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND)).
destruct(bound_member s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(r32 & _ & (S32 & _)).
assert(A32:table_address r32=bw)by(cbn[record_offset]in S32;pose proof(proj2 S32)as E;rewrite Cb in E;injection E as ->;reflexivity).
rewrite A32 in S32.
assert(Dne:table_address dst<>bw).
{ apply(bound_rows_distinct s bs _ old Bind NDold bspec(Build_record_table 32 20 24 32)_ _ Ib ltac:(cbn;tauto));
[rewrite Ob;cbn[record_offset];exact Off|rewrite Ob;exact Sdst|exact S32]. }
destruct(bouter_row s hp owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
set(rows:=pre++post++others).
assert(Irbr:List.In rb rows).
{ rewrite Eold in Irb;apply List.in_app_or in Irb;unfold rows;rewrite !List.in_app_iff.
destruct Irb as[I|[E|I]];[tauto|exfalso;apply Dne;rewrite E;exact Arb|tauto]. }
assert(KeepOf:forall q,List.In q rows ->forall c n x,instance_segments q c n ->contained_word c n x ->memory t x=memory s x)
by(intros q I c n x Seg Cw;exact(Keep c n x(or_intror(ex_intro _ q(conj I Seg)))Cw)).
assert(Oth:forall q,List.In q others ->List.In q rows)by(intros q I;unfold rows;rewrite !List.in_app_iff;tauto).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & _ & _)).
assert(Aqt:table_address qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++replace_arrays dst a::post);split;[exact G|split;[exact T2|split]].
2:{ unfold root_known_empty,gas_cell in *.
rewrite(KeepOf rb Irbr (table_address rb) 88 _ (or_introl(conj eq_refl eq_refl)));[exact Empty|].
destruct Rrb as(Base & _ & Wide & Live).
pose proof(table_contents_segments _ _ _ _ _ _ Live Base Wide (table_address rb)88(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
unfold contained_word;rewrite Arb in *;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite(owned_cell_kept s t hp owns bs ts arr old others rows bs 80 32 T OB ltac:(lia)Keep);exact Cb|].
split;[rewrite(owned_cell_kept s t hp owns bs ts arr old others rows ts 72 32 T OT ltac:(lia)Keep);exact Co|].
split;[exact SrcP|split].
{ apply(owned_mono t _ _(fun v=>resident_member s hp others v /\~Src v /\v<>ow)).
- intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;split;[exact Iq|split;[exact Aq|split;[exact Bq|]]].
exact(ready_member_kept s t hp h q Rq G Dom Byte(KeepOf q(Oth q Iq))).
- rewrite <-Arb;apply(owned_terminal_segment_frame s t hp rb _ _ Rrb);[rewrite Arb;exact Own|exact Dom|exact(KeepOf rb Irbr)]. }
split.
{ destruct T2 as(_ & _ & _ & _ & _ & _ & _ & _ & Grp2 & _).
rewrite <-Aqt;apply(item_values_segment_frame s t h qt Src);[rewrite Aqt;exact Iv| |exact Dom|exact(KeepOf qt(Oth qt Iqt))].
exact(proj1(proj1 Grp2 qt(List.in_or_app _ _ _(or_intror Iqt)))). }
intros r Ir Ar;apply List.in_app_or in Ir;destruct Ir as[Ir|[E|Ir]].
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;left;exact Ir).
exact(linked_segment_frame s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
- exfalso;apply Dne;rewrite <-Ar,<-E;reflexivity.
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;right;right;exact Ir).
exact(linked_segment_frame s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
Qed.
End Qz2b7e.

Module Qz2b7f.
Import Qz1a20 Qz2b70 Qz26a7.
Import Qz2b74 Qz2b68.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz18ac Qz2b6f Qz2b75 Qz2b6a Qze97 Qz2b62 Qz2b61 Qz14e7 Qz154f Qz14e8 Qz1441.
Theorem old_setter {F}(origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) br dst key value ret limit (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(old_sides s tx msg owns limit /\builder_index_origin origin s) ->traced_directory origin s dir limit ->
runtime_catalog_apart_from_packet t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
(old_sides t tx msg owns limit /\builder_index_origin origin t) /\traced_directory origin t dir limit /\
forall h h',heap_ptr_at s h ->heap_ptr_at t h' ->w2n h<=w2n h'.
Proof.
intros BsO TxO FenceO M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & Dir & CatalogB & _ & _ & Strong & Sep & Name & _ & _ & IR & IA & _)
Bin D Operand ArgD Key Val Run ((OldBound & Sides & Idx) & PrevIx) ((h0 & b0 & t0 & z0 & Dir0 & Low0) & Carry)
(_ & _ & _ & _ & _ & _ & _ & _ & (_ & Acc & _) & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & target & post & Old & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
destruct(lookup_mixed_catalog_row s bs _ _ br CatalogB Bin)as(q & I & (_ & Slot) & _).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(reusable_address_unique s hp hp q target (fresh_instance_is_reusable s hp q Rq)Rt);congruence);subst q.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\reusable_instance_ready s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(block_query_at_row s hp tx br owns key owns (pre++tail) target fresh Operand Dw (fun _ _ H=>H) Tx FreshPeer)as(Fit & Q).
destruct(mixed_ordered_insertion s t hp owns pre target tail key value ret M ltac:(congruence) Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Arg:has_word s(strlit "t")(table_address target))by congruence.
assert(SR:forall r,List.In r(fresh++warm) ->reusable_instance_ready s hp r).
{ intros r J;refine(proj1(proj1 Gr r _));apply in_or_app;right;right;unfold tail;apply in_or_app;now right. }
split.
- assert(IX:instance_ready t top index).
{ destruct IR as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros c k x Seg Cell.
destruct(table_contents_segments _ _ _ _ _ _ Live L Wide c k Seg)as(CL & CK & CE).
refine(instance_setter_observes_segment s t hp target key value ret c k Rq M Ptr Max Arg Key Val CL CK CE _ Run x Cell).
intros d l J;destruct(IA d l c k (or_intror(or_intror(ex_intro _ target(conj(in_or_app _ _ _(or_introl I)) J)))) Seg);[now right|now left]. }
split.
2:{ refine(builder_index_origin_trans origin s t PrevIx (same_index_origin s t hp top index Ptr IR Name P IX _)).
rewrite(block_set_names s t ret M Run)by(cbn;tauto);exact Name. }
refine(sides_intro t tx msg owns limit top fresh warm index OldBound _ _ _ _ (fresh_instance_is_reusable t top index IX) _).
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxO|exact C]]|exact Tx].
intros row J;unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;reflexivity || (vm_compute;discriminate).
+ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceO|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
+ intros r J;refine(proj1(proj1 Group r _));apply in_or_app;right;right;unfold tail;apply in_or_app;now right.
+ rewrite(block_set_names s t ret M Run)by(cbn;tauto);exact Name.
+ intros r [<-|J];[exact(Idx hp index Name IR)|exact(Sides hp fresh warm Tx Warm SR r J)].
- split.
2:{ intros u v U V;unfold heap_ptr_at in U,V,P;rewrite Ptr in U;rewrite P in V;injection U as <-;injection V as <-;exact(proj1 Span). }
assert(h0=hp)by(destruct Dir0 as(A0 & _);unfold heap_ptr_at in A0;rewrite Ptr in A0;now injection A0);subst h0.
pose proof(common_directory s hp dir parts b0 records t0 zones z0 Dir Dir0)as Both.
set(ps:=joined_parts parts b0)in *;set(rs:=shared_records records t0)in *;set(zs:=common_zones zones z0)in *.
assert(Read:forall c k,directory_read_piece s hp dir ps rs zs c k ->forall x,contained_word c k x ->memory t x=memory s x).
{ intros c k J x Cell;destruct(directory_piece_bounds s hp dir ps rs zs Both c k J)as(CL & CK & CE).
refine(instance_setter_observes_segment s t hp target key value ret c k Rq M Ptr Max Arg Key Val CL CK CE _ Run x Cell).
intros d l Seg.
destruct(common_protected parts b0 records t0 zones z0 d l (or_introl(Sep target(in_or_app _ _ _(or_introl I))d l Seg)))as(Cover & Rows & Lists).
destruct Both as(_ & _ & _ & _ & _ & Cat).
exact(catalog_pieces_apart s hp dir ps rs zs d l Cat Cover Rows Lists c k J). }
split.
2:{ intros area StartArea;exact(carries_step s t hp top dir ps rs zs Both M Dom Byte P (proj1 Span)
(eq_trans Acc(eq_sym(proj1(proj2 Dir)))) Read area (Carry area StartArea)). }
exists top,ps,rs,zs;split.
+ exact(catalog_directory_piece_frame s t hp top dir ps ps rs zs Both M Dom Byte P (proj1 Span)
(or_introl eq_refl)(eq_trans Acc(eq_sym(proj1(proj2 Dir)))) Read).
+ intros c k J;apply Low0;apply(common_piece s hp dir parts b0 records t0 zones z0 c k Dir0).
exact(directory_read_piece_origin s t hp top dir ps ps rs zs Both Read c k J).
Qed.
End Qz2b7f.
