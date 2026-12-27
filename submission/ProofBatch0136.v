From Candidate Require Import ProofBatch0080 ProofBatch0076 ProofBatch0043 ProofBatch0101 ProofBatch0091 ProofBatch0009 ProofBatch0000 ProofBatch0004 ProofBatch0055 ProofBatch0054 ProofBatch0036 ProofBatch0074 ProofBatch0023 ProofBatch0014 ProofBatch0047 ProofBatch0005 ProofBatch0015 ProofBatch0057 ProofBatch0102 ProofBatch0013 ProofBatch0134 ProofBatch0120 ProofBatch0018 ProofBatch0084 ProofBatch0135 ProofBatch0124 ProofBatch0089 ProofBatch0094 ProofBatch0077 ProofBatch0026 ProofBatch0024 ProofBatch0064 ProofBatch0118 ProofBatch0075 ProofBatch0073 ProofBatch0051 ProofBatch0042 ProofBatch0037 ProofBatch0027 ProofBatch0006 ProofBatch0022 ProofBatch0127 ProofBatch0035 ProofBatch0001 ProofBatch0046 ProofBatch0104 ProofBatch0103 ProofBatch0078 ProofBatch0065 ProofBatch0069 ProofBatch0071 ProofBatch0067 ProofBatch0093 ProofBatch0063 ProofBatch0062 ProofBatch0125 ProofBatch0053 ProofBatch0087 ProofBatch0132 ProofBatch0058 ProofBatch0070 ProofBatch0030 ProofBatch0126 ProofBatch0056 ProofBatch0044 ProofBatch0123 ProofBatch0060 ProofBatch0049 ProofBatch0082 ProofBatch0079 ProofBatch0072 ProofBatch0096 ProofBatch0099 ProofBatch0121 ProofBatch0088 ProofBatch0068 ProofBatch0114 ProofBatch0029 ProofBatch0020 ProofBatch0105 ProofBatch0085 ProofBatch0066 ProofBatch0045 ProofBatch0081 ProofBatch0083 ProofBatch0041 ProofBatch0097 ProofBatch0034 ProofBatch0052 ProofBatch0086 ProofBatch0011 ProofBatch0039 ProofBatch0119 ProofBatch0128 ProofBatch0016 ProofBatch0012 ProofBatch0003 ProofBatch0007 ProofBatch0019 ProofBatch0028 ProofBatch0130 ProofBatch0129 ProofBatch0133 ProofBatch0122 ProofBatch0092 ProofBatch0116 ProofBatch0061 ProofBatch0038 ProofBatch0090 ProofBatch0131 ProofBatch0059 ProofBatch0025 ProofBatch0095 ProofBatch0021 ProofBatch0033 ProofBatch0050 ProofBatch0112 ProofBatch0111 ProofBatch0040 ProofBatch0008 ProofBatch0010 ProofBatch0017 ProofBatch0031 ProofBatch0032.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.

Module Qajn.
Import QwX Qdq.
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
Import QbG QaOd QagM QaoJ Qaic QY QT QU QZ Qaq Qbg QaK Qa4 QQ QpZ Qab QcQ QJ QaY Qag QwX QdB Qaa QaQ Qam QtX Qad Qbk Qdq Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import QaMX QHq QaVT QnP QFx Qah Qiq.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qa08 QaRd QpE QaGw QEF Qlh Qkz Qac Qas Qsq QakR Qaz8.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

 
Definition install_key (s:S):=exists key wide,gas_cell s msg 32=Word key /\
runtime_tables_owning s bs tx msg fence first wide /\owned_query 20 wide key.

Lemma install_cache (s:S):creation_restore_input bs pl rows n bo arr tx log buf msg fence first s ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(_ & w & kb & X & _ & item & addr & inner & (Place & Prefix) & Gap & Sep & _).
exists w,item;exact(conj Gap(conj Place(conj(proj1 Prefix)(conj Sep
(cache_owns s w item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix))))).
Qed.

Theorem root_deposit (entry last:S) child r:
mapped entry ->owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
active_child entry child ->frame_record child ->
has_word entry(strlit "child")child ->has_word entry(strlit "msg")msg ->
install_key entry ->caller_table_links entry ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns entry ->
evaluate(function_body guestFn_create_finish,entry)=(r,last) ->
finish_or_error r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Ch Ms (key & wide & Cell & Tables & Query) Links Publish Run Flow Time (Reg & Cold & Cache).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Cap & _).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(normal_install_prefix entry last child msg ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(proj1 Fee);exact H).
destruct(install_target c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Fr & Gl & Body & Close & (m & addr & LocalMsg & Addr & Read) & High).
unfold has_word in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(fee_then_install entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
pose proof Tables as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Gap & Fits & _).
unfold heap_ptr_at in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
unfold gas_cell in Read,Cell;rewrite Older in Read.
- rewrite Cell in Read;now injection Read.
- rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
subst addr.
assert(OwnedKey:payment_code_target bs tx msg fence first x).
{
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
+ rewrite B,<-(f_equal (@be _ _)Close:be done_=be y),Bi,(Qbg.reached_byte_order _ _ _ _ Visit);reflexivity.
+ now rewrite Globals.
+ split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_deposit_heap entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step & A & I & W).
split.
+ exact(registered_table_heap_frame entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+ exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.
End Qajn.

Module Qabk.
Import QwX Qdq.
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
Import QbG QaOd QagM QaoJ Qaic QY QT QU QZ Qaq Qbg QaK Qa4 QQ QpZ Qab QcQ QJ QaY Qag QwX QdB Qaa QaQ Qam QtX Qad Qbk Qdq Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import QaMX QHq QaVT QnP QFx Qah Qiq.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qa08 QaRd QpE QaGw QEF Qlh Qkz Qac Qas Qsq QakR Qaz8.

Import QN QaT7 Qajn QaD7 QaFg Qa7C Qd8 QaRe Qbet QiF Qcv Qan QdO Qavi Qa4 Qa6f Qav3.
Import extra.

Lemma finish_bound_child (s:S) p ls rt child:
code s=guest_table ->has_word s(strlit "child")child ->
QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "child")child.
Proof.
intros C Ch (vs & V & L & _).
cbn[extra.OPT_MMAP eval]in V;rewrite Ch in V;destruct(FLOOKUP(locals s)(strlit "msg"))as[m|]in V;[injection V as <-|discriminate V].
assert(Fn:FLOOKUP guest_table(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(function_body guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as <- <- <-;reflexivity|discriminate L].
Qed.

Section Transfer.
Variables (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
Definition root_return_data (s:S):=
Pre s /\Reg s /\install_key bs msg tx fence first s.

Lemma finish_return_data (s t:S) child:
mapped s ->creation_journal_bounds bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
state_frame t=state_frame(set_global(strlit "ev")(ValWord child)s) ->
root_return_data s ->root_return_data t.
Proof.
intros M Geo Owned Room Eq (Pre0 & R & key & wide & Cell & Tables & Query).
pose proof Tables as(h & _ & _ & _ & H & A & Cap & _).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;rewrite(f_equal (@globals 64 HostMemory.HostMemory)Eq:globals t=globals(set_global(strlit "ev")(ValWord child)s)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
pose proof(f_equal (@memory 64 HostMemory.HostMemory)Eq:memory t=memory s)as Mem.
assert(Frame:table_heap_frame s t h h).
{ constructor;[exact H|unfold heap_ptr_at;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)Cap)|
apply Names;discriminate|apply Names;discriminate|exact(f_equal (@memaddrs 64 _)Eq)|exact(f_equal (@be 64 _)Eq)|intros;now rewrite Mem]. }
split.
- exact(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo _ t Eq
(restore_input_ev _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s (ValWord child) Pre0)).
- split.
+ refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M R Owned Room Frame _ _);apply Names;discriminate.
+ exists key,wide;split;[unfold gas_cell;now rewrite Mem|split;[|exact Query]].
destruct Frame as[Ptr Top Align Size BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame s t bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older).
Qed.
End Transfer.
End Qabk.

Module QcoY.
Import QY Qhv.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qayz QoJ Qacc Qavi Qxf QaL Qjn Qcv QcU Qyr QeC Qajv QcL QG9 QeY Qbt Qag Qac Qbp QQ QG Qab Qaa QJ Qaf Qan QbC Qyn Qa4 Qaq QbS Qad Qae Qbk QN QT QU Qao QaY Qbn Qnt QnC Qbh Qat QaS.
Open Scope N_scope.

Import HostMemory.
Import QaRd QpE QcEu QaD7 QaRe QaK QdO Qaio QIC Qah Qiq QFx QaQ Qye.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qbl QbX6 Qa6f QHq Qlh QdB Qaw Qas Qdq Qd8 QdJ QrR QgL Qaz Qap Qai Qak.
Import Qbet QEF QiF.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first (s:S):=
caller_table_links s /\payment_bag s bs pl rows n bo arr tx log buf msg fence first.
Import QaGw QaFg Qa7C Qaz8 Qai Qak.

Import Qabk QaT7 Qajn Qa08 QnP Qav.
Local Example root_finish_fn:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Inputs.
Variables (start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
Variables (pl rows n bo log buf ws dir:word 64)(floor:N)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation Data:=(root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Definition root_child_result (process_input:S->word 64->S->Prop):=
(forall s ls rt fr mid,caller_path(child_binding(strlit "process_message"))create_route s root entry ->
reached root entry create_route s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s) in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord fr)),mid) ->
lower<=clock mid ->process_input call fr mid /\Data mid).

Theorem root_exit_steps:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start root entry ->
creation_journal_bounds bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
(forall call,reached root entry (function_body guestFn_create_finish)call ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->
root_child_result (fun _ _ mid=>P mid) ->
creation_exit_steps start entry lower bs arr tx msg fence first packet.
Proof.
intros M Base U Saved Root Geo Owned Room Publish Proc.
assert(Origin:forall q x,returned_creation_site start entry lower bs arr tx msg fence first packet q x ->
exists mid en fr,mapped mid /\Data mid /\frame_record fr /\state_frame en=state_frame mid /\
has_word en(strlit "child")fr /\reached creation_child_tail en q x).
{ intros q x Origin.
destruct Origin as(s & ls & rt & fr & mid & Path & At & Enter & Name & Run & Cut & _ & Tail).
pose proof(proj2(Proc s ls rt fr mid Path At Enter Name Run Cut))as Live.
pose proof(entry_reached root entry create_route s _ _ process_body ls rt At
ltac:(split;reflexivity) Enter)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
assert(Fr:frame_record fr).
{ refine(Qv5.wrapper_frame_record start _ mid _ fr lower M Base
_ _ (or_introl eq_refl) Hit Run Cut).
- intros a y f es b lm sh Ok V Loc Ent High Arena;exact(U a y f es b lm sh Ok V Loc Ent ltac:(lia) Arena).
- intros tag y scratch frame V High Sy A;exact(Saved tag y scratch frame V ltac:(lia) Sy A). }
pose proof(mapped_preserved _ _ _ _ Run (path_mapped _ _ _ _ M Hit))as Mm.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in *.
assert(Named:has_word en(strlit "child")fr)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists mid,en,fr;exact(conj Mm(conj Live(conj Fr(conj eq_refl(conj Named Tail))))). }
split;[|split].
- intros s ls rt fr mid Path At Enter call Name Run Cut.
exact(proj1(Proc s ls rt fr mid Path At Enter Name Run Cut)).
- intros q args x body ls rt r z Here At Site Cache Enter E Flow Cut.
refine(creation_undo_cache start x z bs arr tx msg fence first packet args body ls rt r
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At)) Enter E Flow Cache _).
intros rv -> Exec Diff.
destruct(Origin q x Site)as(mid & en & fr & Mm & (Live & _) & Fr & Eq & Named & Tail).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact Mm).
assert(Mk:restore_mark q=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as(-> & _);reflexivity. }
pose proof(tail_restores bs pl rows n bo arr tx log buf msg fence first floor Geo en fr Me Named Fr
(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo mid en Eq Live) q x Tail Mk)as Init.
destruct(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x (set_locals ls(dec_clock x)) eq_refl Init)as(L & Bag).
exact(creation_undo_bag _ bs pl rows n bo arr tx log buf msg fence first floor Geo L Bag).
- intros q args x body ls rt r z child Nm Here At Site Cache Active Fr Enter E Flow Cut.
destruct(Origin q x Site)as(mid & en & fr & Mm & Data0 & Frame & Eq & Named & Tail).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact Mm).
destruct(finish_tail en fr Me Named q x args Tail Here)as(-> & Ch & Ex).
assert(Act:active_child x fr).
{ change(active_child(state_frame x)fr);rewrite Ex;unfold active_child.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord fr)en))(strlit "ev")=Some(ValWord fr)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(ChildEq:fr=child)by(change(QaK.active_child x child)in Active;unfold QaK.active_child in Act,Active;rewrite Act in Active;now injection Active);subst child.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Mx.
assert(Fn:body=function_body guestFn_create_finish).
{ rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);exact root_finish_fn. }
subst body;set(call:=set_locals ls(dec_clock x))in *.
assert(Fc:state_frame call=state_frame(set_global(strlit "ev")(ValWord fr)mid)).
{ unfold call;change(state_frame x=state_frame(set_global(strlit "ev")(ValWord fr)mid));rewrite Ex.
change(state_frame(set_global(strlit "ev")(ValWord fr)(state_frame en))=
state_frame(set_global(strlit "ev")(ValWord fr)(state_frame mid)));now rewrite Eq. }
destruct(finish_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
mid call fr Mm Geo Owned Room Fc Data0)as(Pre & Reg & Key).
pose proof(entry_reached root entry q x _ _ _ ls rt At Here Enter)as Visit.
exact(proj2(proj2(root_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
call z fr r Mx Owned Room Act Frame (finish_bound_child x _ ls rt fr (proj1 Mx) Ch Enter) Nm Key (proj1 Pre)
(Publish call Visit) E Flow Cut
(conj Reg(conj(install_cache bo arr pl rows n bs msg tx log buf fence first call Pre)
(process_exit_frame start x call _ _ _ _ _ _ _ eq_refl Cache)))))).
Qed.
End Inputs.
End QcoY.

Module QdyW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhR Qmb Qq9 Qm8 QZ QqH Qde Qac QbK QkL QN Qam Qar Qh5 QoA Qad QbW Qdn.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import QcA Qkz QkH QeD QaH QaQ.

Import QmJ Qah QaW QU Qkk ProtectedGlobal Qad9 QQ QY Qdi Qap.
Import pan_commonProps.


Import Q77 Qyu QamR.
Import list.


Import QazG Qans Qbi QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QpE QbK3 QwJ QbL QX9.

Local Example collision_ws:
call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)collision_stores=true.
Proof. vm_compute;reflexivity. Qed.

Theorem packet_cache_writes (start s t:S) bs arr tx msg fence first packet p rv:
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
(p=frame_results \/ (p=collision_stores /\empty_word s)) ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Out AfterMsg Kind Run
(world & item & owns & bytes & Guard & MsgGap & Owned & End & Work & Place & Live & Gap & Apart & Tables).
pose proof Tables as(hp & os & fs & warm & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;refine(full_globals_sound k _ (preserves_key_sound k 5) p _ s t _ (proj1 M) Run).
destruct Kind as[->|[-> _]];[pose proof result_catalog_keys as Check|pose proof collision_catalog_keys as Check];
rewrite forallb_forall in Check;exact(Check k K). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 5) p _ s t _ (proj1 M) Run).
destruct Kind as[->|[-> _]];[apply results_cache_keys;auto|exact collision_ws]. }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ destruct Kind as[->|[-> Empty]].
{ intros a Bound;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia. }
rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)collision_rows ->scalar_field [] e).
{ intros d e I;cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;reflexivity. }
destruct(output_scalar_writes collision_rows s t packet rv Out Empty Fields Run)as(_ & Away).
intros a Dist;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;auto. }
rewrite frame_slot_offset in Dist by(pose proof(w2n_lt hp);lia);lia. }
assert(New:runtime_tables_owning t bs tx msg fence first owns).
{ refine(reserved_tables_across_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align
(conj(N.le_refl _)High) AfterMsg Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros;apply Keep;lia. }
exists world,item,owns,bytes.
refine(conj Guard(conj MsgGap(conj Owned(conj End(conj Work(conj _(conj _(conj Gap(conj Apart New))))))))).
all:destruct Live as(h & H & A & Cap & Low & Cache).
all:(pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready); destruct Place as(lo & hi & Min & Forest); pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _); unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->).
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists h;split;[unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|].
refine(conj A(conj Cap(conj Low(cache_regions_frame s t h h world item Cache (N.le_refl _) Ws Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold contained_word in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold segment_apart in Sep;lia.
Qed.
End QdyW.

Module QaDz.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QU QZ QaL Qajv QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao QasW Qau QbH Qae.

Import QN.

Open Scope N_scope.

Local Abbreviation nonce_body:=(function_body guestFn_increment_nonce).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example nonce_shape:
nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.

Local Example nonce_callee_bindings:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:
has_word s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn [eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base [Word(x+y)%w](memaddrs s)(memory s) with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base [Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Below].
apply(misses_words_sound a base [Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.

Import QaW QbP QaM.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key (preserves_key key 5) nonce_copy)
[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_increment_nonce_keys {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):
mapped s ->R s ->
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u v,state_frame v=state_frame u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,heap_ptr_at pre hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite nonce_shape in Run.
destruct(returning_binding_state _ _ _ _ _ nonce_body s s t ret ltac:(rewrite <-nonce_shape;apply reached_root)Run)
as(vs & body & ls & rt & value & loaded & finish & Args & Lookup & ReadAt & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Arg:forall key,has_word s(strlit "addr")key ->has_word(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in LocalKey;rewrite LocalKey in Args;injection Args as <-.
destruct(QbP.unary_entry_value _ _ _ _ _ _ _ _ (proj1 nonce_callee_bindings) Lookup)as(w & E & Name & _).
injection E as <-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl
(Read _ _ _ ReadAt Arg (Same s (set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp & Heap & Align & Cap).
destruct(returning_sequence nonce_copy (Seq nonce_store nonce_finish) before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_frame before copied (strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)
Heap Align Cap Copy)as(Ptr & Fit & Frame).
destruct(returning_sequence nonce_store nonce_finish copied finish ret eq_refl Suffix)
as(updated & Store & Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Store))as AtFinish.
destruct(returning_sequence nonce_commit (panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)
as(saved & CommitRun & End).
apply return_zero_state in End;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)
as(pc & ls' & rt' & v & last & Entry & Body & Exit & Bind).
pose proof Entry as(vs' & Args' & Lookup' & Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,has_word s(strlit "addr")key ->
has_word(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:has_word updated(strlit "addr")key).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I),
(framed_sound (strlit "addr") nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:has_word updated(strlit "a")hp).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn [nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names & Stable).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & B & _).
assert(Updated:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold heap_ptr_at;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(full_globals_sound key _ (preserves_key_sound key 5) nonce_copy (Check key In)
before copied None (path_code _ _ (proj1 Map) _ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(state_frame saved=state_frame last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg
(Same updated (set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys))Body).
Qed.


Import QxQ Qhi QdB QLB QB2 QGb QaQ QaE QbXa Qa2b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition nonce_fee (tx log fence:word 64)(u:S):=fee_links tx log u /\untouched_storage u tx fence.
Import Qan8 QiF.
Lemma nonce_fee_frame tx log fence (s t:S):
state_frame t=state_frame s ->nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof. intros E ((Links & J) & St);split.
- exact(conj(caller_table_links_frame s t E Links)(admission_journal_frame s t tx log E J)).
- change(untouched_storage (state_frame t) tx fence);now rewrite E. Qed.

Section Fee.
Variables (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation pre s:=(creation_cold_rows s tx fence /\reg s /\nonce_fee tx log fence s).
Theorem nonce_fee_run (entry last:S) ret:
mapped entry ->evaluate(nonce_body,entry)=(Some(panSem.Return ret),last) ->pre entry ->
owns packet bytes ->w2n msg+176<=w2n packet ->owns fence(w2n first-w2n fence) ->w2n log+journal_bytes<=w2n tx ->
(forall en z v,reached nonce_body entry getter en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->pre en ->
evaluate(getter,en)=(Some(panSem.Return v),z) ->pre z) ->
(forall en z v,reached nonce_body entry commit en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->pre en ->
evaluate(commit,en)=(Some(panSem.Return v),z) ->nonce_fee tx log fence z) ->
nonce_fee tx log fence last.
Proof.
intros M Run Init Owned Room Fence Below Read Commit.
refine(returning_increment_nonce_keys entry last ret (fun s=>pre s) (nonce_fee tx log fence) M Init _
(nonce_fee_frame tx log fence) Read _ _ Commit Run).
- intros s t E (C & R & W);split;[change(creation_cold_rows(state_frame t)tx fence);now rewrite E|].
exact(conj(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)(nonce_fee_frame _ _ _ s t E W)).
- intros u _ (_ & (Gr & _) & _);destruct Gr as(h & os & fs & ws0 & Ptr & A & Max & _);exists h;auto.
- intros u v h top At (C & R & Fee & St) Frame Names.
split;[exact(creation_cold_heap u v bs tx msg fence first owns h top (proj1 R) C Frame)|].
split;[refine(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top
(path_mapped _ _ _ _ M At) R Owned Room Frame _ _);apply Names;cbn;tauto|].
destruct Frame as[H E A Span B U D By W].
exact(fee_links_outside_message u v bs tx log msg fence first h top owns (proj1 R) Fence H E (proj1 Span)
B U D By (fun a Bound _=>W a Bound) Below (Names _ (or_intror(or_intror(or_introl eq_refl)))) Fee St).
Qed.
End Fee.
End QaDz.

Module QbNa.
Import QcA Qag.
Import QT.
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
Import Qaw Qas QY QU Qd8 Qbl Qhv QMb Qak QQ Qc8 QIx Qk3 QNu Qbh Qtg QKF QMW QLr Qab Qai QJ QJ0 QE4 QSu QLz QFK QfS QgL Qcm Qa5 QN QG Qaz Qad QhZ QAr QoJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QQy Qhu Qah Qbb Qf9 QfL QEi QaQ.

Import alignment.

Import HostMemory.
Import QRy QeD QvO Qzi Qlh QND Qap.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QG Qaf Qaa Qac QU Qbh Qez Qtg Qaye Qhu Qa4g Qaw QaQ Qcm Qbl Qc8 Qh1 Qas QoG Qpw QgX QrN Qfl Qb2 Qbd Qe0 QbT QaG Qbk Qad QJ Qaz QaE QY Qkt QhZ Qoj QaS QbZ.
Import QfS QZ Qbv QaY Qak Qa5.
Import QQ Qab Qao Qae QcL.
Import Qa24 Qhi.
Import Qam Qby.
Open Scope N_scope.


Import Qa4Y QpE Qans QazD QIX QFq.
Import QT QgL QbK3 Qa8r QEt QwJ QX9 QbS QbL Qkk QnC Qada QaZ Qauo QzO.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.


Import QaYu QdyW Q77 QbX6 QaGw Qlh QJ Qac Qab.
Import QEF Qwa QiF Qdq QaE.
Import QyD.
Import QaDz.
Definition creation_watch (msg log packet:word 64)(owns:word 64->N->Prop)(a:word 64):=
contained_word msg 176 a \/
(w2n log+journal_bytes<=w2n a /\w2n a+8<=w2n packet /\
exists b len,owns b len /\contained_word b len a).
Theorem creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall route last packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached QG.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->

table_heap_frame entry route packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
(forall key,List.In key storage_globals ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached message_wrapper entry route_site route ->registered route ->
creation_cache route bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start route bs arr tx msg fence first packet ->
(let cold:=fun s=>creation_cache s bs pl rows n bo arr tx log buf msg fence first in
let exit:=fun s=>process_cache_exit start s bs arr tx msg fence first packet in
(forall ls rt mid val,let en:=set_locals ls(dec_clock route) in
QJ.entry_call route(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->
reached create_branch route (function_body guestFn_account_deployable)en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
clock last<=clock mid ->registered en ->cold en ->exit en ->
(nonce_fee tx log fence mid /\creation_journal_seed mid bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory mid a=memory route a)) /\registered mid /\caller_table_links mid /\payment_bag mid bs pl rows n bo arr tx log buf msg fence first /\cold mid /\exit mid /\(forall w q,live_cache mid w q ->live_cache route w q)) /\
(forall en mid val,reached create_branch route (function_body guestFn_process_create_message)en ->
evaluate(function_body guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->
clock last<=clock mid ->has_word en(strlit "msg")msg ->
registered en ->cold en ->exit en ->(forall w q,live_cache en w q ->live_cache route w q) ->(nonce_fee tx log fence en /\creation_journal_seed en bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory en a=memory route a)) ->caller_table_links en ->payment_bag en bs pl rows n bo arr tx log buf msg fence first ->exit mid)) ->
entry_cache start last bs arr.
Proof.
intros D start M BL LX route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Heap Keys Globals Path Reg Cold Init (Deploy & Create).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
set(Q0:=fun s=>registered s /\creation_cache s bs pl rows n bo arr tx log buf msg fence first).
assert(Fr:forall u v,state_frame v=state_frame u ->P u ->P v)
by(intros u v;exact(process_exit_frame start u v bs arr tx msg fence first packet)).
assert(F0:forall u v,state_frame v=state_frame u ->Q0 u ->Q0 v).
{ intros u v E (T & C);split.
- exact(registered_message_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T).
- exact(creation_cache_frame u v bs pl rows n bo arr tx log buf msg fence first E C). }
set(Q:=fun s=>(forall w q,live_cache s w q ->live_cache route w q) /\Q0 s /\(nonce_fee tx log fence s /\creation_journal_seed s bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory s a=memory route a)) /\caller_table_links s /\payment_bag s bs pl rows n bo arr tx log buf msg fence first).
assert(Fq:forall u v,state_frame v=state_frame u ->Q u ->Q v).
{ intros u v E (Back & T & (Fees & J & Same) & Ln & w & kb & X & Pack).
split.
{ intros a q Z;exact(Back a q (live_cache_same v u a q Z (f_equal memory_globals (eq_sym E))
(f_equal memaddrs (eq_sym E))(f_equal be (eq_sym E)))). }
assert(SameV:forall a,creation_watch msg log packet owns a ->memory v a=memory route a).
{ intros a W;rewrite(f_equal (@memory _ _)E:memory v=memory u);exact(Same a W). }
refine(conj (F0 u v E T)(conj (conj (nonce_fee_frame _ _ _ u v E Fees)(conj (creation_journal_seed_frame u v bs tx log msg fence first owns E J) SameV))(conj (caller_table_links_frame u v E Ln) _))).
exists w,kb,X;exact(store_bundle_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Pack). }
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached route_site route create_branch route).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ (creation_selection route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
enough(Final:P last).
{ destruct Final as(world & item & kept & bytes & _ & _ & _ & _ & W & A & L & G & B & T).
exact(runtime_entry_cache start last bs arr tx msg fence first world item kept W A L G T
(fun b len Seg Late=>proj2(B b len Seg Late))). }
refine(creation_route_layout route last _ msg packet P Mr Out Msg Zero Run Init _ _).
- intros r mid Ev Good Time.
refine(creation_branch_layout_between_calls route packet P Fr Mr Out Q mid r Fq Ev Good Init _ _ _).
+ intros ls rt z v en Enter To Ex T Live.
destruct(Deploy ls rt z v Enter To Ex ltac:(lia)
(proj1(F0 route en eq_refl (conj Reg Cold))) (proj2(F0 route en eq_refl (conj Reg Cold))) Live)as(J & R & Ln & Bag & C & L & Back).
refine(conj L(conj (conj Back(conj (conj R C)(conj J(conj Ln Bag)))) _)).
refine(global_word_after _ en z _ (strlit "evm_empty") _ Ex).
exact(installed_frame_words input ctxt s0 k _ _ en(strlit "evm_empty") D
(reached_trans _ _ _ _ _ _ Outer To) (or_introl eq_refl)).
+ intros en z v To Ex T Name (Back & (R & C) & J & Ln & Bag) Live.
exact(Create en z v To Ex ltac:(lia) (Name msg Msg) R C Live Back J Ln Bag).
+ intros en z v To Output E Ex Live.
exact(packet_cache_writes start en z bs arr tx msg fence first packet _ _
(path_mapped _ _ _ _ Mr To) Output Room (or_intror(conj eq_refl E)) Ex Live).
- intros post To Ex Output Live.
exact(packet_cache_writes start post last bs arr tx msg fence first packet _ _
(path_mapped _ _ _ _ Mr To) Output Room (or_introl eq_refl) Ex Live).
Qed.
End QbNa.

Module Qbtj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import HostMemory.
Import panSem.
Import lemmas.
Import alist.
Import panProps.
Import QiC Qiq Qas QT Qah QKn Qd8 QIM Qav Qay Qap Qak Qbb QjM QcJ QcH QQ Qcb Qbh Qai Qdy QgY Qaf QJ Qde QaDy QaTg QLc QaE8 Qarc Qsq QgL Qaa QhY QN QG Qit Qdq Qhe.
Import QNl.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition deploy_getter_obs(p:prog 64):bool:=match p with DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "get_account") |_=>false end.
Example deploy_getter_obs_tables:
forallb(excluded_entry deploy_getter_obs arena_family)(functions guestAst)=true /\
forallb(excluded_entry deploy_getter_obs init_only)(functions guestAst)=true /\
deploy_getter_obs QG.entry_call=false /\deploy_getter_obs(Seq first_initializer after_mem_init)=false /\
excludes_site deploy_getter_obs init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem root_deploy_bundle input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower (function_body guestFn_account_deployable)s msg packet ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->caller_table_links s ->creation_journal_names s log ->
creation_deploy_operand s bs tx msg fence first owns ->creation_placement s msg ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start (site & ls & ret0 & At & Enter & _ & _ & _ & _ & Later) U P Run Time Sponge Links (J & _)
((key & extra & Name & Group & Query) & Cell) Placement Seed.
pose proof Seed as(_ & item & address & L & Place & Gaps & JGap & Empty & Rows & Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached QG.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(wrapper_after_attempt_init start _ (proj1 M) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
assert(Origin:forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Init). }
pose proof Place as(_ & (hp & _ & _ & _ & _ & (Ws & _)) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ s C (proj2 ws_pointer_after_init) Path))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(attempt_table_bounds input ctxt s0 k st _ s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Init Path RM J)as(High & Order & _ & Before & After & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key (Cell key Name))as(Al & Low).
pose proof(owned_created_key s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1 & T2 & T3 & T4 & T5).
assert(Ob:deploy_getter_obs(function_body guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(paired_source_arena deploy_getter_obs start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)
M (Qav.declaration_base _ _ _ D) U P Ob (reached_trans _ _ _ _ _ _ Wrapper Later) ltac:(lia))
as(top & fp & sp & (_ & Fp & Sp) & (_ & _ & B1 & B2 & _)).
exact(ordinary_deploy_bundle X ws kb initialized_attempt_tail st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Init Path Work Before After U P Run Time Sp ltac:(lia) Sponge Order Name Key Ix Seed).
Qed.
End Qbtj.

Module QcoZ.
Import QcA Qh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import HostMemory.
Import panSem.
Import lemmas.
Import alist.
Import panProps.
Import QiC Qiq Qas QT Qah QKn Qd8 QIM Qav Qay Qap Qak Qbb QjM QcJ QcH QQ Qcb Qbh Qai Qdy QgY Qaf QJ Qde QaDy QaTg QLc QaE8 Qarc Qsq QgL Qaa QhY QN QG Qit Qdq Qhe.
Import QNl.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import QlL QcA QhR Qh6 Qas QpG QyY Qac QkB QnI Qqu QaDx Qhl Qad.
Open Scope N_scope.


Import QVm Qlh QpE Q77 Qkz Qdd QaQ Qar Qam Qaz QaE Qhu.

Import Qbtj QzG QkH QakR Qaw QEF.

Theorem root_deploy_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower (function_body guestFn_account_deployable)s msg packet ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->caller_table_links s ->creation_journal_names s log ->
creation_deploy_operand s bs tx msg fence first owns ->creation_placement s msg ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
forall stop:word 64,
runtime_tables_owning t bs tx msg fence first owns ->
owns packet (w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
process_cache_exit start s bs arr tx msg fence first packet ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X /\
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet /\
(forall v q,live_cache t v q ->live_cache s v q).
Proof.
intros D start (site & ls & ret0 & At & Enter & _ & _ & _ & _ & Later) U P Run Time Sponge Links (J & _)
((key & extra & Name & Group & Query) & Cell) Placement Seed.
pose proof Seed as(_ & item & address & L & Place & Gaps & JGap & Empty & Rows & Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached QG.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(wrapper_after_attempt_init start _ (proj1 M) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
assert(Origin:forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Init). }
pose proof Place as(_ & (hp & _ & _ & _ & _ & (Ws & _)) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ s C (proj2 ws_pointer_after_init) Path))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(attempt_table_bounds input ctxt s0 k st _ s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Init Path RM J)as(High & Order & _ & Before & After & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key (Cell key Name))as(Al & Low).
pose proof(owned_created_key s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1 & T2 & T3 & T4 & T5).
assert(Ob:deploy_getter_obs(function_body guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(paired_source_arena deploy_getter_obs start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)
M (Qav.declaration_base _ _ _ D) U P Ob (reached_trans _ _ _ _ _ _ Wrapper Later) ltac:(lia))
as(top & fp & sp & (_ & Fp & Sp) & (_ & _ & B1 & B2 & _)).
intros stop Tables PacketOwned Span
(world & old & kept & bytes & Guard & MsgGap & Owned & Size & OldWork & _ & Prior & Gap & Apart & _).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X s Seed)as(stamp & Pin).
pose proof(proj2(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp s Pin))as AtStart.
destruct(live_cache_unique s ws (fst stamp) world old AtStart Prior)as(Ew & Ei).
subst world old.
pose proof(deploy_bundle stamp X ws kb initialized_attempt_tail st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Init Path Work Before After U P Run Time Sp ltac:(lia) Sponge Order Name Key Ix Pin)
as Post.
split;[exact(proj1(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp t Post))|].
destruct Post as(_ & newer & ptr & group & (Placed & Prefix) & Loc & JGap' & _ & _ & _ & Eq & _).
subst newer.
pose proof(cache_owns t ws (fst stamp) kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj (proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique t v q ws (fst stamp) Z (proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/cache_ownership ws (fst stamp) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len),(w2n stop-w2n packet).
refine(conj _ (conj MsgGap(conj (or_introl PacketOwned)(conj _ (conj Work(conj Placed
(conj (proj1 Prefix)(conj Gap(conj _ (join_reservations t bs tx msg fence first _ _ Tables Current)))))))))).
+ right;left;right;auto.
+ lia.
+ intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End QcoZ.

Module QbAd.
Import QcA Qh6.
Import QrR.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaw Qas QT QU QIM Qbl Qap QgX Qai QcQ QJ QEF QQJ QgL QaQ QN QG QdJ Qdq.
Import QRw QQ Qak Qab.
Import Q1T QabV Qe3 Qff Qadd Qaa Qan Qaf QZ QY Q7C QdB Qam Qad.
Import Qbtj QKn Qd8 Qsq.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.

Import QcoZ Qlh QpE Qiz.
Theorem deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first (base:word 64->N->Prop) en mid val packet stop:
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
creation_deploy_operand en bs tx msg fence first owns ->
creation_journal_names en log ->creation_placement en msg ->
wrapper_packet_origin start lower (function_body guestFn_account_deployable) en msg packet ->
reached QG.entry_call start (function_body guestFn_account_deployable) en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
registered en ->caller_table_links en ->payment_bag en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
registered mid /\caller_table_links mid /\payment_bag mid bs pl rows n bo arr tx log buf msg fence first /\
creation_cache mid bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start mid bs arr tx msg fence first packet /\
(forall v q,live_cache mid v q ->live_cache en v q).
Proof.
intros owns registered D start U P Nib Sponge Pl Floor Arr Included OperandSeed Journal Placement Origin Root Run Time Room Fit Init Links Bag Prior.
pose proof OperandSeed as((key & extra & Addr & Gr & Operand) & _).
set(wide:=fun b len=>owns b len \/extra b len).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Protect:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)
by(intros b len R;left;left;exact(Included _ _ R)).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
set(a:=(msg+n2w 16)%w).
assert(Offset:w2n a=w2n msg+16)by(unfold a;apply frame_slot_offset;pose proof(w2n_lt packet);lia).
assert(Sub:forall x len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop x len ->wide x len)
by(intros x len [R|R];left;[left;now apply Included|now right]).
assert(Out:caller_table_links mid /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall q,q=a ->memory mid q=memory en q).
{ refine(payment_observed_links _ (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val
(fun q=>q=a) D U P Nib Sponge Pl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin) Root Run Time Room Sub ltac:(intros q ->;lia) _
(payment_deploy_setters _ (or_introl eq_refl) en lower bs tx msg fence first wide key (path_mapped _ _ _ _ M Root)
ltac:(apply Protect;left;left;left;auto) ltac:(apply Protect;left;right;auto) Addr Operand) (conj Gr (proj2 Init)) Links).
split.
- refine(creation_read_setters _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun q=>q=a) (or_introl eq_refl) (path_mapped _ _ _ _ M Root) Sub _ (ex_intro _ key(conj Addr Operand))).
intros q ->;exists fence,(w2n first-w2n fence);split;[apply Protect;right;auto|unfold contained_word;lia].
- intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Align & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros q ->;pose proof(Fits packet (w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
}
destruct Out as(Ln & (Wide & Reg) & _).
pose proof(runtime_subset mid bs tx msg fence first owns wide Wide (fun b len Own=>or_introl Own))as Tables.
split;[exact(conj Tables Reg)|]. split;[exact Ln|].
destruct Bag as(world & kb & X & Old).
destruct(root_deploy_cache input ctxt s0 k lower en mid val bs pl rows n bo arr tx log buf msg fence first world kb packet owns X
D Origin U P Run Time ltac:(lia) Links Journal OperandSeed Placement Old stop Tables
(or_intror(conj eq_refl eq_refl)) Fit Prior)as(Bundle & Result).
split;[exists world,kb,X;exact Bundle|exact Result].
Qed.
End QbAd.

Module QdyX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiF QT QU QxQ QQ QaGj Qab QJ Qac QwX QdB Qhi Qdq.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Definition payment_nonce_sites :=
(forall en z v,reached body entry (function_body guestFn_get_account) en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),z) ->caller_table_links en ->
creation_cold_rows z tx fence /\ reg z /\ caller_table_links z) /\
(forall en z v,reached body entry (function_body guestFn_modify_state_commit) en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return v),z) ->caller_table_links en ->
reg z /\caller_table_links z).
Theorem payment_nonce_return:
mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->creation_cold_rows entry tx fence ->
owns packet bytes ->w2n msg+176<=w2n packet ->caller_table_links entry ->
payment_nonce_sites ->reg last /\caller_table_links last.
Proof.
intros M Run Init Cold Owned Room Links (Read & Commit).
set(P:=fun s:state 64 F=>reg s /\caller_table_links s).
assert(SameP:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame s t E W). }
refine(returning_increment_nonce_to entry last ret (fun s=>creation_cold_rows s tx fence /\P s) P M
(conj Cold(conj Init Links)) _ _ _ _ _ _ Run).
- intros s t E (C & R);split;[change(creation_cold_rows(state_frame t)tx fence);now rewrite E|exact(SameP s t E R)].
- exact SameP.
- intros en z v At Arg (C & R & W) Ev;exact(Read en z v At Arg R C Ev W).
- intros pre _ (_ & (Gr & _) & _);destruct Gr as(h & os & fs & ws0 & Ptr & A & Max & _);exists h;auto.
- intros pre updated h top At (C & R & W) Frame Names.
split;[exact(creation_cold_heap pre updated bs tx msg fence first owns h top (proj1 R) C Frame)|].
split;[refine(registered_table_heap_frame pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top
(path_mapped _ _ _ _ M At) R Owned Room Frame _ _);apply Names;cbn;tauto|].
exact(payment_runtime_frame pre updated bs tx msg fence first owns h top (proj1 R) Frame W).
- intros en z v At Arg (C & R & W) Ev;exact(Commit en z v At Arg R C Ev W).
Qed.
End Nonce.
End QdyX.

Module Qbtk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import QiF QbP QT QU QxQ QQ QaS8 Qcv Qacc QlQ QcQ QJ QdyX QdB Qhi Qhu QN Qdq.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s o:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition payment_nonce_children:=forall en fin v key (extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached Qcv.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
has_word en(strlit "addr")key ->owned_query 20 wide key ->reg en wide ->creation_cold_rows en tx fence ->
payment_nonce_sites en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide.
Theorem payment_nonce_call (s t:state 64 F):
let call:=discard_call(strlit "increment_nonce")[Var Local(strlit "target")] in
mapped s ->reached Qcv.creation_body entry call s ->lower<=clock t ->
marked_creation_target s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->caller_table_links s ->
payment_nonce_children ->evaluate(call,s)=(None,t) ->
reg t owns /\caller_table_links t.
Proof.
intros call M At Time ((arg & LocalKey & Cell) & (key & extra & Target & Gr & Operand) & Cold) R Owned Room Links Children Ev.
rewrite Target in Cell;injection Cell as <-.
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & Enter & Execute & Shape & ->).
pose proof Enter as(args & Actual & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock s))in *;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Gr (proj2 R)))).
assert(Visit:reached Qcv.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(payment_nonce_return en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide
M Execute Ren Cold (or_introl Owned) Room (caller_table_links_frame s en eq_refl Links)
(Children en fin v key extra Visit Execute Time Addr Operand Ren Cold))as(Final & L).
pose proof(registered_message_frame fin (set_locals(locals s)fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G & C).
split;[exact(conj(runtime_table_restriction _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|
exact(caller_table_links_frame fin (set_locals(locals s)fin) eq_refl L)].
Qed.
End Nonce.
End Qbtk.

Module QbwG.
Import QrR.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaw Qas QT Qd8 Q0S Qbl Qap Qak QQ Qab Qai QJ QaY QQJ QRw Qbtk Qbqh QO4 QgL Qafe Qaa QG QdJ.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guestAst.
Theorem payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first en packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->protected b len) ->
creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->
wrapper_packet_origin start lower (function_body guestFn_process_create_message) en msg packet ->
reached QG.entry_call start (function_body guestFn_process_create_message) en ->w2n msg+176<=w2n packet ->
payment_nonce_children en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold.
assert(Sub:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len)
by(intros b len B;left;exact(Protect b len B)).
split.
2:{ intros u z value Visit Arg R C Ev Links.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(creation_journal_reached (function_body guestFn_process_create_message) en _ u log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Path Names)as(J & Cap).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(proj1 R)as(h & os & fs & warmRows & Ptr & _).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(account_row_at_heap u bs tx msg fence first wide fence h (proj1 R) Ptr (proj2 C)))]. }
exact(proj2(payment_nonce_commit u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key value
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Path))(Arg key Key) Query Sub Room
Lo ltac:(lia) ltac:(lia) ltac:(lia) J Cap R Ready Ev Links)). }
intros getter z value GAt Arg R ColdG Ev Links.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(reached_return_time _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
assert(FromPacket:wrapper_packet_origin start lower (function_body guestFn_get_account) getter msg packet).
{ destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))). }
destruct(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun _=>False) getter z value key D U P Nib Sponge Bl Arr Floor FromPacket To Ev ltac:(lia) Room
(fun _ E=>False_rect _ E) Sub (fun _ E=>False_rect _ E) (Arg key Key) Query R ColdG)as(After & Final & _).
split;[exact After|split;[exact Final|]].
exact(proj2(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide getter z value
D U P Nib Sponge Bl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D FromPacket) To Ev ltac:(lia) Room Sub (ex_intro _ key(conj (Arg key Key) Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) getter lower bs tx msg fence first wide key (path_mapped _ _ _ _ M To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) (Arg key Key) Query) R Links)).
Qed.
End QbwG.

Module QbNb.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8H QbP QjH QaCi Qas QY QT QU Qaeh Qd8 QIM Qayz QajZ Qhv Qap Qak QaE QaL QQ Qcv QcU Qbh Qab Qai Qacc QlQ QJ QaRb QaYn Qwa QLc QaE8 Qarc Qsq QYd QyD QgL Qaa QN Qhr QG Qaz Qdq.
Import QNl.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QH5 QzG.
Import Qaw Qhu Qbtf Qa2c QIM Qam Qas.
Import Qbtk QbwG QdJ Qap Qd8.
Import QdB QaQ QgX Qbl Qad Qhi Qac QiF.
Theorem creation_prefix_registered input ctxt s0 k lower (entry s call:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->owns b size) ->
creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower creation_body entry msg packet ->
reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->state_frame call=state_frame s ->
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
reg entry ->reg call /\caller_table_links call.
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Protect Bounds Origin Root Room Msg
((Storage & Key) & Names & _) Links Path Cut Frame reg Init.
pose proof(path_mapped _ _ _ _ Map Root)as M.
destruct(cleared_creation_prefix entry s msg tx fence M Msg (proj1 Storage) Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qhv.path_seq_r creation_body entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qhv.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(QajZ.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
assert(Packet:owns packet (w2n stop-w2n packet))by(apply Protect;right;auto).
assert(Rz:reg z).
{ pose proof(proj1 Init)as(h & a & b & c & Ptr & Al & Max & _).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(registered_table_heap_frame entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Packet Room _ _ _).
- constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(mark_creation_target_keeps_query entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Protect Mz Rz Key Data Dom Byte Named Execute)as(Cold & NamedKey & KeptKey & Rt & Keep).
pose proof(payment_mark_call entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Protect Mz Rz Key Data Dom Byte Named Execute (caller_table_links_data entry z Data Dom Byte Links))as Lt.
destruct(payment_nonce_call entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns marked s
(path_mapped _ _ _ _ M AtMark) (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _)) Cut
(conj NamedKey(conj KeptKey(Cold Storage))) Rt Packet Room Lt
(payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first entry packet stop owns
D U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room) Inc)as(Rs & Ls).
exact(conj(registered_message_frame s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Rs)
(caller_table_links_frame s call Frame Ls)).
Qed.
End QbNb.

Module Qbgp.
Import QcA Qh6.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8H QbP QjH QaCi Qas QY QT QU Qaeh Qd8 QIM Qayz QajZ Qhv Qap Qak QaE QaL QQ Qcv QcU Qbh Qab Qai Qacc QlQ QJ QaRb QaYn Qwa QLc QaE8 Qarc Qsq QYd QyD QgL Qaa QN Qhr QG Qaz Qdq.
Import QNl.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QH5 QzG.
Theorem pinned_creation_prefix stamp input ctxt initial k lower (entry s:S) msg packet bs pl rows n bo arr tx log buf fence first owns world kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+59<=w2n tx ->w2n sponge_frontier<=w2n bs ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->
pinned_bundle stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->
pinned_bundle stamp s bs pl rows n bo arr tx log buf msg fence first world kb X.
Proof.
intros D start U P (site & l & v & Seen & Bound & _ & _ & _ & _ & Later) Msg
(((Storage & _) & Key) & Names & _ & _ & Place & _) Links BL LX Gap Sponge Path Cut Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached QG.entry_call start message_wrapper(set_locals l(dec_clock site))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(wrapper_after_attempt_init start _ (proj1 Map) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Map Wrapper) Later)as M.
destruct(cleared_creation_prefix entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qhv.path_seq_r creation_body entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qhv.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(QajZ.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(creation_key_data entry z bs tx msg fence first owns Data Dom Byte Key)as(key & extra & Field & Gr & Operand).
assert(Target:gas_cell entry msg 32=Word key)by(unfold gas_cell in *;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al & Low).
pose proof(owned_created_key z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:pinned_bundle stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(pinned_operand stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_ & item & address & L & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & RM & _) & _) & _).
pose proof(caller_table_links_data entry z Data Dom Byte Links)as W.
pose proof(receipt_lookup_indexes z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
destruct(W bs tx B T)as(Order & Fields & _).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(plain_call_none z marked _ _ Execute)as(pc & ls & sh & rv & fin & (args & Actual & Lookup & Tick) & Body & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "mark_account_created")=Some([(strlit "addr",One)],(function_body guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock z))in *.
destruct(prelude_frame_tables z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te & Ke).
pose proof(creation_mark_bundle stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body
(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(resident_mark_created en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf & Keep & _).
pose proof(created_key_keep en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in *.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
destruct(plain_call_none m s _ _ Inc)as(b & ll & rt & value & last & Enter & Call & _ & ->).
pose proof Enter as(vs & Act & Look & _).
assert(Decl:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl Look)as(w & -> & Arg & ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as <-.
set(u:=set_locals ll(dec_clock m))in *.
assert(V:reached creation_body entry (function_body guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(prelude_frame_tables fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu & Ku).
pose proof(proj1(creation_journal_reached creation_body entry _ u log (proj1 M) ltac:(split;reflexivity) V Names))as J.
apply(pinned_frame stamp last (set_locals(locals m)last) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl).
exact(attempt_nonce_bundle stamp X world kb input ctxt initial k st u last key lower bs pl rows n bo arr tx log buf msg fence first value
D Init (reached_trans _ _ _ _ _ _ Route V) U P Mm Tu Arg (or_intror Ku) J Sponge Call Cut
(pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
Import Qac Qh6 QVm Qlh QpE Q77 Qkz Qdd QaQ Qar Qam Qaz QaE Qhu.

Import Qbtj QzG QkH QakR Qaw QEF.


 
Theorem creation_prefix_caches input ctxt initial k lower (entry s call:S) msg packet bs pl rows n bo arr tx log buf fence first owns (stop:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+59<=w2n tx ->w2n sponge_frontier<=w2n bs ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->
state_frame call=state_frame s ->
payment_bag entry bs pl rows n bo arr tx log buf msg fence first ->
runtime_tables_owning call bs tx msg fence first owns ->
owns packet (w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
process_cache_exit start entry bs arr tx msg fence first packet ->
payment_bag call bs pl rows n bo arr tx log buf msg fence first /\
creation_cache call bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start call bs arr tx msg fence first packet /\
(forall v q,live_cache call v q ->live_cache entry v q).
Proof.
intros D start U P Origin Name Seed Links BL LX Limit Sponge Path Time E
(ws & kb & X & Old) Tables PacketOwned Span
(world & old & kept & bytes & Guard & MsgGap & Owned & Size & OldWork & _ & Prior & Gap & Apart & _).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X entry Old)as(stamp & Pin).
pose proof(proj2(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp entry Pin))as AtStart.
destruct(live_cache_unique entry ws (fst stamp) world old AtStart Prior)as(Ew & Ei).
subst world old.
pose proof(pinned_creation_prefix stamp input ctxt initial k lower entry s msg packet bs pl rows n bo arr tx log buf fence first owns ws kb X
D U P Origin Name Seed Links BL LX Limit Sponge Path Time Pin)as Moved.
pose proof(pinned_frame stamp s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Moved)as Post.
split;[exists ws,kb,X;exact(proj1(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp call Post))|].
destruct Post as(_ & newer & ptr & group & (Placed & Prefix) & Loc & JGap' & _ & _ & _ & Eq & _).
subst newer.
pose proof(cache_owns call ws (fst stamp) kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj (proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique call v q ws (fst stamp) Z (proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/cache_ownership ws (fst stamp) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len),(w2n stop-w2n packet).
refine(conj _ (conj MsgGap(conj (or_introl PacketOwned)(conj _ (conj OldWork(conj Placed
(conj (proj1 Prefix)(conj Gap(conj _ (join_reservations call bs tx msg fence first _ _ Tables Current)))))))))).
+ right;left;right;auto.
+ lia.
+ intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End Qbgp.

Module QbDW.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8H QbP QjH QaCi Qas QY QT QU Qaeh Qd8 QIM Qayz QajZ Qhv Qap Qak QaE QaL QQ Qcv QcU Qbh Qab Qai Qacc QlQ QJ QaRb QaYn Qwa QLc QaE8 Qarc Qsq QYd QyD QgL Qaa QN Qhr QG Qaz Qdq.
Import QNl.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QH5 QzG.
Import Qbtf.
Import Qbtk QbwG.
Import QgX Qad Qhi QiF.
Import Qaw Qas QY QT QU QOX Qd8 QIM Qa2c Q0S Qa3n Qav Qbl Qap QZ Qak QaE QQ QaS8 QwU Qab Qai Qacc Qa7l QcQ QJ QaY Qac Qag QO4 QaCU QyD Qa59 QdB QEN QaAr QgL Qhu Qafe Qao3 Qaa QaQ Qam Qkd QG Qaz QdJ.
Import QaL QcU Qcv.
Import Qv3 QZM Qa85 Qbk QpZ QKn.
Theorem creation_transfer_origin input ctxt s0 k lower (entry s call:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->owns b size) ->
creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower creation_body entry msg packet ->
reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->state_frame call=state_frame s ->
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
reg entry ->forall (after:S) hp child,table_heap_frame call after hp hp ->
gas_cell after child 112=Word msg ->
exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
runtime_tables_owning after bs tx msg fence first wide /\
gas_cell after msg 8=Word fence /\gas_cell after fence 152=Word(n2w 0) /\
gas_cell after msg 24=Word(n2w 0) /\creation_placement after msg /\
transfer_fields after msg tx fence child wide /\
(forall a,contained_word msg 176 a ->memory after a=memory entry a) /\
(forall b len a,owns b len ->contained_word b len a ->
w2n log+journal_bytes<=w2n a ->w2n a+8<=w2n packet ->memory after a=memory entry a).
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Included Bounds Origin Root Room Msg
((Storage & Key) & Names & Env & Zero & Loc & Sender) Links Path Cut Frame reg Init after hp child HF Link.
destruct Key as(target & previous & TargetCell & Gr & Operand).
destruct(sender_and_operand entry bs tx msg fence first owns previous target Gr Operand Sender)
as(key_region & sender & TargetTables & TargetQuery & SenderCell & SenderQuery).
set(protected:=fun b len=>owns b len \/key_region b len).
assert(Protect:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len)
by(intros b len H;left;apply Included;exact H).
set(fields:=fun a=>environment_word msg fence a \/contained_word msg 176 a).
set(seen:=fun a=>fields a \/ (w2n log+journal_bytes<=w2n a /\w2n a+8<=w2n packet /\
exists b len,owns b len /\contained_word b len a)).
pose proof TargetTables as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(FieldSpan:forall a,fields a ->w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [Field|Field];[exact(environment_word_bounds entry msg fence a (proj1 Env) Field)|unfold contained_word in Field;lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|[Lo [Hi _]]];[pose proof(FieldSpan a W)|];unfold creation_journal_bounds in Bounds;lia).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|[Lo [Hi _]]];[pose proof(FieldSpan a W)|];unfold creation_journal_bounds in Bounds;lia).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a [Fields|[Lo _]];[pose proof(FieldSpan a Fields)|];unfold creation_journal_bounds in Bounds;lia. }
assert(Saved:forall a,seen a ->exists b len,protected b len /\contained_word b len a).
{ intros a [Fields|(_ & _ & b & len & R & C)];[|exists b,len;exact(conj(or_introl R)C)].
exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia]. }
assert(BroadKey:creation_key_at_route entry bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(runtime_table_restriction entry bs tx msg fence first protected _);[intros b len [O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK & Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Nonce:creation_nonce_children_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen (fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as InnerPath.
destruct(creation_journal_reached (function_body guestFn_process_create_message) entry _ u log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) InnerPath Names)as(J & Cap).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(proj1 R)as(h & os & fs & warmRows & Ptr & _).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(account_row_at_heap u bs tx msg fence first wide fence h (proj1 R) Ptr (proj2 C)))]. }
refine(registered_regular_commit u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root InnerPath))(Arg key Key) Query _ Room _ AwaySeen
Lo ltac:(lia) ltac:(lia) ltac:(lia) J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as InnerPath.
pose proof(reached_return_time _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _ (reached_trans _ _ _ _ _ _ Root InnerPath) Ev ltac:(lia) Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W)) _ _ (Arg key Key) Query R ColdG).
- destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier InnerPath))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(or_introl Rb)C). }
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(cleared_creation_prefix entry s msg tx fence Me Msg (proj1 Storage) Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qhv.path_seq_r creation_body entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qhv.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(QajZ.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ Me AtZ)as Mz.
assert(Packet:protected packet (w2n stop-w2n packet))by(apply Protect;right;auto).
assert(Rz:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
{ pose proof(proj1 Init)as(h & a & b & c & Ptr & Al & Max & _).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(registered_table_heap_frame entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Me (conj TargetTables(proj2 Init)) Packet Room _ _ _).
- constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(mark_creation_target_keeps_query entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Mz Rz BroadKey Data Dom Byte Named Execute)as(Cold & NamedKey & KeptKey & Rt & Keep).
destruct(marked_nonce_call_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen
marked s (fun st=>commit_rows st tx fence)
ltac:(intros u v E Q;change(commit_rows(state_frame v)tx fence);now rewrite E)
(path_mapped _ _ _ _ Me AtMark) (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _)) Cut
(conj NamedKey(conj KeptKey(Cold Storage))) Rt Packet Room BeforeSeen Nonce Inc)as(Rows & Rs & K).
pose proof(registered_message_frame s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Rs)as Rc.
assert(RowsC:commit_rows call tx fence)by(change(commit_rows(state_frame call)tx fence);now rewrite Frame).
pose proof(commit_rows_heap_frame call after bs tx msg fence first protected hp hp (proj1 Rc)
ltac:(apply Protect;left;left;left;right;right;right;right;right;auto) HF RowsC)as RowsA.
destruct HF as[H T A Span BG TG Domain Byte0 Older].
pose proof(proj1 Rc)as(h & os & fs & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Carry:forall a,seen a ->memory after a=memory entry a).
{ intros a W;rewrite Older by(pose proof(Fits _ _ Packet);pose proof(BeforeSeen a W);lia).
rewrite(f_equal (@memory _ _)Frame:memory call=memory s), (K _ W).
destruct(Saved a W)as(b & len & R & Fit);rewrite(Keep b len a R Fit).
now rewrite(f_equal fst Data:memory z=memory entry). }
exists protected;split;[intros b len I;left;exact I|].
split;[exact(reserved_tables_across_older_frame call after bs tx msg fence first hp hp protected (proj1 Rc) H T A Span BG TG Domain Byte0 Older)|].
pose proof(proj1 Env)as(_ & _ & E8 & E152).
assert(WordAt:forall i,i+8<=176 ->gas_cell after msg i=gas_cell entry msg i).
{ intros i Fit;unfold gas_cell;apply Carry;left;right;unfold contained_word.
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(Addr:gas_cell after msg 32=Word target)by(rewrite WordAt by lia;exact TargetCell).
split;[unfold gas_cell;rewrite(Carry (msg+n2w 8)%w ltac:(unfold seen,fields,environment_word;tauto));exact E8|].
split;[unfold gas_cell;rewrite(Carry (fence+n2w 152)%w ltac:(unfold seen,fields,environment_word;tauto));exact E152|].
split;[rewrite WordAt by lia;exact Zero|].
split;[exact(creation_placement_keep entry after msg (WordAt 32 ltac:(lia)) Loc)|].
split;[|split].
2: { intros a W;apply Carry;left;right;exact W. }
2: { intros b len a R C Lo Hi;apply Carry;right;split;[exact Lo|split;[exact Hi|now exists b,len]]. }
refine(conj RowsA(conj Link(conj _ (ex_intro _ target(conj Addr TargetQuery))))).
exists sender;split;[rewrite WordAt by lia;exact SenderCell|exact SenderQuery].
Qed.
End QbDW.

Module QaRf.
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
Import Qcw Qby QtW QhU Qdu QjX Qdf Qio QgX QQ Qam Qar Qad QaX.
Open Scope N_scope.


Import Qis Qpw Qbk.


Import QaE.
Definition creation_band (tx log:word 64)(owns:word 64->N->Prop)(a:word 64):=
w2n log+journal_bytes<=w2n a /\w2n a+8<=w2n tx /\
exists b len,owns b len /\contained_word b len a.
End QaRf.

Module QdyY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qaq QZ QY QhE Qc7 QaK Qavy Qao Qaj QaI QaC QaG QaA Qau QoP QJ Qaf QeT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qazh QaB9 Qazg Qavy Qad6 QuV Qd3 QaK Qai Qaq QaW ProtectedGlobal Qah QeT QU QaA QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Import QaFC QFW.
Lemma cleanup_saved_bank {F}(s t:state 64 F)child msg bank err rv:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
w2n(msg+n2w 48)%w<scratchStart ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->gas_cell t msg 48=Word bank.
Proof.
intros M Fr Ev Msg Bank Err Low Run.
set(a:=(msg+n2w 48)%w)in *;change(memory t a=Word bank).
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(gas_addr(strlit "ev")200)(Const(n2w 0)))(Seq refill_call(Seq halt_call restore_parent))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Run)as(u & First & Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Next)as(y & Second & Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Rest)as(z & Refill & End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl End)as(last & Halt & Restore)end.
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & Gu),(store_keeps_bindings _ _ _ _ Second)as(Ly & Gy).
assert(Eu:active_child u child)by(unfold active_child;rewrite Gu;exact Ev).
assert(Ey:active_child y child)by(unfold active_child;rewrite Gy;exact Eu).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ msg (n2w 48) Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank)) First)as(_ & Wu & _).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0))) Second)as(_ & _ & Wy).
pose proof(mapped_preserved _ _ _ _ First M)as Mu;pose proof(mapped_preserved _ _ _ _ Second Mu)as My.
destruct(refill_call_heap_word y z child a My Fr Ey Low Refill)as(Lz & Ez & Wz).
assert(Er:has_word z(strlit "perr")err)by(unfold has_word;rewrite Lz,Ly,Lu;exact Err).
pose proof(halt_call_heap_word z last child err a (mapped_preserved _ _ _ _ Refill My) Fr Ez Er Low Halt)as H.
rewrite(checked_normal_effect_body restore_parent last a (proj1(mapped_preserved _ _ _ _ Halt(mapped_preserved _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false) ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad) ltac:(intros x e Bad;discriminate Bad) restore_parent eq_refl _ _ _ (reached_root _ _) Restore Logic.I).
rewrite H,Wz,Wy;[exact Wu|apply(heap_away_child child a Fr Low);lia].
Qed.

 
Theorem matched_reservoir_words {F}(start h t:state 64 F) lower child msg rv keys:
forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)keys=true ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
saved_reservoir h h msg ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\
(forall a,w2n a<scratchStart ->memory t a=memory h a).
Proof.
intros Check M B U P At Time Fr Ev Msg Snap Run (bank & Bank & Cell).
destruct(matched_handler_footprint start h t lower child msg rv keys Check M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
split;[exact Keys|].
intros a Low;destruct(classic(a=(msg+n2w 48)%w))as[->|Away];[|exact(Words a Low Away)].
change(gas_cell t msg 48=gas_cell h msg 48);rewrite Cell.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u (proj1 Mh) Snap Call)as(Frame & Names).
refine(cleanup_saved_bank u t child msg bank err rv (mapped_preserved _ _ _ _ Call Mh) Fr _ _ _ _ Low Rest).
- change(active_child(state_frame u)child);now rewrite Frame.
- unfold has_word;now rewrite Names.
- unfold has_word;now rewrite Names.
- unfold has_word;now rewrite Names.
Qed.
End QdyY.

Module Qco0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qaq QZ QY QhE Qc7 QaK Qavy Qao Qaj QaI QaC QaG QaA Qau QoP QJ Qaf QeT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qazh QaB9 Qazg Qavy Qad6 QuV Qd3 QaK Qai Qaq QaW ProtectedGlobal Qah QeT QU QaA QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Import QaFC QFW.
Import QdyY Qbk Qae Qad Qby QiL.
Import alignment.
Import ListNotations.

Definition reservoir_keys:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;
journal_key;strlit "journal";strlit "journal_cap";strlit "ws"].
Lemma reservoir_keys_checked:
forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)reservoir_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem matched_reservoir_heap {F}(start h t:state 64 F) lower child msg rv hp:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
saved_reservoir h h msg ->heap_ptr_at h hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_heap_frame h t hp hp /\
(forall k,List.In k reservoir_keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k).
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Saved Ptr Al Max.
destruct(matched_reservoir_words start h t lower child msg rv reservoir_keys reservoir_keys_checked
M B U P At Time Fr Ev Msg Snap Run Saved)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|exact Keys].
constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;right;left;reflexivity|apply Keys;right;right;left;reflexivity|exact Dom|exact Byte|].
intros a Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia.
Qed.
End Qco0.

Module QbDX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiF QY QiI QU QdO Qak QaL QQ Qcv QaS QcU Qeq Qab Qai QawK QJ QwX QdB Qhi Q8E QgL QdE QeC Qaa QG Qc7 Qbk Qdq.
Import Qbp1.
Import QaVF Qarc Qiq Qah Qbh QIX QiL Qaf.
Open Scope N_scope.

Section Creation.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
Local Abbreviation linked s:=(reg s /\caller_table_links s).
Definition payment_creation_opened (start:state 64 F):=forall s ls rt child z,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
linked call ->
forall after last hp, table_heap_frame call after hp hp ->
(forall key,List.In key storage_globals ->FLOOKUP(globals after)key=FLOOKUP(globals call)key) ->reached creation_body entry process_child_tail after ->
wrapper_packet_origin start lower process_child_tail after msg packet ->reached QG.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")child ->has_word after(strlit "msg")msg ->
opened_child_layout after child ->captured_frame_packet after child ->gas_cell after child 112=panSem.Word msg ->
message_warm_handle after child msg ->linked after ->reg last ->creation_payment_fields after msg fence owns ->linked last.
Definition payment_creation_process :=
(forall s ls rt child z,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
linked call ->reg z ->creation_payment_fields call msg fence owns ->linked z).
End Creation.

Theorem payment_creation_open input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->
owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
payment_creation_opened entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ->
payment_creation_process entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns.
Proof.
intros D start U P Origin0 Root0 PacketOwned MsgEnd Tail s ls rt frame mid Path At Enter en Name Run Cut ((Group & Catalog) & Links) FinalMid Fields.
pose proof(entry_reached creation_body entry create_route s (strlit "process_message") [Var Local(strlit "msg")] process_body ls rt At
ltac:(split;reflexivity) Enter)as VisitCall.
pose proof(reached_trans _ _ _ _ _ _ Root0 VisitCall)as Root.
assert(Origin:wrapper_packet_origin start lower process_body en msg packet).
{ destruct Origin0 as(o & l & r & A & B & C & T & L & H & V).
exists o,l,r;exact(conj A(conj B(conj C(conj T(conj L(conj H(reached_trans _ _ _ _ _ _ V VisitCall))))))). }
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _ & _ & _ & Room & First &
_ & _ & _ & _ & _ & _ & _ & Fits).
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(process_heap_after_open_jstor input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia) Ptr Align High Run Cut)
as(after & last & Visit & Exec & Time & Exit & Cur & (Child & Named) & Layout & Saved & Link & Low & Frame & Keys & Handles).
assert(OriginAfter:wrapper_packet_origin start lower process_child_tail after msg packet).
{ destruct Origin as(originSite & originLs & ret & R & E & V & T & Local & Heap & To).
exists originSite,originLs,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(After:registered_heap after bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(registered_table_heap_frame en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp
(path_mapped _ _ _ _ M Root) (conj Group Catalog) PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
assert(Storage:forall key,List.In key storage_globals ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try (apply Keys;cbn;tauto).
destruct Origin as(o & l & v & Seen & Bound & _ & _ & _ & _ & Next).
assert(Wrapper:reached QG.entry_call start message_wrapper(set_locals l(dec_clock o))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(wrapper_after_attempt_init start _ (proj1 M) Wrapper)as(st & Init & From).
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(reached_trans _ _ _ _ _ _ From Next)as Here.
exact(eq_trans(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ after C (proj2 ws_pointer_after_init)
(reached_trans _ _ _ _ _ _ Here Visit)))
(eq_sym(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ en C (proj2 ws_pointer_after_init) Here)))). }
destruct(Tail s ls rt frame mid Path At Enter Name Run Cut (conj(conj Group Catalog)Links) after last hp Frame Storage (reached_trans _ _ _ _ _ _ VisitCall Visit) OriginAfter
(reached_trans _ _ _ _ _ _ Root Visit) Exec Time Cur Child Named Layout Saved Link
(Handles(runtime_access_handles en bs tx msg fence first owns Group))
(conj After(payment_runtime_frame en after bs tx msg fence first owns hp hp Group Frame Links))
(registered_message_frame mid last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Exit) FinalMid)
(creation_payment_open_frame en after msg fence owns hp Fields ltac:(lia) Frame))as(Final & L).
exact(conj(registered_message_frame last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Final)(caller_table_links_frame last mid Exit L)).
Qed.
End QbDX.

Module QcZB.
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
Import Qaw QiF Qas QY QT Qd6 Qd8 QbGK QaWD Qbku QdO Qbl Qo9 Qap QZ Qaq QbpM QbDh QpK Qaj Qbg QaK Qak QaE QbS Qa4 QQ QeK Qj8 Qab Qai QbA QcQ Qbd QeM Qev QWb Qaf Qan QJ QbHZ Qac QwX QbXY QbIu QO4 QdB Qhi Qaj2 QgL QZM QbRA QSB Qaa QN Qam QG Qad Qbk QoS Qao Qam7 QdJ Qdq.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Local Abbreviation startup:=(function_body guestFn_frame_start).
Local Opaque guest_table evaluate guestAst.
Local Example emitter_decl: FLOOKUP guest_table(strlit "emit_transfer_log")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:evm_quiet_fn(strlit "move_ether")=true /\evm_quiet_fn(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.

Import HostMemory.
Import QaQ.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition startup_effects (Inv:T->Prop) (s:T) lower bs tx msg fence first owns:=
(forall p,reached startup s prologue p ->state_frame p=state_frame s ->
lower<=clock(snd(evaluate(prologue,p))) ->
forall site args x body ls rt r z,calls_here site(strlit "move_ether")args ->
reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
runtime_tables_owning z bs tx msg fence first owns ->Inv z) /\
(forall x ls z h top value,let en:=set_locals ls(dec_clock x)in
mapped en ->evaluate(emitter,en)=(Some(panSem.Return value),z) ->
table_heap_frame en z h top ->Inv x ->Inv z).

Theorem payment_transfers_closed input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(exists dst,gas_cell s msg 32=Word dst /\owned_query 20 owns dst) ->
active_child s child ->frame_record child ->gas_cell s child 112=Word msg ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached startup s move en ->creation_journal_names en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w /\w2n rec+104<=w2n child /\fresh_logs_above s child(rec+n2w 103)%w) ->
commit_rows s tx fence ->
(exists from,gas_cell s msg 16=Word from /\owned_query 20 owns from) ->
forall Inv,startup_effects Inv s lower bs tx msg fence first owns ->
payment_transfer_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns Inv s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered (dst & Target & QD) Active Fr Link Away Geo Journal (rec & Cur & Low & Gap & FreshS) RowsStart (from & FromS & QF)
Inv (MoveInv & EmitInv) p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg Links Final IXold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:active_child p child)by(change(active_child(state_frame p)child);now rewrite Frame).
assert(LinkP:gas_cell p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>gas_cell z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(scalar_frame_access p child 112 Mp Fr ltac:(lia) eq_refl)).
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p (Seq prologue_prefix prologue_dispatch)(prologue_entry p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(prologue_loads_message p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p prologue_prefix(prologue_entry p msg))by(eapply reached_child;[exact Both|constructor]).
assert(From:gas_cell p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>gas_cell z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->scratch_order(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal (@globals _ _) Frame:globals p=globals s).
destruct(frame_start_caller_tail start s(proj1 M)Root)as(caller & Same & Path).
assert(Ordered:ordered_record_globals(globals s)).
{ change(ordered_record_globals(globals(state_frame s)));rewrite Same;destruct Path as[R|Ch].
- exact(timed_prepared_scratch_cap start caller(proj1 M)R).
- exact(ProofBatch0118.QbDh.reached_child_start_record_order start caller(proj1 M)Ch). }
destruct Ordered as(ptr & Name & fp & sp & Fp & Sp & RangeO);rewrite Cur in Name;injection Name as <-.
rewrite frame_slot_offset in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,calls_here site(strlit "move_ether")args ->
reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->lower<=clock z ->
registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
(forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\(caller_table_links x ->caller_table_links z)).
{ clear IXold Final Links;clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(path_code _ _ (proj1 Mp) _ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(state_frame p)tx fence);now rewrite Frame).
assert(Dst:gas_cell p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>gas_cell z msg 32)Frame)Target)).
destruct(returning_transfer_fields p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> & Sender & Recipient).
destruct(quiet_call_finishes_as_return x z _ _ _ _ _ r Cx (proj1 transfer_quiet) Enter Run Flow)as(value & ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o & ls0 & rt0 & V & E & Ex & Cl & N & Hp & Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof(proj1 RegP)as(h & old & fresh & warm & Ptr & Al & Max & _).
pose proof(prologue_move_memory p x site args (proj1 Mp) Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|
exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(registered_table_heap_frame p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp RegP
(Sub _ _ (or_intror(conj eq_refl eq_refl))) Room F _ _);now rewrite G. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
pose proof(commit_rows_heap_frame p en bs tx msg fence first owns h h (proj1 RegP) Protect F Rows)as RowsEn.
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
destruct(initialized_regular_transfer_cells input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch high en z value from dst D U P Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root Nested) Room Range
Sub Covered Sender Recipient QF QD Away J Geo ltac:(unfold high;intros;lia)
(fun u v val key Read Ou Addr Operand Ru Body Time a Later=>
creation_transfer_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp
(reached_trans _ _ _ _ _ _ At Read)(Order a Later) ltac:(unfold high in Later;lia) Body Time Room Sub Addr Operand Ru)
RowsEn Full Run Cut)as(Rz & (_ & Hi) & Wa).
split;[exact Rz|split;[exact Hi|]].
intro Prev;exact(payment_move_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z value from dst D U P Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root Nested) Room Sub Sender Recipient QF QD J Geo RowsEn Full Run Cut (caller_table_links_frame x en eq_refl Prev)). }
pose proof(reached_trans _ _ _ _ _ _ Pre Visit)as Caller;pose proof(entry_reached _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(path_code _ _ (proj1 Mp) _ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(registered_message_frame x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold creation_transfer_call in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;split.
+ exact(proj2(proj2(Move site args x body ls rt r z Here Caller Enter Run Flow Cut)) Links).
+ exact(MoveInv p To Frame CutP site args x body ls rt r z Here Caller Enter Run Flow (proj1 Final)).
- apply bool_decide_spec in Emit;subst f.
destruct(quiet_call_finishes_as_return x z _ _ _ _ _ r Cx (proj2 transfer_quiet) Enter Run Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:fresh_logs_above p child floorA)by(change(fresh_logs_above(state_frame p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->calls_here q(strlit "emit_transfer_log")actual ->
fresh_logs_above u child floorA).
{ intros q u actual Path H;apply(fresh_log_fields_memory_frame p u child floorA Fr Fresh);intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(reached_trans _ _ _ _ _ _ Rp At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
assert(Sys:global_word en(strlit "vm_system_address")).
{ apply(reached_global_word _ _ _ _ _ Hit);change(global_word s0(strlit "vm_system_address")).
exact(install_word _ guestAst _ s0 false ltac:(discriminate) D ProofBatch0082.QaWD.system_word). }
pose proof(emitter_first_append_layout input ctxt s0 k p en child floorA D (proj1 M) Rp At Ap Fr (AtEmitter site x args Caller Here) Low)as Layout.
pose proof(proj1 Re)as(h & os & fs & warm & Ptr & Al & Max & _).
pose proof(transfer_log_older_words en z h value Me Sys Ptr Max Layout Run)as Words.
destruct(transfer_log_heap_frame en z emitter h value (or_introl eq_refl) Me Ptr Al Max Run Words)as(top & HF & Names & Ix).
split;[|exact(EmitInv x ls z h top value Me Run HF IXold)].
exact(payment_runtime_frame en z bs tx msg fence first owns h top (proj1 Re) HF (caller_table_links_frame x en eq_refl Links)).
Qed.
End QcZB.

Module QbAe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qas QY QT Qd8 QcCn Qbl Qo9 Qap QZ Qak QaE QQ Qab Qai QJ Qbp1 QO4 QbhF QdB QBp QgL QN Qam QG QdJ.
Import QcZB QbIu Qdq.
Import QqV.
Import QfH Qaq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition receipt_low (msg te a:word 64):=
creation_payment_field msg te a \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
Definition receipt_high (child a:word 64):=
startup_observed_field child a \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w.

Lemma receipt_low_bound {F}(s:state 64 F)msg te owns a:
creation_payment_fields s msg te owns ->receipt_low msg te a ->
w2n te<=w2n a /\w2n a+8<=w2n msg+176.
Proof.
intros Seed [W|R];[exact(creation_payment_bounds s msg te owns a Seed W)|].
destruct(proj1(proj1 Seed))as(Cap & Gap & _).
change(w2n msg+176<=2952790016)in Cap.
destruct R as[->| ->];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma receipt_high_bound child rec a:frame_record child ->w2n rec+104<=w2n child ->
receipt_high child a ->handler_outside child rec a /\w2n child<=w2n a.
Proof.
intros Fr Gap [W|R];[exact(startup_field_offset child rec a Fr Gap W)|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
assert(O:forall j,j=168 \/j=176 ->handler_outside child rec (child+n2w j)%w /\w2n child<=w2n(child+n2w j)%w).
{ intros j J;split;[split|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i In Eq;apply(f_equal w2n)in Eq;cbn[List.In]in In;
repeat destruct In as[<-|In];try contradiction;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct R as[->| ->];apply O;auto.
Qed.

Theorem payment_creation_start_with input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let startup:=function_body guestFn_frame_start in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
creation_payment_fields s msg fence owns ->startup_geometry s child ->gas_cell s child 112=Word msg ->
creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached startup s (function_body guestFn_move_ether) en ->creation_journal_names en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w /\w2n rec+104<=w2n child /\fresh_logs_above s child(rec+n2w 103)%w) ->
commit_rows s tx fence ->evaluate(startup,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->caller_table_links s ->
forall Inv,startup_frames Inv ->Inv s ->startup_effects Inv s lower bs tx msg fence first owns ->
reg t /\caller_table_links t /\Inv t /\
(forall a,receipt_low msg fence a \/receipt_high child a ->memory t a=memory s a).
Proof.
intros D start startup reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields
(Active & Fr & Empty & rec & Cur & Low & Gap) Link Geo Journal Logs Ready Run Cut R Links Inv Frames Initial Effects.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & Bt & Tf & Fm & Mf & _).
set(watch:=receipt_low msg fence).
assert(Watch104:watch(msg+n2w 104)%w)by(left;left;right;right;reflexivity).
assert(Range:forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet)by(intros a A0;pose proof(receipt_low_bound s msg fence owns a Fields A0);lia).
assert(Cover:forall a,watch a ->exists b len,owns b len /\contained_word b len a).
{ intros a A0;pose proof(receipt_low_bound s msg fence owns a Fields A0);exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|unfold contained_word;lia]. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a A0;pose proof(receipt_low_bound s msg fence owns a Fields A0);destruct Geo as(_ & Hgeo & B & A & _);lia. }
destruct Fields as((_ & Code) & _ & Target & _ & sender & Sender & Query & _).
pose proof(creation_start_from_transfer_inputs input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch s child
D U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Cover Target Active Fr Link Away Geo Journal Logs Ready
(ex_intro _ sender(ex_intro _ owns(conj Sender(conj Query(proj1 R))))))as Actions.
pose proof(payment_transfers_closed input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch s child
D U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Cover Target Active Fr Link Away Geo Journal Logs Ready
(ex_intro _ sender(conj Sender Query)))as Transfers.
set(both:=fun a=>watch a \/receipt_high child a).
assert(WithStack:creation_start_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns both s lower).
{ intros en V Same T0 R0 q f args x b ls sh o z Pick H Hq E Run0 Flow Time0 Rx.
destruct(Actions en V Same T0 R0 q f args x b ls sh o z Pick H Hq E Run0 Flow Time0 Rx)as((Rt & Keep) & Live).
split;[|exact Live];split;[exact Rt|].
intros a [W|Field];apply Keep;[left;exact W|right;exact(proj2(receipt_high_bound child rec a Fr Gap Field))]. }
refine(payment_start_observed bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns Inv s t child rec ret lower both
(or_introl Watch104) _ (path_mapped _ _ _ _ M Root) (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room
Active Fr Empty Cur Low Gap Code Link WithStack Frames Initial (Transfers Inv Effects) Run Cut R Links).
intros a [W|H];[left;exact(proj2(Range a W))|right;exact(proj1(receipt_high_bound child rec a Fr Gap H))].
Qed.

Theorem payment_creation_start input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let startup:=function_body guestFn_frame_start in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
creation_payment_fields s msg fence owns ->startup_geometry s child ->gas_cell s child 112=Word msg ->
creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached startup s (function_body guestFn_move_ether) en ->creation_journal_names en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w /\w2n rec+104<=w2n child /\fresh_logs_above s child(rec+n2w 103)%w) ->
commit_rows s tx fence ->evaluate(startup,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->caller_table_links s ->
reg t /\caller_table_links t /\
(forall a,receipt_low msg fence a \/receipt_high child a ->memory t a=memory s a).
Proof.
intros D start startup reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields
Geometry Link Geo Journal Logs Ready Run Cut R Links.
destruct(payment_creation_start_with input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields Geometry Link Geo Journal Logs Ready Run Cut R Links
(fun _=>True) ltac:(split;intros;exact Logic.I) Logic.I ltac:(split;intros;exact Logic.I))as(Post & End & _ & Keep).
exact(conj Post(conj End Keep)).
Qed.
End QbAe.

Module QbDY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qo9 QLO QgN Qco Qaq Qfg QY Qat QN QT.

Import QZ QpK Qaic QBp.
Open Scope N_scope.

Definition creation_start_cells (fr rec a:word 64):=
w2n rec+104<=w2n a /\outside_fee_words fr a.

Lemma creation_start_packet {F}(s t:state 64 F)fr rec msg:
frame_record fr ->w2n rec+104<=w2n fr ->
fresh_logs_above s fr(rec+n2w 103)%w ->gas_cell s fr 112=Word msg ->
(forall a,creation_start_cells fr rec a ->memory t a=memory s a) ->
fresh_logs_above t fr(rec+n2w 103)%w /\gas_cell t fr 112=Word msg.
Proof.
intros Record Gap Logs Link Keep.
assert(Fit:w2n fr+280<=dimword 64).
{ destruct Record as(_ & Top & _);change(w2n fr+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia. }
split.
- apply(fresh_log_fields_memory_frame_bounded s t fr _ Record Logs).
intros a A Loc;apply Keep;split.
+ rewrite frame_slot_offset in A by lia;lia.
+ intros i I E;subst a;destruct Loc as[L|E].
* destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in L by lia;lia.
* apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia.
- unfold gas_cell;rewrite Keep;[exact Link|].
split;[rewrite frame_slot_offset by lia;lia|exact(message_outside_fee_words fr Record)].
Qed.

Lemma creation_snapshot_packet {F}(s t:state 64 F)fr rec:
frame_record fr ->w2n rec+104<=w2n fr ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
snapshot_cells s t ->forall a,creation_start_cells fr rec a ->memory t a=memory s a.
Proof.
intros Record Gap Cur (_ & Keep) a (High & _).
apply(Keep rec Cur);intro E;subst a;rewrite frame_slot_offset in High by(pose proof(w2n_lt fr);lia);lia.
Qed.
End QbDY.

Module QbIz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc6 Qaq QbAe QbDY QbE QN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma receipt_links_at_head {F}(after head:state 64 F) child rec msg te:
frame_record child ->w2n rec+104<=w2n child ->
child_message_links after child msg ->
(forall a,receipt_low msg te a ->memory head a=memory after a) ->
(forall a,receipt_high child a ->creation_start_cells child rec a ->memory head a=memory after a) ->
child_message_links head child msg.
Proof.
intros Fr Gap (A & B) Low High.
assert(Field:forall i,i=168 \/i=176 ->memory head (child+n2w i)%w=memory after (child+n2w i)%w).
{ intros i I.
assert(Slot:receipt_high child (child+n2w i)%w)by(right;destruct I as[->| ->];auto).
apply High;[exact Slot|].
destruct(receipt_high_bound child rec _ Fr Gap Slot)as((Outside & _) & Bound).
split;[lia|intros j J;apply Outside;cbn[List.In]in J|-*;tauto]. }
unfold child_message_links,load_table in *.
rewrite(Field 168(or_introl eq_refl)),(Field 176(or_intror eq_refl)),
(Low _ (or_intror(or_introl eq_refl))),(Low _ (or_intror(or_intror eq_refl)));auto.
Qed.
End QbIz.

Module Qa9k.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc6 QY QU QdT QZ Qak QQ Q1o Qk3 Qai Qaf QJ QbE Qyr Qbm QeQ QeC QN QG Qao.
Open Scope N_scope.
Import asm.
Import panLang.
Import SourceSemantics Parameters.
Import extra.

Local Opaque guestAst guest_table evaluate.
Theorem receipt_open_links input ctxt s0 k lower after child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start process_child_tail after ->lower<=clock after ->
has_word after(strlit "child")child ->has_word after(strlit "msg")msg ->
w2n msg+176<=scratchStart ->
(forall i,i=152 \/i=160 ->exists tab,gas_cell after msg i=panSem.Word tab /\w2n tab+88<=scratchStart) ->
child_message_links after child msg.
Proof.
intros D start U P At Time Child Msg Sized Tabs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_sole_parent _ _ _ _ _ (proj2(proj2 preparation_origins)) (proj1 M) At eq_refl)as(x & Open & Call).
pose proof(path_code _ _ (proj1 M) _ _ Open)as Cx.
change(child_run root_open x root_open_cont after)in Call.
unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx open_decl L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>
set(entry:=en)in *;rename E into Enter;rename Run into Body end.
pose proof Enter as(vs & Args & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx open_decl Lookup)as ->.

unfold has_word in Child,Msg;cbn[set_var set_locals locals]in Child,Msg.
rewrite FLOOKUP_UPDATE in Child,Msg;injection Child as ->.
change(has_word x(strlit "msg")msg)in Msg.
lazymatch type of Body with evaluate(_,_)=(Some(panSem.Return _),?z)=>rename z into mid end.
change(lower<=clock mid)in Time.
change(child_message_links mid child msg).
destruct(opened_root_heap_words input ctxt s0 k x _ _ mid child lower D U P Open Enter Body Time msg Msg Sized)as(_ & Heap).
assert(Bound:forall i,i=152 \/i=160 ->w2n(load_table(memory x)msg i)+32<=scratchStart).
{ clear -Sized Tabs Heap;intros i I;destruct(Tabs i I)as(q & Slot & Fit).
change(gas_cell mid msg i=panSem.Word q)in Slot.
unfold gas_cell in Slot;rewrite Heap in Slot.
- unfold load_table;rewrite Slot;change(w2n q+32<=scratchStart);lia.
- rewrite frame_slot_offset by(assert(scratchStart<dimword 64)by reflexivity;lia);lia. }
destruct(opened_message_access_handles input ctxt s0 k x _ _ mid child lower D U P Open Enter Body Time msg _
Sized Msg (load_cell_word x msg 152) Bound)as((tab & _ & A & B) & K & _).
rewrite !load_cell_word in A,B;split;[injection A as A;injection B as B;exact(eq_trans A(eq_sym B))|exact K].
Qed.
End Qa9k.

Module QcZC.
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
Import Qdp Qaw QaA QbhD Qbr4 QaHp Qclw Qb6 Qas QY QT QU QjZ Qap Qak QGw QQ QcZ Qtp Qp6 Qab Qai QJ Qac Qpr Qaa QaH QaQ QFu QN Qam Qar QG QE2 QaJ QsX.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation S:=(state 64 F).
Local Abbreviation TK:=(fun x:S=>table_resident_key_at x tx 8 20).
Local Abbreviation BK:=(fun x:S=>table_resident_key_at x bs 72 20).
Variables (root:prog 64)(start:S).
Hypothesis Map:mapped start.
Variable P:S->Prop.
Hypothesis Frame:forall x y, RM x ->state_frame y=state_frame x ->P x ->P y.
Hypothesis Tx:forall x y key, RM x ->RM y ->mapped x ->TK x key ->has_word x(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",x)=(None,y) ->P x ->P y.
Hypothesis Block:forall x y key v, RM x ->RM y ->mapped x ->BK x key ->has_word x(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,x)=(Some(panSem.Return v),y) ->P x ->P y.
Hypothesis Witness:forall x y v,reached root start after_block_read x ->RM x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->P x ->RM y /\P y.

Theorem pre_resident_optional (s t:S)key ret:
reached root start(function_body guestFn_get_pre_state_account_optional)s ->RM s ->
TK s key ->BK s key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->P s ->RM t /\P t.
Proof.
intros Visit Tables Phase B Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj2 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_pre_state_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(resident_mark bs pl rows n bo arr tx log builder msg fence first P Tx s u key Tables Ms Phase B Addr Mark I)as(Ru & Ku & Bu & Iu).
assert(AtTail:reached root start tail u).
{ rewrite(proj2 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }

exact(resident_block bs pl rows n bo arr tx log builder msg fence first root start Map P Frame Block Witness u t key ret AtTail Ru Bu
(account_mark_keeps_bindings s u key Addr Mark) Tail Iu).
Qed.
End Account.

Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>runtime_tables_owning x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Variable P:S->Prop.
Hypothesis Carry:forall (x y:S), (forall b len a,O b len ->contained_word b len a ->memory y a=memory x a) ->P x ->P y.

Theorem pre_resident_owner root (start s t:S)key ret:
mapped start ->reached root start(function_body guestFn_get_pre_state_account_optional)s ->RM s ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached root start after_block_read x ->RM x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x /\P x ->RM y /\Own y /\P y) ->
Own s /\P s ->RM t /\Own t /\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(pre_resident_optional bs pl rows n bo arr tx log builder msg fence first root start Map
(fun x=>Own x /\P x) _ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E (O0 & I0);split;[exact(runtime_tables_frame x y bs tx msg fence first O E O0)|].
exact(Carry x y (fun b len a _ _=>f_equal(fun st:S=>memory st a)E)I0).
- intros x y addr (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _) _ M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(returning_mark_read x y 8 "addr" tx (table_address row)addr
(proj1 M)Ts Slot A Mark)as(en & fin & rv & T & Arg & V & Entry & Body & Exit).
refine(owner_set bs tx msg fence first O BsR TxR MsgR P Carry x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(gas_cell(state_frame en)tx 8=Word(table_address row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _) _ M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(returning_block_mark x y bs (table_address row) val (proj1 M) Bs Slot Mark)
as(en & fin & rv & arg & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in A,Input;rewrite A in Input;injection Input as <-.
refine(owner_set bs tx msg fence first O BsR TxR MsgR P Carry x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[left|exact T].
change(gas_cell(state_frame en)bs 72=Word(table_address row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.

Theorem pre_frozen {F} base root(start s t s0:state 64 F) key ret bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start(function_body guestFn_get_pre_state_account_optional)s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u /\frozen owns base s0 u) ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
refine(pre_resident_owner bs pl rows n bo arr tx log builder msg fence first owns BsR TxR MsgR
(frozen owns base s0) (frozen_owned owns base s0) root start s t key ret Map Visit Tables Phase Block Addr Run _ (conj TablesO Fz)).
intros x y v Hit Rx Read Own;exact(Witness x y v Hit (conj Rx Own) Read).
Qed.

Theorem pre_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
query_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=query_effect bs pl rows n bo arr tx log builder msg fence first).
pose proof(@query_trans HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(pre_resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_pre_state_account_optional) s Ms (Q s) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run (query_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(query_frame bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
refine(Join s x y I _).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Be & _).
refine(query_from_words bs pl rows n bo arr tx log builder msg fence first x y R T Dom Be _ _).
+ intro a;exact(owning_transaction_read_mark_owned x y bs tx msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first)(Build_record_table 8 20 24 32)"addr" addr R
(or_introl eq_refl)Mx A Mark tx 72 a (or_introl(or_intror(conj eq_refl eq_refl)))).
+ intros hp;exact(tx_mark_mutable x y bs tx msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) hp (Build_record_table 8 20 24 32)"addr" addr R
(or_introl eq_refl)Mx A Mark (or_introl eq_refl)).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(query_block_mark bs pl rows n bo arr tx log builder msg fence first x y v R T Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(query_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End QcZC.

Module QcZD.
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
Import Qaw Q2A Qiq Qkz QcA QkH QhR QaZh Qu2 QaOZ Qb6 QY QT Qah QaW QU QaHm QvM Qoa QnM Qap QpG Qak QaE QGw QcJ QiL QQ QcZ Qcb Qtp QNi Qab Qai QjV QgC Qaf QJ Qde QcZC QaN Qcg Qpr Qaa QFE QaH QaQ QFu QN Qam QG Qad QsX.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma pre_optional_growth {F}(s t:state 64 F) low ret:
code s=guest_table ->allocated_through low(globals s) ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->
allocated_through low(globals t).
Proof.
intros C Init Run;refine(returning_marked_heap_floor _ s t low ret C _ _ _ Init Run);vm_compute;reflexivity.
Qed.

Theorem pre_optional_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
inner_extended t bs pl rows n bo arr tx log builder msg fence first L /\
frozen (layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L) bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qak.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_pre_state_account_optional)s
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
destruct(pre_frozen bs (function_body guestFn_get_pre_state_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as(Post & Own & Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & _ & Lim & _).
destruct(pre_optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(stop & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.

Lemma pre_optional_journal_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(function_body guestFn_get_pre_state_account_optional,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (function_body guestFn_get_pre_state_account_optional)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.

Theorem pre_optional_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
heap_ptr_at s hp ->mutable_cells s t tx hp ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
destruct(pre_optional_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L
D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop & old' & fresh' & warm' & New) & Et & Keep).
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_ & _ & Lim & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof New as(Pt & _ & _ & _ & _ & _ & _ & _ & Bs' & Ts' & _).
destruct(pre_optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & Ptr & Grow & _).
pose proof(heap_fold t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(pre_optional_journal_globals s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists log,journal_bytes;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
Theorem pre_optional_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(pre_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_ & _ & _ & _ & Keep).
destruct RM as(hp & _ & _ & _ & H & _).
exact(pre_optional_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp
D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H (Keep hp H)).
Qed.

Theorem root_pre_optional_cache input ctxt initial k main sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached QG.entry_call start main sys ->
reached main sys(function_body guestFn_get_pre_state_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Origin Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys At)as Visit.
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
unfold QY.gas_cell in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qak.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_pre_state_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(Origin after_block_read en
(Qaa.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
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
{ exact(pre_frozen ws (function_body guestFn_get_pre_state_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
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
destruct(pre_optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_get_pre_state_account_optional,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
End QcZD.

Module Qco1.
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
Import QbP QaA QUK Qu2 QakR Qbzd QEV QT QU QaSZ Qav Qap QpG QaE QcJ QQ QcZ Qcb Qcy Qab Qai QbQ QJ Qde Qac QcZD Qeu Qfx Qpr Qaa QN Qmw QG.
Open Scope N_scope.
Import ListNotations.
Local Example pre_decl_k:FLOOKUP guest_table(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_pre_state_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma get_pre_state_account_shape:function_body guestFn_get_pre_state_account=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[loc "addr"]
(Seq(If empty_sender_test empty_sender_call panLang.Skip)(panLang.Return(loc "a"))).
Proof. reflexivity. Qed.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Theorem pre_getter_rows_placed input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first /\floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
mapped start ->reached QG.entry_call start main sys ->reached main sys(function_body guestFn_get_pre_state_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Origin Map Sys Path U P Tables B After Sponge Work Phase Block Addr Run Time.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E (Pl & Rows);exact(conj(placed_frame_eq a b ws item kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(rows_frame_step a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E Rows)). }
assert(Optional:forall en last v,reached(function_body guestFn_get_pre_state_account)s(function_body guestFn_get_pre_state_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_pre_state_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(table_resident_key_frame s en tx 8 20 key E Phase)as Tx.
pose proof(table_resident_key_frame s en bs 72 20 key E Block)as Bs.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct GE as((Place & Cache) & Rows).
split.
- exact(root_pre_optional_cache input ctxt s0 k main sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Origin Sys (Qaa.reached_trans _ _ _ _ _ _ Path At) U P Get ltac:(lia) Work Sponge key Tx Bs (Ad _ Addr) Cache Place).
- exact(pre_optional_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D (Qaa.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) Sponge B After key Tx Bs (Ad _ Addr) Rows). }
pose proof(reached_root (function_body guestFn_get_pre_state_account)s)as Visit.
rewrite get_pre_state_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ pre_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_pre_state_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as((Place & Cache) & Rows).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & warm & H & A & Hi & BT & TF & FM & MF & FH & _) & _) & _).
pose proof(Qaa.reached_trans _ _ _ _ _ _ Root At)as Site.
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
End Qco1.

Module QbSw.
Import Qiz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import HostMemory.
Import Qiq QjH Qas QT Qah QU Qap Qak Qbb QaE QjM QcJ QQ Qcb Qbh Qai Qaf QJ Qde QLc Qco1 Qarc Qsq QgL Qaa QhY QaQ QN QG Qaz Qdq Qhe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QVm Qlh QpE Q77 Qkz Qdd QaQ Qar Qam Qaz QaE Qhu.

Import Qbtj QzG QkH QakR Qaw QEF.

Import Qh6.
Import QcA.
Theorem creation_pre_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first key packet (stop:word 64) owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower (function_body guestFn_get_pre_state_account)s msg packet ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+59<=w2n tx ->caller_table_links s ->
created_key s bs tx msg fence first key ->has_word s(strlit "addr")key ->
runtime_tables_owning t bs tx msg fence first owns ->
owns packet (w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
payment_bag s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet /\
payment_bag t bs pl rows n bo arr tx log buf msg fence first /\
(forall w q,live_cache t w q ->live_cache s w q).
Proof.
intros D start (site & ls & ret0 & At & Enter & _ & _ & _ & _ & Later) U P Run Time Before After Sponge KeyGap Links Key Name Tables PacketOwned Span
(ws & kb & X & _ & item & address & L & Place & Loc & JGap' & Empty & Rows & Sep)
(world & old & kept & bytes & Guard & MsgGap & Owned & Size & OldWork & _ & Prior & Gap & Apart & _).
destruct(live_cache_unique s ws item world old (proj1(proj2 Place)) Prior)as(Ew & Ei).
subst world old.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached QG.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(wrapper_after_attempt_init start _ (proj1 M) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
assert(Origin:forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Init). }
pose proof Place as(_ & (hp & _ & _ & _ & _ & (Ws & _)) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ s C (proj2 ws_pointer_after_init) Path))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first RM Links KeyGap)as Ix.
destruct(created_key_reads s bs tx msg fence first key Key (proj2(proj2 Ix)))as(Tx & Bl).
destruct(pre_getter_rows_placed input ctxt s0 k lower initialized_attempt_tail st s t bs pl rows n bo arr tx first log
(n2w 0) address (BuilderKeyBuffer buf) msg fence first (w2n tx) L key ret ws item kb D Origin M Init Path U P
(conj Place Rows) Before After Sponge Work Tx Bl Name Run Time)as(PlaceT & RowsT).
assert(Bag:payment_bag t bs pl rows n bo arr tx log buf msg fence first).
{ exists ws,kb,(fun _ _=>False);split.
- exact(runtime_subset t bs tx msg fence first _ owns Tables (fun _ _ bad=>False_rect _ bad)).
- exists item,address,L;refine(conj PlaceT(conj Loc(conj JGap'(conj _ (conj RowsT _))))).
+ intros b len Bad;contradiction.
+ intros q I b len c width [Bad|Zone] Seg;[contradiction|exact(Sep q I b len c width (or_intror Zone) Seg)]. }
destruct PlaceT as(Placed & Prefix).
pose proof(cache_owns t ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix)as Current.
split.
- exists ws,item;exact(conj Loc(conj Placed(conj (proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ split;[exact Bag|];intros w q Q.
destruct(live_cache_unique t w q ws item Q (proj1 Prefix))as(-> & ->);exact Prior. }
exists ws,item,(fun b len=>owns b len \/cache_ownership ws item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len),(w2n stop-w2n packet).
refine(conj _ (conj MsgGap(conj (or_introl PacketOwned)(conj _ (conj OldWork(conj Placed
(conj (proj1 Prefix)(conj Gap(conj _ (join_reservations t bs tx msg fence first _ _ Tables Current)))))))))).
+ right;left;right;auto.
+ lia.
+ intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End QbSw.

Module QbDZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QIX QY QT QaW QU Qbkv Qbgb Qaq QaK QaE QaD QQ Qab Qh0 Qe2 QgC QJ Qac Qsq QGz QN Qad.
Import QNl.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import extra.
Local Opaque evaluate guest_table.
Import HostMemory.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Local Example after_read_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)after_creation_read)storage_globals=true.
Proof. vm_compute;reflexivity. Qed.

Lemma after_read_storage raised(s t:T)child ret bs pl rows n bo arr tx log buf msg fence first ws kb X:
frame_record child ->mapped s ->active_child s child ->
evaluate(after_creation_read,s)=(preparation_outcome raised ret,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Fr M Ev Run Before After Old.
pose proof Old as((hp & os & fs & warm & H & A & Max & _) & _).
set(Q:=fun x:T=>heap_ptr_at x hp /\memaddrs x=memaddrs s /\be x=be s /\
forall a,w2n a+8<=w2n hp ->memory x a=memory s a).
assert(End:Q t).
{ refine(creation_after_read Q child Fr _ _ _ raised s t ret M (conj _ Ev) Run).
- intros x y _ E D B (P & Dom & Byte & K).
unfold Q,heap_ptr_at;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x),D,B.
exact(conj P(conj Dom(conj Byte K))).
- intros x (P & _);exists hp;auto.
- intros x y h _ [P S0 Al Span Bs Ts D B L] _ _ _ (P' & Dom & Byte & K).
unfold heap_ptr_at in P,P';rewrite P in P';injection P' as ->.
refine(conj S0(conj(eq_trans D Dom)(conj(eq_trans B Byte)_))).
intros a I;exact(eq_trans(L a I)(K a I)).
- exact(conj H(conj eq_refl(conj eq_refl(fun a _=>eq_refl)))). }
destruct End as(P & D & B & L).
refine(ordinary_world_bundle s t hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X
H P A (conj(N.le_refl _)Max) D B _ Before After (fun a _=>L a) Old).
intros k I;exact(full_globals_sound k _ (preserves_key_sound k 5) after_creation_read
(proj1(forallb_forall _ _)after_read_keys k I) s t _ (proj1 M) Run).
Qed.

Local Example pre_keeps_active:call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.

 
Section Split.
Variable P:T->Prop.
Variable child:word 64.
Hypothesis Frame:forall u v:T,mapped u ->state_frame v=state_frame u ->P u ->P v.
Hypothesis Suffix:forall raised u v rv,mapped u ->P u ->active_child u child ->
evaluate(after_creation_read,u)=(preparation_outcome raised rv,v) ->P v.

Theorem creation_dispatch_split raised(s t:T) msg key ret:
mapped s ->active_child s child ->leaf_table_slot s child 112 msg ->
gas_cell s msg 24=Word(n2w 0) ->gas_cell s msg 32=Word key ->
evaluate(dispatch_body,s)=(preparation_outcome raised ret,t) ->P s ->
(forall en fin v,reached dispatch_body s (function_body guestFn_get_pre_state_account) en ->
has_word en(strlit "addr")key ->evaluate(function_body guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
destruct(finished_creation_preparation raised _ _ s t child msg ret (reached_root _ _) Ev Link Zero Run)
as(arm & end1 & To & Name & Fa & Fend & Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:gas_cell arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>gas_cell x msg 32)Fa)Key)).
destruct(finished_creation_read raised _ _ arm end1 msg key ret To (proj1 Ma) Name Ka Body)
as(en & fin & v & post & last & At & Addr & EnFrame & Ex & Post & Pf & Tail & Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(mapped_preserved _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(mapped_preserved _ _ _ _ Tail Mp)as Ml.
assert(Active:active_child post child).
{ unfold active_child in *.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(full_globals_sound _ _ (@checked_keys_sound HostMemory.HostMemory _) _ pre_keeps_active en fin _ (proj1 Me) Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa)) Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf (Read en fin v At Addr Ex (Frame s en M (eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml (eq_trans Fend Last)(Suffix raised post last ret Mp Ppost Active Tail)).
Qed.
End Split.
End QbDZ.

Module QpY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyX QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qk9 Qcd Qbb Qbv Qf9 Qbr Qky QaV QbF Qan Qbh QfB QaS QeC QgL QdO QTc Q8U Qhu Qik Qa7 QcP Qao QeM QaQ QdI Qep Qaw Qam Qad Qfl Qbl Qas QZ QY Qab QbJ Qbd Qaz QfS QdB Qa4 Qae.
Import QaVw QabV Qb6 QnU Qai Qe3 Qff QGw Qcb Qap QcJ QKA Qpx QJa QdJ QaeX QeK Qm2 Qjw QuJ QbC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyX QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qk9 Qcd Qbb Qbv Qf9 Qbr Qky QaV QbF Qan Qbh QfB QaS QeC QgL QdO QTc Q8U Qhu Qik Qa7 QcP Qao QeM QaQ QdI Qep Qaw Qam Qad Qfl Qbl Qas QZ QY Qab QbJ Qbd Qaz QfS QdB Qa4 Qae.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QabV Qaw Qb6 Qf9 QbF Qas QT Qd6 QU Qbco Q0S Q7C Qbku Qay Qbl Qap Qaq QbRz QaV QaK Qak Qbr QQ Qcb QqV Qbh QKA Qpx Qab Qai QcQ QGm Qcu Qaf QJ QPl QQW QdB QgL Qaa QN QG Q5d QdJ Qae.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Parameters.

Import QgL QrR QG Qaf QJ QQ Qaa Qac QU Qbh Qez Qao Qab Qae Qak Qa5.
 
Definition wrapper_packet_origin {F}(start:state 64 F)(lower:N) p (en:state 64 F) msg packet:=
exists site ls (ret:state 64 F),let entry:=set_locals ls(dec_clock site)in
reached QG.entry_call start invoke_message site /\
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One /\
(ret=ret /\ lower<=clock site /\
has_word entry(strlit "msg")msg /\heap_ptr_at entry packet /\reached message_wrapper entry p en).

Lemma wrapper_path_nibble input ctxt s0 k lower root after msg packet p en pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->input_nibble_order start pl ->
exists nib,FLOOKUP(globals en)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start (site & ls & ret & At & Enter & Run & Time & Named & Heap & Path) To Bound.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
assert(Wrapper:reached QG.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(reached_selected _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))as Later.
destruct(output_nibble_order input ctxt s0 k out p en D R Later)as(bs & nib & B & N & Fit).
exists nib;split;[exact N|apply (Bound nib);rewrite (output_descendant_nibble_origin input ctxt s0 k out en p D R Later) in N;exact N].
Qed.

Lemma wrapper_path_key input ctxt s0 k lower root after msg packet p en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->installed_key_address en.
Proof.
intros D start (site & ls & ret & At & Enter & Run & Time & Named & Heap & Path) To.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
assert(Wrapper:reached QG.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(reached_selected _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exact(output_storage_key_binding input ctxt s0 k out p en D R
(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))).
Qed.

Lemma wrapper_under_output input ctxt s0 k lower root after msg packet:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->under_output start root after.
Proof.
intros D start (site & ls & ret & At & Enter & Run & Time & Named & Heap & Path).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
assert(Wrapper:reached QG.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(reached_selected _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R (reached_trans _ _ _ _ _ _ Sub Path)).
Qed.
End QpY.

Module QaVU.
 
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaAr QaY Qv5 QbS Qav Q7C QQW QNc QgL QdB QT QG QQ QJ Qaf Qab Qad QfS Qam Qas Qaw Qbl.
Import QpY.
Open Scope N_scope.

Import SourceSemantics.
Import Q1T QabV Qb6 Qai QdJ Qap QaQ Qfp Qcb Qe3 Qff Qaa Qan QbC QU Qae QbJ.
Import QpY.
Import panProps.

Import Qadd Qak Qhu.
Import finite_map.
Import string.
Import mlstring.
Import Qbd QxQ Q2k QcQ QoJ Qcv Qbk.
Import panLang.
Import Qjx QJN Q4d QG9 QeY Qbt.
Import Qafe QO4 QKN Qar QaX.
Local Opaque evaluate guest_table guestAst.

Import QZM Q0S QO4 Q1h Qao3.
Local Abbreviation getter:=(function_body guestFn_get_account).

Theorem transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en key world:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start world ->w2n sponge_frontier<=w2n world ->w2n world<=w2n bs ->
w2n world<=w2n arr+128 ->w2n world<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
(forall a,watch a ->w2n world<=w2n a) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch getter.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(creation_read_setters getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror(or_introl eq_refl)) Me Sub Covered (ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet sub x world D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P R Ev Cut).
- destruct(proj1 R)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;pose proof(Range a W);destruct(Covered a W)as(b & len & O & [_ BoundA]);pose proof(Fits b len O).
destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.

Theorem transfer_read_frame (body:prog 64) world input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
creation_read_root body ->invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start world ->w2n sponge_frontier<=w2n world ->w2n world<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch body ->
registered en ->commit_rows en tx fence ->
commit_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Empty:read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns (fun _=>False) body).
{ split.
- intros site f args x child ls rt r z Pick Visit Here Enter call Ev Flow Cut0 R.
exact(conj(proj1(proj1 Updates site f args x child ls rt r z Pick Visit Here Enter Ev Flow Cut0 R))(fun _ E=>False_rect _ E)).
- intros p x z v Kind To Ev End Reg.
exact(conj(proj1(proj2 Updates p x z v Kind To Ev End Reg))(fun _ E=>False_rect _ E)). }
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,watch a ->memory u a=memory en a).
refine((fun out=>conj(proj1(proj1 out))(conj(proj1(proj2 out))(proj2(proj1 out))))(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
body Checked (fun s=>commit_rows s tx fence /\W s) mid val _ _ _ Me Run Cut Empty Init (conj Storage(fun _ _=>eq_refl)))).
- intros s z h top Reg Frame (Q & Words).
split.
2:{ intros a Seen;rewrite <-(Words a Seen);apply(table_older_words _ _ _ _ Frame).
destruct (Before a Seen) as(b & len & O & [_ BoundA]).
destruct(proj1 Reg)as(h0 & os & fs & wm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as <-.
pose proof(Fit b len O);lia. }
exact(commit_rows_heap_frame s z bs tx msg fence first owns h top (proj1 Reg) Protect Frame Q).
- intros site f args x child ls rt r z -> Visit Here Enter call Ev Flow Cut0 R ((S & h & Ptr & A) & Words).
split.
2:{ intros a Seen;exact(eq_trans(proj2(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R) a Seen)(Words a Seen)). }
destruct(creation_read_setter_rows body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R (conj S A))as(Sz & Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top & _ & _ & _ & H & _).
split;[exact Sz|exists top;exact(conj H(account_row_at_heap z bs tx msg fence first owns h top (proj1 Rz) H Az))].
- intros child x z v Kind To Ev End Reg (Q & Words).
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz & Keep).
split;[|intros a Seen;exact(eq_trans(Keep a Seen)(Words a Seen))].
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & TxLo & _ & Fm & Ff & Fh & _ & Ts & _).
pose proof(proj1 Rz)as(h0 & os0 & fs0 & ws1 & Top & _ & _ & _ & _ & _ & _ & _ & _ & TsZ & _).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x world D Root To Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Code.
enough(Pair:storage_before z tx fence /\creation_account_row z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(account_row_at_heap z bs tx msg fence first owns h h0 (proj1 Rz) Top(proj2 Pair)))]. }
refine(regular_rows_older x z bs tx msg fence first owns h (proj1 Reg) Protect Ptr Q (proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts)) _).
intros a L H;destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v Code);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.
End QaVU.

Module QbIA.
 
Import Qan.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbJ Qas Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd2 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QEU QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import QgX Q1c QdB Q4Z.
Import QxQ QKN Qab Qac QOs Q2k QL6 Qhi Q4e QAf Qzt Qhq QoJ QcQ Qbl QZ Qae.
Import panLang.
Import QO4 Qbp QdK Qw8 QMR Qag Qbk QZ.

Import QEN Qhu Qdd QcA Qkz QmJ QhR Qiq QnP Qlh QpE Qh6 Qcg Qah Qd8 Q1h Qni Qdn.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import QaVU Q0S QgL QQW Qak Qde QdJ Qai QG.
Import QpY.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Theorem transfer_leaf_cache input ctxt s0 k lower p (s t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start p s ->lower<=clock t ->
((p=commit /\creation_journal_names s log) \/ (p=getter /\wrapper_packet_origin start lower getter s msg packet)) ->
mapped s ->has_word s(strlit "addr")key ->owned_query 20 owns key ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->
commit_rows s tx fence ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
Live s ->commit_rows t tx fence /\Live t.
Proof.
intros D Start U P Root Time Kind M Addr (KeyFit & Query) Owned Room (BL & LB & BA & AT & AF) Rows Run
((Tables & Catalog) & (w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
assert(Q:owned_query 20 R key).
{ split;[exact KeyFit|intros a A;destruct(Query a A)as(b & len & O & C);exists b,len;split;[now left|exact C]]. }
pose proof Live0 as(h & H & A & Max & Base & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Size & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a /\exists b len,R b len /\contained_word b len a /\
~(w2n log<=w2n a<w2n log+journal_bytes)).
assert(Sub:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->R b len).
{ intros b len [B|(-> & ->)];[right;left;now left|now left]. }
assert(Cover:forall a,watch a ->exists b len,R b len /\contained_word b len a).
{ intros a (_ & b & len & O & C & _);exists b,len;auto. }
assert(Post:commit_rows t tx fence /\
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first R packet(w2n stop-w2n packet) /\
forall a,watch a ->memory t a=memory s a).
{ destruct Kind as[(-> & J & Cap)|(-> & Origin)].
- exact(registered_regular_commit_cells s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch key ret
M Addr Q Sub Room (fun a Seen=>or_intror(Cover a Seen))
ltac:(intros a (_ & _ & _ & _ & _ & Outside);exact Outside) BL ltac:(lia) ltac:(lia) ltac:(lia) J Cap (conj Full Catalog) Rows Run).
- destruct Work as(Front & _ & _ & nib & Nib & Early).
assert(Order:input_nibble_order start w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact Early).
subst start.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s key w
D U P Order Front ltac:(lia) ltac:(lia) ltac:(lia) Origin Root (fun a Watch=>proj1 Watch) Sub Cover Addr Q)as Updates.
exact(transfer_read_frame getter w input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s t ret
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Order Front ltac:(lia) Origin Root Run Time Room Cover Sub
(ex_intro _ key(conj Addr Q)) Updates (conj Full Catalog) Rows). }
destruct Post as(Next & (New & Cat) & Keep).
split;[exact Next|].
pose proof New as(top & _ & _ & _ & After & Al & Limit & _).
destruct(returning_marked_heap_floor p s t (w2n h) ret (proj1 M) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity)
(ex_intro _ h(conj H(conj(N.le_refl _)Max))) Run)as(top' & Ptr & Grow & _).
unfold heap_ptr_at in After;rewrite After in Ptr;injection Ptr as <-.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists (n2w 88),(w2n bs+80-88).
split;[right;left;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cache:live_cache t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(cache_regions_frame s t h top w item Ready Grow
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (p,s) (proj1 M) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity) _ _ Run) Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low & _);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(instance_segment_after_header s h item (proj2(proj2(proj2(proj2 Ready)))) b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold contained_word in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split;[split;[exact(runtime_table_restriction t bs tx msg fence first R owns (fun _ _ O=>or_introl O) New)|exact Cat]|split].
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).
Qed.
End Transfer.
End QbIA.

Module QGW.
 
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbk QpZ QX9 QaQ QgX QrN Qby QQ QN QT Qjy Qyu QJq QfC Qaq QZ QbL Qam.
Open Scope N_scope.

Import QdB Qag.
Import QaVz Qac QaY Qbt Qan QdO QJ Qaf Qaa QeK QeM Qao Qab Qad Qae QU.
Import panProps.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Example get_returns:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\evm_quiet_fn(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.

Import QbAa QFx QnP QMF Qlh QpE Qdb Qev.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbIA QaGT QUI QZM Qd8 Q1h QgL Qai QcQ Qkz Qni Qas QG.
Import QpY.
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Strong s:=(commit_rows s tx fence /\Live s).
Definition move_seed (s:S):=
commit_rows s tx fence /\
exists sender recipient,has_word s(strlit "sender")sender /\has_word s(strlit "recipient")recipient /\
owned_query 20 owns sender /\owned_query 20 owns recipient.

Theorem transfer_seed_return input ctxt s0 k (en t:S) lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start move en ->wrapper_packet_origin start lower move en msg packet ->
(forall s,reached move en commit s ->creation_journal_names s log) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Live en ->move_seed en ->Live t.
Proof.
intros D Start U P Root Origin Journal Geo M Owned Room Run Cut Init (Rows & sender & recipient & Sender & Recipient & QS & QR).
set(R:=fun x:S=>exists y,mapped y /\Strong y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros x(y & My & (_ & (Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->Strong v).
{ intros u v h top Mu (Initial & Ru & Cold & Cache) Frame W Names Ix.
split.
{ destruct Cold as(world & item & _ & _ & _ & _ & Tables).
exact(commit_rows_heap_frame u v bs tx msg fence first _ h top Tables (or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _)) Frame Initial). }
split;[exact(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
exact(packet_cache_open start u v h top bs pl rows n bo arr tx log buf msg fence first packet Frame W Cold Cache). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y & My & Py & D0 & B & E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;pose proof(Extract u Ru)as State.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct Kind as[->| ->].
- destruct(transfer_getter_address en u sender recipient (proj1 M) At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
assert(Route:(b=commit /\creation_journal_names u log) \/ (b=getter /\wrapper_packet_origin start lower getter u msg packet)).
{ destruct Kind as[->| ->];[right|left;exact(conj eq_refl (Journal _ At))].
destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
split;[reflexivity|exists o,ls,ret0].
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower b u v key value D Start U P (reached_trans _ _ _ _ _ _ Root At) ltac:(lia)
Route (path_mapped _ _ _ _ M At) Addr Operand Owned Room Geo (proj1 State) Ex (proj2 State))as End.
apply(Intro v (mapped_preserved _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact End. }
apply(fun Rt=>proj2(Extract t Rt));refine(transfer_workspace en t R ret M (Intro en M (conj Rows Init)) Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame W A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y _ args body ls rt r C(proj2 get_returns)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C(proj1 get_returns)L)as ->.
exact(Act getter _ y value (or_introl eq_refl)(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x (set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.


Definition move_seeds (p:S) lower:=
forall site x args ls rt v y,
reached prologue p site x ->calls_here site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args move ls rt ->
reached prologue p move (set_locals ls(dec_clock x)) ->
evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->
Live(set_locals ls(dec_clock x)) ->move_seed (set_locals ls(dec_clock x)).

Lemma move_writer_from_seeds input ctxt s0 k (p:S) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start prologue p ->wrapper_packet_origin start lower prologue p msg packet ->
(forall s,reached prologue p commit s ->creation_journal_names s log) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped p ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
move_seeds p lower ->cache_prologue_writer Live p lower(strlit "move_ether").
Proof.
intros D Start U P Root Origin Journal Geo Mp Owned Room Sites site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(B:b=move)by(rewrite(Qdb.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(quiet_call_finishes_as_return x y (strlit "move_ether") args move ls rt r C ltac:(vm_compute;reflexivity) Enter Run Flow)as(value & ->).
assert(O:wrapper_packet_origin start lower move (set_locals ls(dec_clock x)) msg packet).
{ destruct Origin as(o & ls0 & ret0 & V & E & Ex0 & C0 & N & Hp & Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(transfer_seed_return input ctxt s0 k _ _ lower value D Start U P (reached_trans _ _ _ _ _ _ Root Visit) O
(fun s Path=>Journal s (reached_trans _ _ _ _ _ _ Visit Path)) Geo (path_mapped _ _ _ _ Mp Visit) Owned Room Run Time Init
(Sites site x args ls rt value y At Here Enter Visit Run Time Init)).
Qed.
End Transfer.
End QGW.

Module QbNc.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaPM Qgt Qbp QaA QY QT QU QIo QQ Qajv Qab Qac Qag Qaf QJ Qbx QN Qhr Q9p Qad Qbk Qao QasW Qau Qae.

Module Receiver.
Open Scope N_scope.

Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(copy_local_account(strlit "r"))
(Seq add_amount(Seq(copied_balance_store_at(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(function_body guestFn_u256_add,fields)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem receiver_journal_workspace {F}(s t:state 64 F)(R:state 64 F->Prop) ret:
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->R v) ->
mapped s ->R s ->
(forall ls rt last v,
entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->
evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(returning_binding_state _ _ _ _ _ receiver_balance_suffix s s t ret (reached_root _ _)Run)
as(vs & body & ls & shape & value & loaded & finish & Args & Lookup & _ & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp & Ptr & Align & Hi).
destruct(returning_sequence (copy_local_account(strlit "r")) _ before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_globals before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)
Ptr Align Hi Copy)as(Address & Fit & GlCopy & Heap & CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(returning_sequence add_amount _ copied finish ret eq_refl Suffix)as(sum & Add & Rest).
destruct(returning_local_call copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)
as(fn & ls' & sh & v & out & (vals & Operands & L & Tick) & Calc & Data & Bind).
pose proof(path_code _ _ (proj1 Map) _ _ AtAdd)as C.
rewrite C in L.
pose proof(@arithmetic_functions_sound F 8(strlit "u256_add")eq_refl vals fn ls' sh
L (set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:memory_globals sum=memory_globals copied).
{ change(memory_globals(state_frame sum)=memory_globals copied);rewrite Data;exact Pure. }
assert(SumPtr:has_word sum(strlit "r")hp).
{ unfold has_word in *;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(assigned_return_shape copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word & Bound & Width).
destruct(returning_sequence (copied_balance_store_at(strlit "r")) _ sum finish ret eq_refl Rest)
as(updated & Write & CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n heap_limit)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(copied_balance_store_keeps_older_words sum updated(strlit "r")hp word SumPtr Bound Width Room Write)
as(Globals & Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1 & _ & E1 & _).
destruct(evaluate_invariants _ _ _ _ Write)as(D2 & _ & E2 & _).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact Old.
- unfold heap_ptr_at;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(upper_frame_of_copied_balance sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n heap_limit);lia) High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _ (path_mapped _ _ _ _ Map AtCopy) (mapped_preserved _ _ _ _ Write (mapped_preserved _ _ _ _ Add (mapped_preserved _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy)))) Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd (seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Write))as AtCommit.
destruct(returning_sequence commit_receiver end_return updated finish ret eq_refl CommitTail)
as(saved & Committed & Return).
apply return_zero_state in Return;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")_ Committed)
as(proc & locals' & result_shape & res & final & Entry & Call & Exit & _).
pose proof Entry as(argv & _ & Look & _).
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Map) _ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _ (Commit _ _ _ Entered (Same updated (set_locals locals'(dec_clock updated)) eq_refl Updated)Call)).
exact Exit.
Qed.


End Receiver.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbbN.
Import QT Qym QU QbLr Q1i QaE QHM QaL QQ Qa7 Qab Qem QeM Qag Q0k Qaf Qan QJ Qbt Qaa QN Qhr Qaz Qbv Qao.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate.

Import QasH QbLq QbF1 QbF0 Qbk Qad Qae QdO QeK Qa4.
Import alignment.
Local Example move_writer_decls:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qjn Qac.
Local Opaque guest_table.
Theorem transfer_journal_workspace {F}(en t:state 64 F)(R:state 64 F->Prop) ret:
mapped en ->R en ->
(forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->R v) ->
(forall p args,calls_here p getter args ->preserves_invocation move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check & Mark & Call).
destruct(checked_prefix_path _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s & last & Path & Found & _ & Suffix).
assert(Live:R s).
{ refine(returning_transfer_prefix en s receiver_balance_suffix R M Init Same _ _ Found (orb_true_intro _ _ (or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>transfer_copy_entry_frame en pre R M Init Same Read At)as Before.
destruct(returning_sender_store_globals en x y p outcome M (fun pre At=>Heap _ (Before pre At)) Store Site StoreRun Flow)as(pre & hp & Entry & Gl & High & Frame).
apply(Carry pre y hp _ (path_mapped _ _ _ _ M Entry) (mapped_preserved _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry) Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in *;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h & Ptr & Al & Max).
pose proof(returning_account_copy_heap_frame u y h v Mx Ptr Al Max Body)as Frame.
destruct(acct_copy_range u y h v Mx Ptr Max Body)as(_ & Span & Gl & Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n heap_limit<=w2n a)in A;lia. }
apply(Carry u y h _ Mx (mapped_preserved _ _ _ _ Body Mx) Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v (entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Rx) Body). }
assert(End:R last).
{ refine(Receiver.receiver_journal_workspace s last R ret _ Heap Carry (path_mapped _ _ _ _ M Found) Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@memory_globals F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v (reached_trans _ _ _ _ _ _ Found At)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Suffix)as(done & Back & Frame);rewrite Run in Back;injection Back as <-.
exact(Same last t(f_equal(@memory_globals F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End QbNc.

Module Q2b.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qe8 Qcr Qa3 QT QU Q7C QdO QQ Qab QcQ QeM QQJ QaGh QN QaJ Qao.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QabV Qb6 Qby QT Qah Qav Qap Qak QQ Qcb Qai Qaf QJ Qq7 Qcg QaQ QN QG Qadd Qdq Qe3 Qff.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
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
Import Qaw QiF Qby Qas QY QT QAf Qzt QU QKN Qbl QZ QaE QQ Qab QcQ QJ Qq7 QaGh QdB Q4e Qhq Qad QaR Qdq.
Import alignment.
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
Import Qaw QiF Qas QY QT QU QKN QMR Qbl QaE QQ Qab QcQ QJ Qac Qag QwX Qbgo QO4 QdB Qhi QEN Qad Qbk Qw8 Qdq QoJ.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbk QpZ QX9 QaQ QgX QrN Qby QQ QN QT Qjy Qyu QJq QfC Qaq QZ QbL Qam.
Import QdB Qag.
Import QaVz Qac QaY Qbt Qan QdO QJ Qaf Qaa QeK QeM Qao Qab Qad Qae QU.
Import panProps.
Import QbAa QFx QnP QMF Qlh QpE Qdb Qev.
Import HostMemory.
Import QaGT QUI QZM Qd8 Q1h QgL Qai QcQ Qkz Qni Qas QG.


Import QB2 QGb QSM QGV QLB QR7 QaLE Qas5 QaKc Qa2l QadQ Qpj Qye QfB QdB QRw Qbgm Qbgo Qbqh QabV QQW.
Import QpY QaVU QbIA QGW QbNc.
Import QcM.
Import QdJ.
Import Qaz.
Import Q0S.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).

Definition fee_rows (tx log fence:word 64)(s:T):=fee_links tx log s /\untouched_storage s tx fence.
Definition with_count rn (s:T):T:=set_globals (globals s |+(journal_key,ValWord rn)) s.

Lemma with_count_same rn (s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->with_count rn s=s.
Proof.
intro H;unfold with_count.
assert(E:globals s |+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.

Lemma with_count_key rn (s:T) key:key<>journal_key ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intro N;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|reflexivity]. Qed.

Lemma with_count_heap_frame rn (s t:T) hp top:
table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros [H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold heap_ptr_at in *;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.

Lemma with_count_tables rn (s:T) bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h & _ & _ & _ & Ptr & Al & Max & _).
refine(owning_heap_frame s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold heap_ptr_at;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.

Lemma fee_rows_growth (s t:T) bs tx log msg fence first owns hp top:
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
table_heap_frame s t hp top ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
fee_rows tx log fence s ->fee_rows tx log fence t.
Proof.
intros G Own [H E A Span B U D By W] Below Count (Fee & St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E (proj1 Span) B U D By
(fun a Bound _=>W a Bound) Below Count Fee St).
Qed.

Lemma counted_growth rn (s t:T) bs tx log msg fence first owns hp top:
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
table_heap_frame s t hp top ->w2n log+journal_bytes<=w2n tx ->
fee_rows tx log fence(with_count rn s) ->fee_rows tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top (with_count_tables rn s _ _ _ _ _ _ G) Own (with_count_heap_frame rn s t hp top F) Below _).
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.

Lemma fee_rows_same (s t:T) bs tx log msg fence first owns:
w2n log+journal_bytes<=w2n tx ->runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows tx log fence s ->fee_rows tx log fence t.
Proof.
intros Below G Own Eq D B (Fee & St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.

 
Local Definition read_calls:=Eval vm_compute in call_closure 5000 [](QcM.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:
List.forallb(Qah.entry_ok journal_key read_member)(functions guestAst)=true /\
Qah.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en mid:T) val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_ & rn & Count & _).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qah.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qah.run_keeps_key _ _ (proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
assert(KeyOwn:owns(block_key_address bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log journal_bytes)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite <-(with_count_same rn mid End).
refine(proj1(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
getter nonce_getter_checked (fun s=>fee_rows tx log fence(with_count rn s)) mid val _ _ _ Me Run Time
(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) en key pl
D U P Nib Sponge Bl Arr Floor Origin Root (fun _ E=>False_ind _ E) Sub (fun _ E=>False_ind _ E) Addr Operand) Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top (proj1 Reg) Region Frame Below Q).
- intros site f args x body ls rt r z -> Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(entry_reached getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
rewrite(with_count_same rn call (Counts _ _ Inside))in Q;destruct Q as(Fee & St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qah.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)Inside)as(Kb & _).
rewrite(Qah.run_keeps_key _ _ (proj1 read_count_check)(setter,call)(proj1 Mx) Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(read_set_destination getter en call (or_intror(or_introl eq_refl)) (proj1 Me) Inside)as(field & holder & dst & k0 & Kind & Fields).
pose proof(proj1 Reg)as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
+ rewrite Ts in G;injection G as <-;pose proof(creation_read_key getter en call key k0 (or_intror(or_introl eq_refl)) (proj1 Me) Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log (Some false) (Build_record_table 8 20 24 32) dst key (n2w 1) v
(proj1 Reg) ltac:(left;reflexivity) ltac:(left;reflexivity) Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[intro E;discriminate E|right;exact Operand]) TxOwn LogOwn Fee St).
+ rewrite Bs in G;injection G as <-;pose proof(creation_read_key getter en call key k0 (or_intror(or_introl eq_refl)) (proj1 Me) Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log (Some true) account_index_table dst key (n2w 1) v
(proj1 Reg) ltac:(apply in_or_app;right;left;reflexivity) I Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[reflexivity|right;exact Operand]) TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x (Counts _ _ At))in Q;destruct Q as(Fee & St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qah.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At)as(Kb & _).
exact(Qah.run_keeps_key _ _ (proj1 read_count_check)(child,x)(proj1 Mx) Kb _ _ Ev). }
rewrite(with_count_same rn z (eq_trans Zk (Counts _ _ At))).
pose proof(proj1 Reg)as(hp & os & fs & warm & Hp & Al & Hi & _).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(witness_word_kept x z a v (proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(witness_word_kept_sr x z a v (proj1 Mx));[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(returning_marked_heap_floor child x z(w2n hp)v (proj1 Mx) ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity) ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
assert(Keys:forall g,List.In g [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S0);apply andb_true_iff in A as(G & W).
assert(K:Qah.keeps_key g ws_member child=true)by(destruct Kind as[->| ->];assumption).
exact(Qah.run_keeps_key _ _ G (child,x) (proj1 Mx) K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns (block_key_address bs) (w2n pl) Bl BsKey KeyLog KeyOwn Prefix
(proj1 Reg) Hp H (proj1 Span) (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) Dom Byte
(fun a Low Top _=>Old a Low Top) Below Zk Fee St).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.

Theorem commit_journal (en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
creation_journal_names en log ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
fee_rows tx log fence en ->commit_rows t tx fence /\reg t /\fee_rows tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo (J & Cap) Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence /\reg s /\fee_rows tx log fence s).
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte ((St & hp & H & A) & R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(carried_storage_before s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem].
- refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After (proj1 R) Region Data Dom Byte W). }
assert(Lift:forall s z,state_frame z=state_frame s ->P s ->P z).
{ intros s z E (C & R & W);split;[change(commit_rows(state_frame z)tx fence);now rewrite E|split].
- exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After (proj1 R) Region (f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E) W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval (C & R & W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code Visit)as Bind.
assert(Names:creation_journal_names u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo (proj1 Names) (proj2 Names) C Eval)as(C1 & R1 & Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
destruct(commit_jset_operands en u tx Code Visit Ts)as(tab & arg & val & _ & Slot & Tab & K1 & Value).
pose proof(modify_state_commit_journal_key en u key Code Key Visit)as K0.
change(has_word u(strlit "key")key)in K0;unfold has_word in K0,K1;rewrite K0 in K1;injection K1 as <-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns modified_account_spec tab key val value Mu
ltac:(apply Base;left;left;left;left;auto) ltac:(apply Base;left;left;right;auto)
ltac:(apply Base;left;left;left;right;right;right;left;right;auto) Names Before After
ltac:(unfold modified_account_spec,tx_rows;cbn[List.In];tauto) ltac:(cbn;lia) Slot ltac:(left;reflexivity) Q Tab K0 Value (proj1 R) Eval
(proj1 W)(proj2 W)).
- pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same u v Mu Data D B (conj C(conj R W))). }
exact(observed_commit_return en t P ret Map Run Lift Same Writers (conj Rows(conj Init Fee))).
Qed.

Local Lemma move_returns:evm_quiet_fn(strlit "get_account")=true /\
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.

Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en t:T) ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->owned_query 20 owns sender ->owned_query 20 owns recipient ->
(forall u,reached move en commit u ->creation_journal_names u log) ->creation_journal_bounds bs tx log bo arr floor ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
fee_rows tx log fence en ->commit_rows t tx fence /\reg t /\fee_rows tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL & LB & BA & AT & AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
assert(Below:w2n log+journal_bytes<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence /\reg s /\fee_rows tx log fence s).
set(R:=fun x:T=>exists y,mapped y /\Strong y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros x(y & My & (_ & (Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Strong v).
{ intros u v h top Mu (Rows & Ru & Fu) Frame A I0 J.
split;[exact(commit_rows_heap_frame u v bs tx msg fence first _ h top (proj1 Ru) Area Frame Rows)|split].
- exact(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top (proj1 Ru) Region Frame Below J Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y & My & Py & D0 & B & E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows & Reg & Fu).
pose proof(reached_return_time _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct Kind as[->| ->].
- destruct(transfer_getter_address en u sender recipient (proj1 M) At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v (mapped_preserved _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) u key pl
D U P Nib Sponge Bl Arr Floor O To (fun _ E=>False_ind _ E) Sub (fun _ E=>False_ind _ E) Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) u v value
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia) Room (fun _ E=>False_ind _ E) Sub
(ex_intro _ key(conj Addr Operand)) Updates Reg Rows)as(Next & New & _).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key
D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia) Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Mu Addr Operand Sub Room BL Below ltac:(lia) ltac:(lia) (Names u At) Reg Rows Ex Fu). }
apply(Extract t);refine(transfer_journal_workspace en t R ret M (Intro en M(conj InitialRows(conj Init Fee))) Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value (or_introl eq_refl)(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x (set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Q2b.

Module Qb5B.
Import QaRf.
Import QaE.
Import QwX QEF QNl QiF Qsq QiL.
Import Qv3.
Import QnP.
Import Qaz7 Qd8.

Import Qco QhQ QLl Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiF QY QT Qca QaW QiI QU Qpj Qav Qbl Qbg QgX QaK Qak Qep QQ QaS Qd3 Qeq Qrl Qab Qai QbA Qh0 QuV QgC Qyu QJq QfC QJ QaY Qac Qag QKH Qu3 Qq7 QCb QdB Qhi QBp Qkw QdI QgL QdE QeC Qaa QaQ QFW QN QG Qc7 Qad Qbk Qbs Qdq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QFx QFq QpE Qlh.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QMF QOo Qa4 Qev QMj Qam Qaq.
Import Q3E QbDZ Qbgb Qbkv QZM Qaic QZ QY QIX Qah.
Import QaDz.

Section Creation.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Example after_read_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)after_creation_read)storage_globals=true.
Proof. vm_compute;reflexivity. Qed.


 
Import QcA Qh6.
Lemma creation_read_suffix raised(s t:S)child ret:
frame_record child ->mapped s ->active_child s child ->
evaluate(after_creation_read,s)=(preparation_outcome raised ret,t) ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
owns(n2w 88)(w2n bs+80-88) ->
live_child_cache s ->transfer_fields s msg tx fence child owns ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owns fence(w2n first-w2n fence) ->nonce_fee tx log fence s ->
caller_table_links s ->payment_bag s bs pl rows n bo arr tx log buf msg fence first ->
(forall v q,live_cache t v q ->live_cache s v q) /\
(live_child_cache t /\transfer_fields t msg tx fence child owns) /\
nonce_fee tx log fence t /\caller_table_links t /\payment_bag t bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->gas_cell t msg i=gas_cell s msg i) /\
forall a,creation_band tx log owns a ->memory t a=memory s a.
Proof.
intros Fr M Ev Run Owned Room Prefix ((Group & Cat) & Cold & Cache) (Rows & Link & Src & Dst) BL LX Fence Fees Links (w & kb & X & Bundle).
pose proof Group as(hp & os & fs & warm & H & A & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
set(Q:=fun x:S=>heap_ptr_at x hp /\memaddrs x=memaddrs s /\be x=be s /\
gas_cell x child 112=Word msg /\forall a,w2n a+8<=w2n hp ->memory x a=memory s a).
assert(End:Q t).
{ refine(creation_after_read Q child Fr _ _ _ raised s t ret M (conj _ Ev) Run).
- intros x y _ E D B (P & Dom & Byte & Child & K).
unfold Q,heap_ptr_at,gas_cell;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x),D,B.
exact(conj P(conj Dom(conj Byte(conj Child K)))).
- intros x (P & _);exists hp;auto.
- intros x y h _ [P S0 Al Span Bs Ts D B L] _ _ Cells (P' & Dom & Byte & Child & K).
unfold heap_ptr_at in P,P';rewrite P in P';injection P' as ->.
refine(conj S0(conj(eq_trans D Dom)(conj(eq_trans B Byte)(conj _ _)))).
+ unfold gas_cell;rewrite(Cells _ (message_outside_fee_words child Fr));exact Child.
+ intros a I;exact(eq_trans(L a I)(K a I)).
- exact(conj H(conj eq_refl(conj eq_refl(conj Link(fun a _=>eq_refl))))). }
destruct End as(P & D & B & L & Keep).
assert(Keys:forall k,List.In k storage_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 5) after_creation_read
(proj1(forallb_forall _ _)after_read_keys k I) s t _ (proj1 M) Run). }
assert(F:table_heap_frame s t hp hp).
{ constructor;try assumption;[exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto]. }
split.
{ intros v q Q0.
destruct Cold as(world & item & _ & Place & Before & _).
pose proof(Fits _ _ Prefix)as(_ & _ & Size);change(w2n(n2w 88:word 64))with 88 in Size.
destruct(live_placed_at_open s t bs hp hp world item F ltac:(lia)
(Keys (strlit "ws") ltac:(cbn;tauto)) Before Place)as(Z & _).
destruct(live_cache_unique t v q world item Q0 Z)as(-> & ->);exact Before. }
split.
2:{ split;[exact(Q2b.fee_rows_growth s t bs tx log msg fence first owns hp hp Group Fence F LX (Keys _ (or_introl eq_refl)) Fees)|].
split;[exact(payment_runtime_frame s t bs tx msg fence first owns hp hp Group F Links)|].
split.
- exists w,kb,X;exact(ordinary_world_bundle s t hp hp bs pl rows n bo arr tx log buf msg fence first w kb X
H P A (conj(N.le_refl _)Max) D B Keys BL LX (fun a _=>Keep a) Bundle).
- split.
+ intros i Fit;pose proof(Fits _ _ Owned);unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia.
+ intros a (_ & Hi & _);apply Keep;destruct Group as(_ & _ & _ & _ & _ & _ & _ & _ & BT & FM & _);pose proof(Fits _ _ Owned);lia. }
split.
- split.
+ refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M (conj Group Cat) Owned Room F _ _).
all:exact(full_globals_sound _ _ (preserves_key_sound _ 5) after_creation_read
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run).
+ exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet F
(Keys (strlit "ws") ltac:(cbn;tauto)) Cold Cache).
- refine(conj(commit_rows_heap_frame s t bs tx msg fence first owns hp hp Group Prefix F Rows)(conj L _)).
pose proof(Fits _ _ Owned).
destruct Src as(a & Sa & Qa);destruct Dst as(b & Db & Qb).
split;[exists a;split;[|exact Qa]|exists b;split;[|exact Qb]];unfold gas_cell;rewrite Keep;
[exact Sa|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|exact Db|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia].
Qed.
End Creation.
End Qb5B.

Module Qb5C.
Import QaRf.
Import QrR.
Import QrU Qte QdL QeS.
Import QKn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiF QY QT Qca QaW QiI QU Qpj Qav Qbg QaK Qak QaL QQ Qcv QaS QcU Qd3 Qeq Qab Qai QbA Qh0 QuV QgC Qyu QJq QfC QJ QaY Qac Qag QbDX QKH QwX QCb QdB Qhi QBp QgL QdE QeC Qaa QFW QN QG Qc7 Qad Qbk Qbs Qdq.
Import Qbp1.
Import QrP Qbkv QQJ QRw QdJ Qap Qaw Qbl Qas QaD Qao3 QaQ Qam Qqm QbIz Qa9k Qc6 Q8E QbDY QZ QbDi Qo9 Qbco Q3S Qd6 QO4 QZM QbAe Qd8.
Import QbSw QaE8 Qv3 QnP QEF QaE Qaq QcQ Qe2 Qaz.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account).
Import QcA.
Theorem creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (depth x fin:S) value key frame cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
mapped start ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+59<=w2n tx ->
wrapper_packet_origin start lower pre x msg packet ->
reached QG.entry_call start depth_prepare depth ->
reached depth_prepare depth pre x ->scratch_order cap(globals depth) ->
cap<=w2n(frame+n2w 112)%w ->frame_record frame ->
evaluate(pre,x)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word x(strlit "addr")key ->owned_query 20 owns key ->aligned 3 key ->w2n msg+176<=w2n key ->
caller_table_links x ->payment_bag x bs pl rows n bo arr tx log buf msg fence first ->
live x ->transfer_fields x msg tx fence frame owns ->
(forall w q,live_cache fin w q ->live_cache x w q) /\
(live fin /\transfer_fields fin msg tx fence frame owns) /\
caller_table_links fin /\payment_bag fin bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->gas_cell fin msg i=gas_cell x msg i) /\
forall a,creation_band tx log owns a ->memory fin a=memory x a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd O RootDepth At Order Cap Rec Read Cut Room Span Sub
Name Query Al Low W Bag (R & Cold & Cache) (Q & Link & Src & Dst).
pose proof(reached_trans _ _ _ _ _ _ RootDepth At)as ToRead.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & A & Max & BT & TF & FM & MF & _).
set(watch:=fun a=>Qam.contained_word msg 176 a \/creation_band tx log owns a).
assert(Range:forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet).
{ intros a [[Lo Hi]|(Lo & Hi & _)];lia. }
assert(Inside:forall a,contained_word msg 176 a ->contained_word fence (w2n first-w2n fence) a).
{ intros a [Lo Hi];unfold contained_word;lia. }
assert(Slab:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Save:forall a,watch a ->exists b len,owns b len /\contained_word b len a).
{ intros a [A0|(_ & _ & SeenWord)];[exists fence,(w2n first-w2n fence);exact(conj Slab(Inside a A0))|exact SeenWord]. }
pose proof(registered_account_read_updates _ (or_intror eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value key
D U P Nib Sponge Bl Arr Floor O ToRead Read ltac:(lia) Room Range Sub
Save Name Query)as Updates.
destruct(payment_observed_links _ (or_intror(or_intror eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value watch
D U P Nib Sponge Bl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D O) ToRead Read ltac:(lia) Room Sub (fun a A=>proj2(Range a A)) Updates
(payment_deploy_setters _ (or_intror(or_intror eq_refl)) x lower bs tx msg fence first owns key (path_mapped _ _ _ _ M ToRead)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Name Query) R W)as(Wf & Rf & Kf).

destruct(creation_pre_cache input ctxt s0 k lower x fin value bs pl rows n bo arr tx log buf msg fence first key packet stop owns
D O U P Read Cut BL LX ltac:(lia) KeyEnd W
(owned_created_key x bs tx msg fence first owns key (proj1 R) Al Low Query) Name
(proj1 Rf) (Sub _ _ (or_intror(conj eq_refl eq_refl))) Span Bag Cache)as(Cf & Pf & BagF & Back).
split;[exact Back|].
assert(MsgKeep:forall i,i+8<=176 ->gas_cell fin msg i=gas_cell x msg i).
{ intros i Fit;unfold gas_cell;apply Kf;left;unfold contained_word.
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
split;[|exact(conj Wf(conj BagF (conj MsgKeep(fun a W0=>Kf a (or_intror W0)))))].
split;[exact(conj Rf(conj Cf Pf))|].
split.
{ exact(proj1(regular_account_read _ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value
(or_intror(or_intror eq_refl)) ProofBatch0118.Qao3.pre_getter_checked D U P Nib Sponge Bl O ToRead Read ltac:(lia) Room
(fun a A=>proj2(Range a A)) Sub (ex_intro _ key(conj Name Query)) Updates R Q)). }

split.
- assert(Hi:scratchStart<=w2n(frame+n2w 112)%w).
{ destruct Rec as(F & Top & _);change(w2n frame+280<=2965299200)in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold gas_cell;rewrite(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key (frame+n2w 112)%w cap
D U P Nib Sponge Bl Arr Floor O RootDepth At Order Cap Hi Read Cut Room Sub Name Query R);exact Link.
- destruct Src as(a & Sa & Qa);destruct Dst as(b & Db & Qb);split.
+ exists a;split;[rewrite MsgKeep by lia;exact Sa|exact Qa].
+ exists b;split;[rewrite MsgKeep by lia;exact Db|exact Qb].
Qed.
End Qb5C.

Module QbnH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qe8 Qcr Qa3 QT QU Q7C QdO QQ Qab QcQ QeM QQJ QaGh QN QaJ Qao.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QabV Qb6 Qby QT Qah Qav Qap Qak QQ Qcb Qai Qaf QJ Qq7 Qcg QaQ QN QG Qadd Qdq Qe3 Qff.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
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
Import Qaw QiF Qby Qas QY QT QAf Qzt QU QKN Qbl QZ QaE QQ Qab QcQ QJ Qq7 QaGh QdB Q4e Qhq Qad QaR Qdq.
Import alignment.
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
Import Qaw QiF Qas QY QT QU QKN QMR Qbl QaE QQ Qab QcQ QJ Qac Qag QwX Qbgo QO4 QdB Qhi QEN Qad Qbk Qw8 Qdq QoJ.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbk QpZ QX9 QaQ QgX QrN Qby QQ QN QT Qjy Qyu QJq QfC Qaq QZ QbL Qam.
Import QdB Qag.
Import QaVz Qac QaY Qbt Qan QdO QJ Qaf Qaa QeK QeM Qao Qab Qad Qae QU.
Import panProps.
Import QbAa QFx QnP QMF Qlh QpE Qdb Qev.
Import HostMemory.
Import QaGT QUI QZM Qd8 Q1h QgL Qai QcQ Qkz Qni Qas QG.


Import QB2 QGb QSM QGV QLB QR7 QaLE Qas5 QaKc Qa2l QadQ Qpj Qye QfB QdB QRw Qbgm Qbgo Qbqh QabV QQW.
Import QpY QaVU QbIA QGW QbNc.
Import QcM.
Import QdJ.
Import Qaz.
Import Q0S.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import QrR.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QabV Qaw Qas QT QU Q7C Qbl Qap Qak Qa4 QQ Q1T Qab Qai QcQ Qan QJ Qq7 Qbgm QQW QdB QgL Qaa QaQ QN QG Qbk QdJ Qdq.

Import Q2b Qao3 Q0S.
Open Scope N_scope.
Local Definition read_calls:=Eval vm_compute in call_closure 5000 []
(QcM.callees(function_body guestFn_account_deployable)++
QcM.callees(function_body guestFn_get_account)++
QcM.callees(function_body guestFn_get_pre_state_account)).
Section Reads.
Variable getter:prog 64.
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check (Choice:creation_read_root getter):
List.forallb(Qah.entry_ok journal_key read_member)(functions guestAst)=true /\
Qah.keeps_key journal_key read_member getter=true.
Proof. destruct Choice as[->|[->| ->]];vm_compute;split;reflexivity. Qed.

Theorem creation_read_fee (Choice:creation_read_root getter) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en mid:T) val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start getter en ->reached QG.entry_call start getter en ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(read_count_check Choice)as Checked.
pose proof(proj2(proj1 Rows))as(_ & rn & Count & _).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qah.reached_keeps_key _ _(proj1 Checked)_ _ _ _ (proj1 Me)(proj2 Checked)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qah.run_keeps_key _ _ (proj1 Checked)(getter,en)(proj1 Me)(proj2 Checked)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
assert(KeyOwn:owns(block_key_address bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log journal_bytes)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite <-(with_count_same rn mid End).
refine(proj1(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
getter ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.Qao3.pre_getter_checked]) (fun s=>fee_rows tx log fence(with_count rn s)) mid val _ _ _ Me Run Time
_ Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top (proj1 Reg) Region Frame Below Q).
- intros site f args x body ls rt r z -> Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(entry_reached getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
rewrite(with_count_same rn call (Counts _ _ Inside))in Q;destruct Q as(Fee & St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qah.reached_keeps_key _ _(proj1 Checked)_ _ _ _ (proj1 Me)(proj2 Checked)Inside)as(Kb & _).
rewrite(Qah.run_keeps_key _ _ (proj1 Checked)(setter,call)(proj1 Mx) Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(read_set_destination getter en call Choice (proj1 Me) Inside)as(field & holder & dst & k0 & Kind & Fields).
pose proof(proj1 Reg)as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
+ rewrite Ts in G;injection G as <-;pose proof(creation_read_key getter en call key k0 Choice (proj1 Me) Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log (Some false) (Build_record_table 8 20 24 32) dst key (n2w 1) v
(proj1 Reg) ltac:(left;reflexivity) ltac:(left;reflexivity) Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[intro E;discriminate E|right;exact Operand]) TxOwn LogOwn Fee St).
+ rewrite Bs in G;injection G as <-;pose proof(creation_read_key getter en call key k0 Choice (proj1 Me) Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log (Some true) account_index_table dst key (n2w 1) v
(proj1 Reg) ltac:(apply in_or_app;right;left;reflexivity) I Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[reflexivity|right;exact Operand]) TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x (Counts _ _ At))in Q;destruct Q as(Fee & St).
destruct(under_output_nibble input ctxt s0 k getter en child x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qah.reached_keeps_key _ _(proj1 Checked)_ _ _ _ (proj1 Me)(proj2 Checked)At)as(Kb & _).
exact(Qah.run_keeps_key _ _ (proj1 Checked)(child,x)(proj1 Mx) Kb _ _ Ev). }
rewrite(with_count_same rn z (eq_trans Zk (Counts _ _ At))).
pose proof(proj1 Reg)as(hp & os & fs & warm & Hp & Al & Hi & _).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(witness_word_kept x z a v (proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(witness_word_kept_sr x z a v (proj1 Mx));[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(returning_marked_heap_floor child x z(w2n hp)v (proj1 Mx) ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity) ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
assert(Keys:forall g,List.In g [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S0);apply andb_true_iff in A as(G & W).
assert(K:Qah.keeps_key g ws_member child=true)by(destruct Kind as[->| ->];assumption).
exact(Qah.run_keeps_key _ _ G (child,x) (proj1 Mx) K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns (block_key_address bs) (w2n pl) Bl BsKey KeyLog KeyOwn Prefix
(proj1 Reg) Hp H (proj1 Span) (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) Dom Byte
(fun a Low Top _=>Old a Low Top) Below Zk Fee St).
- split.
+ exact(creation_read_setters getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
(fun _=>False) Choice Me Sub (fun _ E=>False_rect _ E) (ex_intro _ key(conj Addr Operand))).
+ intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D (reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.

Theorem creation_read_region_fee (Choice:creation_read_root getter) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en mid:T) val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
QgL.wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
deployable_key_region en bs tx msg fence first owns ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BK KL Below (key & extra & Addr & Gr & Operand) Init Run Time Rows.
exact(creation_read_fee Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
(fun b len=>owns b len \/extra b len) en mid val key D U P Nib Sponge Bl Arr Floor
(QrR.wrapper_under_output input ctxt s0 k lower getter en msg packet D Origin) Root Room
(fun b len B=>or_introl(Sub b len B)) BK KL Below Addr Operand (conj Gr(proj2 Init)) Run Time Rows).
Qed.
End Reads.
End QbnH.

Module Qceo.
Import QaRf.
Import QrR.
Import QrU Qte QdL QeS.
Import QKn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiF QY QT Qca QaW QiI QU Qpj Qav Qbg QaK Qak QaL QQ Qcv QaS QcU Qd3 Qeq Qab Qai QbA Qh0 QuV QgC Qyu QJq QfC QJ QaY Qac Qag QbDX QKH QwX QCb QdB Qhi QBp QgL QdE QeC Qaa QFW QN QG Qc7 Qad Qbk Qbs Qdq.
Import Qbp1.
Import QrP Qbkv QQJ QRw QdJ Qap Qaw Qbl Qas QaD Qao3 QaQ Qam Qqm QbIz Qa9k Qc6 Q8E QbDY QZ QbDi Qo9 Qbco Q3S Qd6 QO4 QZM QbAe Qd8.
Import QbSw QaE8 Qv3 QnP QEF QaE Qaq QcQ Qe2 Qaz.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account).
Import Q3E Qb5B Qb5C Qwa Qbgb QIY Qah QaS QpE.
Import QbDZ.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Example pre_keeps_active:call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.

 
Section Split.
Variable P:T->Prop.
Variable child:word 64.
Hypothesis Frame:forall u v:T,mapped u ->state_frame v=state_frame u ->P u ->P v.
Hypothesis Suffix:forall raised u v rv,mapped u ->P u ->active_child u child ->
evaluate(after_creation_read,u)=(preparation_outcome raised rv,v) ->P v.

Theorem creation_dispatch_entry raised(s t:T) msg key ret:
mapped s ->active_child s child ->leaf_table_slot s child 112 msg ->
gas_cell s msg 24=Word(n2w 0) ->gas_cell s msg 32=Word key ->
evaluate(dispatch_body,s)=(preparation_outcome raised ret,t) ->P s ->
(forall en fin v,reached dispatch_body s (function_body guestFn_get_pre_state_account) en ->
state_frame en=state_frame s ->has_word en(strlit "addr")key ->evaluate(function_body guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
destruct(finished_creation_preparation raised _ _ s t child msg ret (reached_root _ _) Ev Link Zero Run)
as(arm & end1 & To & Name & Fa & Fend & Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:gas_cell arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>gas_cell x msg 32)Fa)Key)).
destruct(finished_creation_read raised _ _ arm end1 msg key ret To (proj1 Ma) Name Ka Body)
as(en & fin & v & post & last & At & Addr & EnFrame & Ex & Post & Pf & Tail & Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(mapped_preserved _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(mapped_preserved _ _ _ _ Tail Mp)as Ml.
assert(Active:active_child post child).
{ unfold active_child in *.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(full_globals_sound _ _ (@checked_keys_sound HostMemory.HostMemory _) _ pre_keeps_active en fin _ (proj1 Me) Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa)) Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf (Read en fin v At (eq_trans EnFrame Fa) Addr Ex (Frame s en M (eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml (eq_trans Fend Last)(Suffix raised post last ret Mp Ppost Active Tail)).
Qed.
End Split.
Import QaDz QbnH.

Import QcA.
Theorem creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (depth finish:S) raised v frame cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
mapped start ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+59<=w2n tx ->
wrapper_packet_origin start lower depth_prepare depth msg packet ->
reached QG.entry_call start depth_prepare depth ->scratch_order cap(globals depth) ->
cap<=w2n(frame+n2w 112)%w ->frame_record frame ->
evaluate(depth_prepare,depth)=(preparation_outcome raised v,finish) ->lower<=clock finish ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
active_child depth frame ->gas_cell depth msg 8=Word fence ->gas_cell depth fence 152=Word(n2w 0) ->
gas_cell depth msg 24=Word(n2w 0) ->creation_placement depth msg ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->nonce_fee tx log fence depth ->
caller_table_links depth ->payment_bag depth bs pl rows n bo arr tx log buf msg fence first ->
live depth ->transfer_fields depth msg tx fence frame owns ->
(forall w q,live_cache finish w q ->live_cache depth w q) /\
(live finish /\transfer_fields finish msg tx fence frame owns) /\
nonce_fee tx log fence finish /\caller_table_links finish /\payment_bag finish bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->gas_cell finish msg i=gas_cell depth msg i) /\
forall a,creation_band tx log owns a ->memory finish a=memory depth a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Origin Root Order Cap Rec Body Time Room Span Sub
Active Env Empty Zero Place BK KL Fees Links Bag Live Fields.
pose proof Fields as(_ & Link & _ & key & Addr & Query).
destruct(Place key Addr)as(Al & Low).
pose proof(path_mapped _ _ _ _ M Root)as Md.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
set(G:=fun s=>(forall w q,live_cache s w q ->live_cache depth w q) /\
(live s /\transfer_fields s msg tx fence frame owns) /\
nonce_fee tx log fence s /\caller_table_links s /\payment_bag s bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->gas_cell s msg i=gas_cell depth msg i) /\
forall a,creation_band tx log owns a ->memory s a=memory depth a).
assert(Exit:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E (Back & (L & F) & Fee & C & (w & kb & X & Bundle) & Keep & Band);split.
{ intros vv q Z;apply Back;exact(live_cache_same b a vv q Z
(f_equal memory_globals (eq_sym E))(f_equal memaddrs (eq_sym E))(f_equal be (eq_sym E))). }
split.
2:{ split;[exact(nonce_fee_frame _ _ _ a b E Fee)|].
split;[exact(caller_table_links_frame a b E C)|split].
- exists w,kb,X;exact(store_bundle_frame a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Bundle).
- split;intros i Fit;unfold gas_cell;rewrite(f_equal (@memory _ _) E:memory b=memory a);[exact(Keep i Fit)|exact(Band i Fit)]. }
split.
- exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a b E L).
- exact(transfer_fields_same a b bs tx msg fence first frame owns owns (proj1(proj1 L)) Prefix
(f_equal (@memory_globals HostMemory.HostMemory)E) (f_equal (@memaddrs 64 HostMemory.HostMemory)E)
(f_equal (@be 64 HostMemory.HostMemory)E) F). }
destruct(empty_depth_finished_dispatch raised depth finish frame msg fence v (proj1 Md) Active
(scalar_frame_access depth frame 112 Md Rec ltac:(lia) eq_refl) Link Env Empty Body)
as(dispatch & ended & rv & ToBody & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md ToBody)as Ms.
apply(Exit ended finish End).
refine(creation_dispatch_entry G frame (fun u t _=>Exit u t) _ raised dispatch ended msg key rv Ms _ _ _ _ Eval
(Exit depth dispatch Frame (conj (fun _ _ Z=>Z)(conj(conj Live Fields)(conj Fees(conj Links(conj Bag (conj (fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))) _).
- intros flag fa fb result MapA (Back & (L & F) & Fee & C & B & Words & Band) Act RunA.
destruct(creation_read_suffix start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
flag fa fb frame result Rec MapA Act RunA Owned Room Prefix L F BL LX ltac:(apply Sub;left;right;auto) Fee C B)as(Rev & Next & Ft & Ct & Bt & Kept & ReadBand).
split;[exact(fun w q Z=>Back w q (Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj (fun i Hi=>eq_trans (Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans (ReadBand i Hi) (Band i Hi))))))).
- exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Frame) Active).
- exact(conj(scalar_frame_access dispatch frame 112 Ms Rec ltac:(lia) eq_refl)
(eq_trans(f_equal(fun x=>gas_cell x frame 112)Frame)Link)).
- exact(eq_trans(f_equal(fun x=>gas_cell x msg 24)Frame)Zero).
- exact(eq_trans(f_equal(fun x=>gas_cell x msg 32)Frame)Addr).
- intros x fin value Earlier Same Name Read (Back & (L & F) & Fee & C & B & Words & Band).
pose proof(reached_trans _ _ _ _ _ _ ToBody Earlier)as At.
pose proof(reached_return_time _ _ _ _ At)as Cut;rewrite Body,Read in Cut;cbn[snd]in Cut.
assert(Source:wrapper_packet_origin start lower pre x msg packet).
{ destruct Origin as(o & l & ret & V & E & Ex & C0 & N & Hp & Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 At))))))). }
pose proof(creation_read_fee pre (or_intror(or_intror eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value key
D U P Nib Sponge Bl Arr Floor (QrR.wrapper_under_output input ctxt s0 k lower pre x msg packet D Source)
(reached_trans _ _ _ _ _ _ Root At) Room Sub BK KL LX Name Query (proj1 L) Read ltac:(lia) Fee)as Ft.
destruct(creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key frame cap
D M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Source Root At Order Cap Rec Read ltac:(lia) Room Span Sub Name Query Al Low
C B L F)as(Rev & Next & Ct & Bt & Kept & ReadBand).
split;[exact(fun w q Z=>Back w q (Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj (fun i Hi=>eq_trans (Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans (ReadBand i Hi) (Band i Hi))))))).
Qed.
End Qceo.

Module QbD0.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qaw QY Qd8 Qpj QaFE Qcf QDT QpG QaE Qri Qos Qw7 QaD Qa2 QagI QaH Q4Y Qar QaJ Qbe QaR QoJ.
Import Ast HostMemory.
Import SourceSemantics.
Import QaoL QqY QEF QhK Qjz QjI QkC Qai QbE QJ QaS QG Qaa QdL QcQ QaQ QKn QkA QB2 QiF Qam.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Lemma creation_launch_words (entry opened head:S) bs tx msg fence first (owns:word 64->N->Prop):
w2n msg+176<dimword 64 ->
message_warm_order entry msg ->
(forall a,contained_word msg 176 a ->memory opened a=memory entry a) ->
(forall i,List.In i [24;32;152;160] ->gas_cell head msg i=gas_cell opened msg i) ->
creation_placement opened msg ->(exists dst,gas_cell opened msg 32=Word dst /\owned_query 20 owns dst) ->
runtime_tables_owning head bs tx msg fence first owns ->
message_warm_order head msg /\creation_placement head msg /\
exists key,gas_cell head msg 32=Word key /\owned_query 20 owns key /\runtime_tables_owning head bs tx msg fence first owns.
Proof.
intros Fit Order Keep Words Place (dst & Name & Query) Tables.
split.
- pose proof(message_warm_order_frame entry opened msg ltac:(lia) Keep Order)as Warm.
unfold message_warm_order,load_table in *;unfold gas_cell in Words.
rewrite(Words 152 ltac:(cbn;auto)),(Words 160 ltac:(cbn;auto));exact Warm.
- pose proof(Words 32 ltac:(cbn;auto))as Target.
split;[exact(creation_placement_keep opened head msg Target Place)|].
exists dst;exact(conj(eq_trans Target Name)(conj Query Tables)).
Qed.
End QbD0.

Module QbwH.
Import QhT Qaf.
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
Import Qa8 QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaF QaO QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.

Import QaU QHa Qcs.
Import QbQ.
Import Qc5 QLm Qa0.
Import Qbf QfG QbB.
Import QbM Qe6 QbeY.

Import Qfs QdG QG1.

Import Qu4 Q6h QbvN Qb4 QdL QeE QaS Qaa QG QJ Qac Qm0.


Import Qa4Z.

Lemma returning_head_ticks {F}(s t:state 64 F) rv:
code s=guest_table ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
clock t+2<=clock s.
Proof.
intros C E.
destruct(source_work_total statement_steps driver s)as(k & K).
destruct(run_frames_trace _ _ _ _ E K)as(fin & j & Trace & _).
inversion Trace as[st Off|st y last h rest On Run Work More];subst.
- cbn[frame_guard eval initial_frames set_var set_locals locals]in Off.
rewrite FLOOKUP_UPDATE in Off;discriminate.
- exact(returning_active_ticks s t (initial_frames s) rv C E (prefix_entry s) On).
Qed.
End QbwH.

Module Qcep.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qaw QY Qd8 Qpj QaFE Qcf QDT QpG QaE Qri Qos Qw7 QaD Qa2 QagI QaH Q4Y Qar QaJ Qbe QaR QoJ.
Import Ast HostMemory.
Import SourceSemantics.
Import QaoL QqY QEF QhK QtZ Qjz QjI QkC Qai QbE QJ QaS QG Qaa QdL QcQ QaQ QKn QkA QB2 QiF Qam.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QbD0 QanN QaQn QbwH QhQ QQ Qaf QdE Qv3 QnP QSN Qis QlV QGb Qlh QaK Qc6 QbD Qaz QB2 Qdq Qik Qae QaFa QFX.

Theorem creation_reservation input ctxt s0 k cut (entry after head finish:S) rv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start cut ->evaluate(driver,head)=(Some(panSem.Return rv),finish) ->cut<=clock finish ->
w2n msg+176<=w2n packet ->
sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names head log ->
message_warm_order entry msg ->
(forall a,contained_word msg 176 a ->memory after a=memory entry a) ->
creation_placement after msg ->transfer_fields after msg tx fence child owns ->
live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head ->
ordinary_range_roots start (cut+1) ->ordinary_range_debits start (cut+1) ->
fee_links tx log head ->untouched_storage head tx fence ->
(forall i,List.In i [24;32;152;160] ->gas_cell head msg i=gas_cell after msg i) ->
history_read_limit head dir (w2n tx) ->cache_read_layout head dir ->
active_child head child ->gas_cell head child 112=Word msg ->child_message_links head child msg ->
gas_cell head child 16=Word(n2w 0) ->
ordinary_reservation_inputs cut bo arr pl rows n bs msg tx log buf dir fence first start head.
Proof.
intros D start At U P Seeds Run Paid End Base BL LX Names Warm Keep Placement Fields
((Tables & _) & Cold & _) Roots Debits (Links & Journal) Storage Words Limit Cache Active Handle Child Height.
destruct(Seeds cut (N.le_refl _))as(Setters & Auth & Transfers & _).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
pose proof(returning_head_ticks head finish rv (path_code QG.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ At) Run)as Ticks.
destruct(creation_launch_words entry after head bs tx msg fence first owns
ltac:(pose proof(w2n_lt packet);lia) Warm Keep Words Placement (proj2(proj2(proj2 Fields))) Tables)
as(Order & Place & key & Name & Query & Owned).
assert(Low:w2n bs<=w2n heap_limit).
{ destruct Tables as(hp & _ & _ & _ & _ & _ & Bound & Before & After & Fm & Mf & Top & _);lia. }
pose proof(untouched_payment_bag head bs pl rows n bo arr tx log buf msg fence first Base
(block_key_above_record bs Low) LX Names Storage Journal Cold)as Bag.
refine(conj Limit(conj Order(conj (caller_table_links_frame head (initial_frames head) eq_refl Links)
(conj Cache(conj _ (conj _ (conj _ (conj Roots Debits)))))))).
- intros ev E;unfold active_child in E,Active;rewrite Active in E;injection E as <-.
split;[exact Handle|split;[exact Child|unfold cell_nat;rewrite Height;reflexivity]].
- right;split;[exact Place|exists key,owns;exact(conj Name(conj Owned Query))].
- destruct Bag as(world & kb & X & Bundle).
refine(protected_initial_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D At Up Sp (setter_tables_next _ _ Setters) Auth (timed_transfer_sites_up start cut (cut+1) ltac:(lia) Transfers) ltac:(lia) _).
intros Root Fields2;exact(root_bundle_head head bs pl rows n bo arr tx log buf msg fence first world kb X BL LX Root Fields2 Bundle).
Qed.
End Qcep.

Module Qbql.
Import QaRf.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qaw QY Qd8 Qpj QaFE Qcf QDT QpG QaE Qri Qos Qw7 QaD Qa2 QagI QaH Q4Y Qar QaJ Qbe QaR QoJ.
Import Ast HostMemory.
Import SourceSemantics.
Import QaoL QqY QEF QhK Qjz QjI QkC Qai QbE QJ QaS QG Qaa QdL QcQ QaQ QKn QkA QB2 QiF Qam.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QbD0 QanN QaQn QbwH QhQ QQ Qaf QdE Qv3 QnP QSN Qis QlV QGb Qlh QaK Qc6 QbD Qaz QB2 Qdq Qik Qae.


Import Qcep QeC Q5n Q5o QBp QCb Qh0 Qd3 Q3E.
Import lemmas.
Local Opaque evaluate guestAst.
Import QaDz.
Import QcA.
Definition creation_prepared (after:S) msg tx log fence frame wide (post:S):=
nonce_fee tx log fence post /\transfer_fields post msg tx fence frame wide /\
(forall i,i+8<=176 ->gas_cell post msg i=gas_cell after msg i) /\
(forall w q,live_cache post w q ->live_cache after w q) /\
forall a,creation_band tx log wide a ->memory post a=memory after a.
Section Sites.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
 
Definition replay_sites_for (ready:S->Prop) msg tx log buf dir floor fence first packet stop owns (after last:S) (frame:word 64):=
let live:=QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live post ->ready post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->~settled_root_entry head ->~matched_empty_root head ->
ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start head).

Definition child_replay_sites:=replay_sites_for (fun _=>True).
End Sites.
Section Replay.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_facts:=
forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
fee_links tx log head /\untouched_storage head tx fence /\
(forall i,List.In i [24;32;152;160] ->gas_cell head msg i=gas_cell after msg i) /\
(~settled_root_entry head ->~matched_empty_root head ->
history_read_limit head dir (w2n tx) /\cache_read_layout head dir /\
active_child head frame /\gas_cell head frame 112=Word msg /\child_message_links head frame msg /\
gas_cell head frame 16=Word(n2w 0)).

Theorem creation_replay_from_heads input ctxt s0 k (entry:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start process_child_tail after ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->ordinary_range_roots start (lower+1) ->ordinary_range_debits start (lower+1) ->
w2n msg+176<=w2n packet ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall p s,reached process_child_tail after p s ->creation_journal_names s log) ->
message_warm_order entry msg ->
(forall a,contained_word msg 176 a ->memory after a=memory entry a) ->
creation_placement after msg ->transfer_fields after msg tx fence frame wide ->
creation_launch_facts ->
replay_sites_for start lower bo arr pl rows n bs ws (creation_prepared after msg tx log fence frame wide) msg tx log buf dir floor fence first packet stop wide after last frame /\
(forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
settled_root_entry head \/matched_empty_root head ->
fee_links tx log head /\untouched_storage head tx fence /\gas_cell head msg 32=gas_cell after msg 32).
Proof.
intros D Init Root U P Seeds Roots Debits Room Base BL LX Names Order Keep Place Fields Facts.
split;intros post ToPost Body Active Lp Ready head finish out Visit Run Cut Live.
all:destruct(Facts post ToPost Body Active Lp Ready head finish out Visit Run Cut Live)as(Fee & Untouched & Words & More).
2:{ intro Short;exact(conj Fee(conj Untouched(Words 32 ltac:(cbn;auto)))). }
intros NS NM;destruct(More NS NM)as(Limit & Cache & Ev & Handle & Link & Height).
pose proof(reached_trans _ _ _ _ _ _ ToPost Visit)as ToHead.
pose proof(creation_reservation input ctxt s0 k lower entry after head finish out bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide frame D)as Step.
rewrite <-Init in Step.
exact(Step (reached_trans _ _ _ _ _ _ Root ToHead) U P Seeds Run Cut Room Base BL LX (Names _ _ ToHead)
Order Keep Place Fields Live Roots Debits Fee Untouched Words Limit Cache Ev Handle Link Height).
Qed.
End Replay.
End Qbql.

Module Qco2.
Import QaRf.
Import Qco0.
Import QEu Qo8.
Import QtL QD4.
Import QKW Qxw.
Import QwU QLJ Qe8 QcQ.
Import QaGv QrY.
Import QaBq Qaw Qas Qaz.
Import QHI.
Import QMn QtC Qeq QhD Qav QdE QZ.
Import QdO.
Import QKa Qnh QmH Qs6 Qcn Qao Qah.
Import Qan.
Import QuO Qkw QdI Qep QkX QJ Qbt Qca Qh0.
Import QrP Qe2.
Import QIY Qni.
Import Qv3.
Import QnP.
Import Qaz7 Qd8.

Import Qco QhQ QLl Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiF QY QT Qca QaW QiI QU Qpj Qav Qbl Qbg QgX QaK Qak Qep QQ QaS Qd3 Qeq Qrl Qab Qai QbA Qh0 QuV QgC Qyu QJq QfC QJ QaY Qac Qag QKH Qu3 Qq7 QCb QdB Qhi QBp Qkw QdI QgL QdE QeC Qaa QaQ QFW QN QG Qc7 Qad Qbk Qbs Qdq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QFx QFq QpE Qlh.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QMF QOo Qa4 Qev QMj Qam Qaq.
Import Q3E Qceo QYd QEF QKn Q3S Qd6 Q8H Qap QdJ.
Import Qbql QaDz QadQ.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Import QcA.
Theorem creation_child_return (Post:S->Prop) input ctxt s0 k (after last:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall z,reached process_child_tail after (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached QG.entry_call start process_child_tail after ->opened_child_layout after frame ->gas_cell after frame 112=Word msg ->
mapped after ->has_word after(strlit "msg")msg ->active_child after frame ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->
lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
live_child_cache after ->transfer_fields after msg tx fence frame owns ->
w2n packet+96<=w2n stop ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n(block_key_address bs)+59<=w2n tx ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
gas_cell after msg 8=Word fence ->gas_cell after fence 152=Word(n2w 0) ->
gas_cell after msg 24=Word(n2w 0) ->creation_placement after msg ->
caller_table_links after ->payment_bag after bs pl rows n bo arr tx log buf msg fence first ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->nonce_fee tx log fence after ->
(forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live_child_cache post ->creation_prepared after msg tx log fence frame owns post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live_child_cache head ->Post finish) ->
(forall x y,state_frame y=state_frame x ->Post x ->Post y) ->
(forall x h t hp,live_child_cache x ->transfer_fields x msg tx fence frame owns ->
caller_table_links x ->payment_bag x bs pl rows n bo arr tx log buf msg fence first ->
mapped h ->state_frame h=state_frame x ->table_heap_frame h t hp hp ->
(forall k,List.In k reservoir_keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->
Done t ->Post t) ->
Post last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields
Span Nib Sponge Bl Arr Floor KeyEnd Cover EnvA EmptyA ZeroA Placement Links Bag BK KL FeeA PreparedSites PostFrame Matched.
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live_child_cache post ->creation_prepared after msg tx log fence frame owns post ->Post last).
{ intros post To Ev Ac Live Ready.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_post_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Post input ctxt s0 k post last frame D Init U P Seeds Geo O (fun z R=>JournalAt z (reached_trans _ _ _ _ _ _ To R)) (reached_trans _ _ _ _ _ _ Root To)
Cut Ac Owned Room Ev Live (proj1(proj2 Ready)) PostFrame (PreparedSites post To Ev Ac Live Ready)). }
pose proof Geo as(BL & LB & BA & AX & AF).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
assert(KeepFee:forall x y,live_child_cache x ->memory_globals y=memory_globals x ->
memaddrs y=memaddrs x ->be y=be x ->nonce_fee tx log fence x ->nonce_fee tx log fence y).
{ intros x y L Eq Dm B (F & St);exact(same_journal bs msg tx log fence first owns ltac:(lia) x y
(proj1(proj1 L)) Fence Eq Dm B F St). }
destruct(saved_child_preparation_path after last (ValWord frame)msg(proj1 Ma) Named Run)as[Skip|(raised & depth & finish & v & Prep & To & Eq & Body & Result)].
- destruct Skip as(post & At & Same & Normal).
apply(Prepared post At Normal).
+ unfold active_child;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+ exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post Owned Room Ma Same (reached_domain _ _ _ _ At)
(Qbg.reached_byte_order _ _ _ _ At) Initial).
+ split;[exact(KeepFee after post Initial Same (reached_domain _ _ _ _ At)
(Qbg.reached_byte_order _ _ _ _ At) FeeA)|].
split.
2:{ split;[intros i _;unfold gas_cell;now rewrite(f_equal fst Same:memory post=memory after)|].
split;[|intros a _;now rewrite(f_equal fst Same:memory post=memory after)].
intros w q Z;exact(live_cache_same post after w q Z (eq_sym Same)
(eq_sym(reached_domain _ _ _ _ At))(eq_sym(Qbg.reached_byte_order _ _ _ _ At))). }
exact(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post frame Initial Same (reached_domain _ _ _ _ At)
(Qbg.reached_byte_order _ _ _ _ At) Fields).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(reached_domain _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(reached_return_time _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as RootDepth.
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
destruct Layout0 as(_ & _ & rec & NameRec & Gap).
destruct(reached_depth_record_order start depth (proj1 M0) RootDepth)as(_ & current & NameCur & Bound).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem0.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl0.
rewrite Gl0,NameRec in NameCur;injection NameCur as <-.
assert(AtDepth:wrapper_packet_origin start lower depth_prepare depth msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ Earlier Depth))))))). }
assert(BagD:payment_bag depth bs pl rows n bo arr tx log buf msg fence first).
{ destruct Bag as(w & kb & X & Old);exists w,kb,X.
exact(store_operand after depth bs pl rows n bo arr tx log buf msg fence first w kb X BL ltac:(lia)
(conj Gl0(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq)))) Old). }
assert(Gf0:(forall w q,live_cache finish w q ->live_cache depth w q) /\
(live_child_cache finish /\transfer_fields finish msg tx fence frame owns) /\
nonce_fee tx log fence finish /\caller_table_links finish /\payment_bag finish bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->gas_cell finish msg i=gas_cell depth msg i) /\
forall a,creation_band tx log owns a ->memory finish a=memory depth a).
{ pose proof(creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
depth finish raised v frame (w2n rec) D)as Step.
rewrite <-Init in Step.
refine(Step M0 U P Nib Sponge Bl Arr Floor BL ltac:(lia) KeyEnd AtDepth RootDepth Bound _ Rec Body ltac:(lia) Room Span Cover
_ _ _ _ _ BK KL (KeepFee after depth Initial Eq Dom Byte FeeA) (caller_table_links_data after depth Eq Dom Byte Links) BagD
(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after depth Owned Room Ma Eq Dom Byte Initial)
(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after depth frame Initial Eq Dom Byte Fields)).
- destruct Rec as(_ & High & _);change(w2n frame+280<=2965299200)in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold active_child;now rewrite Gl0.
- unfold gas_cell;now rewrite Mem0.
- unfold gas_cell;now rewrite Mem0.
- unfold gas_cell;now rewrite Mem0.
- exact(creation_placement_keep after depth msg ltac:(unfold gas_cell;now rewrite Mem0) Placement). }
destruct Gf0 as(Back & (Gf & Ff) & FeeF & LinksF & BagF & BankF & BandF).
assert(Live:active_child finish frame).
{ unfold active_child;rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+ destruct Result as(handler & done & Entry & Same & Handler & End & Msg & SavedBank & Snap).
pose proof(reached_return_time _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(PostFrame done last End).
assert(N:has_word handler(strlit "msg")msg)by(unfold has_word;rewrite Msg;exact Named).
assert(L:active_child handler frame)by(unfold active_child;rewrite(f_equal (@globals _ _) Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish handler Same Gf)as Current.
destruct(classic(snapshot_matches handler))as[Yes|No].
* destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
pose proof(reached_trans _ _ _ _ _ _ Root Entry)as AtHandler.
assert(TimeH:lower<=clock handler)by(pose proof(evaluate_clock _ _ _ _ Handler);lia).
assert(Base:base_addr start=n2w sourceBase)by(rewrite Init;exact(declaration_base _ _ _ D)).
assert(Saved:saved_reservoir handler handler msg).
{ destruct SavedBank as(bank & Local & Cell);exists bank;split;[exact Local|].
change(gas_cell(state_frame handler)msg 48=Word bank);rewrite Same.
change(gas_cell finish msg 48=Word bank);rewrite (BankF 48 ltac:(lia)).
unfold gas_cell;rewrite Mem0;exact Cell. }
pose proof(proj1(proj1 Current))as(hp & os & fs & ws0 & Ptr & Al & Max & _).
destruct(matched_reservoir_heap start handler done lower frame msg _ hp
M Base Up Sp AtHandler TimeH Rec L N Yes Handler Saved Ptr Al Max)as(Framed & Keeps).
exact(Matched finish handler done hp Gf Ff LinksF BagF (path_mapped _ _ _ _ M AtHandler) Same Framed Keeps
(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet
M Base Up Sp AtHandler TimeH Rec L N Yes Handler (proj2(proj2 Current)))).
* assert(Auth:~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0))).
{ intros(te & Env & Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.

assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & Fit & EndHeap & _).
change(w2n h<=scratchStart)in Max.
rewrite <-Gl;refine(empty_depth_keeps_journal depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia) _ _ Body _);
[rewrite Gl;exact Active|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|reflexivity]. }
exfalso;apply Auth;exists fence;exact(conj EnvA EmptyA).
+ destruct Result as(post & At & Same & Normal).
apply(Prepared post At Normal).
* unfold active_child;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post Owned Room (mapped_preserved _ _ _ _ Body Md) Same);[rewrite Df,Dom;exact(reached_domain _ _ _ _ At)|
rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Gf].
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
split.
{ refine(KeepFee finish post Gf Same _ _ FeeF).
- rewrite Df,Dom;exact(reached_domain _ _ _ _ At).
- rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At). }
split.
2:{ split.
2:{ split;[|intros a W;rewrite(f_equal fst Same:memory post=memory finish),(BandF a W);now rewrite Mem0].
intros w q Z;refine(live_cache_same depth after w q (Back w q _) (eq_sym Eq) (eq_sym Dom) (eq_sym Byte)).
refine(live_cache_same post finish w q Z (eq_sym Same) _ _).
- rewrite Df,Dom;exact(eq_sym(reached_domain _ _ _ _ At)).
- rewrite Bf,Byte;exact(eq_sym(Qbg.reached_byte_order _ _ _ _ At)). }
intros i Fit;transitivity (gas_cell finish msg i);[unfold gas_cell;now rewrite(f_equal fst Same:memory post=memory finish)|].
rewrite(BankF i Fit);unfold gas_cell;now rewrite Mem0. }
refine(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post frame Gf Same _ _ Ff).
-- rewrite Df,Dom;exact(reached_domain _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At).
Qed.
End Tail.
End Qco2.

Module Qba5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbf QbM Qb4 QbB QaS QdL QaO QJ Qac QN QaF QhT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qm0.
 
Theorem terminal_history {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,state_frame y=state_frame x ->Live x ->Live y) ->
(forall x y:state 64 F,state_frame y=state_frame x ->Result x ->Result y) ->
Live s ->
(forall x y j,(exists pre,Qb4.driver_prefix s pre /\live_history Live s pre /\enters_loop frame_guard pre=true /\x=dec_clock pre) ->reached driver s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->
source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->Live x ->
(eval y frame_guard=Some(ValWord(n2w 0)) ->Result y) /\(enters_loop frame_guard y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 Step Run Time;destruct(source_work_total statement_steps driver s)as(k & W).
destruct(run_frames_trace s t rv k Run W)as(fin & j & Trace & End & _);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->Qb4.driver_prefix s u ->live_history Live s u ->reached driver s frame_loop u ->(eval u frame_guard=Some(ValWord(n2w 0)) ->Result u) ->(enters_loop frame_guard u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix History At Before More;[exact(Before Off)|].
destruct(frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step (dec_clock x)y j' (ex_intro _ x(conj Prefix(conj History(conj On eq_refl)))) Inside Iter Cost ltac:(lia) (Lf x (dec_clock x) eq_refl (More On)))as(R & L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|exact(history_next Live s x y History Prefix On Iter (More On) L)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter (or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace (prefix_entry s) (history_entry Live s) (reaches_frame_loop s));[cbn[initial_frames frame_guard eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;discriminate|intros _;exact(Lf s (initial_frames s) eq_refl L0)].
Qed.
End Qba5.

Module QaNB.
Import QaYv QazF Qaa3.
Import QU QN.
Import QaU Qbf QJ Qab.
Import Qfd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiF Qah Q5o Qu4 QbL QaK QQ QaS QaO QeI Qac Quf QwX Qlj Q5n QdB Qhi QDI QN QaF Qad Qbk Qdq.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qau8 Qb4 QdL QbB QbM Qmk Qc5 QiO QaB Qcu Qaa Qaf Qac Qae Qaq QaF QaO.
Import Qm0.
Import HostMemory.
Import Q3E QpE QnP Qiq QFx.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaCs.

Import Qba5 Qaq1 Qcj Qfs Qg1 QjL Q9l QaJ2 QXr Qe6.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):

evaluate(frame_step_select,before_selection(dec_clock x))=(None,a) ->
evaluate(Qg1.epilogue_call,a)=(None,ep) ->
evaluate(child_arm,ep)=(None,b) ->
eval (leave_local(dec_clock x)b(strlit "done"))frame_guard=eval x frame_guard.
Proof.
intros Sel Epi Arm.
pose proof(keeps_local_sound(strlit "go") (frame_step_select,before_selection(dec_clock x)) ltac:(vm_compute;reflexivity) _ _ Sel (or_introl eq_refl))as K1.
pose proof(keeps_local_sound(strlit "go") (Qg1.epilogue_call,a) ltac:(vm_compute;reflexivity) _ _ Epi (or_introl eq_refl))as K2.
pose proof(keeps_local_sound(strlit "go") (child_arm,ep) ltac:(vm_compute;reflexivity) _ _ Arm (or_introl eq_refl))as K3.
set(y:=leave_local(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,leave_local;cbn [set_locals locals];rewrite res_var_lookup;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(set_var_key(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go") ltac:(discriminate)). }
assert(Guard:eval y frame_guard=eval x frame_guard)by(unfold frame_guard;cbn[eval];now rewrite G).
exact Guard.
Qed.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



 
Definition terminal_sites (s:S)(Result:S->Prop):=
forall pre a b ep,Qb4.driver_prefix s pre ->live_history G s pre ->
enters_loop frame_guard pre=true ->lower+1<=clock pre ->G pre ->
reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
state_frame a=state_frame pre ->G a ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->evaluate(Qg1.epilogue_call,a)=(None,ep) ->
evaluate(root_finish,ep)=(None,b) ->Result b.

Theorem ordinary_terminal (s t:S) rv (Result:S->Prop):
mapped s ->G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
(forall x y,state_frame y=state_frame x ->Result x ->Result y) ->
terminal_sites s Result ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros M Init (Finish & Other) Gf Last Run Time.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
apply(terminal_history G Result s t rv lower Lf Gf Init);[|exact Run|exact Time].
intros x y j (pre & Prefix & History & On0 & ->) At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(frame_loop_enter _ On0)as(w & _ & _ & Pos);lia. }
destruct(history_iteration_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & Sel & Done0 & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
- assert(Origin:payment_origin G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj Frame History))))).
split.
+ intro Off.
destruct(finish_branches_root mid fin Done0 End)as(ep & _ & Epi & [(_ & Root)|(_ & _ & Arm)]).
* eapply(Gf fin);[reflexivity|].
exact(Last pre mid fin ep Prefix History On0 Above (Lf (dec_clock pre) pre eq_refl Before) Site Done0 Frame (Lf _ _ Frame Before) End Cut Epi Root).
* rewrite(child_guard_unchanged pre mid ep fin Sel Epi Arm)in Off.
destruct(frame_loop_enter _ On0)as(w & Test & NZ & _);rewrite Off in Test;injection Test as <-;contradiction NZ;reflexivity.
+ destruct(Finish _ _ Site Done0 End Cut Origin (Lf _ _ Frame Before))as[(Stop & Z)|Next].
* intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word (dec_clock pre) fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
* intros _;eapply(Lf fin);[reflexivity|exact Next].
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
split;[|intros _;eapply(Lf out);[reflexivity|exact Next]].
intro Off.
set(z:=leave_dispatch(dec_clock pre)out pc)in *.
assert(Go:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals pre)(strlit "go")).
{ unfold z,leave_dispatch.
do 3(rewrite leave_go by discriminate).
rewrite(framed_h_sound (strlit "go") frame_dispatch_call eq_refl _ _ _ Body Logic.I).
unfold a;cbn[frame_call_state before_selection set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Guard:eval z frame_guard=eval pre frame_guard)by(unfold frame_guard;cbn[eval];now rewrite Go).

destruct(frame_loop_enter _ On0)as(w & Test & NZ & _);rewrite Guard,Test in Off;injection Off as ->;contradiction NZ;reflexivity.
Qed.
End Driver.
End QaNB.

Module QdyZ.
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
Import Qkz QcA QkH Qh6 QakR Qiz QEZ Qas QvM QpG QyY QaE QbK QkB QY7 QnI Qqu Qaga Qhl QaQ Qam Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QEF Qsq QVH Qaz QzG QbMN Qg1 QaBR Qdq QiF Qd8 QaGw QQ.

 
Lemma terminal_bag (a:S) bs pl rows n bo arr tx log buf msg fence first frames:
w2n bs<=w2n(block_key_address bs) ->w2n bs<=w2n log ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
payment_bag a bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Low Before (Cache0 & Loc & _ & address & lo & prior & Min & R & Fl & Gap).
assert(Empty:storage_head bs pl rows n bo arr tx log buf msg fence first a []).
{ split;[exact Cache0|split;[exact Loc|split]].
- intros _ w i C p r I;contradiction.
- exists address,lo,prior;split;[exact Min|split;[exact R|split;[exact Fl|]]].
intros hp q H Ready Reg b k c l [(Res & p & r & I & _)|Live] Seg;[contradiction|].
exact(Gap hp q H Ready Reg b k c l(or_intror Live) Seg). }
destruct Cache0 as(world & item & Gaps & Place & Cache & Group).
assert(Apart:cache_key_apart world item bs).
{ pose proof(cache_slot_below_block a world bs item Cache Place).
intros p len [(-> & ->)|Seg];unfold segment_apart;[lia|].
destruct(Gaps p len Seg)as([L|L] & _);lia. }
exists world,(block_key_address bs),(chain_regions a []).
refine(store_bundle_entry a bs pl rows n bo arr tx log buf msg fence first [] world item _ Empty _ _ Before _).
- eexists;split;[exact Group|intros p r I;contradiction].
- eexists;split;[exact Group|intros p r I;contradiction].
- refine(cache_owned_return a world item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros p len T;specialize(Apart p len T);unfold segment_apart in *;lia.
Qed.

Lemma terminal_restore_input (a ep:S) bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped a ->w2n bs<=w2n(block_key_address bs) ->creation_journal_bounds bs tx log bo arr floor ->
caller_table_links a ->storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(Qg1.epilogue_call,a)=(None,ep) ->
creation_restore_input bs pl rows n bo arr tx log buf msg fence first ep.
Proof.
intros M Low Bounds Links Head Run.
split;[exact(proj1(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Bounds Links Head Run))|].
destruct(terminal_bag a bs pl rows n bo arr tx log buf msg fence first frames Low ltac:(pose proof(proj1 Bounds);lia) Head)
as(ws & kb & X & Bundle).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X a Bundle)as(stamp & Pin).
pose proof(epilogue_bundle stamp a ep bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Run Pin)as Post.
exists ws,kb,X;exact(proj1(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp ep Post)).
Qed.
End QdyZ.

Module Qbcz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiF Qah Q5o Qu4 QbL QaK QQ QaS QaO QeI Qac Quf QwX Qlj Q5n QdB Qhi QDI QN QaF Qad Qbk Qdq.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import HostMemory.
Import Qabk Qajn Qaz8 QdyZ Qd8 Qqu Qg1 QpZ QaBR QaE QY QaGw Qaz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qaw QiF QcA QaeL Qh6 Qdd QmN QaJ2 Qas Qd8 QKL Qr1 QbM Qak QeE QaE Qb4 QbB QQ QaS QdL Qab QJ Qac QkB Q6Q Qm0 QqY QbRZ Qqu QbMO QDI QN QG Qad Qdq.
Import Qg1 QaHW.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qa1P Qc6 Qaq Qps Quf QQx QY QY9 QdB QeI.

Import QaQj Qbl Qaw Qas.
Import QaTh.
Import Qis QaBp Qayi Qq6 QagI.
Import Qbep QVz QBt QJ Qan.
Import QaK QagP.
Section Driver.
Variables (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Local Abbreviation Data:=(root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Geo:creation_journal_bounds bs tx log bo arr floor.
Lemma terminal_root_finish (s t:S):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(root_finish,s)=(None,t) ->Data s ->Data t.
Proof.
intros M Owned Room Run (Live & Reg & key & wide & Cell & Tables & Query);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(run_keeps_key k (fun _=>false) _ (root_finish,s)(proj1 M) Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(root_restore_memory _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }

split.
- refine(restore_input_heap _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s t hp hp Heap _ Live).
intros k [<-|[<-|[<-|[<-|[]]]]];apply Keys;reflexivity.
- split.
+ refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap _ _);apply Keys;reflexivity.
+ exists key,wide;split;[unfold gas_cell;now rewrite Mem|split;[|exact Query]].
destruct Heap as[H T Align Size BG TG D B Older].
exact(reserved_tables_across_older_frame s t bs tx msg fence first _ _ wide Tables H T Align Size BG TG D B Older).
Qed.

Lemma terminal_target (x ep:S) frames:
mapped x ->caller_table_links x ->storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(Qg1.epilogue_call,x)=(None,ep) ->
gas_cell ep msg 32=gas_cell x msg 32.
Proof.
intros M Links H Run;pose proof Geo as Bounds.
destruct(epilogue_exit x ep (proj1 M) Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ unfold gas_cell;now rewrite(f_equal (@memory _ _)Eq:memory ep=memory x). }
destruct H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
pose proof(rollback_live_frame x e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))as Live.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Fe Links) Bounds Live W)as(_ & _ & High & _ & Groups).
pose proof(journal_message_words e last bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first
Live Groups 32 ltac:(lia))as K.
unfold gas_cell in K|-*.
rewrite (f_equal (@memory _ _)Fl:memory ep=memory last),K,(f_equal (@memory _ _)Fe:memory e=memory x);reflexivity.
Qed.

Lemma terminal_epilogue (a ep:S) frames:
mapped a ->w2n bs<=w2n(block_key_address bs) ->caller_table_links a ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(Qg1.epilogue_call,a)=(None,ep) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->history_read_limit a dir (w2n tx) ->
registered_heap a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
install_key bs msg tx fence first a ->Data ep.
Proof.
intros M Low Links Storage Run Cover Room Keep RegA (key & wide & Cell & R & Q).
pose proof(terminal_target a ep frames M Links Storage Run)as Eq.
assert(Reg:registered_heap ep bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
{ pose proof Storage as(_ & _ & _ & address & lo & prior & Min & State & Floor & Gap).
assert(Active:floored_live a bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)).
{ exists prior;split;[exact State|intros p T;exact(N.le_trans _ _ _ Min (Floor p T))]. }
exact(history_epilogue_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room M Links Geo Storage Run
(history_replays_from_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep
(fun b len K=>Cover b len(or_introl K))
(frozen_replay_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address M Links Geo Active (proj2 RegA) Keep)) RegA). }
split;[exact(terminal_restore_input a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Low Geo Links Storage Run)|].
split;[exact Reg|exists key,wide;split;[exact(eq_trans Eq Cell)|split;[|exact Q]]].
exact(proj2(proj2(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Geo Links Storage Run)) wide R).
Qed.
End Driver.
End Qbcz.

Module Qap6.
Import QaYv QazF Qaa3.
Import QU QN.
Import QaU Qbf QJ Qab.
Import Qfd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiF Qah Q5o Qu4 QbL QaK QQ QaS QaO QeI Qac Quf QwX Qlj Q5n QdB Qhi QDI QN QaF Qad Qbk Qdq.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qau8 Qb4 QdL QbB QbM Qmk Qc5 QiO QaB Qcu Qaa Qaf Qac Qae Qaq QaF QaO.
Import Qm0.
Import HostMemory.
Import Q3E QpE QnP Qiq QFx.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaCs.

Import Qba5 Qaq1 Qcj Qfs Qg1 QjL Q9l QaJ2 QXr Qe6.

Import QaNB Qbcz Qabk Qajn Qaz8 QatW Qrx Qsj Qqu Qqm Qps QqY QaD5 QE2 Qas Qaw Qbl Qd8 Qaz QY Qdo Qdm.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.




Local Abbreviation Data:=(root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:creation_journal_bounds bs tx log bo arr floor.

Lemma root_return_frame (s t:S):state_frame t=state_frame s ->Data s ->Data t.
Proof.
intros Frame (Pre & R & key & wide & Cell & T & Query).
split;[exact(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s t Frame Pre)|split].
- exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exists key,wide;split;[unfold gas_cell;now rewrite(f_equal (@memory _ _)Frame:memory t=memory s)|].
exact(conj(runtime_tables_frame s t bs tx msg fence first wide Frame T)Query).
Qed.

Definition last_target (s:S):=
forall pre a b ep,Qb4.driver_prefix s pre ->live_history G s pre ->
enters_loop frame_guard pre=true ->lower+1<=clock pre ->G pre ->
reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
state_frame a=state_frame pre ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->evaluate(Qg1.epilogue_call,a)=(None,ep) ->
evaluate(root_finish,ep)=(None,b) ->
exists key,gas_cell s msg 32=panSem.Word key /\gas_cell pre msg 32=panSem.Word key.

Lemma terminal_from_heads (s:S):
mapped s ->w2n bs<=w2n(block_key_address bs) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
last_target s ->
terminal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s Data.
Proof.
intros M Low Base (Heads & _) Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq Ga E Cut Epi Root.
destruct(Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq E Cut Epi Root)as(key & HeadWord & Now).
destruct(Heads pre Hist On Tick)as(Active & Storage & Query & sel & Cover & Clear & Incl).
pose proof Active as(((ev & rec & tail & root & stack & X & Nest & Spill & _) & _) & _ & _ & Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_ & _ & _ & _ & _ & _ & Caller & _).
pose proof(proj1 X)as(EvHead & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
pose proof(path_mapped _ _ _ _ M At)as Ma.
refine(terminal_root_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo
ep b (mapped_preserved _ _ _ _ Epi Ma) Owned Room Root _).
refine(terminal_epilogue bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo
a ep ((ev,rec)::tail) Ma Low (caller_table_links_frame pre a Eq Caller)
(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))
Epi Base Room (history_limit_same pre a dir (w2n tx) Eq (covered_limit _ _ _ _ _ Cover)) (proj1 Ga) _).
exists key,owns;split;[unfold gas_cell;now rewrite(f_equal (@memory _ _)Eq:memory a=memory pre)|].
exact(conj(proj1(proj1 Ga))(Query key HeadWord)).
Qed.

Theorem active_root_data (s t:S) rv:
mapped s ->w2n bs<=w2n(block_key_address bs) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
last_target s ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Data t.
Proof.
intros M Low Base Live Sites Heads Key Run Cut.
exact(ordinary_terminal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
s t rv Data M Live Sites root_return_frame (terminal_from_heads s M Low Base Heads Key) Run Cut).
Qed.
End Driver.
End Qap6.

Module QcEv.
Import QZ.
Import QaYv QazF Qaa3.
Import QU QN.
Import QaU Qbf QJ Qab.
Import Qfd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiF Qah Q5o Qu4 QbL QaK QQ QaS QaO QeI Qac Quf QwX Qlj Q5n QdB Qhi QDI QN QaF Qad Qbk Qdq.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qau8 Qb4 QdL QbB QbM Qmk Qc5 QiO QaB Qcu Qaa Qaf Qac Qae Qaq QaF QaO.
Import Qm0.
Import HostMemory.
Import Q3E QpE QnP Qiq QFx.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaCs.

Import Qba5 Qaq1 Qcj Qfs Qg1 QjL Q9l QaJ2 QXr Qe6.

Import QaNB Qabk Qajn Qaz8 QatW Qrx Qsj Qqu Qqm Qps QqY QaD5 QE2 Qas Qaw Qbl Qd8 Qaz QY Qdo Qdm.
Import Qap6 Qbcz Qaq QpZ Qah.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.




Local Abbreviation Data:=(root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:creation_journal_bounds bs tx log bo arr floor.

Theorem initial_root_data (s t:S) rv:
mapped s ->Data s ->(~settled_root_entry s ->~matched_empty_root s ->Data t) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->Data t.
Proof.
intros M Initial Sites Run.
pose proof(root_return_frame bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Geo)as Same.
destruct(source_work_total statement_steps driver s)as(k & Work).
destruct(classic(settled_root_entry s))as[Stopped|More].
{ destruct(proj2(finished_root_result s t rv k M Stopped Run Work))as[E|(ep & fin & E & Root & Back)].
- exact(Same s t E Initial).
- assert(Me:mapped ep)by(change(mapped(state_frame ep));now rewrite E).
exact(Same fin t Back(terminal_root_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo ep fin Me Owned Room Root (Same s ep E Initial))). }
destruct(classic(matched_empty_root s))as[Ready|Other].
2:exact(Sites More Other).
refine(proj2(matched_empty_root_driver s t rv k Data M Ready Run Work Same _ _ Initial)).
- intros x y Mx Root;exact(terminal_root_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo x y Mx Owned Room Root).
- intros en last err v Eq Arg Body (Pre & Re & key & wide & Cell & Tables & Query).
destruct Ready as(ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact M).
assert(A:active_child en ev)by(change(active_child(state_frame en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(state_frame en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal (@globals _ _) Eq:globals en=globals s);exact Cur).
destruct(exception_catalog_footprint en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _ & _ & _ & MF & FH & _);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }

split.
+ refine(restore_input_heap _ _ _ _ _ _ _ _ _ _ _ _ _ Geo en last hp hp Frame _ Pre).
intros name Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key name helpers _ (exception_fn,en)(proj1 Me) _ _ _ Body);destruct Member as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity.
+ split.
* refine(registered_table_heap_frame en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
* exists key,wide;split;[unfold gas_cell;rewrite Words by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia);exact Cell|split;[|exact Query]].
destruct Frame as[H T Align Size BG TG X Y Older].
exact(reserved_tables_across_older_frame en last bs tx msg fence first _ _ wide Tables H T Align Size BG TG X Y Older).
Qed.
End Driver.
End QcEv.

Module QcEw.
Import Qik.
Import QiF QaT4.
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
Import panLang.
Import QbG QY QaK QdL QcQ QabO Qqm QrU QqS QeS QN Qam QbD.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QaSd.
Import Q3E.
Import Qbl Qaw.
Import QaFf QFn QnY.
Import Q1Z.
Import QO5.
Import QY9.
Import QOn.
Import Qiz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QkC QnJ QtH QgR Qas Qc6 QjL Qg1 QU Qd8 QpT Qap QaU Qbf QbM QaK QCx QbB QQ QaS QdL Qai QeI Qjz QjI QhK QJ Qag QUE QZO QMs QDd Quf QHU Qps Qm0 QPU QIN QKX QZZ Q1Y QSL Qqm QrU QqS QdB QdE QeS QaQ QN Qkd QG QbD Qaz Qdq.
Import QUL Qol QQK.
Import QoT QME.
Import QhQ QqY QOg.
Import QKo Q1r QNM Qae Qak QCQ QrB Qt9 Qb4 Qab.
Import QT QaH QOb QMA Q4C Q2t Q4n QKp Q12 QO6 QaE.
Import QQe Q4R QeE.
Import QrA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QSN QaD5 QnP QFn.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QZg QX7 QXP QXV QrR QdJ.
Import Qaq1 QSt QkA Qdf Qar QpE Qis QaCs QatW Q5o Q5n Qsj.
Import QaYx QNz QTz QlV QaQm.
Import QanN QcEv Qap6 Qabk Qiz.
Section Driver.
Variables (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Local Abbreviation GW start wide:=(QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).

Local Abbreviation Data:=(root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem reserved_root_data input ctxt s0 k (s t:S) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->under_output start driver s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->w2n(block_key_address bs)+64<=w2n arr+128 ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(~settled_root_entry s ->~matched_empty_root s ->ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start s) ->
(forall wide:word 64->N->Prop,
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->
(settled_root_entry s \/matched_empty_root s ->Data s) ->
Data t.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites Before.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(settled_root_entry s \/matched_empty_root s))as[Early|Later].
{ refine(initial_root_data bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Room Bounds s t rv Map (Before Early) _ Run).
intros A B;exfalso;tauto. }
assert(A:~settled_root_entry s)by tauto.
assert(B:~matched_empty_root s)by tauto.
assert(BKey:w2n bs<=w2n(block_key_address bs)).
{ pose proof(proj1(proj1 Live))as(hcap & _ & _ & _ & _ & _ & Cap & Bl & Tr & Fm & Mf & End & _).
pose proof(block_key_above_record bs ltac:(lia));lia. }
destruct(reserved_active_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut (Init A B))
as(wide & Incl & Base & W & Heads).
assert(Key:last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s).
{ intros pre a b ep Prefix Hist On Tick Pre AtA Done0 Eq E Cut0 Epi Root.
destruct(proj1 Heads pre Hist On Tick)as((_ & _ & (_ & WordAt) & _) & _).
destruct(Init A B)as(_ & _ & _ & _ & _ & Dest & _).
destruct Dest as[(key & _ & _ & Field)|(_ & key & w & Field & _)];
exists key;exact(conj Field(eq_trans WordAt Field)). }
destruct(active_root_data start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Base _ _ (or_intror(conj eq_refl eq_refl))) Room Bounds s t rv Map BKey Base W (Sites wide Base Heads) Heads
Key Run Cut)as(Undo & (Tables & Reg) & Install).
exact(conj Undo(conj(conj(runtime_subset t bs tx msg fence first owns wide Tables Incl)Reg)Install)).
Qed.
End Driver.
End QcEw.

Module QcEx.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8H QbP QjH QaCi Qas QY QT QU Qaeh Qd8 QIM Qayz QajZ Qhv Qap Qak QaE QaL QQ Qcv QcU Qbh Qab Qai Qacc QlQ QJ QaRb QaYn Qwa QLc QaE8 Qarc Qsq QYd QyD QgL Qaa QN Qhr QG Qaz Qdq.
Import QNl.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QH5 QzG.
Import Qbtf.
Import Qbtk QbwG.
Import QgX Qad Qhi QiF.
Import Qaw Qas QY QT QU QOX Qd8 QIM Qa2c Q0S Qa3n Qav Qbl Qap QZ Qak QaE QQ QaS8 QwU Qab Qai Qacc Qa7l QcQ QJ QaY Qac Qag QO4 QaCU QyD Qa59 QdB QEN QaAr QgL Qhu Qafe Qao3 Qaa QaQ Qam Qkd QG Qaz QdJ.
Import QaL QcU Qcv.
Import Qv3 QZM Qa85 Qbk QpZ QKn.

Import QaDz Q2b.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Theorem marked_nonce_fee input ctxt s0 k lower (entry s t:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->owns b size) ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
QgL.wrapper_packet_origin start lower creation_body entry msg packet ->
reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->
creation_journal_names entry log ->
let call:=discard_call(strlit "increment_nonce")[Var Local(strlit "target")] in
reached creation_body entry call s ->lower<=clock t ->
marked_creation_target s bs tx msg fence first owns ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
evaluate(call,s)=(None,t) ->nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect (Lo & End & Hi & Tx & Lim) BK KL Origin Root Room Names
call At Time ((arg & LocalKey & Cell) & (key & extra & Target & Gr & Operand) & Cold) R Ev Fee.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as M.
rewrite Target in Cell;injection Cell as <-.
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & Enter & Execute & Shape & ->).
pose proof Enter as(args & Actual & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock s))in *;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet))by(exact(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Gr (proj2 R)))).
assert(Visit:reached Qcv.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).

change(lower<=clock fin)in Time.
assert(Sub:forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->wide b size)
by(intros b size B;left;exact(Protect b size B)).
refine(nonce_fee_frame _ _ _ fin (set_locals(locals s)fin) eq_refl _).
refine(nonce_fee_run bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) wide en fin v M Execute
(conj Cold (conj Ren (nonce_fee_frame _ _ _ s en eq_refl Fee))) _ Room _ ltac:(lia) _ _).
- apply Sub;right;auto.
- apply Sub;left;right;auto.
- intros u z value GAt Arg (C & Reg & Fees) Run.
pose proof(reached_trans _ _ _ _ _ _ Visit GAt)as Inner.
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as Path.
pose proof(reached_return_time _ _ _ _ GAt)as T;rewrite Execute,Run in T;cbn[snd]in T.
assert(O:QgL.wrapper_packet_origin start lower (function_body guestFn_get_account) u msg packet).
{ destruct Origin as(o & l & ret & V & E & Ex & Cut & N & Hp & Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj Cut(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Inner))))))). }
destruct(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide (fun _=>False) u z value key
D U P Nib Sponge Bl Arr Floor O Path Run ltac:(lia) Room ltac:(intros;contradiction) Sub ltac:(intros;contradiction)
(Arg key Addr) Operand Reg C)as(C1 & R1 & _).
refine(conj C1(conj R1 (getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide u z value key
D U P Nib Sponge Bl Arr Floor _ Path Room Sub BK KL ltac:(lia) (Arg key Addr) Operand Reg Run ltac:(lia) Fees))).
destruct O as(o & l & ret & V & E & Ex & Cut & N & Hp & Earlier);exists o,l,ret.
pose proof(evaluate_clock _ _ _ _ Ex)as Bound;change(clock ret<=clock o-1)in Bound.
refine(conj V(conj E(conj eq_refl(conj _ (conj N(conj Hp Earlier))))));lia.
- intros u z value CAt Arg (C & Reg & Fees) Run.
pose proof(reached_trans _ _ _ _ _ _ Visit CAt)as Inner.
pose proof(creation_journal_reached creation_body entry _ u log (proj1 Me) ltac:(split;reflexivity) Inner Names)as N.
pose proof(proj1 Reg)as(h & os & fs & warmRows & Ptr & _).
exact(proj2(proj2(commit_journal u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key value
(path_mapped _ _ _ _ Me Inner) (Arg key Addr) Operand Sub Room Lo ltac:(lia) ltac:(lia) ltac:(lia) N Reg
(conj (proj1 C) (ex_intro _ h (conj Ptr (account_row_at_heap u bs tx msg fence first wide fence h (proj1 Reg) Ptr (proj2 C))))) Run Fees))).
Qed.
End QcEx.

Module QcZE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import Qdp Qaw QiF QbP QaA Qas QY QT QU QIM Q7C Qbl QQ QpZ Qacc QlQ Qac Qag QaGh QdB Qhi Qhu QaQ QN Qar QaJ Qbe QaR Qau Qdq.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Import HostMemory.
Import QaDz QbM5 QaE.
Theorem fee_mark_body(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
deployable_key_region s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof.
intros regular reg Base M (Tables & Cat)(key & extra & Local & Group & Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h & old & fresh & warm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh spec Tx Member)as(pre & stored & post & Rows & (Slot & _)).
change(evaluate(Seq(mark_read_call 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence (mark_read_call 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid & Mark & Tail);apply return_zero_state in Tail;subst t.
destruct(returning_mark_read s mid 56 "addr" tx (table_address stored)key(proj1 M)Ts Slot Local Mark)
as(en & fin & value & Dst & K & V & Entry & E & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Cell:gas_cell en tx 56=Word(table_address stored)).
{ change(gas_cell(state_frame en)tx 56=Word(table_address stored));rewrite Entry;exact(proj2 Slot). }
intro Links.
assert(G:runtime_tables_owning en bs tx msg fence first wide).
{ exact(proj1(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
destruct(nonce_fee_frame _ _ _ s en Entry Links)as((L & J) & St).
apply(nonce_fee_frame _ _ _ fin (empty_locals mid) Exit).
destruct(mark_keeps_rollback en fin bs tx msg fence first wide log (Some false) spec (table_address stored) key (n2w 1) value G
Member ltac:(cbn;tauto) Cell Me Dst K V E
ltac:(left;apply Base;left;left;right;auto)
ltac:(left;apply Base;left;left;left;right;right;right;left;right;auto) J St)as(J1 & St1).
split;[split;[|exact J1]|exact St1].
exact(payment_runtime_set en fin bs tx msg fence first wide false spec (table_address stored) key (n2w 1) value G
ltac:(left;apply Base;left;left;left;left;auto) ltac:(left;apply Base;left;left;right;auto)
L ltac:(intro FalseEq;discriminate FalseEq) Member Cell Me Dst K V (proj1 Query)(proj2 Query) E).
Qed.
Theorem fee_mark_call(en s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
creation_key_at_route en bs tx msg fence first owns ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(creation_key_data en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key & extra & Field & Gr & Operand).
assert(LocalKey:has_word s(strlit "target")key).
{ apply Named;unfold gas_cell in *;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & (args & Actual & Lookup & Tick) & Execute & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "mark_account_created")=Some([(strlit "addr",One)],(function_body guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(call:=set_locals ls(dec_clock s))in *.
assert(Reg:reg call)by(exact(registered_message_frame s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:runtime_tables_owning call bs tx msg fence first wide).
{ pose proof Gr as(h & os & fs & ws0 & Ptr & A & Max & _).
exact(reserved_tables_across_older_frame s call bs tx msg fence first h h _ Gr Ptr Ptr A
(conj(N.le_refl _)Max) eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:deployable_key_region call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(runtime_table_restriction call bs tx msg fence first wide (fun b len=>wide b len \/False) ltac:(intros b len [B|[]];exact B) Group).
- destruct Operand as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C)]. }
intro Links.
apply(nonce_fee_frame _ _ _ fin (set_locals(locals s)fin) eq_refl).
exact(fee_mark_body call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v
(fun b len O=>or_introl(Base b len O)) M (conj Group(proj2 Reg)) KR Execute (nonce_fee_frame _ _ _ s call eq_refl Links)).
Qed.
End QcZE.

Module QbNd.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8H QbP QjH QaCi Qas QY QT QU Qaeh Qd8 QIM Qayz QajZ Qhv Qap Qak QaE QaL QQ Qcv QcU Qbh Qab Qai Qacc QlQ QJ QaRb QaYn Qwa QLc QaE8 Qarc Qsq QYd QyD QgL Qaa QN Qhr QG Qaz Qdq.
Import QNl.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QH5 QzG.
Import Qbtf.
Import Qbtk QbwG.
Import QgX Qad Qhi QiF.
Import Qaw Qas QY QT QU QOX Qd8 QIM Qa2c Q0S Qa3n Qav Qbl Qap QZ Qak QaE QQ QaS8 QwU Qab Qai Qacc Qa7l QcQ QJ QaY Qac Qag QO4 QaCU QyD Qa59 QdB QEN QaAr QgL Qhu Qafe Qao3 Qaa QaQ Qam Qkd QG Qaz QdJ.
Import QaL QcU Qcv.
Import Qv3 QZM Qa85 Qbk QpZ QKn.
Import QcEx QcZE QaDz QadQ.
Theorem creation_prefix_fee input ctxt s0 k lower (entry s call:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->owns b size) ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
wrapper_packet_origin start lower creation_body entry msg packet ->
reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->

caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->state_frame call=state_frame s ->
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
reg entry ->nonce_fee tx log fence entry ->nonce_fee tx log fence call.
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Included Bounds BK KL Origin Root Room Msg
((Storage & Key) & Names & Env & Zero & Loc & Sender) Path Cut Frame reg Init (Fee & St).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(cleared_creation_prefix entry s msg tx fence Me Msg (proj1 Storage) Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qhv.path_seq_r creation_body entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qhv.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(QajZ.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ Me AtZ)as Mz.
assert(Packet:owns packet (w2n stop-w2n packet))by(apply Included;right;auto).
assert(Rz:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ pose proof(proj1 Init)as(h & a & b & c & Ptr & Al & Max & _).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(registered_table_heap_frame entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Me (conj (proj1 Init)(proj2 Init)) Packet Room _ _ _).
- constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(mark_creation_target_keeps_query entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Included Mz Rz Key Data Dom Byte Named Execute)as(Cold & NamedKey & KeptKey & Rt & Keep).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(same_journal bs msg tx log fence first owns ltac:(lia) entry z (proj1 Init)
ltac:(apply Included;left;right;auto) Data Dom Byte Fee St)as AtZFee.
pose proof(fee_mark_call entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Included Mz Rz Key Data Dom Byte Named Execute AtZFee)as Marked.
refine(nonce_fee_frame _ _ _ s call Frame _).
exact(marked_nonce_fee input ctxt s0 k lower entry marked s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U P Nib Sponge Bl Arr Floor Included (conj Lo(conj End(conj Hi(conj Tx Lim)))) BK KL Origin Root Room Names
(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _)) Cut
(conj NamedKey(conj KeptKey(Cold Storage))) Rt Inc Marked).
Qed.
End QbNd.

Module QabB.
 
Import QavI QaxH Qsj Qab.
Import QTT QgM.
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
Import Qiq QT Qah Qee Qfd Qcn QZ QbL Qaq QaK QaE QbS Qa4 QQ Qev QJ Qac Qwa Qsq QYd QGz Qlj QN Q97 QsT QsO Qad.
Open Scope N_scope.
Import QH5 QzG Qar.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qyu QaW ProtectedGlobal.
Section Start.
Variable Step:S->Prop.
Hypothesis same_step:forall x y,state_frame y=state_frame x ->Step x ->Step y.
Hypothesis step_heap:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k (strlit "journal_n"::strlit "ws"::startup_catalog_keys) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Step x ->Step y.
Lemma journal_start_from_prologue (s t:S) ev rec ret:
mapped s ->empty_word s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->Step z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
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
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(same_step z before S0 (Keep en z _ Site Entry B Logic.I)).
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

destruct(exception_catalog_footprint st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys & Words).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].

destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
apply(same_step u before Res).
refine(step_heap st u Mst D Byte _ (fun a Bound=>Words a ltac:(lia))
(same_step z st Hst (Keep en z _ Site Entry B eq_refl))).
intros k [<-|[<-|K]].
+ exact(full_globals_sound (strlit "journal_n") _ (preserves_key_sound (strlit "journal_n") 5) exception_fn
ltac:(vm_compute;reflexivity) st u _ (proj1 Mst) Hand).
+ exact(full_globals_sound (strlit "ws") _ (preserves_key_sound (strlit "ws") 5) exception_fn
ltac:(vm_compute;reflexivity) st u _ (proj1 Mst) Hand).
+ apply Keys;cbn in K|-*;tauto. }
destruct Pre as(R & Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(same_step last t End).
refine(step_heap before last _ D Byte _ Low Prev).
2:{ intros k _;now rewrite G. }
change(mapped(state_frame before)).
destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- rewrite S0;exact(mapped_preserved _ _ _ _ B Men).
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
rewrite Res;apply(mapped_preserved _ _ _ _ Hand).
change(mapped(state_frame handler));rewrite S0;exact(mapped_preserved _ _ _ _ B Men).
Qed.
End Start.
End QabB.

Module QNS.
 
Import Q1c.
Import QbX2 Qa2l QB2 QGb QSM Qan8 Qbe QaD QoJ QaQ QGV.
Import HostMemory.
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
Import Qaw QiF Qavb Qby Qas QY QT QU Qd8 Qbl QZ QaE QQ Qab QcQ QJ Qac QbK Qq7 QaGh QdB Q4e Qhi QaDS Qhq Qam QaJ Qad QaR Qdq.
Import alignment.
Import QadA Qac.
Import lemmas.
Import QuO QLB QB2 QGb Qos QiL QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QmH QY QT Qah Qca QiI QU QkX Qs6 QdO Qbl Qcn QZ Qaq Qbg QgX QaK Qep Qa4 QQ QaS Qd3 Qeq Qrl QZp QtL Qab QbA Qh0 QuV QfC Qan QJ QaY Qbt Qag Qkw QdI QgL QeC Qaa QaQ QN QG Qc7 Qad Qbs Qxw.
Import QaUJ QamF Q5s Qv3 Qlh QpE QnP Qae.
Import HostMemory.
Import QaHv Qa2k Qacs Qdi Qam QaR QbK.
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
Import QbJ QY QHA QFf QZ QaE Qos QiL QGV QHK QN Qam Qar QaJ Qad QaR Qdq.
Import QB2 Qbk QaQ Qq7 QHH.
Import QaBc QaGg Qa2 QaD Qbe QGb QSM QoJ.
Import HostMemory.
Import Qbi.
Import QT.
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
Import QbJ QY QHA QFf QZ QaE Qos QiL QGV QHK QN Qam Qar QaJ Qad QaR Qdq.
Import QB2 Qbk QaQ Qq7 QHH.
Import QaBc QaGg Qa2 QaD Qbe QGb QSM QoJ.
Import HostMemory.
Import Qas5 QbM4 Qj3 Qa8J QQ Qaf Qaa QU QaG Qbw.
Import QaGh QbM5 Qa1O QbG Qko Qarl Qdi QaHv Qacs QaX QH0 Qa3.
Import QGb QSM QLB QR7 QaLE Qa2l QaKc QadQ Qbes.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition message_offsets:=[24;32;152;160].
 
Class MessageWords:Type:=kept_words:N ->word_lab 64 ->Prop.
Section Words.
Context {message_words:MessageWords}.
Definition words_kept (msg:word 64)(s:S):=forall i,List.In i message_offsets ->kept_words i (gas_cell s msg i).
Definition untouched_message (msg:word 64)(s:S) tx fence:=untouched_storage s tx fence /\words_kept msg s.

Lemma message_words_keep (s t:S) msg:
(forall i,List.In i message_offsets ->gas_cell t msg i=gas_cell s msg i) ->words_kept msg s ->words_kept msg t.
Proof. intros K W i I;rewrite(K i I);exact(W i I). Qed.

Lemma message_offset_bound i:List.In i message_offsets ->24<=i /\i+8<=176.
Proof. unfold message_offsets;cbn;intros [<-|[<-|[<-|[<-|[]]]]];lia. Qed.
Lemma message_words_low (s t:S) bs tx msg fence first owns hp:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
(forall a,w2n a+8<=w2n hp ->w2n msg<=w2n a ->memory t a=memory s a) ->
forall i,List.In i message_offsets ->gas_cell t msg i=gas_cell s msg i.
Proof.
intros (h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Mf & Fh & _) H K i I;pose proof(message_offset_bound i I).
pose proof(warm_heap_unique s h hp Ptr H)as Eq;subst h.
unfold gas_cell;apply K;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma message_words_region (s t:S) bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
(forall a,contained_word fence(w2n first-w2n fence)a ->memory t a=memory s a) ->
forall i,List.In i message_offsets ->gas_cell t msg i=gas_cell s msg i.
Proof.
intros (h & _ & _ & _ & Ptr & _ & _ & _ & _ & Fm & Mf & Fh & _) K i I;pose proof(message_offset_bound i I).
unfold gas_cell;apply K;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma same_journal bs msg tx log fence first (owns:word 64->N->Prop) (Bound:w2n log+journal_bytes<=w2n tx) (s t:S):
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
fee_links tx log s ->(untouched_message msg) s tx fence ->
fee_links tx log t /\(untouched_message msg) t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee (St & Words).
destruct(QadQ.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F & U).
split;[exact F|split;[exact U|]].
apply(message_words_keep s t msg);[|exact Words].
intros;unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
(forall i,List.In i message_offsets ->gas_cell site msg i=gas_cell e msg i) ->
fee_links tx log e ->(untouched_message msg) e tx fence ->
fee_links tx log site /\(untouched_message msg) site tx fence.
Proof.
intros A B C D E F G H I J K L W Fee (St & Words).
destruct(QLB.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe & U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
Lemma fee_links_scratch (e site:S)bs tx log msg fence first hp top owns key low:
low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->
owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->(untouched_message msg) e tx fence ->
fee_links tx log site /\(untouched_message msg) site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Fee (St & Words).
destruct(QR7.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe & U).
refine(conj Fe(conj U(message_words_keep e site msg (message_words_low e site bs tx msg fence first owns hp G H _) Words))).
pose proof G as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
intros a Fit High;apply O;lia.
Qed.
Theorem mark_fee_links (s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owns bs 80 ->owns fence(w2n first-w2n fence) ->mark_query s in_block row dst key owns ->
owns tx 72 ->owns log journal_bytes ->
fee_links tx log s ->(untouched_message msg) s tx fence ->
fee_links tx log t /\(untouched_message msg) t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee (St & Words).
destruct(QaLE.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe & U).
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I))as W.
exact(conj Fe(conj U(message_words_keep s t msg (message_words_region s t bs tx msg fence first owns A (fun a=>W fence _ a K)) Words))).
Qed.
Theorem mutable_set_rollback (s t:S)bs tx msg fence first owns log row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
owns fence(w2n first-w2n fence) ->
owns bs 80 ->owns tx 72 ->owns log journal_bytes ->
List.In row tx_rows ->record_offset row<>32 ->
gas_cell s tx(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
owned_query (record_key_size row) owns key ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
fee_links tx log s ->(untouched_message msg) s tx fence ->
fee_links tx log t /\(untouched_message msg) t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee (St & Words).
destruct(Qa2l.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe & U).
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns (Some false) row dst key value ret A E G H I J K M))as W.
exact(conj Fe(conj U(message_words_keep s t msg (message_words_region s t bs tx msg fence first owns A (fun a=>W fence _ a R)) Words))).
Qed.
Theorem mutable_jset_rollback (s t:state 64 HostMemory.HostMemory)bs tx log msg fence first (owns:word 64->N->Prop) spec dst key val rv:
mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log journal_bytes ->creation_journal_names s log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
List.In(record_offset spec)[16;48;64] ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->runtime_tables_owning s bs tx msg fence first owns ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
fee_links tx log s ->(untouched_message msg) s tx fence ->
fee_links tx log t /\(untouched_message msg) t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown (J & Cap) Before After Member Off Slot Mut Query Tab K0 Value R Run (Links & J0) St.
pose proof R as(h & os & fs & ws0 & Ptr & Ah & Max & BL & TL & MF & Ff & Fh & Bs & Ts & _ & Tr & _ & _ & _ & Bounds).
destruct(row_binding_member s tx _ _ spec Tr Member)as(xs & q & ys & _ & (Dd & _) & _).
destruct(mutable_jset_writer s t h tx log dst key val rv (record_offset spec) Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)
J Cap Tab K0 Value Ah ltac:(lia) ltac:(lia) Mut (conj Dd Slot) J0 Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write & Je).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(reserved_tables_across_journal s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown
(Nm _ (or_introl eq_refl)) (Nm _ (or_intror(or_introl eq_refl))) Dom Byte Write)as Ren.
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first h top owns log journal_bytes 0 R Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown) _ _ Dom Byte (N.le_0_l _) (or_introl eq_refl) _ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:gas_cell en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Se:untouched_storage en tx fence).
{ destruct St as(St & _);refine(untouched_by_frame s en tx fence St _ Dom _).
- destruct St as((addr & _ & (_ & Field0) & _ & Low & High) & _).
intros tab Sl;rewrite Field0 in Sl;injection Sl as <-.
split;[rewrite <-Field0|split];unfold gas_cell;apply Write;
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:words_kept msg en).
{ refine(message_words_keep s en msg (message_words_low s en bs tx msg fence first owns h R Ptr _) (proj2 St)).
intros a Fit High;apply Write;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF
OwnB OwnT Jown
Member ltac:(cbn[List.In]in Mut;lia) Field (path_mapped _ _ _ _ Ms Visit) T K V Query Exec (conj L Je) (conj Se Words))
as((Lf & Jf) & Sf).
split;[exact(conj(caller_table_links_frame fin t End Lf)(admission_journal_frame fin t tx log End Jf))|].
change((untouched_message msg) (state_frame t) tx fence);rewrite End.
exact Sf.
Qed.

Lemma fee_links_lookup (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->
lookup_kept e site bs tx msg owns ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->(untouched_message msg) e tx fence ->
fee_links tx log site /\(untouched_message msg) site tx fence.
Proof.
intros A B C D E F G H I J K L Fee (St & Words).
assert(W:forall i,List.In i message_offsets ->gas_cell site msg i=gas_cell e msg i).
{ pose proof A as(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & Mf & Fh & _ & _ & Bl & Tr & Wa & Gr & _).
intros i In;pose proof(message_offset_bound i In).
unfold gas_cell;apply(J h old fresh warm Ptr Bl Tr Wa Gr);right;right;left.
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
destruct(Qbes.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe & U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.

 
Lemma message_words_field (s t:S) bs tx msg fence first owns hp off:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->off<=168 ->~List.In off message_offsets ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
forall i,List.In i message_offsets ->gas_cell t msg i=gas_cell s msg i.
Proof.
intros (h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Mf & Fh & _) H Hi Ne K i I;pose proof(message_offset_bound i I).
pose proof(warm_heap_unique s h hp Ptr H)as Eq;subst h.
unfold gas_cell;apply K;[rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt hp);lia).
apply Ne;replace off with i by lia;exact I.
Qed.

End Words.
End QNS.

Module Qaq2.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qe8 Qcr Qa3 QT QU Q7C QdO QQ Qab QcQ QeM QQJ QaGh QN QaJ Qao.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QabV Qb6 Qby QT Qah Qav Qap Qak QQ Qcb Qai Qaf QJ Qq7 Qcg QaQ QN QG Qadd Qdq Qe3 Qff.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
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
Import Qaw QiF Qby Qas QY QT QAf Qzt QU QKN Qbl QZ QaE QQ Qab QcQ QJ Qq7 QaGh QdB Q4e Qhq Qad QaR Qdq.
Import alignment.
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
Import Qaw QiF Qas QY QT QU QKN QMR Qbl QaE QQ Qab QcQ QJ Qac Qag QwX Qbgo QO4 QdB Qhi QEN Qad Qbk Qw8 Qdq QoJ.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbk QpZ QX9 QaQ QgX QrN Qby QQ QN QT Qjy Qyu QJq QfC Qaq QZ QbL Qam.
Import QdB Qag.
Import QaVz Qac QaY Qbt Qan QdO QJ Qaf Qaa QeK QeM Qao Qab Qad Qae QU.
Import panProps.
Import QbAa QFx QnP QMF Qlh QpE Qdb Qev.
Import HostMemory.
Import QaGT QUI QZM Qd8 Q1h QgL Qai QcQ Qkz Qni Qas QG.


Import QB2 QGb QSM QGV QLB QR7 QaLE Qas5 QaKc Qa2l QadQ Qpj Qye QfB QdB QRw Qbgm Qbgo Qbqh QabV QQW.
Import QNS.
Import QpY QaVU QbIA QGW QbNc.
Import QcM.
Import QdJ.
Import Qaz.
Import Q0S.
Section Words.
Context {message_words:MessageWords}.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).

Definition fee_rows (msg tx log fence:word 64)(s:T):=fee_links tx log s /\(untouched_message msg) s tx fence.
Definition with_count rn (s:T):T:=set_globals (globals s |+(journal_key,ValWord rn)) s.

Lemma with_count_same rn (s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->with_count rn s=s.
Proof.
intro H;unfold with_count.
assert(E:globals s |+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.

Lemma with_count_key rn (s:T) key:key<>journal_key ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intro N;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|reflexivity]. Qed.

Lemma with_count_heap_frame rn (s t:T) hp top:
table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros [H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold heap_ptr_at in *;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.

Lemma with_count_tables rn (s:T) bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h & _ & _ & _ & Ptr & Al & Max & _).
refine(owning_heap_frame s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold heap_ptr_at;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.

Lemma fee_rows_growth (s t:T) bs tx log msg fence first owns hp top:
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
table_heap_frame s t hp top ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros G Own [H E A Span B U D By W] Below Count (Fee & St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E (proj1 Span) B U D By
(fun a Bound _=>W a Bound) Below Count (message_words_low s t bs tx msg fence first owns hp G H (fun a Fit _=>W a Fit)) Fee St).
Qed.

Lemma counted_growth rn (s t:T) bs tx log msg fence first owns hp top:
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
table_heap_frame s t hp top ->w2n log+journal_bytes<=w2n tx ->
fee_rows msg tx log fence(with_count rn s) ->fee_rows msg tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top (with_count_tables rn s _ _ _ _ _ _ G) Own (with_count_heap_frame rn s t hp top F) Below _).
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.

Lemma fee_rows_same (s t:T) bs tx log msg fence first owns:
w2n log+journal_bytes<=w2n tx ->runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros Below G Own Eq D B (Fee & St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.

 
Local Definition read_calls:=Eval vm_compute in call_closure 5000 [](QcM.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:
List.forallb(Qah.entry_ok journal_key read_member)(functions guestAst)=true /\
Qah.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en mid:T) val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
fee_rows msg tx log fence en ->fee_rows msg tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_ & rn & Count & _).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qah.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qah.run_keeps_key _ _ (proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
assert(KeyOwn:owns(block_key_address bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log journal_bytes)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite <-(with_count_same rn mid End).
refine(proj1(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
getter nonce_getter_checked (fun s=>fee_rows msg tx log fence(with_count rn s)) mid val _ _ _ Me Run Time
(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) en key pl
D U P Nib Sponge Bl Arr Floor Origin Root (fun _ E=>False_ind _ E) Sub (fun _ E=>False_ind _ E) Addr Operand) Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top (proj1 Reg) Region Frame Below Q).
- intros site f args x body ls rt r z -> Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(entry_reached getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
rewrite(with_count_same rn call (Counts _ _ Inside))in Q;destruct Q as(Fee & St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qah.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)Inside)as(Kb & _).
rewrite(Qah.run_keeps_key _ _ (proj1 read_count_check)(setter,call)(proj1 Mx) Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(read_set_destination getter en call (or_intror(or_introl eq_refl)) (proj1 Me) Inside)as(field & holder & dst & k0 & Kind & Fields).
pose proof(proj1 Reg)as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
+ rewrite Ts in G;injection G as <-;pose proof(creation_read_key getter en call key k0 (or_intror(or_introl eq_refl)) (proj1 Me) Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log (Some false) (Build_record_table 8 20 24 32) dst key (n2w 1) v
(proj1 Reg) ltac:(left;reflexivity) ltac:(left;reflexivity) Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[intro E;discriminate E|right;exact Operand]) TxOwn LogOwn Fee St).
+ rewrite Bs in G;injection G as <-;pose proof(creation_read_key getter en call key k0 (or_intror(or_introl eq_refl)) (proj1 Me) Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log (Some true) account_index_table dst key (n2w 1) v
(proj1 Reg) ltac:(apply in_or_app;right;left;reflexivity) I Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[reflexivity|right;exact Operand]) TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x (Counts _ _ At))in Q;destruct Q as(Fee & St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qah.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At)as(Kb & _).
exact(Qah.run_keeps_key _ _ (proj1 read_count_check)(child,x)(proj1 Mx) Kb _ _ Ev). }
rewrite(with_count_same rn z (eq_trans Zk (Counts _ _ At))).
pose proof(proj1 Reg)as(hp & os & fs & warm & Hp & Al & Hi & _).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(witness_word_kept x z a v (proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(witness_word_kept_sr x z a v (proj1 Mx));[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(returning_marked_heap_floor child x z(w2n hp)v (proj1 Mx) ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity) ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
assert(Keys:forall g,List.In g [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S0);apply andb_true_iff in A as(G & W).
assert(K:Qah.keeps_key g ws_member child=true)by(destruct Kind as[->| ->];assumption).
exact(Qah.run_keeps_key _ _ G (child,x) (proj1 Mx) K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns (block_key_address bs) (w2n pl) Bl BsKey KeyLog KeyOwn Prefix
(proj1 Reg) Hp H (proj1 Span) (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) Dom Byte
(fun a Low Top _=>Old a Low Top) Below Zk Fee St).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.

Theorem commit_journal (en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
creation_journal_names en log ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
fee_rows msg tx log fence en ->commit_rows t tx fence /\reg t /\fee_rows msg tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo (J & Cap) Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence /\reg s /\fee_rows msg tx log fence s).
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte ((St & hp & H & A) & R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(carried_storage_before s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem].
- refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After (proj1 R) Region Data Dom Byte W). }
assert(Lift:forall s z,state_frame z=state_frame s ->P s ->P z).
{ intros s z E (C & R & W);split;[change(commit_rows(state_frame z)tx fence);now rewrite E|split].
- exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After (proj1 R) Region (f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E) W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval (C & R & W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code Visit)as Bind.
assert(Names:creation_journal_names u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo (proj1 Names) (proj2 Names) C Eval)as(C1 & R1 & Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
destruct(commit_jset_operands en u tx Code Visit Ts)as(tab & arg & val & _ & Slot & Tab & K1 & Value).
pose proof(modify_state_commit_journal_key en u key Code Key Visit)as K0.
change(has_word u(strlit "key")key)in K0;unfold has_word in K0,K1;rewrite K0 in K1;injection K1 as <-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns modified_account_spec tab key val value Mu Region
ltac:(apply Base;left;left;left;left;auto) ltac:(apply Base;left;left;right;auto)
ltac:(apply Base;left;left;left;right;right;right;left;right;auto) Names Before After
ltac:(unfold modified_account_spec,tx_rows;cbn[List.In];tauto) ltac:(cbn;lia) Slot ltac:(left;reflexivity) Q Tab K0 Value (proj1 R) Eval
(proj1 W)(proj2 W)).
- pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same u v Mu Data D B (conj C(conj R W))). }
exact(observed_commit_return en t P ret Map Run Lift Same Writers (conj Rows(conj Init Fee))).
Qed.

Local Lemma move_returns:evm_quiet_fn(strlit "get_account")=true /\
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.

Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en t:T) ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->owned_query 20 owns sender ->owned_query 20 owns recipient ->
(forall u,reached move en commit u ->creation_journal_names u log) ->creation_journal_bounds bs tx log bo arr floor ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
fee_rows msg tx log fence en ->commit_rows t tx fence /\reg t /\fee_rows msg tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL & LB & BA & AT & AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
assert(Below:w2n log+journal_bytes<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence /\reg s /\fee_rows msg tx log fence s).
set(R:=fun x:T=>exists y,mapped y /\Strong y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros x(y & My & (_ & (Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Strong v).
{ intros u v h top Mu (Rows & Ru & Fu) Frame A I0 J.
split;[exact(commit_rows_heap_frame u v bs tx msg fence first _ h top (proj1 Ru) Area Frame Rows)|split].
- exact(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top (proj1 Ru) Region Frame Below J Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y & My & Py & D0 & B & E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows & Reg & Fu).
pose proof(reached_return_time _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct Kind as[->| ->].
- destruct(transfer_getter_address en u sender recipient (proj1 M) At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v (mapped_preserved _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) u key pl
D U P Nib Sponge Bl Arr Floor O To (fun _ E=>False_ind _ E) Sub (fun _ E=>False_ind _ E) Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) u v value
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia) Room (fun _ E=>False_ind _ E) Sub
(ex_intro _ key(conj Addr Operand)) Updates Reg Rows)as(Next & New & _).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key
D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia) Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Mu Addr Operand Sub Room BL Below ltac:(lia) ltac:(lia) (Names u At) Reg Rows Ex Fu). }
apply(Extract t);refine(transfer_journal_workspace en t R ret M (Intro en M(conj InitialRows(conj Init Fee))) Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value (or_introl eq_refl)(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x (set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.

End Words.
End Qaq2.

Module QbwI.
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
Import QcA Qh6 QCR Qby QY Qac QbK QXT QaQ QN Qam Qar Qth Qad QaX QbW.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QhR QTx QZ QaD Qdn Qmm.


Import Qbk QFx.
Lemma open_cache_back (s t:S) bs hp top w item:
table_heap_frame s t hp top ->w2n bs<=w2n hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
live_cache s w item ->cache_placed s w bs ->
forall v q,live_cache t v q ->live_cache s v q.
Proof.
intros Frame End Key L P v q Q.
destruct(live_placed_at_open s t bs hp top w item Frame End Key L P)as(Z & _).
destruct(live_cache_unique t v q w item Q Z)as(-> & ->);exact L.
Qed.
End QbwI.

Module QbSx.
Import QaRf.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import QbL Qb7 QgN QY QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QdB Qhi QaQ Qbk QfC Qbfq Qbfr QaK Qco QaL Qd3 Qjn Qaa Qac Qag QaY QJ Qaf QG QQ QN QT Qak QU Qad Qae Qai QbS Qaq QgC QaS Qu0 Qbg Qbs Qab Qmz Qam.

Import QSe QdE QBp Qbql QaDz Qv3 Qlh QFq QZ9 QFx QpE QnP QaE QZ.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Lemma unique_prepared_driver (sys s t:S):
code sys=guest_table ->reached prepared sys driver s ->reached prepared sys driver t ->s=t.
Proof.
destruct driver_unique_tables as(Closed & Inv & _).
assert(Body:excludes_site(fun q=>negb(separated driver_mark outside_driver q))(outside_names above_system)prepared=true)
by(vm_compute;reflexivity).
assert(Hit:driver_mark driver=true)by reflexivity.
intros C A B.
set(mark:=driver_mark)in *;set(outside:=outside_driver)in *;set(root:=prepared)in *;set(p:=driver)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(excluded_reach (fun q=>negb(separated mark outside q)) (outside_names above_system) Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn [excludes_site];rewrite Hit;reflexivity).
exact(proj2(focused_unique mark outside Closed root sys p s
(marked_focused mark outside Closed root sys p s C Safe A Live) Hit C p t
(marked_focused mark outside Closed root sys p t C Safe B Live) Hit)).
Qed.

Import QcA QbwI.
Section Origin.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Theorem creation_start_origin input ctxt s0 k post head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start prepared post ->lower<=clock last ->active_child post frame ->
wide packet(w2n stop-w2n packet) ->wide fence(w2n first-w2n fence) ->w2n msg+176<=w2n packet ->
w2n log+journal_bytes<=w2n tx ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live post ->creation_prepared after msg tx log fence frame wide post ->reached prepared post driver head ->
exists launch en mid rv,reached prepared post process_launch_tail launch /\
lower<=clock launch /\state_frame en=state_frame launch /\
reached prepared post (function_body guestFn_frame_start)en /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
lower<=clock mid /\state_frame head=state_frame mid /\startup_geometry en frame /\
live en /\creation_prepared after msg tx log fence frame wide en.
Proof.
intros D Init U P Root Cut Active Packet Fence Room Below Run L (Fee & Fields & Words & Back & Band) At.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
pose proof(registered_prepared_driver input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet (w2n stop-w2n packet) D)as Step.
rewrite <-Init in Step.
destruct(Step Up Sp Root Cut Active (proj1 L) Packet Room Run)
as(launch & en & mid & rv & actual & finish & out & Visit & Entry & In & InitRun & Head & Fh & Drive & T & Fend & (h & HF & Cells) & RegEn & Older & Link & Geometry & Quiet).
assert(Code:code start=guest_table)by(rewrite Init;exact(evaluate_decls_functions _ guestAst s0 D)).
pose proof(unique_prepared_driver post head actual (path_code _ _ Code _ _ Root) At (reached_trans _ _ _ _ _ _ Visit Head))as ->.
pose proof(reached_trans _ _ _ _ _ _ Visit Entry)as To.
pose proof(reached_return_time _ _ _ _ To)as Time;rewrite Run,InitRun in Time;cbn[snd]in Time.
exists launch,en,mid,rv;refine(conj Visit(conj _ (conj In _))).
{ pose proof(reached_clock _ _ _ _ Entry);pose proof(evaluate_clock _ _ _ _ InitRun);lia. }
refine(conj To(conj InitRun(conj (N.le_trans _ _ _ Cut Time)(conj Fh(conj Geometry _))))).
pose proof L as(Reg & Cold & Cache).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF
ltac:(now rewrite(proj1 Cells)) Cold Cache)as(CL & PL).
split;[exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL)
(process_exit_frame start launch en _ _ _ _ _ _ _ In PL)))|].
split.
- refine(nonce_fee_frame _ _ _ launch en In _).
exact(Q2b.fee_rows_growth post launch bs tx log msg fence first wide h h (proj1 Reg) Fence HF Below
ltac:(now rewrite(proj1 Cells)) Fee).
- split;[exact(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
post launch en h frame L HF In Link Fields)|].
split.
2:{ split.
{ intros w item Live;apply Back.
destruct Cold as(v & q & _ & Place & L0 & _).
pose proof(proj1 Reg)as(g & _ & _ & _ & Hp & _ & _ & B & F & M & J & End & _).
pose proof(table_heap_before _ _ _ _ HF)as Hp0.
unfold heap_ptr_at in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as <-.
exact(open_cache_back post launch bs h h v q HF ltac:(lia) ltac:(now rewrite(proj1 Cells)) L0 Place w item
(live_cache_same en launch w item Live (f_equal memory_globals (eq_sym In))
(f_equal memaddrs (eq_sym In))(f_equal be (eq_sym In)))). }
intros a W;rewrite <-(Band a W);destruct W as(_ & _ & b & len & O & C);exact(Older b len a O C). }
intros i Fit;rewrite <-(Words i Fit).
pose proof(proj1 Reg)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & Fm & Mf & _).
unfold gas_cell;apply(Older _ _ _ Fence);unfold contained_word.
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia.
Qed.
End Origin.
End QbSx.

Module Qco3.
 
Import QEu Qo8.
Import QtL QD4.
Import QKW Qxw.
Import QwU QLJ Qe8 QcQ.

Import QrY.

Import Qaw Qas Qaz.

Import QHI.
Import QMn QtC Qeq QhD Qav QdE QZ.
Import QdO.
Import QKa Qnh QmH Qs6 Qcn Qao Qah.
Import Qan.
Import QuO Qkw QdI Qep QkX QJ Qbt Qca Qh0.
Import QrP Qe2.
Import QIY Qni.
Import Qv3.
Import QnP.
Import Qaz7 Qd8.
Import QpY.

Import Qco QhQ QLl Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiF QY QT Qca QaW QiI QU Qpj Qav Qbl Qbg QgX QaK Qak Qep QQ QaS Qd3 Qeq Qrl Qab Qai QbA Qh0 QuV QgC Qyu QJq QfC QJ QaY Qac Qag QKH Qu3 Qq7 QCb QdB Qhi QBp Qkw QdI QgL QdE QeC Qaa QaQ QFW QN QG Qc7 Qad Qbk Qbs Qdq.
Import QpY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QFx QFq QpE Qlh.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QMF QOo Qa4 Qev QMj Qam Qaq.

Import alignment.
Import QgN.
Import Q3E QGW.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qae.
Import QaI.
Import Qmz.
Import Qaj.
Import QaC.
Import QbS.

Import QaE.
Import QnP QB2 QGb QSM QLB QR7 Qpj QfB Q5F QIX Q2b QabB.
Import QNS Qaq2.

Import Qaf.
Import Qrw.
Import Qjx.
Import QJ4.
Import QeM.
Import QbSx Qbql QaDz QBp.
Import QpY.
Section Words.
Context {message_words:MessageWords}.
 
Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
reached QG.entry_call start prologue p ->active_child p child ->frame_record child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall site x args b ls rt r y,reached prologue p site x ->calls_here site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(r,y) ->finish_or_error r ->lower<=clock y ->
Reg(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init (Fee & St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qdb.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in *.
pose proof Init as((Tables & Registered) & Cold & Cache).
pose proof Cache as(wd & item & _ & _ & _ & _ & _ & _ & (Front & _) & _ & (_ & _ & _ & _ & _ & W & _) & _).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w & q & _ & _ & _ & _ & _ & _ & _ &
(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _) &
(_ & _ & _ & _ & _ & Name & (_ & Eq) & _ & Room & _) & _).
rewrite W in Name;injection Name as <-.
unfold gas_cell in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(top & End & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(world_dispatch_word input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key storage_globals ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];
exact(run_keeps_key _ _ Cl (precompile_dispatch,en) C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns (block_key_address bs) (w2n wd) Le BsKey KeyLog
(Sub _ _ (or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _ (message_prefix_region _ _ _ _ _ _ _ _ _ _ _))
Tables Ptr End (proj1 Span) (All(strlit "bs") ltac:(cbn;tauto)) (All(strlit "ts") ltac:(cbn;tauto)) Dom Byte
(fun a Low High _=>Mem a Low High) Below (All journal_key (or_introl eq_refl)) Fee St).
Qed.

Local Lemma count_kept_at_start:
forallb(fun k=>call_global_check k(preserves_key k 5)(function_body guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::startup_catalog_keys)=true.
Proof. vm_compute;reflexivity. Qed.


Import QdJ Qap.
Theorem creation_started_journal input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns (post x en mid head:state 64 HostMemory.HostMemory) child rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Live:=QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->payment_seeds start cut ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
QgL.wrapper_packet_origin start cut prepared post msg packet ->
(forall q,reached prepared post (function_body guestFn_modify_state_commit) q ->creation_journal_names q log) ->
reached QG.entry_call start prepared post ->
reached prepared post process_launch_tail x ->cut<=clock x ->state_frame en=state_frame x ->
reached prepared post (function_body guestFn_frame_start)en ->
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) ->
cut<=clock mid ->state_frame head=state_frame mid ->startup_geometry en child ->
Live en ->transfer_fields en msg tx fence child owns ->fee_rows msg tx log fence en ->
Live head /\fee_rows msg tx log fence head.
Proof.
intros D start Live U P Seeds Nib SpPl PlBs Geo BsKey KeyLog Room Cover Origin Names Rp PX Cut In AtStart InitRun Time Head
(EvEn & Fr & Empty & rec & Name & Low & Gap) Initial Fields FeeEn.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I0;apply Cover;left;exact I0).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+journal_bytes<=w2n tx)by(destruct Geo as(_ & ? & ? & ? & _);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,state_frame v=state_frame u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below (proj1(proj1 Lu)) Region
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E) Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top (proj1(proj1 Lu)) Region F Below J Fu). }
assert(RX:reached QG.entry_call start process_launch_tail x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(reached_trans _ _ _ _ _ _ Rp AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
pose proof(f_equal (@globals 64 _) In:globals en=globals x)as Gen.
assert(ActiveX:active_child x child)by(unfold active_child in *;now rewrite <-Gen).
assert(Cur:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by now rewrite <-Gen.
enough(Live mid /\Rows mid)as(Lm & Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head Head Lm)|].
exact(FrameRows mid head Head Lm Fm). }
destruct(classic(quiet_system_message en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1 & os1 & fs1 & ws1 & Ptr1 & Align1 & High1 & _).
destruct(quiet_start_heap_frame en mid child rec rv hp1 (strlit "journal_n"::strlit "ws"::startup_catalog_keys)
count_kept_at_start ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed & K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _ (or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm & Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed (K _ (or_introl eq_refl)) FeeEn)].
split;[|exact(conj Cm Pm)].
refine(registered_table_heap_frame en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me (proj1 Initial) Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(raised_transaction_cut _ _ _ U P)as(Up & Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u /\Rows u).
refine(journal_start_from_prologue Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E (Lu & Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words (Lu & Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte
(fun q I0=>Keys q (or_intror I0)) Words Lu)|].
pose proof(proj1(proj1 Lu))as(h & _ & _ & _ & Ph & Ah & Hh & _).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _ (Keys _ (or_introl eq_refl)) Fu).
constructor;[exact Ph|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|
exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(reached_return_time _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:active_child u child).
{ unfold active_child;rewrite(f_equal (@globals 64 _) SameU:globals u=globals en);exact EvEn. }
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u child Initial
(f_equal memory_globals SameU) (f_equal memaddrs SameU) (f_equal be SameU) Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u child cut (path_mapped _ _ _ _ Me Site) ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ AtStart Site)as FromP.
assert(O:QgL.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(Qaz7.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u cut D eq_refl U P (reached_trans _ _ _ _ _ _ RootEn Site) O
(fun q R=>Names q (reached_trans _ _ _ _ _ _ FromP R))
Geo (path_mapped _ _ _ _ Me Site) Owned Room Reads)as Move.
pose proof Geo as(BL & LB & BA & AT & ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u child cut D (reached_trans _ _ _ _ _ _ RootEn Site) ActiveU Fr ltac:(lia) ArrLo)as Dispatch.
assert(Emit:forall rn,cache_prologue_writer(fun q=>Live q /\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(launched_cache_emitter input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia) RX Evx Cur
(reached_trans _ _ _ _ _ _ RootEn Site) (eq_trans SameU In) Body Finished ltac:(lia) _ _).
- intros y0 (((Group & _) & _) & _).
destruct Group as(hp2 & os2 & fs2 & ws2 & Ptr2 & Align2 & High2 & _);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys (Lx & Fx);pose proof Lx as(Registered & ColdX & CacheX).
split.
+ split.
* refine(registered_table_heap_frame x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
* exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _ (or_introl eq_refl)) ColdX CacheX).
+ exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top (proj1 Registered) Region Framed Below Fx). }
refine(cache_prologue_from_writers Step u z0 r cut _ (path_mapped _ _ _ _ Me Site)
(conj LiveU (FrameRows en u SameU Initial FeeEn)) Body Finished ltac:(lia) (conj _(conj _ _))).
+ intros x0 y0 Mx0 (Gl0 & Dom & Byte & Words) (Lu & Fu).
split.
* refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
* pose proof(proj1(proj1 Lu))as(h & _ & _ & _ & Ph & Ah & Hh & _).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0) Fu).
constructor;[exact Ph|unfold heap_ptr_at;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|
exact Dom|exact Byte|intros a B0;apply Words;lia].
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 (Lx & Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(path_code _ _ (proj1 Mu) _ _ At0)as C.
assert(B0:b=function_body guestFn_move_ether)by(rewrite(Qdb.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(quiet_call_finishes_as_return x0 y0 (strlit "move_ether") args _ ls rt v C ltac:(vm_compute;reflexivity) Enter Run0 Flow)as(value & ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr & sender & recipient & Sn & Rc & QS & QR).
assert(O0:QpY.wrapper_packet_origin start cut (function_body guestFn_move_ether) (set_locals ls(dec_clock x0)) msg packet).
{ destruct O as(o & ls0 & ret0 & V & E & Ex0 & C0 & N & Hp & Earlier).
pose proof(evaluate_clock _ _ _ _ Ex0)as Bound;change(clock ret0<=clock o-1)in Bound.
exists o,ls0,ret0;exact(conj V(conj E(conj eq_refl(conj (N.le_trans _ _ _ C0 (N.le_trans _ _ _ Bound (N.le_sub_l _ _)))(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient
D U P Nib SpPl ltac:(lia) ltac:(lia) ltac:(lia) O0 (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ RootEn Site) Visit) Room Cover BsKey KeyLog
Sn Rc QS QR (fun q R=>Names q (reached_trans _ _ _ _ _ _ FromP (reached_trans _ _ _ _ _ _ Visit R))) Geo Cr (proj1 Lx) Run0 Time0 Fx))).
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 (Lx & Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D
(reached_trans _ _ _ _ _ _ RootEn Site) ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 (Lx & Fx).
pose proof(proj2(proj1 Fx))as(_ & rn & Count & _).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(path_code _ _ (proj1 Mu) _ _ At0)as C.
assert(B0:b=function_body guestFn_emit_transfer_log)by(rewrite(Qdb.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0
(conj Lx (eq_rect_r Rows Fx (with_count_same rn _ Count))))as(Ly & Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key (or_introl eq_refl))as Check;
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(run_keeps_key _ _ Cl (function_body guestFn_emit_transfer_log,set_locals ls(dec_clock x0)) C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.

End Words.
End Qco3.

Module QcZF.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import QbL Qb7 QgN QY QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QdB Qhi QaQ Qbk QfC Qbfq Qbfr QaK Qco QaL Qd3 Qjn Qaa Qac Qag QaY QJ Qaf QG QQ QN QT Qak QU Qad Qae Qai QbS Qaq QgC QaS Qu0 Qbg Qbs Qab Qmz Qam.

Import QSe QdE QBp Qbql QaDz Qv3 Qlh QFq QZ9 QFx QpE QnP QaE QZ.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import QeC Q8Z QgH QOl.

Lemma exact_preparation (sys post:S):
code sys=guest_table ->reached process_child_tail sys prepared post ->evaluate(preparation,sys)=(None,post).
Proof.
intros C Path.
destruct(reached_prepared_normal sys post C Path)as(mid & Run).
enough(post=mid)as -> by exact Run.
assert(Other:reached process_child_tail sys prepared mid).
{ change(reached(Seq Skip(Seq preparation prepared))sys prepared mid).
eapply reached_child;[|apply seq_right_run;exact Run].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct prepared_unique_tables as(Closed & Inv & _).
assert(Body:excludes_site(fun q=>negb(separated prepared_mark outside_preparation q))(outside_names above_system)process_child_tail=true)
by(vm_compute;reflexivity).
assert(Hit:prepared_mark prepared=true)by reflexivity.
set(mark:=prepared_mark)in *;set(outside:=outside_preparation)in *;set(root:=process_child_tail)in *;set(p:=prepared)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(excluded_reach (fun q=>negb(separated mark outside q)) (outside_names above_system) Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn [excludes_site];rewrite Hit;reflexivity).
exact(proj2(focused_unique mark outside Closed root sys p post
(marked_focused mark outside Closed root sys p post C Safe Path Live) Hit C p mid
(marked_focused mark outside Closed root sys p mid C Safe Other Live) Hit)).
Qed.
End QcZF.

Module QcZG.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGR Qa4 QYk QmH Qjx Qbp Qag Qcc Qd3 QkX QeY Qbt QG6 QbC Qca Qaq Qfg QaC QaI Qaj QY QU Qcn Qah QJ Qan Qaf Qab QQ Qbo QG QN QT QbH QcD Qc0 Qao.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque guest_table guestAst.
Import QahZ QazR QZ QaK QaMx Qej QqV QuN QFA Q1y QbA QKw Qak Qav Qaa QaP Qai Qax QcZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qeq QPM QRW QPj QhK QtZ Qaq Qwi QG QQ QT QN QJ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai QaS Qd3 QbH Qag Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import Qab QZ QdO Q3y QQR.
Open Scope N_scope.
Import QAJ Q3y.
Import Q4H QbV QKw QaK Qv5 Qyr Qeq QaHK Qax Qaz Qaq QaNn QhD QbL Qca QoS Qc7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGR Qa4 QYk QmH Qjx Qbp Qag Qcc Qd3 QkX QeY Qbt QG6 QbC Qca Qaq Qfg QaC QaI Qaj QY QU Qcn Qah QJ Qan Qaf Qab QQ Qbo QG QN QT QbH QcD Qc0 Qao.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque guest_table guestAst.
Import QahZ QaK QaMx Qej Q1y QbA Qak Qaa Qax QcZ.
Import QaS QRW QFA QqV QuN QaTL QPM QaQN QhK QtZ QSz QCH Q6K Q3S QKw QazR Qag.
Import QaIg Qaxj QHG QFh Qxj QUB QLw Qn4 Qbw Qhv QbC Qc0 Qac.
Import QdJ Qap.
Import QaJD QfS QaQ QaP Qai QgL QJI.
Import QEu Qo8.
Import QOI QiI Q58 Q3E Qbg.
Import QtL QD4.
Import QKW Qxw.
Import QwU QLJ Qe8 QcQ.
Import QaGv QrY.
Import QaBq Qaw Qas Qaz.
Import QHI.
Import QMn QtC Qeq QhD Qav QdE QZ.
Import QdO.
Import QKa Qnh QmH Qs6 Qcn Qao Qah.
Import Qan.
Import QuO Qkw QdI Qep QkX QJ Qbt Qca Qh0.
Import QrP Qe2.
Import QIY Qni.
Import Qv3.
Import QnP.
Import Qaz7 Qd8.
Import Qco QhQ QLl Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiF QY QT Qca QaW QiI QU Qpj Qav Qbl Qbg QgX QaK Qak Qep QQ QaS Qd3 Qeq Qrl Qab Qai QbA Qh0 QuV QgC Qyu QJq QfC QJ QaY Qac Qag QKH Qu3 Qq7 QCb QdB Qhi QBp Qkw QdI QgL QdE QeC Qaa QaQ QFW QN QG Qc7 Qad Qbk Qbs Qdq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QFx QFq QpE Qlh.
Import HostMemory.
Import QMF QOo Qa4 Qev QMj Qam Qaq.
Import QdJ Qap.
Import QfS QaQ QaP Qai QgL QJI.
Import QEu Qo8.
Import QOI QiI Q58 Qbg.
Import QtL QD4.
Import QKW Qxw.
Import QwU QLJ Qe8 QcQ.
Import QrY.
Import Qaw Qas Qaz.
Import QHI.
Import QMn QtC Qeq QhD Qav QdE QZ.
Import QdO.
Import QKa Qnh QmH Qs6 Qcn Qao Qah.
Import Qan.
Import QuO Qkw QdI Qep QkX QJ Qbt Qca Qh0.
Import QrP Qe2.
Import QIY Qni.
Import Qv3.
Import QnP.
Import Qd8.
Import Qco QhQ QLl Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiF QY QT Qca QaW QiI QU Qpj Qav Qbl Qbg QgX QaK Qak Qep QQ QaS Qd3 Qeq Qrl Qab Qai QbA Qh0 QuV QgC Qyu QJq QfC QJ QaY Qac Qag QKH Qu3 Qq7 QCb QdB Qhi QBp Qkw QdI QgL QdE QeC Qaa QaQ QFW QN QG Qc7 Qad Qbk Qbs Qdq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QFx QFq QpE Qlh.
Import HostMemory.
Import QMF QOo Qa4 Qev QMj Qam Qaq.
Import QEu Qo8.
Import QtL QD4.
Import QKW Qxw.
Import QwU QLJ Qe8 QcQ.
Import QrY.
Import Qaw Qas Qaz.
Import QHI.
Import QMn QtC Qeq QhD Qav QdE QZ.
Import QdO.
Import QKa Qnh QmH Qs6 Qcn Qao Qah.
Import Qan.
Import QuO Qkw QdI Qep QkX QJ Qbt Qca Qh0.
Import QrP Qe2.
Import QIY Qni.
Import Qv3.
Import QnP.
Import Qd8.
Import Qco QhQ QLl Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiF QY QT Qca QaW QiI QU Qpj Qav Qbl Qbg QgX QaK Qak Qep QQ QaS Qd3 Qeq Qrl Qab Qai QbA Qh0 QuV QgC Qyu QJq QfC QJ QaY Qac Qag QKH Qu3 Qq7 QCb QdB Qhi QBp Qkw QdI QgL QdE QeC Qaa QaQ QFW QN QG Qc7 Qad Qbk Qbs Qdq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QFx QFq QpE Qlh.
Import HostMemory.
Import QMF QOo Qa4 Qev QMj Qam Qaq.
Import QaAu Qd3.
Open Scope N_scope.
Import QaFY QadA QadQ QaO QaF QGb QSM QB2.
Import QRW QEA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qjz.
 
Local Example gas_used_decl:
FLOOKUP guest_table(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Definition link_field (ev a:word 64):=exists i,List.In i [16;112;168;176] /\a=(ev+n2w i)%w.
Lemma link_field_offset ev a:link_field ev a ->exists i,List.In i [16;112;168;176] /\a=(ev+n2w i)%w.
Proof. exact(fun H=>H). Qed.
Lemma link_store {F}(s t:state 64 F) ev a e off:
frame_record ev ->active_child s ev ->link_field ev a ->(off=192 \/ off=200) ->
QazR.word_locals s ->word_value e=true ->
evaluate(Store(gas_addr(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros (_ & Bound & _) Current Field O Loc One Run.
destruct(link_field_offset _ _ Field)as(i & I & ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite frame_slot_offset by lia;reflexivity).
destruct(bounded_store_effect _ e s t None (ev+n2w off)%w 8 (gas_address_eval s _ ev off Current)
ltac:(rewrite Addr;lia) ltac:(intros v V;rewrite(word_value_length s e v Loc One V);reflexivity) Run)as(_ & Keep).
apply Keep;unfold outside_interval;rewrite Addr;rewrite frame_slot_offset by (cbn in I;intuition lia);cbn in I;intuition lia.
Qed.
Theorem depth_prepare_link_field {F}(en t:state 64 F)ev msg ret a:
mapped en ->active_child en ev ->gas_cell en ev 112=panSem.Word msg ->handler_frame_cells ev ->frame_record ev ->
w2n msg+176<=scratchStart ->link_field ev a ->
(forall p s,reached depth_prepare en p s ->QazR.word_locals s) ->depth_prepare_outcome_cells en a ->
evaluate(depth_prepare,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i & I & ->);destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@tracked_word F a(memory en a)).
assert(Plan:preserves_phrase depth_prepare en P depth_prepare).
{ refine(invariant_check_sound depth_prepare en P(tracked_word_frame a(memory en a))
direct_prepare preparation_callee _ _ depth_prepare direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold direct_prepare in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+ apply(tracked_word_frame _ _ s z);[|exact Prior].
exact(arithmetic_read_only_sound no_reads no_reads_sound p Pure s z outcome(proj1 Ms)Eval).
+ apply prepare_store_exact in Stores;unfold P,tracked_word in *.
pose proof(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare en p s
(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(normal_store_flow _ _ _ _ _ Eval Flow)as ->.
* rewrite(link_store s z ev a (Var Local(strlit "used")) 200 Fr Current Field (or_intror eq_refl)(Loc _ _ Visit) eq_refl Eval);exact Prior.
* rewrite(link_store s z ev a (panLang.Const(n2w 0)) 192 Fr Current Field (or_introl eq_refl)(Loc _ _ Visit) eq_refl Eval);exact Prior.
* assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(reservoir_message_read en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(gas_cell s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(frame_slot_read s ev 72 w Current Slot Read)as Value.
destruct(stored_word s z _ _ _ _(increment_eval s _ msg(n2w 48)LocalMsg)Value Eval)as(_ & _ & Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_address in Eq by
(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+ unfold P,tracked_word in *.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+ apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(tracked_word_frame _ _ s z);[|exact Prior].
exact(arithmetic_read_only_sound _ no_reads_sound (function_body guestFn_frame_state_gas_used)
eq_refl (set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End QcZG.

Module Qasc.
 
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

Import QOf QY QT Qah Qca Qd6 Qdb QeX Qfg QfH Qqi Qcn Qo9 QZ QsG QpK QaK Qct Qak QxC QMa Qmz QCk QMm QbS Qa4 QQ QcZ QaS Qyc Qd3 QqV Qab Qai QaO QbA Qjx QGZ Qjz Qpm Qev QHz QjI QLe QfC QqP Qaf QhK QtZ Qwb QJ Qac QmR Qco QuN QeS Qaa QN QG QaF QgK Qrw QHT QsT Qjy QoS QLN Qao Qau QoU.
Import QFX.
Import QAR Qba1 Qa03.
Open Scope N_scope.

Local Opaque guest_table guestAst evaluate.

Import QaO0 QaIG QbmD.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Theorem head_prologue_fields input ctxt s0 k cut x en r fin ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
setter_tables_from start(cut+1) ->completed_authorizations start cut ->
timed_transfer_sites start cut ->
cut<=clock x ->reached QG.entry_call start process_launch_tail x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached QG.entry_call start prologue en ->state_frame en=state_frame x ->
evaluate(prologue,en)=(r,fin) ->finish_or_error r ->cut<=clock fin ->
precompile_observed_cell_lh ev a ->w2n ev<=w2n a ->
memory fin a=memory en a.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin Obs High.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct(prepared_message_root_exited input ctxt s0 k x cut D U P Setters (proj1 Auth) Time At)
as(ev' & rec' & Root & Gap & Cells & Fr & Lo).
pose proof Root as(E1 & E2 & _).
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof Fr as(FLo & FRoof & _);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Above:scratchStart<=w2n a)by lia.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=guest_table)by exact(path_code _ _ C0 _ _ Site).
destruct(gas_cell en ev 112)as[msg]eqn:Ptr;destruct(classic(quiet_transfer en msg))as[Quiet|Busy].
- exact(initialized_quiet_prologue_observed_lh input ctxt s0 k en ev msg a r fin D Site Even Fr Above Obs Ptr Quiet Run Flow).
- destruct(prepared_fresh_log_outcomes_exited input ctxt s0 k x cut D U P Setters (proj1 Auth) Time At)as(e & cursor & E & R & Fresh).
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
assert(Target:b=precompile_dispatch)by(rewrite(Qdb.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(initialized_dispatch_keeps_observed_cell_lh input ctxt s0 k site y args ls rt ev a o z D
(Qaa.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(modexp_division_frame a Above)Eval Good).
Qed.

 
Theorem start_call_cells input ctxt s0 k lower (x y:state 64 HostMemory.HostMemory) ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1+1) ->completed_authorizations start (lower+1) ->
timed_transfer_sites start (lower+1) ->
reached QG.entry_call start process_launch_tail x ->active_child x ev ->lower+1<=clock y ->
evaluate(Qco.start_call,x)=(None,y) ->
forall i,List.In i [16;112;168;176] ->gas_cell y ev i=gas_cell x ev i.
Proof.
intros D start U P Setters Auth Sites At E Time Call i Ii.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
destruct(initialized_launch_record input ctxt s0 k lower x ev D U P At ltac:(lia) E)as(rec & Fr & Cur & Lo & Gap).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty") D At ltac:(cbn;auto))as Empty.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Mx);apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity|lia|reflexivity]).
assert(Wide:w2n ev+280<=18446744073709551616)by(destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;lia).
assert(Ib:i<=232)by(cbn in Ii;intuition lia).
set(a:=(ev+n2w i)%w).
assert(Outside:handler_outside ev rec a).
{ split;[intros j K Eq;unfold a in Eq;apply(f_equal w2n)in Eq;cbn in K,Ii;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|
intro Eq;unfold a in Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
change(memory y a=memory x a).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(normal_call_has_clock _ _ _ _ _ Call)).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in *.
change(memory last a=memory en a).
destruct(classic(quiet_system_message x ev))as[Q|B].
+ exact(proj2(quiet_start_table_words en last ev rec ret Mx Empty E Cur Fr Gap Q Body) a Outside).
+ assert(Entry:reached process_launch_tail x (function_body guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with (rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
assert(Keep:forall pen z rr,reached(function_body guestFn_frame_start)en prologue pen ->
state_frame pen=state_frame en ->evaluate(prologue,pen)=(rr,z) ->finish_or_error rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Body Do)as T.
assert(Hi:w2n ev<=w2n a)by(unfold a;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
refine(head_prologue_fields input ctxt s0 k(lower+1)x pen rr z ev rec _ D U P Setters Auth Sites ltac:(lia)At E Cur
(Qaa.reached_trans _ _ _ _ _ _ At(Qaa.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(lower+1<=clock last)in Time;lia)_ Hi).
cbn in Ii;destruct Ii as[<-|[<-|[<-|[<-|[]]]]];[left;right;exists 16;split;[tauto|reflexivity]|right;exists 112;split;[tauto|reflexivity]|left;right;exists 168;split;[tauto|reflexivity]|left;right;exists 176;split;[tauto|reflexivity]]. }
exact(proj2(startup_protected_cell en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
End Qasc.

Module Qdy0.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import QbL Qb7 QgN QY QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QdB Qhi QaQ Qbk QfC Qbfq Qbfr QaK Qco QaL Qd3 Qjn Qaa Qac Qag QaY QJ Qaf QG QQ QN QT Qak QU Qad Qae Qai QbS Qaq QgC QaS Qu0 Qbg Qbs Qab Qmz Qam.

Import QSe QdE QBp Qbql QaDz Qv3 Qlh QFq QZ9 QFx QpE QnP QaE QZ.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import QgH QOl.


Import QaA Qao QcZF QbSx QbwH QcZG Qasc QhQ QkC Qa9k Qeq Qap4 Qbx Qah Qrw Qc6 QbE QbL Qb7 QgN Q8Z QeC.
Import panLang.
Local Opaque evaluate guest_table guestAst.

Theorem creation_start_path input ctxt s0 k lower (post last head finish:S) child out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prepared post ->active_child post child ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last) ->
reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->
exists x y,reached QG.entry_call start process_launch_tail x /\active_child x child /\
evaluate(Qco.start_call,x)=(None,y) /\state_frame head=state_frame y /\lower+1<=clock y /\
(forall i,List.In i [16;112;168;176] ->gas_cell x child i=gas_cell post child i).
Proof.
intros D start U P Root Active Run Visit DriveRun Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(returning_head_ticks _ _ _ (path_code _ _ (proj1 Mp) _ _ Visit) DriveRun)as Time.
pose proof(reached_clock _ _ _ _ Visit)as Top.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ (reached_root prepared post) Run)
as(s & t & Path & To & _ & Actual).
pose proof(path_mapped _ _ _ _ Mp To)as Ms.
destruct(returning_sequence Qco.start_call driver_tail s t _ eq_refl Actual)as(next & Call & Tail).
assert(Step:reached process_launch_tail s driver_tail next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(returning_sequence drive (panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back & Drive & Ret).
destruct(returning_local_call next back None _ _ Drive)as(q & ds & rt & out0 & last0 & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP guest_table(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mn) Fd L)as ->.
set(actual:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached process_launch_tail s driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).

pose proof(unique_prepared_driver post head actual (proj1 Mp) Visit (reached_trans _ _ _ _ _ _ To Rhead))as Heq.
assert(T:lower+1<=clock next).
{ rewrite Heq in Time;change(clock finish+2<=clock next-1)in Time;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root To)as RX.
destruct(snapshot_older_words input ctxt s0 k lower post s D U P Root ltac:(lia) Path)as(Gl & _).
assert(A:active_child s child)by(unfold active_child;now rewrite Gl).
exists s,next;refine(conj RX(conj A(conj Call(conj _ (conj T _))))).
- rewrite Heq;reflexivity.
- destruct(initialized_launch_record input ctxt s0 k lower s child D U P RX ltac:(pose proof(evaluate_clock _ _ _ _ Call);lia) A)
as(rec & Fr & Cur & Low & Gap).
rewrite Gl in Cur.
destruct(before_mark_state _ _ _ _ _ Path)as(atmark & Prefix & Data).
destruct(snapshot_effect post atmark rec (proj1 Mp) Cur Prefix)as(_ & Words).
intros i I;unfold gas_cell;rewrite <-(f_equal fst Data:memory atmark=memory s);apply Words.
destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi.
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
End Qdy0.

Module Qa6h.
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

Import Qbp QmH QY QT Qah Qca Qd6 QU Qn4 Q3y QkX QRW QahZ QGR QCH Qfg Qav QdO Qcn QZ QbL Qaq QaC Qaj QPM Qbo QaK Qak QaP QaG QazR QQ QaS QG6 QaMx Qd3 QaQN Qeq QaTL Qej QdN Qab Qai QaO QbA QKw Qe2 QEA Qaf QhK QtZ Qan QJ QaY Qbt Qag QAR QadQ Qbwn QaTf QbzT QaBP QeY QYk QSz Qcc QuN Qaa QN QQR QhD QG QaF Qc0 Qao QbH.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Example gas_used_decl:
FLOOKUP guest_table(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Definition link_field (ev a:word 64):=exists i,List.In i [16;112;168;176] /\a=(ev+n2w i)%w.
Lemma link_field_offset ev a:link_field ev a ->exists i,List.In i [16;112;168;176] /\a=(ev+n2w i)%w.
Proof. exact(fun H=>H). Qed.
Lemma link_store {F}(s t:state 64 F) ev a e off:
frame_record ev ->active_child s ev ->link_field ev a ->(off=192 \/ off=200) ->
QazR.word_locals s ->word_value e=true ->
evaluate(Store(gas_addr(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros (_ & Bound & _) Current Field O Loc One Run.
destruct(link_field_offset _ _ Field)as(i & I & ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite frame_slot_offset by lia;reflexivity).
destruct(bounded_store_effect _ e s t None (ev+n2w off)%w 8 (gas_address_eval s _ ev off Current)
ltac:(rewrite Addr;lia) ltac:(intros v V;rewrite(word_value_length s e v Loc One V);reflexivity) Run)as(_ & Keep).
apply Keep;unfold outside_interval;rewrite Addr;rewrite frame_slot_offset by (cbn in I;intuition lia);cbn in I;intuition lia.
Qed.
Theorem depth_prepare_link_field {F}(en t:state 64 F)ev msg ret a:
mapped en ->active_child en ev ->gas_cell en ev 112=panSem.Word msg ->handler_frame_cells ev ->frame_record ev ->
w2n msg+176<=scratchStart ->link_field ev a ->
(forall p s,reached depth_prepare en p s ->QazR.word_locals s) ->depth_prepare_outcome_cells en a ->
evaluate(depth_prepare,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i & I & ->);destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@tracked_word F a(memory en a)).
assert(Plan:preserves_phrase depth_prepare en P depth_prepare).
{ refine(invariant_check_sound depth_prepare en P(tracked_word_frame a(memory en a))
direct_prepare preparation_callee _ _ depth_prepare direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold direct_prepare in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+ apply(tracked_word_frame _ _ s z);[|exact Prior].
exact(arithmetic_read_only_sound no_reads no_reads_sound p Pure s z outcome(proj1 Ms)Eval).
+ apply prepare_store_exact in Stores;unfold P,tracked_word in *.
pose proof(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare en p s
(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(normal_store_flow _ _ _ _ _ Eval Flow)as ->.
* rewrite(link_store s z ev a (Var Local(strlit "used")) 200 Fr Current Field (or_intror eq_refl)(Loc _ _ Visit) eq_refl Eval);exact Prior.
* rewrite(link_store s z ev a (panLang.Const(n2w 0)) 192 Fr Current Field (or_introl eq_refl)(Loc _ _ Visit) eq_refl Eval);exact Prior.
* assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(reservoir_message_read en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(gas_cell s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(frame_slot_read s ev 72 w Current Slot Read)as Value.
destruct(stored_word s z _ _ _ _(increment_eval s _ msg(n2w 48)LocalMsg)Value Eval)as(_ & _ & Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_address in Eq by
(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+ unfold P,tracked_word in *.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+ apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(tracked_word_frame _ _ s z);[|exact Prior].
exact(arithmetic_read_only_sound _ no_reads_sound (function_body guestFn_frame_state_gas_used)
eq_refl (set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
 
Theorem return_link_fields input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_authorizations start lower ->
forall s en fin ev rec v,
reached QG.entry_call start preparation s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
reached preparation s depth_prepare en ->memory_globals en=memory_globals s ->
evaluate(depth_prepare,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
forall a,link_field ev a ->memory fin a=memory en a.
Proof.
intros D start U P Setters Raw prep en fin ev rec v Site Ev Cur Fr Gap Inside Same Run Cut a Field.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
assert(Time:lower<=clock prep)by(pose proof(path_clock_bound _ _ _ _ Inside);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(initialized_preparation_field input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg & Value & Ext).
assert(A:active_child en ev)by(unfold active_child in *;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:gas_cell en ev 112=panSem.Word msg)by(unfold gas_cell in *;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
assert(Auth:forall cell,cell=(ev+n2w 112)%w \/link_field ev cell ->authorization_word_sites en msg cell).
{ intros cell Choice te count Te Cnt Pos entry Deleg site s f args b ls rt Hits Here Class Enter.
assert(Off:exists i,List.In i [16;112;168;176] /\cell=(ev+n2w i)%w)by(destruct Choice as[->|F];[exists 112;split;[cbn;auto|reflexivity]|exact(link_field_offset _ _ F)]).
destruct Off as(i & Off & ->).
assert(Roof:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(descendant_write_separation deleg_body entry b _ _ (entry_reached _ _ _ _ _ _ _ _ _ Hits Here Enter)).
refine(empty_local_delegation_frame input ctxt s0 k en entry ev msg _ D (Raw prep en Site Time Inside Same (ex_intro _ v(ex_intro _ fin(conj Run Cut)))) Hit Deleg
(preparation_depth_arenas start prep en lower M (declaration_base _ _ _ D) U P Site Time Same)
A (proj1 Fr) Cells V Ext _ _ _).
- rewrite frame_slot_offset by(cbn in Off;intuition lia);pose proof(proj1 Fr);lia.
- apply(cursor_order_for start en rec _ (proj1 M)Hit);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite frame_slot_offset by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia. }
assert(Init:QazR.word_locals start).
{ change(QazR.word_locals s0);eapply declarations_keep_word_locals;[exact D|apply wl_empty]. }
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(High:w2n ev<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i & Fits & ->);rewrite frame_slot_offset by(cbn in Fits;intuition lia);lia. }
assert(Away:forall i,List.In i [48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ destruct(link_field_offset _ _ Field)as(i & Fits & ->);intros j J Eq;apply(f_equal w2n)in Eq.
rewrite !frame_slot_offset in Eq by(cbn in Fits,J;intuition lia);cbn in Fits,J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/ cell=a ->
table_writes_separate b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(initialized_delegation_word input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite frame_slot_offset by lia|];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app [48;56;80] [64;72;184;192] i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
apply(depth_prepare_link_field en fin ev msg v a Me A V Cells Fr Ext Field);[| |exact Run].
- intros p x At;exact(proj1(reached_word_locals QG.entry_call start p x (proj1 M) eq_refl Init(reached_trans _ _ _ _ _ _ Hit At))).
- intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold depth_helper in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
+ exact(run_memory_cell body(set_locals ls(dec_clock x))a (path_code _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qbo.checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ At)Enter)r z Body).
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

Theorem completed_child_cells input ctxt s0 k lower (p s:state 64 HostMemory.HostMemory) ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->completed_authorizations start lower ->
reached QG.entry_call start preparation p ->opened_child_layout p ev ->
evaluate(preparation,p)=(None,s) ->lower<=clock s ->
forall i,List.In i [16;112;168;176] ->gas_cell s ev i=gas_cell p ev i.
Proof.
intros D start U P Setters Auth Site Lay Run Cut i I.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
destruct(source_work_total statement_steps preparation p)as(work & W).
destruct(normal_preparation_mapped_trace p s work(proj1 Mp)Run W)as[(Same & _)|(depth & fin & v & j & _ & Entry & Body & _ & Same & _ & _ & To)].
- unfold gas_cell;now rewrite(f_equal fst Same:memory s=memory p).
- destruct Lay as(Fr & Act & rec & Cur & Gap).
pose proof(reached_return_time _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
pose proof(return_link_fields input ctxt s0 k lower D U P Setters (proj2 Auth) p depth fin ev rec v Site Act Cur Fr Gap To Entry Body ltac:(lia)
(ev+n2w i)%w (ex_intro _ i(conj I eq_refl)))as Keep.
unfold gas_cell;rewrite(f_equal fst Same:memory s=memory fin),Keep;now rewrite(f_equal fst Entry:memory depth=memory p).
Qed.

 
Theorem completed_operand_fields input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->completed_authorizations start lower ->depth_operand_fields start lower.
Proof.
intros D start U P Setters (_ & Ret).
exact(return_guarded_depth_operands input ctxt s0 k lower D U P Setters
(return_preparation_field_authorizations input ctxt s0 k lower _(fun ev a H=>or_introl H)D
(return_prepared_authorization_fields input ctxt s0 k lower D U P Ret))).
Qed.
End Qa6h.

Module QbX7.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import QbL Qb7 QgN QY QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QdB Qhi QaQ Qbk QfC Qbfq Qbfr QaK Qco QaL Qd3 Qjn Qaa Qac Qag QaY QJ Qaf QG QQ QN QT Qak QU Qad Qae Qai QbS Qaq QgC QaS Qu0 Qbg Qbs Qab Qmz Qam.

Import QSe QdE QBp Qbql QaDz Qv3 Qlh QFq QZ9 QFx QpE QnP QaE QZ.

Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import QgH QOl.


Import QaA Qao QcZF QbSx QbwH QcZG Qasc QhQ QkC Qa9k Qeq Qap4 Qbx Qah Qrw Qc6 QbE QbL Qb7 QgN Q8Z QeC.
Import panLang.
Local Opaque evaluate guest_table guestAst.


Import Qdy0 Qcn Qap4 Q8E QaQ Qaw QY QaE QhQ Qa6h QFX QhK QtZ.
Theorem creation_head_cells input ctxt s0 k lower (p post last head finish:S) child out msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->payment_seeds start lower ->
reached QG.entry_call start process_child_tail p ->opened_child_layout p child ->
gas_cell p child 112=panSem.Word msg ->child_message_links p child msg ->
reached process_child_tail p prepared post ->active_child post child ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last) ->
reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->
(forall i,List.In i [24;32;152;160] ->gas_cell head msg i=gas_cell p msg i) ->
active_child head child /\gas_cell head child 112=panSem.Word msg /\child_message_links head child msg /\
gas_cell head child 16=panSem.Word(n2w 0).
Proof.
intros D start U P Seeds Rp Layout Link Links To Active Run Visit Drive Cut Words.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Rp To)as Root.
pose proof(exact_preparation p post (path_code _ _ (proj1 M) _ _ Rp) To)as Prep.
pose proof(reached_trans _ _ _ _ _ _ Rp(child_tail_preparation_site p))as Site.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
destruct(Seeds lower (N.le_refl _))as(Setters & Auth & Busy & _).
destruct(Seeds (lower+1) ltac:(lia))as(_ & Auth1 & _).
pose proof(returning_head_ticks _ _ _ (path_code _ _ (path_code _ _ (proj1 M) _ _ Root) _ _ Visit) Drive)as T.
pose proof(reached_clock _ _ _ _ Visit)as T0.
pose proof(completed_child_cells input ctxt s0 k lower p post child D Up Sp (setter_tables_next _ _ Setters) Auth Site Layout Prep ltac:(lia))as Prepared.
pose proof(initialized_preparation_height input ctxt s0 k p child D Site (proj1(proj2 Layout)))as Zero.
destruct(creation_start_path input ctxt s0 k lower post last head finish child out D Up Sp Root Active Run Visit Drive Cut)
as(x & y & RX & ActiveX & StartRun & Head & Time & Snapped).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(start_call_cells input ctxt s0 k lower x y child D Up Sp (setter_tables_next _ _ (setter_tables_next _ _ Setters)) Auth1 (timed_transfer_sites_up start lower (lower+1) ltac:(lia) Busy) RX ActiveX Time StartRun)as Started.
assert(All:forall i,List.In i [16;112;168;176] ->gas_cell head child i=gas_cell p child i).
{ intros i I;rewrite <-(Prepared i I),<-(Snapped i I),<-(Started i I);unfold gas_cell;now rewrite(f_equal (@memory _ _) Head:memory head=memory y). }
split.
{ unfold active_child;rewrite(f_equal (@globals _ _) Head:globals head=globals y).
pose proof(run_keeps_key _ _ (proj1 active_writer_table)(Qco.start_call,x)(proj1 Mx) eq_refl _ _ StartRun)as K;rewrite K;exact ActiveX. }
split;[rewrite All by(cbn;auto);exact Link|].
split;[|rewrite All by(cbn;auto);exact Zero].
destruct Links as(A & B);unfold child_message_links in *.
change(theWord(gas_cell p child 168)=theWord(gas_cell p msg 152))in A;change(theWord(gas_cell p child 176)=theWord(gas_cell p msg 160))in B.
change(theWord(gas_cell head child 168)=theWord(gas_cell head msg 152) /\theWord(gas_cell head child 176)=theWord(gas_cell head msg 160)).
rewrite !All,!Words by(cbn;auto);exact(conj A B).
Qed.
End QbX7.

Module QbX8.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qaw QY Qd8 Qpj QaFE Qcf QDT QpG QaE Qri Qos Qw7 QaD Qa2 QagI QaH Q4Y Qar QaJ Qbe QaR QoJ.
Import Ast HostMemory.
Import SourceSemantics.
Import QaoL QqY QEF QhK Qjz QjI QkC Qai QbE QJ QaS QG Qaa QdL QcQ QaQ QKn QkA QB2 QiF Qam.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QbD0 QanN QaQn QbwH QhQ QQ Qaf QdE Qv3 QnP QSN Qis QlV QGb Qlh QaK Qc6 QbD Qaz QB2 Qdq Qik Qae.


Import Qcep QeC Q5n Q5o QBp QCb Qh0 Qd3 Q3E.
Import lemmas.
Local Opaque evaluate guestAst.
Import QaDz.
Import Qbql Qco3 QbSx Qbl Qas QgL Qap QdJ QNS.
Import QbX7 Q8E Qa9k Qeq QZ9 Qaq QU QN.
Section Replay.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_layout:=
forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
(~settled_root_entry head ->~matched_empty_root head ->
history_read_limit head dir (w2n tx) /\cache_read_layout head dir).

Theorem creation_launch_with_layout input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall p q,reached process_child_tail after p q ->creation_journal_names q log) ->
reached QG.entry_call start process_child_tail after ->lower<=clock last ->
opened_child_layout after frame ->has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
gas_cell after frame 112=Word msg ->runtime_tables_owning after bs tx msg fence first wide ->
creation_launch_layout ->
creation_launch_facts start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame.
Proof.
intros D Init U P Seeds Nib Sp Pl Geo BK KL Room Cover O Names Root Cut Open Child Msg Link Tables Layout
post To Run Active Live Ready head finish out Visit Body Time AtHead.
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp.
destruct(creation_start_origin start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame
input ctxt s0 k post head D Init U P Rp Cut Active ltac:(apply Cover;right;auto) ltac:(apply Cover;left;right;auto)
Room ltac:(destruct Geo as(_ & ? & ? & ? & _);lia) Run Live Ready Visit)
as(x & en & mid & rv & PX & Tx & In & At & Ev & T & H & Geometry & Initial & (Fee & St) & Fields & Words & _).
assert(Origin:wrapper_packet_origin start lower prepared post msg packet).
{ destruct O as(o & l & ret & V & E & Ex & C & N & Hp & Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
set(W:=(fun i v=>v=gas_cell after msg i):MessageWords).
assert(K:@words_kept W msg en).
{ intros i Hi;exact(Words i (proj2(message_offset_bound i Hi))). }
pose proof(@creation_started_journal W input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide post x en mid head frame rv D)as Step.
rewrite <-Init in Step.
destruct(Step U P Seeds Nib Sp Pl Geo BK KL Room Cover Origin
(fun q R=>Names _ q (reached_trans _ _ _ _ _ _ To R)) Rp PX Tx In At Ev T H Geometry Initial Fields
(conj Fee(conj St K)))as(_ & F & S0 & WordsH).
refine(conj F(conj S0(conj WordsH _))).
intros NS NM.
destruct(Layout post To Run Active Live Ready head finish out Visit Body Time AtHead NS NM)as(Limit & Cache).
refine(conj Limit(conj Cache _)).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp1).
pose proof(creation_head_cells input ctxt s0 k lower after post last head finish frame out msg D)as Cells.
rewrite <-Init in Cells.
refine(Cells U P Seeds Root Open Link _ To Active Run Visit Body Time WordsH).
pose proof(receipt_open_links input ctxt s0 k lower after frame msg D)as Links.
rewrite <-Init in Links.
refine(Links Up Sp1 Root _ Child Msg _ (runtime_access_handles after bs tx msg fence first wide Tables)).
- pose proof(reached_clock _ _ _ _ To);pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Tables as(hp & _ & _ & _ & _ & _ & High & _ & _ & _ & Mf & End & _).
change(w2n hp<=scratchStart)in High;lia.
Qed.
End Replay.
End QbX8.

Module QbIB.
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
Import Qcw Qby QtW QhU Qdu QjX Qdf Qio QgX QQ Qam Qar Qad QaX.
Open Scope N_scope.


Import Qis Qpw Qbk.

Import QrE Qj5 Qln.

 
Lemma creation_route_limit {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence packet stop area:
mapped s ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf ws dir floor fence ->
history_reads_within s dir (bounded_reads area tx) ->w2n tx<=w2n packet ->
table_heap_frame s t packet stop ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
history_reads_within t dir (bounded_reads area tx).
Proof.
intros M (hp & parts & records & zones & D & (old & fresh & B & T & G & _) & Ix & _)
(h & ps & rs & zs & Alt & Within) Tx [H P Al Span Bl Tr Dom Byte Older] Ac Id.
destruct(Ix hp old fresh (proj1 D) B T G)as(index & Name & _ & _ & Ready & _).
assert(hp=packet)by(pose proof(proj1 D)as A;unfold heap_ptr_at in A,H;rewrite H in A;now injection A).
assert(h=packet)by(pose proof(proj1 Alt)as A;unfold heap_ptr_at in A,H;rewrite H in A;now injection A).
subst hp h.
pose proof Within as(Pieces & Index & _).
assert(Keep:forall b len,directory_read_piece s packet dir ps rs zs b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len I a W;apply Older;unfold contained_word in W;pose proof(proj1(Pieces b len I));lia. }
assert(New:instance_ready t stop index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t packet stop _ _ _ (table_lanes index)_ Live (proj1 Span) W eq_refl Dom Byte).
intros b len a Seg Inside;apply Older;unfold contained_word in Inside.
pose proof(proj1(Index index Name (conj Base(conj W(conj Wide Live))) b len Seg));lia. }
exists stop,ps,rs,zs;split.
- exact(catalog_directory_piece_frame s t packet stop dir ps ps rs zs Alt M Dom Byte P (proj1 Span) (or_introl eq_refl) Ac Keep).
- exact(catalog_reads_within_frame s t packet stop dir ps ps rs zs _ index Alt Within Keep Name Id Ready New).
Qed.
End QbIB.

Module Qbtl.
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
Import Qcw Qby QtW QhU Qdu QjX Qdf Qio QgX QQ Qam Qar Qad QaX.
Open Scope N_scope.


Import Qis Qpw Qbk.

Import HostMemory.
Import Qd8 QaE QjX QbIB QgA QbGz Qbl Qaw QaQ QKF Qbk QhU.
Import Qis Qdf Qds Qn9 Qdu QiP QHK QbW QbK QdI Qep.
Import Qar.
Import Qio.
Import QaH.
Import Qa2.
Import Qcw.
Import QaX.
Import Qg5.
Import QBS.
Import Qa3.
Import QaR.

 
Definition frozen_piece (s:state 64 HostMemory.HostMemory) dir parts records zones index (b:word 64) len:=
exists hp,heap_ptr_at s hp /\(directory_read_piece s hp dir parts records zones b len \/instance_segments index b len).

Import Qj5 Qln.
Theorem scan_reads_fixed bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns (p:state 64 HostMemory.HostMemory) area:
creation_journal_bounds bs tx log bo arr floor ->
registered_scan_tables p bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns ->index_message_separation p msg ->
history_reads_within p dir (bounded_reads area tx) ->
exists parts records zones index,history_frozen p dir (w2n tx) parts records zones index /\
(forall b len,frozen_piece p dir parts records zones index b len ->area b len) /\
(forall hp old fresh warm,heap_ptr_at p hp ->
List.Forall2(represents_block_row p bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row p tx)tx_rows fresh ->List.Forall2(represents_block_row p msg)message_access_rows warm ->
forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready p hp r ->
forall b len c k,frozen_piece p dir parts records zones index b len ->instance_segments r c k ->segment_apart b len c k) /\
forall b len,frozen_piece p dir parts records zones index b len ->
(88<=w2n b /\24<=len /\w2n b+len<=w2n tx) /\w2n log+journal_bytes<=w2n b.
Proof.
intros(_ & LogBo & BoArr & ArrTx & Lo) (Runtime & Packet) IndexMsg (top & more & others & zs & Alt & Pieces & Idx & _).
destruct Packet as(hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Pack & Warm) & IX).
assert(top=hp)by(pose proof(proj1 Alt)as A;unfold heap_ptr_at in A,H;rewrite H in A;now injection A);subst top.
pose proof(history_directory_meet p hp dir parts records zones more others zs Dir Alt)as Meet.
set(rs:=fun v=>records v /\others v)in *.
assert(Origin:forall b len,directory_read_piece p hp dir parts rs zones b len ->directory_read_piece p hp dir more others zs b len).
{ intros b len P.
apply(directory_read_piece_origin p p hp hp dir more parts others zs Alt (fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] & L)|(ad & k & [_ A] & V & L)]];[now left|right;left;auto|right;right;exists ad,k;auto]. }
assert(FloorR:catalog_address_floor dir rs zones floor).
{ destruct Floor as(L & R & Z);split;[exact L|split];[intros ad [A _];exact(R ad A)|intros ad k b len [A _];exact(Z ad k b len A)]. }
assert(ReadIx:reusable_instance_ready p hp index)by exact(fresh_instance_is_reusable _ _ _ Ready).
exists parts,rs,zones,index.
split.
{ exists hp;split;[exact Meet|split;[split|split;[exact Name|exact Ready]]].
- intros b len P;exact(proj1(Pieces b len(Origin b len P))).
- intros r A R b len P;exact(proj1(Idx r A R b len P)). }
split.
{ intros b len (h & Ptr & R).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct R as[I|I];[exact(proj2(Pieces b len(Origin b len I)))|exact(proj2(Idx index Name Ready b len I))]. }
split.
- intros h os fs wrs Ptr Os Fs Wrs r In R b len c k (h1 & Ptr1 & Piece) Seg.
unfold heap_ptr_at in Ptr,Ptr1,H;rewrite H in Ptr,Ptr1;injection Ptr as <-;injection Ptr1 as <-.
assert(SameRow:forall x base specs xs ys,List.Forall2(represents_block_row p base)specs xs ->List.Forall2(represents_block_row p base)specs ys ->
List.In x xs ->exists y,List.In y ys /\table_address y=table_address x).
{ intros x base specs xs ys F;revert ys;induction F as[|sp a sps az Row F IH];intros ys G I;[destruct I|].
inversion G as[|sp' b0 sps' bz RowB G'];subst;destruct I as[<-|I].
- exists b0;split;[now left|].
unfold represents_block_row in Row,RowB.
destruct Row as((_ & Row) & _),RowB as((_ & RowB) & _);rewrite Row in RowB;now injection RowB.
- destruct(IH _ G' I)as(y & Iy & Ey);exists y;split;[now right|exact Ey]. }
assert(Cat:account_list_catalog p hp parts rs zones)by exact(proj2(proj2(proj2(proj2(proj2 Meet))))).
assert(TablePiece:catalog_separates_table parts records zones r ->directory_read_piece p hp dir parts rs zones b len ->segment_apart b len c k).
{ intros Cs P;destruct(Cs c k Seg)as(Cov & Recs & Zs).
exact(catalog_pieces_apart p hp dir parts rs zones c k Cat Cov(fun ad A=>Recs ad(proj1 A))(fun ad j q m A=>Zs ad j q m(proj1 A)) b len P). }
apply List.in_app_or in In as[In|In].
+ assert(Member:List.In r(old++fresh)).
{ assert(Find:exists y,List.In y(old++fresh) /\table_address y=table_address r).
{ apply List.in_app_or in In as[In|In].
- destruct(SameRow r _ _ _ _ Os Bl In)as(y & Iy & Ey);exists y;split;[apply List.in_or_app;now left|exact Ey].
- destruct(SameRow r _ _ _ _ Fs Tr In)as(y & Iy & Ey);exists y;split;[apply List.in_or_app;now right|exact Ey]. }
destruct Find as(y & Iy & Ey).
pose proof(proj1(proj1 Group y Iy))as Ry.
rewrite(reusable_address_unique p hp hp r y R Ry(eq_sym Ey));exact Iy. }
destruct Piece as[P|P];[exact(TablePiece(Sep r Member)P)|].
enough(Z:segment_apart c k b len)by(unfold segment_apart in *;tauto).
refine(Apart c k b len _ P);right;right;exists r;split;[exact Member|exact Seg].
+ destruct Piece as[P|P].
* apply TablePiece;[|exact P].
destruct Warm as(_ & warm & Wr & All).
destruct(SameRow r _ _ _ _ Wrs Wr In)as(y & Iy & Ey).
destruct(All y Iy)as(Ry & Sy).
rewrite(reusable_address_unique p hp hp r y R Ry(eq_sym Ey));exact Sy.
* exact(proj2(IndexMsg hp index H Name Ready b len P)wrs r c k Wrs In R Seg).
- intros b len (h1 & Ptr1 & Piece).
unfold heap_ptr_at in Ptr1,H;rewrite H in Ptr1;injection Ptr1 as <-.
destruct Piece as[P|P].
+ pose proof(directory_piece_bounds p hp dir parts rs zones Meet b len P).
pose proof(proj1(Pieces b len(Origin b len P))).
pose proof(catalog_read_piece_floor p hp dir parts rs zones floor(proj2(proj2(proj2(proj2(proj2 Meet)))))FloorR b len P).
lia.
+ assert(Wide:24<=len).
{ destruct ReadIx as(_ & _ & Wd & (Min & _ & _ & _ & End & pos & next & live & slots & Lay & _)).
pose proof Lay as((TR & NR & OR) & KF & KN & _);clear -P Wd Min.
unfold instance_segments,array_segments,table_segment in P;destruct P as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
unfold array_capacity,Qar.table_stride in *;nia. }
pose proof(proj1(Idx index Name Ready b len P)).
pose proof(reusable_table_start p hp index b len ReadIx P).
lia.
Qed.
End Qbtl.

Module Qb5D.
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
Import Qcw Qby QtW QhU Qdu QjX Qdf Qio QgX QQ Qam Qar Qad QaX.
Open Scope N_scope.


Import Qis Qpw Qbk.

Import HostMemory.
Import Qd8 QaE QjX QbIB QgA QbGz Qbl Qaw QaQ QKF Qbk QhU.
Import Qis Qdf Qds Qn9 Qdu QiP QHK QbW QbK QdI Qep.
Import Qar.
Import Qio.
Import QaH.
Import Qa2.
Import Qcw.
Import QaX.
Import Qg5.
Import QBS.
Import Qa3.
Import QaR.


Import Qbtl QAr Qcm Qbe Qb8 QbJ.
Import ListNotations.

Import Qj5 Qln.
Theorem creation_route_regions (s t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf ws dir floor msg fence first hp stop (owns:word 64->N->Prop) area:
wrapper_scan_seed s bs pl rows n bo arr tx log buf ws dir floor fence ->
warmed_message_tables s msg fence first ->
creation_journal_bounds bs tx log bo arr floor ->
message_tables_owning s bs tx msg fence first owns ->
table_heap_frame s t hp stop ->w2n hp+96<=w2n stop ->
(forall k,List.In k [strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
history_reads_within t dir (bounded_reads area tx) ->
exists parts records zones index,history_frozen t dir (w2n tx) parts records zones index /\
let piece:=frozen_piece t dir parts records zones index in
(forall b len,piece b len ->w2n log+journal_bytes<=w2n b /\w2n b+len<=w2n tx) /\
(forall b len,piece b len ->area b len) /\
message_tables_owning s bs tx msg fence first (fun b len=>owns b len \/piece b len) /\
runtime_tables_owning t bs tx msg fence first (add_interval (fun b len=>owns b len \/piece b len) hp stop).
Proof.
intros Seed Warmed Bounds0 Tables Frame Room Keys Limit.
pose proof Frame as[Ptr Stop Al Span BG TG Dom Byte Keep].
pose proof(reserve_message_buffer s t bs tx msg fence first hp stop owns Tables Ptr Stop Al ltac:(lia) BG TG Dom Byte Keep)as After.
destruct(Seed t hp stop msg first _ Warmed Frame Keys (seed_owned_runtime_tables _ _ _ _ _ _ _ After)
(or_intror(conj eq_refl eq_refl)))as(Scan & Index & _).
destruct(scan_reads_fixed bs pl rows n bo arr tx log buf ws dir floor hp _ msg fence first _ t area Bounds0 Scan Index Limit)
as(parts & records & zones & index & Frozen & Safe & Clear & SpanR).
exists parts,records,zones,index;split;[exact Frozen|intro piece].
split;[intros b len R;destruct(SpanR b len R)as((_ & _ & L) & E);auto|].
split;[exact Safe|].
assert(New:message_tables_owning s bs tx msg fence first(fun b len=>owns b len \/piece b len)).
{ destruct Tables as(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len [I|R];[exact(Bounds b len I)|destruct(SpanR b len R)as((L & W & E) & _);lia]]].
assert(B:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(T:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(W:List.Forall2(represents_block_row t msg)message_access_rows warm).
{ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
destruct(extend_ordered_tables s t hp stop stop owns ((old++fresh)++warm) [] Gr Unique (fun b n O=>proj2(proj2(Bounds b n O))) ltac:(lia) Dom Byte Keep ltac:(cbn;lia))as(G & _).
rewrite app_nil_r in G;split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(Ready & Away);split;[exact Ready|].
intros b len c k [O|R] Seg;[exact(Away b len c k O Seg)|].
exact(Clear stop old fresh warm Stop B T W r I (fresh_instance_is_reusable _ _ _ (proj1(proj1 G r I))) b len c k R Seg). }
split;[exact New|].
apply seed_owned_runtime_tables.
exact(reserve_message_buffer s t bs tx msg fence first hp stop _ New Ptr Stop Al ltac:(lia) BG TG Dom Byte Keep).
Qed.
End Qb5D.

Module QbX9.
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
Import Qcw Qby QtW QhU Qdu QjX Qdf Qio QgX QQ Qam Qar Qad QaX.
Open Scope N_scope.


Import Qis Qpw Qbk.

Import HostMemory.
Import Qd8 QaE QjX QbIB QgA QbGz Qbl Qaw QaQ QKF Qbk QhU.
Import Qis Qdf Qds Qn9 Qdu QiP QHK QbW QbK QdI Qep.
Import Qar.
Import Qio.
Import QaH.
Import Qa2.
Import Qcw.
Import QaX.
Import Qg5.
Import QBS.
Import Qa3.
Import QaR.


Import Qbtl QAr Qcm Qbe Qb8 QbJ.
Import ListNotations.


Import Qbh Qbs Qbg QN Qah QE8 QJ QaRf.
Import panLang.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition no_builder_init (f:mlstring):bool:=(no_fresh_tx f &&negb(bool_decide(f=strlit "bal_init")))%bool.
Example account_names_closed:List.forallb(Qah.entry_ok (strlit "bal_accounts") no_builder_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example index_names_closed:List.forallb(Qah.entry_ok (builder_index_name false) no_builder_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example account_names_route:keeps_key (strlit "bal_accounts") no_builder_init Qbh.route_site=true.
Proof. vm_compute;reflexivity. Qed.
Example index_names_route:keeps_key (builder_index_name false) no_builder_init Qbh.route_site=true.
Proof. vm_compute;reflexivity. Qed.

Theorem creation_route_frozen (route t:S) q bs tx log msg fence first packet stop (owns:word 64->N->Prop) dir parts records zones index:
mapped route ->reached Qbh.route_site route q t ->
heap_ptr_at route stop ->w2n packet<=w2n stop ->
history_frozen route dir (w2n tx) parts records zones index ->
let piece:=frozen_piece route dir parts records zones index in
(forall b len,piece b len ->w2n log+journal_bytes<=w2n b /\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->owns b len) ->owns packet(w2n stop-w2n packet) ->
runtime_tables_owning t bs tx msg fence first owns ->
(forall a,creation_band tx log owns a ->memory t a=memory route a) ->
history_frozen t dir (w2n tx) parts records zones index.
Proof.
intros M Path H Room Frozen piece Span Sub Packet (hp & os & fs & ws & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits) Keep.
refine(history_frozen_step route t dir _ _ _ _ _ stop hp Frozen M H P
ltac:(pose proof(Fits _ _ Packet);lia) (reached_domain _ _ _ _ Path)
(Qbg.reached_byte_order _ _ _ _ Path)
(proj2(reached_keeps_key _ _ account_names_closed _ _ _ _ (proj1 M) account_names_route Path))
(proj2(reached_keeps_key _ _ index_names_closed _ _ _ _ (proj1 M) index_names_route Path)) _).
intros b len Seg a W;apply Keep.
assert(R:piece b len)by(exists stop;auto).
destruct(Span b len R)as(Lo & Hi);unfold contained_word in W.
split;[lia|split;[lia|exists b,len;exact(conj(Sub b len R)W)]].
Qed.
End QbX9.

Module Qceq.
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
Import Qcw Qby QtW QhU Qdu QjX Qdf Qio QgX QQ Qam Qar Qad QaX.
Open Scope N_scope.


Import Qis Qpw Qbk.

Import HostMemory.
Import Qd8 QaE QjX QbIB QgA QbGz Qbl Qaw QaQ QKF Qbk QhU.
Import Qis Qdf Qds Qn9 Qdu QiP QHK QbW QbK QdI Qep.
Import Qar.
Import Qio.
Import QaH.
Import Qa2.
Import Qcw.
Import QaX.
Import Qg5.
Import QBS.
Import Qa3.
Import QaR.


Import Qbtl QAr Qcm Qbe Qb8 QbJ.
Import ListNotations.


Import Qbh Qbs Qbg QN Qah QE8 QJ QaRf.
Import panLang.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QbX9 QlV QcA Qiz.

 
Theorem creation_cached_layout (route head:S) q (bs tx log msg fence first packet stop:word 64) (owns:word 64->N->Prop) dir parts records zones index:
mapped route ->reached Qbh.route_site route q head ->
heap_ptr_at route stop ->w2n tx<=w2n packet ->w2n packet<=w2n stop ->
history_frozen route dir (w2n tx) parts records zones index ->
let piece:=frozen_piece route dir parts records zones index in
(forall b len,piece b len ->w2n log+journal_bytes<=w2n b /\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->owns b len) ->owns packet(w2n stop-w2n packet) ->
runtime_tables_owning head bs tx msg fence first owns ->
(forall b len,piece b len ->forall a,contained_word b len a ->memory head a=memory route a) ->
(forall ws item,live_cache head ws item ->forall b len,piece b len ->
forall c k,instance_segments item c k ->segment_apart b len c k) ->
history_read_limit head dir (w2n tx) /\cache_read_layout head dir.
Proof.
intros M Path H Before Room Frozen piece Span Sub Packet T Keep Away.
assert(AtHead:history_frozen head dir (w2n tx) parts records zones index).
{ refine(creation_route_frozen route head q bs tx log msg fence first packet stop (add_interval piece packet stop)
dir parts records zones index M Path H Room Frozen Span (fun b len R=>or_introl R)
(or_intror(conj eq_refl eq_refl)) (runtime_subset head bs tx msg fence first _ owns T _) _).
- intros b len [I|[-> ->]];[exact(Sub b len I)|exact Packet].
- intros a (_ & Hi & b & len & [I|[-> ->]] & W).
+ exact(Keep b len I a W).
+ unfold contained_word in W;lia. }
split;[exact(history_frozen_limit _ _ _ _ _ _ _ AtHead)|].
destruct AtHead as(top & New & _ & Key & Ready).
exists top,parts,records,zones,index;split;[exact New|split;[exact Key|split;[exact Ready|]]].
destruct Frozen as(hp & Old & _).
intros ws item Live b len P;apply(Away ws item Live b len).
exists hp;split;[exact(proj1 Old)|].
destruct P as[D|I];[left|now right].
refine(directory_read_piece_origin route head hp top dir parts parts records zones Old _ b len D).
intros c k C a W;refine(Keep c k _ a W);exists hp;exact(conj(proj1 Old)(or_introl C)).
Qed.
End Qceq.

Module Qb5E.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qaw QY Qd8 Qpj QaFE Qcf QDT QpG QaE Qri Qos Qw7 QaD Qa2 QagI QaH Q4Y Qar QaJ Qbe QaR QoJ.
Import Ast HostMemory.
Import SourceSemantics.
Import QaoL QqY QEF QhK Qjz QjI QkC Qai QbE QJ QaS QG Qaa QdL QcQ QaQ QKn QkA QB2 QiF Qam.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QbD0 QanN QaQn QbwH QhQ QQ Qaf QdE Qv3 QnP QSN Qis QlV QGb Qlh QaK Qc6 QbD Qaz QB2 Qdq Qik Qae.


Import Qcep QeC Q5n Q5o QBp QCb Qh0 Qd3 Q3E.
Import lemmas.
Local Opaque evaluate guestAst.
Import QaDz.
Import Qbql Qco3 QbSx Qbl Qas QgL Qap QdJ QNS.
Import QbX7 Q8E Qa9k Qeq QZ9 Qaq QU QN.
Import QbX8 Qceq Qbtl Qis QaRf QcA Qbh Qbk Qad Qaa QaX Qam QaE Qar.
Section Replay.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Variable route:S.
Definition creation_directory_steps (piece:word 64->N->Prop):=

forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
(~settled_root_entry head ->~matched_empty_root head ->
(forall b len,piece b len ->forall a,contained_word b len a ->memory head a=memory post a) /\
(forall ws0 item,live_cache head ws0 item ->forall b len,piece b len ->
forall c k,instance_segments item c k ->segment_apart b len c k)).


Theorem creation_layout_from_steps parts records zones index:
mapped route ->reached Qbh.route_site route process_child_tail after ->
heap_ptr_at route stop ->w2n tx<=w2n packet ->w2n packet<=w2n stop ->
history_frozen route dir (w2n tx) parts records zones index ->
let piece:=frozen_piece route dir parts records zones index in
(forall b len,piece b len ->w2n log+journal_bytes<=w2n b /\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->wide b len) ->wide packet(w2n stop-w2n packet) ->
(forall b len,piece b len ->forall a,contained_word b len a ->memory after a=memory route a) ->
creation_directory_steps piece ->
creation_launch_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame.
Proof.
intros M Path H Before Room Frozen piece Span Sub Packet Read Steps post Hit Run A L Ready head finish out Visit Body Time Live NS NM.
destruct(Steps post Hit Run A L Ready head finish out Visit Body Time Live NS NM)as(Keep & Away).
refine(creation_cached_layout route head driver bs tx log msg fence first packet stop wide dir parts records zones index
M (reached_trans _ _ _ _ _ _ Path (reached_trans _ _ _ _ _ _ Hit Visit)) H Before Room Frozen Span Sub Packet
(proj1(proj1 Live)) _ Away).
destruct Ready as(_ & _ & _ & _ & Bank).
intros b len R a W;rewrite(Keep b len R a W),<-(Read b len R a W).
apply Bank;destruct(Span b len R)as(Lo & Hi);unfold contained_word in W.
split;[lia|split;[lia|exists b,len;exact(conj(Sub b len R)W)]].
Qed.
End Replay.
End Qb5E.

Module Q78.
 
Import Q1c.
Import QbX2 Qa2l QB2 QGb QSM Qan8 Qbe QaD QoJ QaQ QGV.
Import HostMemory.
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
Import Qaw QiF Qavb Qby Qas QY QT QU Qd8 Qbl QZ QaE QQ Qab QcQ QJ Qac QbK Qq7 QaGh QdB Q4e Qhi QaDS Qhq Qam QaJ Qad QaR Qdq.
Import alignment.
Import QadA Qac.
Import lemmas.
Import QuO QLB QB2 QGb Qos QiL QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QmH QY QT Qah Qca QiI QU QkX Qs6 QdO Qbl Qcn QZ Qaq Qbg QgX QaK Qep Qa4 QQ QaS Qd3 Qeq Qrl QZp QtL Qab QbA Qh0 QuV QfC Qan QJ QaY Qbt Qag Qkw QdI QgL QeC Qaa QaQ QN QG Qc7 Qad Qbs Qxw.
Import QaUJ QamF Q5s Qv3 Qlh QpE QnP Qae.
Import HostMemory.
Import QaHv Qa2k Qacs Qdi Qam QaR QbK.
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
Import QbJ QY QHA QFf QZ QaE Qos QiL QGV QHK QN Qam Qar QaJ Qad QaR Qdq.
Import QB2 Qbk QaQ Qq7 QHH.
Import QaBc QaGg Qa2 QaD Qbe QGb QSM QoJ.
Import HostMemory.
Import Qbi.
Import QT.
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
Import QbJ QY QHA QFf QZ QaE Qos QiL QGV QHK QN Qam Qar QaJ Qad QaR Qdq.
Import QB2 Qbk QaQ Qq7 QHH.
Import QaBc QaGg Qa2 QaD Qbe QGb QSM QoJ.
Import HostMemory.
Import Qas5 QbM4 Qj3 Qa8J QQ Qaf Qaa QU QaG Qbw.
Import QaGh QbM5 Qa1O QbG Qko Qarl Qdi QaHv Qacs QaX QH0 Qa3.
Import QGb QSM QLB QR7 QaLE Qa2l QaKc QadQ Qbes.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QNS.
Import QkC Qbr Qde.
Import QE8.
Import Qbb.
Import Qiq.
Import Qak.
Import QaV.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(function_body guestFn_jset).
Class ReadPieces:Type:={read_piece:word 64->N->Prop;read_value:word 64->word_lab 64->Prop;read_world:word 64;read_block:word 64}.
Section Reads.
Context {reads:ReadPieces}.
Definition read_names (s:S):=
FLOOKUP(globals s)(strlit "ws")=Some(ValWord read_world) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord read_block).
Definition read_band (log b:word 64) len:=
w2n log+journal_bytes<=w2n b \/(w2n read_world<=w2n b /\w2n b+len<=w2n read_block).
Definition reads_kept (log:word 64)(owns:word 64->N->Prop)(tx:word 64)(s:S):=
(forall b len,read_piece b len ->owns b len /\read_band log b len /\w2n b+len<=w2n tx) /\
(forall b len a,read_piece b len ->contained_word b len a ->read_value a(memory s a)) /\read_names s.
Definition untouched_reads (log:word 64)(owns:word 64->N->Prop)(s:S) tx fence:=untouched_storage s tx fence /\reads_kept log owns tx s.
Lemma read_names_kept (s t:S):
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->read_names s ->read_names t.
Proof. intros W B (Ws & Bs);split;[now rewrite W|now rewrite B]. Qed.
Lemma reads_keep (s t:S) log owns tx:
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall b len a,read_piece b len ->contained_word b len a ->owns b len ->read_band log a 8 ->w2n a+8<=w2n tx ->memory t a=memory s a) ->
reads_kept log owns tx s ->reads_kept log owns tx t.
Proof.
intros W Bk K (B & V & N0);split;[exact B|split;[|exact(read_names_kept s t W Bk N0)]].
intros b len a P C;destruct(B b len P)as(O & Lo & Hi).
rewrite(K b len a P C O);[exact(V b len a P C)| |].
- unfold contained_word in C;destruct Lo as[Lo|(Lo & Up)];[left|right];lia.
- unfold contained_word in C;lia.
Qed.
Lemma block_run (p:prog 64)(s t:S) r:
code s=guest_table ->keeps_key(strlit "bs")no_fresh_tx p=true ->evaluate(p,s)=(r,t) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs").
Proof.
intros C K Run.
pose proof(proj1(forallb_forall _ _)miss_layout_keys (strlit "bs") ltac:(cbn;tauto))as Keys;apply andb_true_iff in Keys as[Closed _].
exact(run_keeps_key _ _ Closed(p,s) C K r t Run).
Qed.
 

Lemma world_run (p:prog 64)(s t:S) r:
code s=guest_table ->keeps_key(strlit "ws")after_init_name p=true ->evaluate(p,s)=(r,t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C K Run;exact(run_keeps_key _ _ (proj1 ws_pointer_after_init)(p,s) C K r t Run). Qed.
Lemma world_reach (p q:prog 64)(s t:S):
code s=guest_table ->keeps_key(strlit "ws")after_init_name p=true ->reached p s q t ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C K At;exact(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) p s q t C K At)). Qed.
Lemma same_journal {guard:word 64->N->Prop} bs msg tx log fence first (owns:word 64->N->Prop) (Bound:w2n log+journal_bytes<=w2n tx) (s t:S):
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
fee_links tx log s ->(untouched_reads log guard) s tx fence ->
fee_links tx log t /\(untouched_reads log guard) t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee (St & Reads).
destruct(QadQ.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F & U).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
refine(conj F(conj U(reads_keep _ _ _ _ _ ltac:(now rewrite Gl) ltac:(now rewrite Gl) _ Reads)));intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
(forall i,List.In i message_offsets ->gas_cell site msg i=gas_cell e msg i) ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") ->
fee_links tx log e ->(untouched_reads log guard) e tx fence ->
fee_links tx log site /\(untouched_reads log guard) site tx fence.
Proof.
intros A B C D E F G H I J K L W Wk Fee (St & Reads).
destruct(QLB.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe & U).
destruct A as(h0 & _ & _ & _ & P0 & _ & _ & BT0 & TF0 & FM0 & MF0 & FH0 & Bg0 & _).
pose proof(warm_heap_unique e h0 hp P0 C);subst h0.
pose proof(proj2(proj2 Reads))as(Wn & Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk F _ Reads)));intros b len a Pc Cw Ow Lo Hi.
apply J;destruct Lo as[Lo|(Lo & Up)];rewrite ?Bg0 in *;lia.
Qed.
Lemma fee_links_scratch {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns key low:
low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->
owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") ->
(forall w a,FLOOKUP(globals e)(strlit "ws")=Some(ValWord w) ->w2n w<=w2n a ->w2n a+8<=w2n bs ->w2n a+8<=w2n hp ->memory site a=memory e a) ->
fee_links tx log e ->(untouched_reads log guard) e tx fence ->
fee_links tx log site /\(untouched_reads log guard) site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Wk LowW Fee (St & Reads).
destruct(QR7.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe & U).
destruct G as(h0 & _ & _ & _ & P0 & _ & _ & BT0 & TF0 & FM0 & MF0 & FH0 & Bg0 & _).
pose proof(warm_heap_unique e h0 hp P0 H);subst h0.
pose proof(proj2(proj2 Reads))as(Wn & Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk K _ Reads)));intros b len a Pc Cw Ow Lo Hi.
destruct Lo as[Lo|(Lo & Up)];rewrite ?Bg0 in *;[apply O;lia|apply(LowW _ a Wn);lia].
Qed.
Theorem mark_fee_links (s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owns bs 80 ->owns fence(w2n first-w2n fence) ->mark_query s in_block row dst key owns ->
owns tx 72 ->owns log journal_bytes ->
fee_links tx log s ->(untouched_reads log owns) s tx fence ->
fee_links tx log t /\(untouched_reads log owns) t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee (St & Reads).
destruct(QaLE.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe & U).
refine(conj Fe(conj U(reads_keep _ _ _ _ _ (world_run (function_body guestFn_htab_set) _ _ _ (proj1 E) eq_refl I) (block_run (function_body guestFn_htab_set) _ _ _ (proj1 E) eq_refl I) _ Reads)));intros b len a Pc Cw Ow Lo Hi.
exact(proj1(mark_keeps_regions s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I)b len a Ow Cw).
Qed.
Theorem mutable_set_rollback (s t:S)bs tx msg fence first owns log row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
owns fence(w2n first-w2n fence) ->
owns bs 80 ->owns tx 72 ->owns log journal_bytes ->
List.In row tx_rows ->record_offset row<>32 ->
gas_cell s tx(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
owned_query (record_key_size row) owns key ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
fee_links tx log s ->(untouched_reads log owns) s tx fence ->
fee_links tx log t /\(untouched_reads log owns) t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee (St & Reads).
destruct(Qa2l.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe & U).
refine(conj Fe(conj U(reads_keep _ _ _ _ _ (world_run (function_body guestFn_htab_set) _ _ _ (proj1 H) eq_refl M) (block_run (function_body guestFn_htab_set) _ _ _ (proj1 H) eq_refl M) _ Reads)));intros b len a Pc Cw Ow Lo Hi.
exact(proj1(mark_keeps_regions s t bs tx msg fence first owns (Some false) row dst key value ret A E G H I J K M)b len a Ow Cw).
Qed.
Theorem mutable_jset_rollback (s t:state 64 HostMemory.HostMemory)bs tx log msg fence first (owns:word 64->N->Prop) spec dst key val rv:
mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log journal_bytes ->creation_journal_names s log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
List.In(record_offset spec)[16;48;64] ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->runtime_tables_owning s bs tx msg fence first owns ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
fee_links tx log s ->(untouched_reads log owns) s tx fence ->
fee_links tx log t /\(untouched_reads log owns) t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown (J & Cap) Before After Member Off Slot Mut Query Tab K0 Value R Run (Links & J0) St.
pose proof R as(h & os & fs & ws0 & Ptr & Ah & Max & BL & TL & MF & Ff & Fh & Bs & Ts & _ & Tr & _ & _ & _ & Bounds).
destruct(row_binding_member s tx _ _ spec Tr Member)as(xs & q & ys & _ & (Dd & _) & _).
destruct(mutable_jset_writer s t h tx log dst key val rv (record_offset spec) Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)
J Cap Tab K0 Value Ah ltac:(lia) ltac:(lia) Mut (conj Dd Slot) J0 Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write & Je).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(reserved_tables_across_journal s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown
(Nm _ (or_introl eq_refl)) (Nm _ (or_intror(or_introl eq_refl))) Dom Byte Write)as Ren.
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first h top owns log journal_bytes 0 R Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown) _ _ Dom Byte (N.le_0_l _) (or_introl eq_refl) _ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:gas_cell en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Se:untouched_storage en tx fence).
{ destruct St as(St & _);refine(untouched_by_frame s en tx fence St _ Dom _).
- destruct St as((addr & _ & (_ & Field0) & _ & Low & High) & _).
intros tab Sl;rewrite Field0 in Sl;injection Sl as <-.
split;[rewrite <-Field0|split];unfold gas_cell;apply Write;
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:reads_kept log owns tx en).
{ pose proof(proj2(proj2(proj2(proj2 St))))as Bn;rewrite Bs in Bn;injection Bn as Bn.
refine(reads_keep s en _ _ _ _ _ _ (proj2 St)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- apply Nm;now left.
- intros b len a _ _ _ Lo Hi;apply Write;destruct Lo as[Lo|(Lo & Up)];rewrite <-?Bn in *;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF
OwnB OwnT Jown
Member ltac:(cbn[List.In]in Mut;lia) Field (path_mapped _ _ _ _ Ms Visit) T K V Query Exec (conj L Je) (conj Se Words))
as((Lf & Jf) & Sf).
split;[exact(conj(caller_table_links_frame fin t End Lf)(admission_journal_frame fin t tx log End Jf))|].
change((untouched_reads log owns) (state_frame t) tx fence);rewrite End.
exact Sf.
Qed.
Lemma fee_links_lookup {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->
lookup_kept e site bs tx msg owns ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") ->
fee_links tx log e ->(untouched_reads log guard) e tx fence ->
fee_links tx log site /\(untouched_reads log guard) site tx fence.
Proof.
intros A B C D E F G H I J K L Wk Fee (St & Reads).
destruct(Qbes.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe & U).
destruct A as(h0 & _ & _ & _ & P0 & _ & _ & BT0 & TF0 & FM0 & MF0 & FH0 & Bg0 & _).
pose proof(warm_heap_unique e h0 hp P0 B);subst h0.
pose proof(proj2(proj2 Reads))as(Wn & Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk E _ Reads)));intros b len a Pc Cw Ow Lo Hi.
apply I;lia.
Qed.
Lemma reads_wider (s:S) log (owns more:word 64->N->Prop) tx fence:
(forall b len,owns b len ->more b len) ->untouched_reads log owns s tx fence ->untouched_reads log more s tx fence.
Proof. intros Sub (St & B & V);refine(conj St(conj _ V));intros b len P;destruct(B b len P)as(O & X);exact(conj(Sub b len O)X). Qed.
Lemma reads_narrow (s t:S) log (owns more:word 64->N->Prop) tx fence last:
untouched_reads log owns s tx last ->untouched_reads log more t tx fence ->untouched_reads log owns t tx fence.
Proof. intros (_ & B & _) (St & _ & V);exact(conj St(conj B V)). Qed.
Lemma reads_return (s t:S) log (owns more:word 64->N->Prop) tx fence (A:Prop):
untouched_reads log owns s tx fence ->A /\untouched_reads log more t tx fence ->A /\untouched_reads log owns t tx fence.
Proof. intros Old (L & New);exact(conj L(reads_narrow s t log owns more tx fence fence Old New)). Qed.
End Reads.

 
Lemma world_order input ctxt s0 k p (x:S) w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
before_cut tail_marker ProofBatch0086.Qzu.journal_entry_mark ProofBatch0086.Qzu.before_journal_name p=false ->
reached QG.entry_call start p x ->FLOOKUP(globals x)(strlit "ws")=Some(ValWord w) ->witness_cache_after_workspaces start w.
Proof.
intros D start Cut At W.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qzu.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Cut At)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Init)as(h & v & b & it & _ & _ & _ & _ & _ & Work & (Name & _) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ _ _ _ (path_code _ _ (proj1 M) _ _ Init) (proj2 ws_pointer_after_init)Path)),Name in W.
injection W as <-;exact Work.
Qed.

Ltac world_code := first
[assumption |match goal with M:mapped ?s |- code ?s=_ =>exact(proj1 M) end |match goal with M:mapped _ |- _ =>exact(proj1 M) end].
Ltac world_kept := first
[reflexivity
|match goal with G:globals ?t=_ |- FLOOKUP(globals ?t)_=_ =>rewrite G,?FLOOKUP_UPDATE;reflexivity end
|match goal with R:evaluate(?p,?s)=(_,?t) |- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_ =>
exact(world_run p s t _ ltac:(world_code) ltac:(vm_compute;reflexivity) R) end
|match goal with R:reached ?p ?s ?q ?t |- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_ =>
exact(world_reach p q s t ltac:(world_code) ltac:(vm_compute;reflexivity) R) end
|match goal with G:state_frame ?t=state_frame ?s |- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_ =>
change(FLOOKUP(globals(state_frame t))(strlit "ws")=FLOOKUP(globals(state_frame s))(strlit "ws"));now rewrite G end].
End Q78.

Module Qazp.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qe8 Qcr Qa3 QT QU Q7C QdO QQ Qab QcQ QeM QQJ QaGh QN QaJ Qao.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QabV Qb6 Qby QT Qah Qav Qap Qak QQ Qcb Qai Qaf QJ Qq7 Qcg QaQ QN QG Qadd Qdq Qe3 Qff.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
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
Import Qaw QiF Qby Qas QY QT QAf Qzt QU QKN Qbl QZ QaE QQ Qab QcQ QJ Qq7 QaGh QdB Q4e Qhq Qad QaR Qdq.
Import alignment.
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
Import Qaw QiF Qas QY QT QU QKN QMR Qbl QaE QQ Qab QcQ QJ Qac Qag QwX Qbgo QO4 QdB Qhi QEN Qad Qbk Qw8 Qdq QoJ.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbk QpZ QX9 QaQ QgX QrN Qby QQ QN QT Qjy Qyu QJq QfC Qaq QZ QbL Qam.
Import QdB Qag.
Import QaVz Qac QaY Qbt Qan QdO QJ Qaf Qaa QeK QeM Qao Qab Qad Qae QU.
Import panProps.
Import QbAa QFx QnP QMF Qlh QpE Qdb Qev.
Import HostMemory.
Import QaGT QUI QZM Qd8 Q1h QgL Qai QcQ Qkz Qni Qas QG.


Import QB2 QGb QSM QGV QLB QR7 QaLE Qas5 QaKc Qa2l QadQ Qpj Qye QfB QdB QRw Qbgm Qbgo Qbqh QabV QQW.
Import QNS Q78.
Import QpY QaVU QbIA QGW QbNc.
Import QcM.
Import QdJ.
Import Qaz.
Import Q0S.
Import Qde.
 
Section Reads.
Context {reads:ReadPieces}.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).

Definition fee_rows (msg:word 64)(owns:word 64->N->Prop)(tx log fence:word 64)(s:T):=fee_links tx log s /\(untouched_reads log owns) s tx fence.
Definition with_count rn (s:T):T:=set_globals ((globals s |+(strlit "ws",ValWord read_world)) |+(journal_key,ValWord rn)) s.

Lemma with_count_same rn (s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord read_world) ->with_count rn s=s.
Proof.
intros H V;unfold with_count.
assert(E:(globals s |+(strlit "ws",ValWord read_world)) |+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|].
rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ws"=key))as[<-|N1];[now rewrite V|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.

Lemma with_count_key rn (s:T) key:key<>journal_key ->key<>strlit "ws" ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intros N N1;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|].
rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ws"=key));[congruence|reflexivity]. Qed.

Lemma with_count_heap_frame rn (s t:T) hp top:
table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros [H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold heap_ptr_at in *;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.

Lemma with_count_tables rn (s:T) bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h & _ & _ & _ & Ptr & Al & Max & _).
refine(owning_heap_frame s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold heap_ptr_at;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.

Lemma fee_rows_growth (s t:T) bs tx log msg fence first owns hp top:
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
table_heap_frame s t hp top ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
fee_rows msg owns tx log fence s ->fee_rows msg owns tx log fence t.
Proof.
intros G Own [H E A Span B U D By W] Below Count Wk (Fee & St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E (proj1 Span) B U D By
(fun a Bound _=>W a Bound) Below Count (message_words_low s t bs tx msg fence first owns hp G H (fun a Fit _=>W a Fit)) Wk Fee St).
Qed.

Lemma counted_growth rn (s t:T) bs tx log msg fence first owns hp top:
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
table_heap_frame s t hp top ->w2n log+journal_bytes<=w2n tx ->
fee_rows msg owns tx log fence(with_count rn s) ->fee_rows msg owns tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top (with_count_tables rn s _ _ _ _ _ _ G) Own (with_count_heap_frame rn s t hp top F) Below _ _);
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.

Lemma fee_rows_same (s t:T) bs tx log msg fence first owns:
w2n log+journal_bytes<=w2n tx ->runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows msg owns tx log fence s ->fee_rows msg owns tx log fence t.
Proof.
intros Below G Own Eq D B (Fee & St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.

 
Local Definition read_calls:=Eval vm_compute in call_closure 5000 [](QcM.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:
List.forallb(Qah.entry_ok journal_key read_member)(functions guestAst)=true /\
Qah.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en mid:T) val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
(forall w,FLOOKUP(globals en)(strlit "ws")=Some(ValWord w) ->witness_cache_after_workspaces start w) ->
fee_rows msg owns tx log fence en ->fee_rows msg owns tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time WorkEn Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_ & rn & Count & _).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qah.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qah.run_keeps_key _ _ (proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
assert(KeyOwn:owns(block_key_address bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log journal_bytes)by(apply Sub;left;left;left;right;right;right;left;right;auto).
pose proof(proj1(proj2(proj2(proj2(proj2 Rows)))))as WorldEn.
assert(Worlds:forall q x,reached getter en q x ->FLOOKUP(globals x)(strlit "ws")=Some(ValWord read_world)).
{ intros q x At;rewrite(world_reach getter q en x (proj1 Me) ltac:(vm_compute;reflexivity) At);exact WorldEn. }
assert(WorldMid:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord read_world)).
{ rewrite(world_run getter en mid _ (proj1 Me) ltac:(vm_compute;reflexivity) Run);exact WorldEn. }
rewrite <-(with_count_same rn mid End WorldMid).
refine(proj1(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
getter nonce_getter_checked (fun s=>fee_rows msg owns tx log fence(with_count rn s)) mid val _ _ _ Me Run Time
(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) en key pl
D U P Nib Sponge Bl Arr Floor Origin Root (fun _ E=>False_ind _ E) Sub (fun _ E=>False_ind _ E) Addr Operand) Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top (proj1 Reg) Region Frame Below Q).
- intros site f args x body ls rt r z -> Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(entry_reached getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
rewrite(with_count_same rn call (Counts _ _ Inside)(Worlds _ _ Inside))in Q;destruct Q as(Fee & St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qah.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)Inside)as(Kb & _).
rewrite(Qah.run_keeps_key _ _ (proj1 read_count_check)(setter,call)(proj1 Mx) Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk (eq_trans(world_run setter call z _ (proj1 Mx) ltac:(vm_compute;reflexivity) Body)(Worlds _ _ Inside))).
destruct(read_set_destination getter en call (or_intror(or_introl eq_refl)) (proj1 Me) Inside)as(field & holder & dst & k0 & Kind & Fields).
pose proof(proj1 Reg)as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
+ rewrite Ts in G;injection G as <-;pose proof(creation_read_key getter en call key k0 (or_intror(or_introl eq_refl)) (proj1 Me) Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log (Some false) (Build_record_table 8 20 24 32) dst key (n2w 1) v
(proj1 Reg) ltac:(left;reflexivity) ltac:(left;reflexivity) Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[intro E;discriminate E|right;exact Operand]) TxOwn LogOwn Fee St).
+ rewrite Bs in G;injection G as <-;pose proof(creation_read_key getter en call key k0 (or_intror(or_introl eq_refl)) (proj1 Me) Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log (Some true) account_index_table dst key (n2w 1) v
(proj1 Reg) ltac:(apply in_or_app;right;left;reflexivity) I Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[reflexivity|right;exact Operand]) TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x (Counts _ _ At)(Worlds _ _ At))in Q;destruct Q as(Fee & St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qah.reached_keeps_key _ _(proj1 read_count_check)_ _ _ _ (proj1 Me)(proj2 read_count_check)At)as(Kb & _).
exact(Qah.run_keeps_key _ _ (proj1 read_count_check)(child,x)(proj1 Mx) Kb _ _ Ev). }
rewrite(with_count_same rn z (eq_trans Zk (Counts _ _ At)) (eq_trans(world_run child x z _ (proj1 Mx) ltac:(destruct Kind as[->| ->];vm_compute;reflexivity) Ev)(Worlds _ _ At))).
pose proof(proj1 Reg)as(hp & os & fs & warm & Hp & Al & Hi & _).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(witness_word_kept x z a v (proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(witness_word_kept_sr x z a v (proj1 Mx));[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(returning_marked_heap_floor child x z(w2n hp)v (proj1 Mx) ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity) ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
assert(Keys:forall g,List.In g [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S0);apply andb_true_iff in A as(G & W).
assert(K:Qah.keeps_key g ws_member child=true)by(destruct Kind as[->| ->];assumption).
exact(Qah.run_keeps_key _ _ G (child,x) (proj1 Mx) K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns (block_key_address bs) (w2n pl) Bl BsKey KeyLog KeyOwn Prefix
(proj1 Reg) Hp H (proj1 Span) (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) Dom Byte
(fun a Low Top _=>Old a Low Top) Below Zk
(world_run child x z _ (proj1 Mx) ltac:(destruct Kind as[->| ->];vm_compute;reflexivity) Ev)
ltac:(intros wx a Nwx Lox _ Top;
destruct(WorkEn wx (eq_trans(eq_sym(world_reach getter child en x (proj1 Me) ltac:(vm_compute;reflexivity) At))Nwx))as(Fr0 & _ & _ & nb & Nb & Nr);
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x wx D Origin At
ltac:(intros z0 Nz;pose proof(eq_trans(eq_sym Nb)Nz)as Eqn;injection Eqn as <-;exact Nr))as(nib0 & Bound0 & Gap0);
rewrite Bound in Bound0;injection Bound0 as <-;
destruct Kind as[->| ->];
[apply(witness_word_kept x z a v (proj1 Mx));[|exact Ev];
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia
|apply(witness_word_kept_sr x z a v (proj1 Mx));[|exact Ev];
apply(initialized_witness_word_sr input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia]) Fee St).
- rewrite(with_count_same rn en Count WorldEn);exact Rows.
Qed.

Theorem commit_journal (en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
creation_journal_names en log ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
fee_rows msg owns tx log fence en ->commit_rows t tx fence /\reg t /\fee_rows msg owns tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo (J & Cap) Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence /\reg s /\fee_rows msg owns tx log fence s).
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte ((St & hp & H & A) & R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(carried_storage_before s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem].
- refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After (proj1 R) Region Data Dom Byte W). }
assert(Lift:forall s z,state_frame z=state_frame s ->P s ->P z).
{ intros s z E (C & R & W);split;[change(commit_rows(state_frame z)tx fence);now rewrite E|split].
- exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After (proj1 R) Region (f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E) W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval (C & R & W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code Visit)as Bind.
assert(Names:creation_journal_names u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo (proj1 Names) (proj2 Names) C Eval)as(C1 & R1 & Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
destruct(commit_jset_operands en u tx Code Visit Ts)as(tab & arg & val & _ & Slot & Tab & K1 & Value).
pose proof(modify_state_commit_journal_key en u key Code Key Visit)as K0.
change(has_word u(strlit "key")key)in K0;unfold has_word in K0,K1;rewrite K0 in K1;injection K1 as <-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns modified_account_spec tab key val value Mu Region
ltac:(apply Base;left;left;left;left;auto) ltac:(apply Base;left;left;right;auto)
ltac:(apply Base;left;left;left;right;right;right;left;right;auto) Names Before After
ltac:(unfold modified_account_spec,tx_rows;cbn[List.In];tauto) ltac:(cbn;lia) Slot ltac:(left;reflexivity) Q Tab K0 Value (proj1 R) Eval
(proj1 W)(proj2 W)).
- pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same u v Mu Data D B (conj C(conj R W))). }
exact(observed_commit_return en t P ret Map Run Lift Same Writers (conj Rows(conj Init Fee))).
Qed.

Local Lemma move_returns:evm_quiet_fn(strlit "get_account")=true /\
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.

Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (en t:T) ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->owned_query 20 owns sender ->owned_query 20 owns recipient ->
(forall u,reached move en commit u ->creation_journal_names u log) ->creation_journal_bounds bs tx log bo arr floor ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall w,FLOOKUP(globals en)(strlit "ws")=Some(ValWord w) ->witness_cache_after_workspaces start w) ->
fee_rows msg owns tx log fence en ->commit_rows t tx fence /\reg t /\fee_rows msg owns tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut WorkEn Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL & LB & BA & AT & AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
assert(Below:w2n log+journal_bytes<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence /\reg s /\fee_rows msg owns tx log fence s).
set(R:=fun x:T=>exists y,mapped y /\Strong y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros x(y & My & (_ & (Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Strong v).
{ intros u v h top Mu (Rows & Ru & Fu) Frame A I0 J W0.
split;[exact(commit_rows_heap_frame u v bs tx msg fence first _ h top (proj1 Ru) Area Frame Rows)|split].
- exact(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top (proj1 Ru) Region Frame Below J W0 Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y & My & Py & D0 & B & E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows & Reg & Fu).
pose proof(reached_return_time _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct Kind as[->| ->].
- destruct(transfer_getter_address en u sender recipient (proj1 M) At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v (mapped_preserved _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) u key pl
D U P Nib Sponge Bl Arr Floor O To (fun _ E=>False_ind _ E) Sub (fun _ E=>False_ind _ E) Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) u v value
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia) Room (fun _ E=>False_ind _ E) Sub
(ex_intro _ key(conj Addr Operand)) Updates Reg Rows)as(Next & New & _).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key
D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia)
(fun w Nw=>WorkEn w(eq_trans(eq_sym(world_reach move getter en u (proj1 M) ltac:(vm_compute;reflexivity) At))Nw)) Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Mu Addr Operand Sub Room BL Below ltac:(lia) ltac:(lia) (Names u At) Reg Rows Ex Fu). }
apply(Extract t);refine(transfer_journal_workspace en t R ret M (Intro en M(conj InitialRows(conj Init Fee))) Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J W)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value (or_introl eq_refl)(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x (set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.

End Reads.
End Qazp.

Module QcZH.
 
Import QEu Qo8.
Import QtL QD4.
Import QKW Qxw.
Import QwU QLJ Qe8 QcQ.

Import QrY.

Import Qaw Qas Qaz.

Import QHI.
Import QMn QtC Qeq QhD Qav QdE QZ.
Import QdO.
Import QKa Qnh QmH Qs6 Qcn Qao Qah.
Import Qan.
Import QuO Qkw QdI Qep QkX QJ Qbt Qca Qh0.
Import QrP Qe2.
Import QIY Qni.
Import Qv3.
Import QnP.
Import Qaz7 Qd8.
Import QpY.

Import Qco QhQ QLl Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiF QY QT Qca QaW QiI QU Qpj Qav Qbl Qbg QgX QaK Qak Qep QQ QaS Qd3 Qeq Qrl Qab Qai QbA Qh0 QuV QgC Qyu QJq QfC QJ QaY Qac Qag QKH Qu3 Qq7 QCb QdB Qhi QBp Qkw QdI QgL QdE QeC Qaa QaQ QFW QN QG Qc7 Qad Qbk Qbs Qdq.
Import QpY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QFx QFq QpE Qlh.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QMF QOo Qa4 Qev QMj Qam Qaq.

Import alignment.
Import QgN.
Import Q3E QGW.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qae.
Import QaI.
Import Qmz.
Import Qaj.
Import QaC.
Import QbS.

Import QaE.
Import QnP QB2 QGb QSM QLB QR7 Qpj QfB Q5F QIX Q2b QabB.
Import QNS Q78 Qazp.

Import Qaf.
Import Qrw.
Import Qjx.
Import QJ4.
Import QeM.
Import QbSx Qbql QaDz QBp.
Import QpY.
Section Reads.
Context {reads:ReadPieces}.
 
Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
reached QG.entry_call start prologue p ->active_child p child ->frame_record child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall site x args b ls rt r y,reached prologue p site x ->calls_here site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(r,y) ->finish_or_error r ->lower<=clock y ->
Reg(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init (Fee & St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qdb.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in *.
pose proof Init as((Tables & Registered) & Cold & Cache).
pose proof Cache as(wd & item & _ & _ & _ & _ & _ & _ & (Front & _) & _ & (_ & _ & _ & _ & _ & W & _) & _).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w & q & _ & _ & _ & _ & _ & _ & _ &
(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _) &
(_ & _ & _ & _ & _ & Name & (_ & Eq) & _ & Room & _) & _).
rewrite W in Name;injection Name as <-.
unfold gas_cell in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(top & End & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(world_dispatch_word input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key storage_globals ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];
exact(run_keeps_key _ _ Cl (precompile_dispatch,en) C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns (block_key_address bs) (w2n wd) Le BsKey KeyLog
(Sub _ _ (or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _ (message_prefix_region _ _ _ _ _ _ _ _ _ _ _))
Tables Ptr End (proj1 Span) (All(strlit "bs") ltac:(cbn;tauto)) (All(strlit "ts") ltac:(cbn;tauto)) Dom Byte
(fun a Low High _=>Mem a Low High) Below (All journal_key (or_introl eq_refl)) (All (strlit "ws") ltac:(cbn;tauto)) ltac:(intros wx ax Nwx Lox _ Hix;rewrite W in Nwx;injection Nwx as <-;apply Mem;lia) Fee St).
Qed.

Local Lemma count_kept_at_start:
forallb(fun k=>call_global_check k(preserves_key k 5)(function_body guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::startup_catalog_keys)=true.
Proof. vm_compute;reflexivity. Qed.


Import QdJ Qap.
Theorem creation_started_reads input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns (post x en mid head:state 64 HostMemory.HostMemory) child rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Live:=QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->payment_seeds start cut ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
QgL.wrapper_packet_origin start cut prepared post msg packet ->
(forall q,reached prepared post (function_body guestFn_modify_state_commit) q ->creation_journal_names q log) ->
reached QG.entry_call start prepared post ->
reached prepared post process_launch_tail x ->cut<=clock x ->state_frame en=state_frame x ->
reached prepared post (function_body guestFn_frame_start)en ->
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) ->
cut<=clock mid ->state_frame head=state_frame mid ->startup_geometry en child ->
Live en ->transfer_fields en msg tx fence child owns ->fee_rows msg owns tx log fence en ->
Live head /\fee_rows msg owns tx log fence head.
Proof.
intros D start Live U P Seeds Nib SpPl PlBs Geo BsKey KeyLog Room Cover Origin Names Rp PX Cut In AtStart InitRun Time Head
(EvEn & Fr & Empty & rec & Name & Low & Gap) Initial Fields FeeEn.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I0;apply Cover;left;exact I0).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+journal_bytes<=w2n tx)by(destruct Geo as(_ & ? & ? & ? & _);lia).
set(Rows:=fee_rows msg owns tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,state_frame v=state_frame u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below (proj1(proj1 Lu)) Region
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E) Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Rows u ->Rows v).
{ intros u v h top Lu F J W0 Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top (proj1(proj1 Lu)) Region F Below J W0 Fu). }
assert(RX:reached QG.entry_call start process_launch_tail x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(reached_trans _ _ _ _ _ _ Rp AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
pose proof(f_equal (@globals 64 _) In:globals en=globals x)as Gen.
assert(ActiveX:active_child x child)by(unfold active_child in *;now rewrite <-Gen).
assert(Cur:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by now rewrite <-Gen.
enough(Live mid /\Rows mid)as(Lm & Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head Head Lm)|].
exact(FrameRows mid head Head Lm Fm). }
destruct(classic(quiet_system_message en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1 & os1 & fs1 & ws1 & Ptr1 & Align1 & High1 & _).
destruct(quiet_start_heap_frame en mid child rec rv hp1 (strlit "journal_n"::strlit "ws"::startup_catalog_keys)
count_kept_at_start ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed & K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _ (or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm & Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed (K _ (or_introl eq_refl)) (K _ (or_intror(or_introl eq_refl))) FeeEn)].
split;[|exact(conj Cm Pm)].
refine(registered_table_heap_frame en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me (proj1 Initial) Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(raised_transaction_cut _ _ _ U P)as(Up & Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u /\Rows u).
refine(journal_start_from_prologue Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E (Lu & Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words (Lu & Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte
(fun q I0=>Keys q (or_intror I0)) Words Lu)|].
pose proof(proj1(proj1 Lu))as(h & _ & _ & _ & Ph & Ah & Hh & _).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _ (Keys _ (or_introl eq_refl)) (Keys (strlit "ws") ltac:(cbn;tauto)) Fu).
constructor;[exact Ph|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|
exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(reached_return_time _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:active_child u child).
{ unfold active_child;rewrite(f_equal (@globals 64 _) SameU:globals u=globals en);exact EvEn. }
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u child Initial
(f_equal memory_globals SameU) (f_equal memaddrs SameU) (f_equal be SameU) Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u child cut (path_mapped _ _ _ _ Me Site) ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ AtStart Site)as FromP.
assert(O:QgL.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(Qaz7.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u cut D eq_refl U P (reached_trans _ _ _ _ _ _ RootEn Site) O
(fun q R=>Names q (reached_trans _ _ _ _ _ _ FromP R))
Geo (path_mapped _ _ _ _ Me Site) Owned Room Reads)as Move.
pose proof Geo as(BL & LB & BA & AT & ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u child cut D (reached_trans _ _ _ _ _ _ RootEn Site) ActiveU Fr ltac:(lia) ArrLo)as Dispatch.
assert(Emit:forall rn,cache_prologue_writer(fun q=>Live q /\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(launched_cache_emitter input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia) RX Evx Cur
(reached_trans _ _ _ _ _ _ RootEn Site) (eq_trans SameU In) Body Finished ltac:(lia) _ _).
- intros y0 (((Group & _) & _) & _).
destruct Group as(hp2 & os2 & fs2 & ws2 & Ptr2 & Align2 & High2 & _);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys (Lx & Fx);pose proof Lx as(Registered & ColdX & CacheX).
split.
+ split.
* refine(registered_table_heap_frame x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
* exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _ (or_introl eq_refl)) ColdX CacheX).
+ exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top (proj1 Registered) Region Framed Below Fx). }
refine(cache_prologue_from_writers Step u z0 r cut _ (path_mapped _ _ _ _ Me Site)
(conj LiveU (FrameRows en u SameU Initial FeeEn)) Body Finished ltac:(lia) (conj _(conj _ _))).
+ intros x0 y0 Mx0 (Gl0 & Dom & Byte & Words) (Lu & Fu).
split.
* refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
* pose proof(proj1(proj1 Lu))as(h & _ & _ & _ & Ph & Ah & Hh & _).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0) ltac:(now rewrite Gl0) Fu).
constructor;[exact Ph|unfold heap_ptr_at;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|
exact Dom|exact Byte|intros a B0;apply Words;lia].
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 (Lx & Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(path_code _ _ (proj1 Mu) _ _ At0)as C.
assert(B0:b=function_body guestFn_move_ether)by(rewrite(Qdb.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(quiet_call_finishes_as_return x0 y0 (strlit "move_ether") args _ ls rt v C ltac:(vm_compute;reflexivity) Enter Run0 Flow)as(value & ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr & sender & recipient & Sn & Rc & QS & QR).
assert(O0:QpY.wrapper_packet_origin start cut (function_body guestFn_move_ether) (set_locals ls(dec_clock x0)) msg packet).
{ destruct O as(o & ls0 & ret0 & V & E & Ex0 & C0 & N & Hp & Earlier).
pose proof(evaluate_clock _ _ _ _ Ex0)as Bound;change(clock ret0<=clock o-1)in Bound.
exists o,ls0,ret0;exact(conj V(conj E(conj eq_refl(conj (N.le_trans _ _ _ C0 (N.le_trans _ _ _ Bound (N.le_sub_l _ _)))(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient
D U P Nib SpPl ltac:(lia) ltac:(lia) ltac:(lia) O0 (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ RootEn Site) Visit) Room Cover BsKey KeyLog
Sn Rc QS QR (fun q R=>Names q (reached_trans _ _ _ _ _ _ FromP (reached_trans _ _ _ _ _ _ Visit R))) Geo Cr (proj1 Lx) Run0 Time0
ltac:(intros wx Nwx;pose proof(proj2(proj2 Lx))as Px;destruct Px as(w1 & it & ow & by0 & _ & _ & _ & _ & Wk1 & _ & (h1 & _ & _ & _ & _ & Nm1 & _) & _);
pose proof(eq_trans(eq_sym Nm1)Nwx)as Eqw;injection Eqw as <-;exact Wk1) Fx))).
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 (Lx & Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D
(reached_trans _ _ _ _ _ _ RootEn Site) ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+ intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 (Lx & Fx).
pose proof(proj2(proj1 Fx))as(_ & rn & Count & _).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(path_code _ _ (proj1 Mu) _ _ At0)as C.
assert(B0:b=function_body guestFn_emit_transfer_log)by(rewrite(Qdb.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(proj1(proj2(proj2(proj2(proj2 Fx)))))as World0.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0
(conj Lx (eq_rect_r Rows Fx (with_count_same rn _ Count World0))))as(Ly & Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key (or_introl eq_refl))as Check;
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(run_keeps_key _ _ Cl (function_body guestFn_emit_transfer_log,set_locals ls(dec_clock x0)) C Em _ _ Run0);exact Count. }
assert(World1:FLOOKUP(globals y0)(strlit "ws")=Some(ValWord read_world)).
{ rewrite (world_run (function_body guestFn_emit_transfer_log) (set_locals ls(dec_clock x0)) y0 _ C ltac:(vm_compute;reflexivity) Run0);exact World0. }
rewrite(with_count_same rn y0 End World1)in Fy;exact Fy.
Qed.

End Reads.
End QcZH.

Module QcEy.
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
Import QcA Qh6 QCR Qby QY Qac QbK QXT QaQ QN Qam Qar Qth Qad QaX QbW.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QhR QTx QZ QaD Qdn Qmm.

Lemma cache_low_range (s:S) w bs item:
live_cache s w item ->cache_placed s w bs ->
w2n w+40<=w2n(table_address item) /\w2n(table_address item)+88<=w2n bs.
Proof.
intros(h & _ & _ & _ & _ & _ & (_ & Slot) & _ & Low & _)
(lo & hi & _ & tab & bound & kinds & live & child & Cell & End & _).
unfold gas_cell in Slot;rewrite Slot in Cell;injection Cell as <-;auto.
Qed.

Lemma cache_low_identity (s t:S) w bs item:
live_cache s w item ->cache_placed s w bs ->
FLOOKUP(globals t)(strlit "ws")=Some(ValWord w) ->
(forall a,w2n w<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
forall v q,live_cache t v q ->v=w /\q=item.
Proof.
intros L P Key Keep v q T.
destruct(cache_low_range s w bs item L P)as(Low & High).
destruct L as(h & _ & _ & _ & _ & _ & (_ & Slot) & _ & _ & R).
destruct T as(k & _ & _ & _ & _ & K & (_ & Q) & _ & _ & Ready).
rewrite Key in K;injection K as <-;split;[reflexivity|].
assert(E:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->
gas_cell t b i=gas_cell s b i).
{ intros b i A B;unfold gas_cell;apply Keep;
rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
rewrite E,Slot in Q by lia;injection Q as Addr.
rewrite <-(read_reusable_instance t k q (fresh_instance_is_reusable t k q Ready)),
<-(read_reusable_instance s h item (fresh_instance_is_reusable s h item R)).
unfold read_table_instance,read_table_word.
rewrite <-Addr;now rewrite !E by lia.
Qed.
End QcEy.

Module QcZI.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qaw QY Qd8 Qpj QaFE Qcf QDT QpG QaE Qri Qos Qw7 QaD Qa2 QagI QaH Q4Y Qar QaJ Qbe QaR QoJ.
Import Ast HostMemory.
Import SourceSemantics.
Import QaoL QqY QEF QhK Qjz QjI QkC Qai QbE QJ QaS QG Qaa QdL QcQ QaQ QKn QkA QB2 QiF Qam.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QbD0 QanN QaQn QbwH QhQ QQ Qaf QdE Qv3 QnP QSN Qis QlV QGb Qlh QaK Qc6 QbD Qaz QB2 Qdq Qik Qae.


Import Qcep QeC Q5n Q5o QBp QCb Qh0 Qd3 Q3E.
Import lemmas.
Local Opaque evaluate guestAst.
Import QaDz.
Import Qbql Qco3 QbSx Qbl Qas QgL Qap QdJ QNS.
Import QbX7 Q8E Qa9k Qeq QZ9 Qaq QU QN.
Import QbX8 Qceq Qbtl Qis QaRf QcA Qbh Qbk Qad Qaa QaX Qam QaE Qar.
Import Qb5E Q78 QcZH.

Import QcEy Qmm QhR Qh6 Qac QFx.
Lemma cache_zone_tables (s:S) bs tx msg fence first (wide:word 64->N->Prop) world item:
runtime_tables_owning s bs tx msg fence first wide ->
wide(n2w 88)(w2n bs+80-88) ->live_cache s world item ->cache_placed s world bs ->
runtime_tables_owning s bs tx msg fence first
(fun b len=>wide b len \/ (b=world /\len=w2n bs-w2n world)).
Proof.
intros(h & old & fresh & warm & H & A & Cap & BT & TF & FM & MF & FH & B & T & O & F & M & (Rows & Pairs) & ND & Size) Prefix L P.
destruct(cache_low_range s world bs item L P)as(Low & High).
destruct L as(_ & _ & _ & _ & W & _).
assert(Min:88<=w2n world)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
exists h,old,fresh,warm.
refine(conj H(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj O(conj F(conj M(conj (conj _ Pairs)(conj ND _))))))))))))))).
- intros r I;destruct(Rows r I)as(R & Q);split;[exact R|].
intros b len c k [X|[-> ->]] Seg;[exact(Q b len c k X Seg)|].
specialize(Q _ _ c k Prefix Seg);unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Q;lia.
- intros b len [X|[-> ->]];[exact(Size b len X)|lia].
Qed.

Lemma transfer_fields_extend (s:S) msg tx fence frame (wide ext:word 64->N->Prop):
(forall b len,wide b len ->ext b len) ->
transfer_fields s msg tx fence frame wide ->transfer_fields s msg tx fence frame ext.
Proof.
intros Sub (Rows & Slot & Src & Dst).
assert(G:forall addr,owned_query 20 wide addr ->owned_query 20 ext addr).
{ intros addr (B & K);split;[exact B|];intros a W;destruct(K a W)as(b & len & O & C);exists b,len;exact(conj(Sub b len O)C). }
split;[exact Rows|split;[exact Slot|]];destruct Src as(x & X & LX);destruct Dst as(y & Y & LY).
split;[exists x;exact(conj X(G x LX))|exists y;exact(conj Y(G y LY))].
Qed.
End QcZI.

Module Qco4.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qaw QY Qd8 Qpj QaFE Qcf QDT QpG QaE Qri Qos Qw7 QaD Qa2 QagI QaH Q4Y Qar QaJ Qbe QaR QoJ.
Import Ast HostMemory.
Import SourceSemantics.
Import QaoL QqY QEF QhK Qjz QjI QkC Qai QbE QJ QaS QG Qaa QdL QcQ QaQ QKn QkA QB2 QiF Qam.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QbD0 QanN QaQn QbwH QhQ QQ Qaf QdE Qv3 QnP QSN Qis QlV QGb Qlh QaK Qc6 QbD Qaz QB2 Qdq Qik Qae.


Import Qcep QeC Q5n Q5o QBp QCb Qh0 Qd3 Q3E.
Import lemmas.
Local Opaque evaluate guestAst.
Import QaDz.
Import Qbql Qco3 QbSx Qbl Qas QgL Qap QdJ QNS.
Import QbX7 Q8E Qa9k Qeq QZ9 Qaq QU QN.
Import QbX8 Qceq Qbtl Qis QaRf QcA Qbh Qbk Qad Qaa QaX Qam QaE Qar.
Import Qb5E Q78 QcZH.
Import QbwI QcZI QcEy Qmm.
Section Replay.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Theorem creation_directory_from_cache input ctxt s0 k (piece:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall p q,reached process_child_tail after p q ->creation_journal_names q log) ->
reached QG.entry_call start process_child_tail after ->lower<=clock last ->
(forall b len,piece b len ->wide b len) ->
(forall b len,piece b len ->w2n log+journal_bytes<=w2n b /\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->outside_cache after b len) ->
creation_directory_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame piece.
Proof.
intros D Init U P Seeds Nib Sp Pl Geo BK KL Room Cover O Names Root Cut Sub Span Layout
post To Run Active Live Ready head finish out Visit Body Time AtHead NS NM.

pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp.
destruct(creation_start_origin start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame
input ctxt s0 k post head D Init U P Rp Cut Active ltac:(apply Cover;right;auto) ltac:(apply Cover;left;right;auto)
Room ltac:(destruct Geo as(_ & ? & ? & ? & _);lia) Run Live Ready Visit)
as(x & en & mid & rv & PX & Tx & In & At & Ev & T & H & Geometry & Initial & (Fee & St) & Fields & Words & Same & Saved).
assert(Origin:wrapper_packet_origin start lower prepared post msg packet).
{ destruct O as(o & l & ret & V & E & Ex & C & N & Hp & Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
pose proof(proj1(proj1 Initial))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
pose proof(proj1(proj2 Initial))as(world & item & _ & Place & Cache & _).
pose proof Cache as(_ & _ & _ & _ & _ & W & _).
destruct(cache_low_range en world bs item Cache Place)as(Low & High).
set(zone:=fun (b:word 64)(len:N)=>b=world /\len=w2n bs-w2n world).
set(ext:=fun b len=>wide b len \/zone b len).
set(R:=Build_ReadPieces (fun b len=>piece b len \/zone b len) (fun a v=>v=memory en a) world bs).
assert(K:@reads_kept R log ext tx en).
{ split;[|exact(conj(fun b len a _ _=>eq_refl)(conj W Bs))].
intros b len [I|[-> ->]].
- destruct(Span b len I)as(Lo & Hi);exact(conj(or_introl(Sub b len I))(conj(or_introl Lo)Hi)).
- pose proof(proj1(proj1 Initial))as(_ & _ & _ & _ & _ & _ & _ & BT & _).
split;[right;split;reflexivity|split;[right;cbn;split;lia|lia]]. }
assert(Prefix:wide(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(cache_zone_tables en bs tx msg fence first wide world item (proj1(proj1 Initial)) Prefix Cache Place)as Large.
pose proof(@creation_started_reads R input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop ext post x en mid head frame rv D)as Step.
rewrite <-Init in Step.
destruct(Step U P Seeds Nib Sp Pl Geo BK KL Room (fun b len I=>or_introl(Cover b len I)) Origin
(fun q R0=>Names _ q (reached_trans _ _ _ _ _ _ To R0)) Rp PX Tx In At Ev T H Geometry
(conj(conj Large(proj2(proj1 Initial)))(proj2 Initial))
(transfer_fields_extend en msg tx fence frame wide ext (fun b len I=>or_introl I) Fields)
(conj Fee(conj St K)))as(_ & _ & _ & _ & Final & Key & _).
split.
- intros b len I a A;destruct Ready as(_ & _ & _ & _ & Kept).
destruct(Span b len I)as(Lo & Hi);unfold contained_word in A.
assert(Band:creation_band tx log wide a)by(split;[lia|split;[lia|exists b,len;exact(conj(Sub b len I)A)]]).
exact(eq_trans(Final b len a (or_introl I) A)(eq_trans(Saved a Band)(eq_sym(Kept a Band)))).
- intros v q L b len I.
assert(LowKeep:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory head a=memory en a).
{ intros a A B;apply(Final world (w2n bs-w2n world) a (or_intror(conj eq_refl eq_refl)));unfold contained_word;lia. }
destruct(cache_low_identity en head world bs item Cache Place Key LowKeep v q L)as(-> & ->).
exact(Layout b len I world item (Same world item Cache)).
Qed.
End Replay.
End Qco4.

Module QbD1.
Import panLang.
Import QaQn.
Import QrR.
Import QatW QaZP Qaq1 Q5o Q5n.
Import QaFY.
Import Qbv.
Import QaSc QhZ Qik Qb2 QaE.
Import Qan QkX QadA QadQ QZp Qa4 QJ Qag QeC.
Import QaZR QaVF.
Import Qan8 QiF.
Import QNE.
Import QSM.
Import QGb QB2 Qhu QaH.
Import Qa09 Q69 Qq6 QFW QuV Qd3 QaS Qdq QnP QaK Qas.
Import QaQo.
Import Qni.
Import Qkd.
Import QaYw.
Import QaAu.
Import QdJ Qap Qaz.
Import QtL Qxw Qaxj QuO.
Import QoG.
Import QKF.
Import QFq.
Import QIY Qv3.
Import Qd8.
Import QhQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ QeC Qc7 Qeq Qa5 QaS QawK QgL Qhi QaQ QgX QrN Qaw Qbl Qas QfS Qad QpZ QX9 QY Qab QZ Qbk Qfl Qae Qai QdE Qak QT QN QU.
Import QaJ Qar Qbe QaH Qbi QiI QdB.
Open Scope N_scope.


Import HostMemory.
Import Q8E QFx Qlh QpE QaYu Qah Qlf Qay QbZ.
Local Opaque evaluate guest_table guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")outside_state_init process_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem process_cache_from_tail (Post:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall en mid frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_body en msg packet ->reached QG.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
registered en ->
creation_cache en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
(forall after last hp,reached process_body en process_child_tail after ->table_heap_frame en after hp hp ->
(forall key,List.In key opening_catalog_names_jstor ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached QG.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
creation_cache after bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start after bs arr tx msg fence first packet ->
Post last) ->
(forall x y,state_frame y=state_frame x ->Post x ->Post y) ->Post mid.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base owns registered
Origin Root Run Cut Name MsgEnd Span (Group & Catalog) Seed Live Tail PostFrame.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _ & _ & _ & Room & First &
_ & _ & _ & _ & _ & _ & _ & Fits).
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(process_heap_after_open_jstor input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia) Ptr Align High Run Cut)
as(after & last & Visit & Exec & Time & Exit & Cur & (Child & Named) & Layout & Saved & Link & Low & Frame & Keys & Handles).
assert(OriginAfter:wrapper_packet_origin start lower process_child_tail after msg packet).
{ destruct Origin as(site & ls & ret & R & E & V & T & Local & Heap & To).
exists site,ls,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(registered_table_heap_frame en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp
(path_mapped _ _ _ _ M Root) (conj Group Catalog) PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(path_code _ _ (proj1 M) _ _ Root) open_process_keeps_cache_pointer Visit))as WsAfter.
destruct(packet_cache_open start en after hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame WsAfter Seed Live)
as(Cold & Current).
apply(PostFrame last mid Exit).
exact(Tail after last hp Visit Frame Keys OriginAfter
(reached_trans _ _ _ _ _ _ Root Visit) Exec Time Cur Child Named Layout Saved Link
(Handles(runtime_access_handles en bs tx msg fence first owns Group)) MsgEnd Span After Cold Current).
Qed.

Import QRy QeD Qby.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q3E.
Import QYq QaAX Q92.
Import Qaac.
Import QbkR.
Import QanN.
Import QbM9 QPE QIx.
Import QcoY Qa6f QbNa QaD7 QbS Qav QbAd Qav3 QNl QKn QIM Qwa QEF Qsq QGV QGz Qbh QIX Qauo Qada QaZ QxQ QiF Qd8.
Import QbNb QdO Qcv Qbgp QyD Qdq Qhu Qa8r QaS.
Import QbDW Qco2 Qv3 QwX.

Import Qayz Qxf QaL Qjn QcU Qiz.
Import QaDz QbNd QbnH.
Import Qbql QbX8 QSN QkA.
Import Qbtl Qis QbIB Qb5D.
Import QbX9 QaRf.
Import Qb5E.
Import Qj5 Qln Qco4 QbwI Qmm.
Section Children.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition process_cache_tail (entry:S) msg tx log buf dir floor fence first (regions:word 64->N->Prop):=forall en mid frame packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_body en msg packet ->reached QG.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->
creation_cache en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
forall after last hp,reached process_body en process_child_tail after ->table_heap_frame en after hp hp ->
(forall key,List.In key opening_catalog_names_jstor ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached QG.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
creation_cache after bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start after bs arr tx msg fence first packet ->
fee_links tx log after ->untouched_storage after tx fence ->
(depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
child_replay_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after last frame).

Definition wrapper_tail_children site ls ret val:=
payment_children_for start lower bo arr pl rows n bs ws site ls ret val
(fun entry ptr msg tx log buf dir floor fence first owns watch=>
creation_cache site bs pl rows n bo arr tx log buf msg fence first ->
entry_cache start entry bs arr ->fee_links tx log entry ->
(sourceBase<=w2n ptr ->process_cache_tail entry msg tx log buf dir floor fence first owns) /\
(ptr=n2w 0 ->history_reads_within entry dir (bounded_reads (outside_cache entry) tx) /\message_warm_order entry msg /\
ordinary_range_roots start (lower+1) /\ordinary_range_debits start (lower+1))).


End Children.

Theorem prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop (more:word 64->N->Prop) (after last:S) frame (ready:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->input_nibble_order start pl ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
creation_journal_bounds bs tx log bo arr floor ->
(forall p s,reached process_child_tail after p s ->creation_journal_names s log) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached QG.entry_call start process_child_tail after ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->more b len) ->
replay_sites_for start lower bo arr pl rows n bs ws ready msg tx log buf dir floor fence first packet stop more after last frame ->
forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->
QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->ready post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->
QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start head ->
process_cache_exit start finish bs arr tx msg fence first packet /\
((settled_root_entry head \/matched_empty_root head ->
Qabk.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more head) ->
Qabk.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more finish).
Proof.
intros D start M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog Geo JournalAt AfterOrigin AtAfter Before Protect Drive.
intros post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ AtAfter (reached_trans _ _ _ _ _ _ AtPost VisitHead)))as HeadMap.
destruct(wrapper_under_output input ctxt s0 k lower process_child_tail after msg packet D AfterOrigin)
as(output & InitOut & FromOut).
pose proof(reached_trans _ _ _ _ _ _ AtPost VisitHead)as DriverAt.
assert(Sites:forall wide:word 64->N->Prop,
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head).
{
clear Protect;intros wide Protect HeadInputs.
assert(Publish:forall en,reached driver head Qc2.finish_body en ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower history_setter_cells).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY (Rx & Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL & LB & BA & AT & AF).
refine(history_publication_high input ctxt s0 k lower Qc2.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit) _
(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit)))
(reached_trans _ _ _ _ _ _ AtAfter Hit) Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(HeapPublish:forall en,reached driver head Qc2.finish_body en ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower (history_setter_heap bs arr tx msg fence first)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY (Rx & Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL & LB & BA & AT & AF).
refine(history_publication_heap input ctxt s0 k lower Qc2.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit) _
(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit)))
(reached_trans _ _ _ _ _ _ AtAfter Hit) Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(LowPublish:forall en,reached driver head Qc2.finish_body en ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower (ordinary_setter_low start bs)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY (Rx & Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL & LB & BA & AT & AF).
refine(ordinary_setter_from_inputs input ctxt s0 k lower e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit)
(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit)))
(reached_trans _ _ _ _ _ _ AtAfter Hit) Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY (conj Rx Lx)). }
refine(ordinary_cache_from_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Before head input ctxt s0 k finish out D eq_refl U P NibOrder Sponge ltac:(lia)
(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt)))
(fun p st Hit=>JournalAt p st (reached_trans _ _ _ _ _ _ DriverAt Hit)) M Seeds
(reached_trans _ _ _ _ _ _ AtAfter (reached_trans _ _ _ _ _ _ AtPost VisitHead)) DriveBody DriveCut HeadMap _ KeyLog ltac:(pose proof(Geo)as(_ & LBound & _);lia) (Geo)
(ordinary_head_adapter start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head HeadMap (Geo)
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Before Publish HeapPublish LowPublish
(fun b len R=>Protect b len (or_introl R)) ltac:(pose proof(Geo)as(_ & LB & BA & AT & _);lia)
HeadInputs)).
exact Protect.
}
split.
refine(ordinary_reserved_return lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out
D M (reached_trans _ _ _ _ _ _ AtAfter DriverAt)
(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt)))
U P Seeds DigBefore ltac:(pose proof(Geo)as(_ & LB & BA & AT & _);lia) NibOrder Sponge ltac:(lia) (Geo)
(fun st Hit=>JournalAt _ st (reached_trans _ _ _ _ _ _ DriverAt Hit))
Before Protect LiveHead DriveBody DriveCut
(Drive post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead) Sites).
refine(QcEw.reserved_root_data lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out
D M (reached_trans _ _ _ _ _ _ AtAfter DriverAt)
(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt)))
U P Seeds DigBefore ltac:(pose proof(Geo)as(_ & LB & BA & AT & _);lia) NibOrder Sponge ltac:(lia) (Geo)
(fun st Hit=>JournalAt _ st (reached_trans _ _ _ _ _ _ DriverAt Hit))
Before Protect LiveHead DriveBody DriveCut
(Drive post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead) Sites).
Qed.

Theorem prepared_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop (more:word 64->N->Prop) (after last:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->input_nibble_order start pl ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
creation_journal_bounds bs tx log bo arr floor ->
(forall p s,reached process_child_tail after p s ->creation_journal_names s log) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached QG.entry_call start process_child_tail after ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->more b len) ->
child_replay_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame ->
forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->
QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->
prepared_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more post frame.
Proof.
intros D start M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive
post To Run Active Live head finish out Visit Body Cut Current.
exact(proj1(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame (fun _=>True)
D M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive
post To Run Active Live Logic.I head finish out Visit Body Cut Current)).
Qed.




Import QZ QdB.
Lemma matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop
(base wide:word 64->N->Prop) frame (x h t:S) hp:
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,base b len ->wide b len) ->wide packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
QnP.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start x ->
transfer_fields x msg tx fence frame wide ->
caller_table_links x ->payment_bag x bs pl rows n bo arr tx log buf msg fence first ->
mapped h ->state_frame h=state_frame x ->table_heap_frame h t hp hp ->
(forall k,List.In k Qco0.reservoir_keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->
Qabk.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base t.
Proof.
intros Geo Inc Own Room Live (_ & _ & _ & key & Field & Query) Links Bag M Eq Heap Names.
pose proof(proj1(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide x h Eq Live))as R.
pose proof(registered_table_heap_frame h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M R Own Room Heap
(Names _ ltac:(right;right;right;left;reflexivity))
(Names _ ltac:(right;right;right;right;left;reflexivity)))as(Tables & Reg).
split.
- refine(Qaz8.restore_input_heap _ _ _ _ _ _ _ _ _ _ _ _ _ Geo h t hp hp Heap _
(Qaz8.restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x h Eq (conj Links Bag))).
intros k K;apply Names;do 5 right;exact K.
- split;[exact(conj(runtime_subset t bs tx msg fence first base wide Tables Inc)Reg)|].
exists key,wide;split;[|exact(conj Tables Query)].
pose proof(proj1 R)as(top & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Fit & EndHeap & _).
pose proof(table_heap_before _ _ _ _ Heap)as H;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
unfold gas_cell;rewrite(table_older_words _ _ _ _ Heap)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
now rewrite(f_equal (@memory _ _) Eq:memory h=memory x).
Qed.

Theorem tail_cache_children input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(block_key_address bs)+52<=w2n bo ->
transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)site ->
invocation_fee_links site ->wrapper_tail_children start lower bo arr pl rows n bs ws site ls ret val ->
wrapper_cache_children start lower bo arr pl rows n bs ws site ls ret val.
Proof.
intros D start U P Seeds DigBefore NibOrder Sponge PlBs KeyBo Inv FeeSite Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache.
assert(FeeStart:fee_links tx log s).
{ pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj2 Journal)as(BsLog & LogBo & BoArr & ArrTx & _).
destruct(FeeSite bs tx log Bs Ts (proj1(proj1 Journal)) ltac:(lia) ltac:(lia))as(Ln & OwnJ).
exact(conj(caller_table_links_frame site s eq_refl Ln)(admission_journal_frame site s tx log eq_refl OwnJ)). }
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache FeeStart)as(Process & Create).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof Layout as(_ & _ & _ & _ & _ & Sk0 & Log0 & _).
assert(KeyLog:w2n(block_key_address bs)+64<=w2n log).
{ pose proof Inv as(_ & All).
destruct(All ws eq_refl)as(_ & idxJ & _).
destruct idxJ as(idx & heap0 & sk & j & owner & tab & _ & SK & J & Cap & _ & After & _).
change(FLOOKUP(globals site)sk_key=Some(ValWord(block_key_address bs)))in Sk0.
change(FLOOKUP(globals site)(strlit "journal")=Some(ValWord log))in Log0.
rewrite Sk0 in SK;injection SK as <-;rewrite Log0 in J;injection J as <-;exact After. }
split.
2:{ intro Zero;pose proof(proj2 Journal)as(BL0 & LB0 & BA0 & AX0 & _).
destruct(Create Zero)as(Limit & Order & Roots & Debits).
intros route last packet stop small reg0 Origin Visit Body Time Named Null Out Room Span Prefix Keys GKeep ToRoute Init0 Cold0 Live.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & TxFit & Fence & _).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & EntryCatalog).
assert(RouteLimit:history_reads_within route dir(bounded_reads (outside_cache s) tx)).
{ refine(creation_route_limit s route bs pl rows n bo arr tx log buf ws dir floor (w2n fence) packet stop (outside_cache s)
(path_mapped _ _ _ _ M At) EntryCatalog Limit ltac:(lia) Prefix _ _);apply Keys;cbn;tauto. }
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
destruct(creation_route_regions site route bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (outside_cache s)
Seed Warm (proj2 Journal) Tables SiteFrame Span (fun k I=>Keys k (or_intror(or_intror I))) RouteLimit)
as(parts & records & zones & index & Frozen & PieceBounds & Protected & Big & Group0).
assert(ApartRoute:forall b len,frozen_piece route dir parts records zones index b len ->outside_cache route b len).
{ intros b len I w q Z;apply(Protected b len I w q).
destruct Owned as(world & item & _ & Place & L0 & _).
refine(open_cache_back s route bs packet stop world item Prefix ltac:(lia) _ L0 Place w q Z).
apply GKeep;unfold storage_globals;cbn;tauto. }
set(extended:=fun b len=>owns b len \/frozen_piece route dir parts records zones index b len)in *.
set(base:=add_interval extended packet stop)in *.
pose proof(conj Group0(proj2 Init0))as Init.
clear Tables Create;rename Big into Tables.
refine(creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws s msg tx log buf dir floor fence first extended D M BL0 ltac:(lia)
route last packet stop Origin Visit Body Time Named Null Out Room Span Prefix Keys GKeep ToRoute Init Cold0 Live _).
intros cold exit.
assert(Outer:reached route_site route create_branch route).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ (creation_selection route last msg _ Named Null Body)). }
split.
2:{ intros en mid v To Ex T Name Reg Prior Before DeployBack (FeeCreation & J0 & DeployKeep) Ln Bag.
pose proof(reached_trans _ _ _ _ _ _ Outer To)as Path.
pose proof(reached_trans _ _ _ _ _ _ Visit Path)as Root.
assert(Src:wrapper_packet_origin start lower (function_body guestFn_process_create_message) en msg packet).
{ destruct Origin as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ J Path))))))). }
assert(Nm:creation_journal_names en log).
{ assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M At).
exact(creation_journal_reached message_wrapper s _ en log (proj1 Ms)
ltac:(split;vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ ToRoute Path) (proj1 Journal)). }
pose proof(proj2 Journal)as(BL & LB & BA & AX & AF).
assert(Writers:creation_exit_steps start en lower bs arr tx msg fence first packet).
{ refine(root_exit_steps start en lower bs arr tx msg fence first packet pl rows n bo log buf ws dir floor stop base
M (declaration_base _ _ _ D) U P Root (proj2 Journal) (or_intror(conj eq_refl eq_refl)) Room _ _).
2:{ intros st ls0 rt0 fr z AtBind Rst Ent call LocalMsg Eval Tz.
pose proof(entry_reached _ en _ st (strlit "process_message") _ process_body ls0 rt0 Rst
ltac:(split;reflexivity) Ent)as VisitCall.
assert(OriginCall:wrapper_packet_origin start lower process_body call msg packet).
{ destruct Src as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ J VisitCall))))))). }
assert(SiteTime:lower<=clock st).
{ pose proof(evaluate_clock _ _ _ _ Eval)as Ct;change(clock z<=clock st-1)in Ct;lia. }
assert(ProtectBase:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->base b len).
{ intros p l [R|R];[left;left;left;left;exact R|right;exact R]. }
destruct(creation_prefix_registered input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) ProtectBase (proj2 Journal)
Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg)as(TablesCall & LinksCall).
destruct(creation_prefix_caches input ctxt s0 k lower en st call msg packet bs pl rows n bo arr tx log buf fence first base stop
D U P Src Name J0 Ln BL ltac:(lia) ltac:(lia) ltac:(lia) AtBind SiteTime eq_refl Bag (proj1 TablesCall)
(or_intror(conj eq_refl eq_refl)) Span Before)as(BagCall & CC & PC & PrefixBack).
set(Post:=fun x:S=>process_cache_exit start x bs arr tx msg fence first packet /\
Qabk.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base x).
assert(FrPost:forall x y,state_frame y=state_frame x ->Post x ->Post y).
{ intros x y Eq (Q & R).
exact(conj(process_exit_frame start x y bs arr tx msg fence first packet Eq Q)
(Qap6.root_return_frame bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base (proj2 Journal) x y Eq R)). }
refine(process_cache_from_tail Post input ctxt s0 k lower bo arr pl rows n bs ws D U P
call z fr msg tx log buf dir floor fence first packet stop extended OriginCall
(reached_trans _ _ _ _ _ _ Root VisitCall) Eval Tz LocalMsg Room Span TablesCall CC PC
_ FrPost).
intros after last0 hp Visit0 HF Keys0 Orig0 At0 Run0 Cut0 Cur Child Named0 Layout0 Captured Link Handles Before0 Size Reg0 Cold1 Current.
destruct(creation_transfer_origin input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) ProtectBase (proj2 Journal)
Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg after hp fr HF Link)
as(wide & Inc & Group & Env & Empty0 & Zero0 & Placement & Transfer & MsgKeep & ReadKeep).
assert(WrapperKeep:forall a,Qam.contained_word msg 176 a ->memory after a=memory s a).
{ intros a W;rewrite(MsgKeep a W),(DeployKeep a (or_introl W)).
destruct Prefix as[_ _ _ _ _ _ _ _ Older];apply Older;unfold Qam.contained_word in W;lia. }
assert(BK:w2n bs+80<=w2n(block_key_address bs)).
{ apply block_key_above_record;destruct(proj1 Reg)as(hcap & _ & _ & _ & _ & _ & Cap & Bl & Tr & Fm & Mf & End & _);lia. }
pose proof(creation_prefix_fee input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) ProtectBase (proj2 Journal)
BK KeyLog Src Root Room Name J0 AtBind SiteTime eq_refl Reg FeeCreation)as FeeCall.
assert(FeeOpened:nonce_fee tx log fence after).
{ refine(Q2b.fee_rows_growth call after bs tx log msg fence first base hp hp
(proj1 TablesCall) _ HF ltac:(lia) _ FeeCall).
- apply ProtectBase;left;right;auto.
- apply Keys0;unfold opening_catalog_names_jstor;cbn;tauto. }
assert(Protect:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len)
by(intros b len H;apply Inc,ProtectBase,H).
assert(Names0:forall p a,reached process_child_tail after p a ->creation_journal_names a log).
{ intros p a Hit;refine(creation_journal_reached Qcv.creation_body en p a log (path_code _ _ (proj1 M) _ _ Root)
ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _ VisitCall (reached_trans _ _ _ _ _ _ Visit0 Hit)) Nm). }
assert(ApartHead:forall b len,frozen_piece route dir parts records zones index b len ->outside_cache after b len).
{ intros b len I w q Z.
apply(ApartRoute b len I w q),DeployBack,PrefixBack.
destruct CC as(world & item & _ & Place & L0 & _).
pose proof(proj1 TablesCall)as(g & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ HF)as P0.
unfold heap_ptr_at in Ptr,P0;rewrite P0 in Ptr;injection Ptr as <-.
refine(open_cache_back call after bs hp hp world item HF ltac:(lia) _ L0 Place w q Z).
exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root VisitCall))
open_process_keeps_cache_pointer Visit0)). }
pose proof(creation_directory_from_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
input ctxt s0 k (frozen_piece route dir parts records zones index) D eq_refl U P Seeds NibOrder Sponge PlBs
(proj2 Journal) BK KeyLog Room Protect Orig0 Names0 At0 Cut0
(fun b len W=>Inc b len (or_introl(or_intror W))) PieceBounds ApartHead)as LayoutSteps.
assert(LayoutLaunch:creation_launch_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr).
{ refine(creation_layout_from_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
route parts records zones index (path_mapped _ _ _ _ M Visit)
(reached_trans _ _ _ _ _ _ Path (reached_trans _ _ _ _ _ _ VisitCall Visit0)) (table_heap_after _ _ _ _ Prefix)
ltac:(lia) ltac:(lia) Frozen PieceBounds (fun b len W=>Inc b len (or_introl(or_intror W)))
(Inc _ _ (or_intror(conj eq_refl eq_refl))) _ LayoutSteps).
intros b len W a A0.
destruct(PieceBounds b len W)as(Lo & Hi);unfold Qam.contained_word in A0.
assert(R:base b len)by(left;right;exact W).
rewrite(ReadKeep b len a R A0 ltac:(lia) ltac:(lia)).
apply DeployKeep;right;split;[lia|split;[lia|exists b,len;exact(conj R A0)]]. }
assert(SrcBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) (N.le_trans _ _ (w2n bs) Sponge ltac:(lia))).
pose proof(creation_launch_with_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
input ctxt s0 k D eq_refl U P Seeds NibOrder Sponge PlBs (proj2 Journal) BK KeyLog Room Protect Orig0 Names0 At0 Cut0 Layout0 Child Named0 Link Group LayoutLaunch)as Launch.
pose proof(creation_replay_from_heads start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
input ctxt s0 k s D eq_refl At0 U P Seeds Roots Debits Room SrcBs BL ltac:(lia) Names0 Order WrapperKeep Placement Transfer Launch)
as(Drive & Inactive).
assert(Bundle:payment_bag after bs pl rows n bo arr tx log buf msg fence first).
{ destruct BagCall as(world & kb & X & Old);exists world,kb,X.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root VisitCall))
open_process_keeps_cache_pointer Visit0))as WsAfter.
destruct HF as[Ptr0 Ptr1 Align0 Span0 _ _ Dom Byte Older].
refine(ordinary_world_bundle call after hp hp bs pl rows n bo arr tx log buf msg fence first world kb X
Ptr0 Ptr1 Align0 Span0 Dom Byte _ BL ltac:(lia) (fun a _=>Older a) Old).
intros g [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try exact WsAfter;apply Keys0;cbn;tauto. }
refine(creation_child_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide Post
input ctxt s0 k after last0 fr D eq_refl U P Seeds (proj2 Journal) Orig0 (Names0 _) At0 Layout0 Link
(path_mapped _ _ _ _ M At0) Named0 (proj1(proj2 Layout0)) Run0 Cut0 (Inc _ _ (or_intror(conj eq_refl eq_refl)))
Before0 (conj(conj Group(proj2 Reg0))(conj Cold1 Current)) Transfer Size NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
Protect Env Empty0 Zero0 Placement (payment_runtime_frame call after bs tx msg fence first base hp hp (proj1 TablesCall) HF LinksCall)
Bundle BK KeyLog FeeOpened _ FrPost _).
- intros post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead.
destruct(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
(creation_prepared after msg tx log fence fr wide) D M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog (proj2 Journal) Names0 Orig0 At0 Before0 Protect Drive
post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead)as(Exit & Result).
assert(Early:settled_root_entry head \/matched_empty_root head ->
Qabk.root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide head).
{ intro Short.
destruct(Inactive post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead Short)
as((Caller & JournalH) & Untouched & SameTarget).
pose proof(Names0 _ head (reached_trans _ _ _ _ _ _ ToPost VisitHead))as NamesH.
pose proof(proj1(proj1 LiveHead))as(hcap & _ & _ & _ & _ & _ & Cap & Bl & Tr & Fm & Mf & End & _).
assert(SB:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
split.
- exact(conj Caller(untouched_payment_bag head bs pl rows n bo arr tx log buf msg fence first ltac:(lia)
(block_key_above_record bs ltac:(lia)) ltac:(lia) NamesH Untouched JournalH (proj1(proj2 LiveHead)))).
- split;[exact(proj1 LiveHead)|].
destruct Transfer as(_ & _ & _ & dst & WordAt & Read).
exists dst,wide;exact(conj(eq_trans SameTarget WordAt)(conj(proj1(proj1 LiveHead))Read)). }
destruct(Result Early)as(Pre & (Rt & Ct) & Key).
exact(conj Exit(conj Pre(conj(conj(runtime_subset finish bs tx msg fence first base wide Rt Inc)Ct)Key))).
- intros x h t top Lx Fields Links BagX Mh Eq Frame Names CacheEnd.
exact(conj CacheEnd(matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base wide fr
x h t top (proj2 Journal) Inc (Inc _ _ (or_intror(conj eq_refl eq_refl))) Before0 Lx Fields Links BagX Mh Eq Frame Names)). }
intros call Hit.
destruct(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Src)as(output & Out0 & Sub).
assert(J:creation_journal_names call log).
{ refine(creation_journal_reached Qcv.creation_body en _ call log (path_code _ _ (proj1 M) _ _ Root) _ Hit Nm).
split;vm_compute;reflexivity. }
refine(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) _ ltac:(lia) (proj2 Journal) J
(ex_intro _ output(conj Out0(reached_trans _ _ _ _ _ _ Sub Hit)))
(reached_trans _ _ _ _ _ _ Root Hit) Room).
intros p l [R|R];[left;left;left;left;exact R|right;exact R]. }
exact(creation_packet_exit start lower en mid v bs arr tx msg fence first packet
M (declaration_base _ _ _ D) (installed_frame_words input ctxt s0 k _ _ en _ D Root (or_introl eq_refl))
U P Root Ex ltac:(lia) Name
Writers). }
intros lc rt mid v en Call To Ex T Reg _ Prior.
destruct Journal as(Jnames & Geometry).
destruct Layout as(_ & _ & Target & _ & Geo & _);destruct Geo as[? [KeyStart KeyEnd] KeyArray Buf ? Fit Floor].
assert(Path:reached route_site route (function_body guestFn_account_deployable) en)
by exact(reached_trans _ _ _ _ _ _ Outer To).
split.
{ pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & Mf & _).
assert(Saved:forall a,creation_watch msg log packet base a ->exists b len,extended b len /\Qam.contained_word b len a).
{ intros a [W|(_ & Hi & b & len & R & W)].
- exists fence,(w2n first-w2n fence);split;[left;left;left;right;auto|unfold Qam.contained_word in *;lia].
- destruct R as[R|[-> _]];[now exists b,len|unfold Qam.contained_word in W;lia]. }
split.
1:{ pose proof(creation_key_from_wrapper site route ls ptr bs tx msg fence first packet stop extended (path_code _ _ (proj1 M) _ _ Visit)
ltac:(left;left;left;left;left;left;auto) Cold Tables Target (proj2 Dest) Prefix Room ltac:(lia) Named Null lc rt Call)as Operand.
destruct Geometry as(BL & LB & BA & AX & _).
refine(creation_read_region_fee (function_body guestFn_account_deployable) (or_introl eq_refl)
input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base en mid v
D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) _ (reached_trans _ _ _ _ _ _ Visit Path) Room _
KeyStart KeyLog ltac:(lia) (proj1 Operand) Reg Ex ltac:(lia) _).
- destruct Origin as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ J Path))))))).
- intros p l [R|R];[left;left;left;left;exact R|right;exact R].
- destruct Owned as(world & item & _ & _ & _ & _ & G).
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
refine(nonce_fee_frame _ _ _ route en eq_refl _).
refine(Q2b.fee_rows_growth site route bs tx log msg fence first _ packet stop G _ SFrame ltac:(lia) _ _).
+ left;right;auto.
+ apply GKeep;unfold storage_globals;cbn;tauto.
+ exact(nonce_fee_frame _ _ _ s site eq_refl (conj FeeStart (initial_untouched_storage s bs tx fence Cold Storage))). }
refine(deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first extended
(creation_watch msg log packet base) D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros a [[L H]|[L [H _]]];lia)
(fun b len R=>or_introl(or_introl(or_introl R))) Saved en mid v packet stop
_ _ _ _ Null _ _ _ (reached_trans _ _ _ _ _ _ Visit Path) Ex ltac:(lia) Room Span ltac:(intros a [[L H]|[L [H _]]];lia) Reg).
- exact(creation_key_from_wrapper site route ls ptr bs tx msg fence first packet stop extended (path_code _ _ (proj1 M) _ _ Visit)
ltac:(left;left;left;left;left;left;auto) Cold Tables Target (proj2 Dest) Prefix Room ltac:(lia) Named Null lc rt Call).
- exact(creation_cold_at_route site route ls tx msg bs fence first packet stop extended Storage Cold Tables
ltac:(left;left;left;left;left;right;right;right;right;right;auto) Prefix Room).
- unfold creation_journal_names;change(creation_journal_names route log).
destruct Jnames as(J & Cap);unfold creation_journal_names;rewrite !GKeep by(unfold storage_globals;cbn;tauto);exact(conj J Cap).
- exact(creation_packet_seed site route ls ptr msg fence packet stop Target (proj2 Dest) Empty Prefix Room Null).
- exact(creation_placement_at_route site route ls ptr msg packet stop Target (proj2 Dest) Prefix Room Null).
- assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
exact(message_sender_same_frame route en _ _ _ _ _ eq_refl (message_sender_older site route bs tx msg fence first packet stop SenderRegion SFrame Room)).
- destruct Origin as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ J Path))))))).
}
refine(deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first extended en mid v packet stop
D U P NibOrder Sponge ltac:(lia) ltac:(lia) ltac:(lia) (fun b len R=>or_introl(or_introl(or_introl R)))
_ _ _ _ (reached_trans _ _ _ _ _ _ Visit Path) Ex ltac:(lia) Room Span Reg _ _ Prior).
- exact(creation_key_from_wrapper site route ls ptr bs tx msg fence first packet stop extended (path_code _ _ (proj1 M) _ _ Visit)
ltac:(left;left;left;left;left;left;auto) Cold Tables Target (proj2 Dest) Prefix Room ltac:(lia) Named Null lc rt Call).
- unfold creation_journal_names;change(creation_journal_names route log).
destruct Jnames as(J & Cap);unfold creation_journal_names;rewrite !GKeep by(unfold storage_globals;cbn;tauto);exact(conj J Cap).
- exact(creation_placement_at_route site route ls ptr msg packet stop Target (proj2 Dest) Prefix Room Null).
- destruct Origin as(o & ol & ret0 & V & E & R & C & N & Hp & J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ J Path))))))).
- exact(caller_table_links_frame route en eq_refl (payment_prefix_links s route bs tx msg fence first packet stop extended Tables Prefix (proj1 FeeStart))).
- assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) (N.le_trans _ _ (w2n bs) Sponge ltac:(lia))).
destruct(cold_payment_bag s bs pl rows n bo arr tx log buf msg fence first extended Tables
(fun b len R=>or_introl(or_introl(or_introl R))) LowBs KeyStart ltac:(destruct Geometry as(_ & LB & BA & AX & _);lia)
Jnames Storage (proj2 FeeStart) (creation_cache_frame site s _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Owned))as(world & kb & X & Old).
exists world,kb,X.
destruct Prefix as[Hp New Align Span0 _ _ Dom Byte Older].
destruct Geometry as(BL & LB & BA & AX & _).
exact(ordinary_world_bundle s en packet stop bs pl rows n bo arr tx log buf msg fence first world kb X
Hp New Align Span0 Dom Byte GKeep BL ltac:(lia) (fun a _=>Older a) Old). }
intros Low en mid frame packet stop more registered Count JournalAt Origin Root Body Time Name Room Span Heap Keys Init Prior Live.
refine(process_cache_from_tail (fun x=>process_cache_exit start x bs arr tx msg fence first packet) input ctxt s0 k lower bo arr pl rows n bs ws D U P
en mid frame msg tx log buf dir floor fence first packet stop owns Origin Root Body Time Name Room Span Init Prior Live _ (fun x y=>process_exit_frame start x y bs arr tx msg fence first packet)).
intros after last hp Visit HF OpenKeys AfterOrigin AtAfter Exec T Cur Child Named Layout0 Captured Link Handles Before Size Reg Cold0 Current.
pose proof(Process Low en mid frame packet stop Origin Root Body Time Name Room Span Heap Keys Init Prior Live
after last hp Visit HF OpenKeys AfterOrigin AtAfter Exec T Cur Child Named Layout0 Captured Link Handles Before Size Reg Cold0 Current)as Sites.


assert(NZ:ptr<>n2w 0).
{ intros E;rewrite E in Low;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia. }
destruct Safe as[Bad|(PtrLow & PtrEnd)];[contradiction|].
assert(Fields:transfer_fields after msg tx fence frame more).
{ refine(transfer_fields_first s en after bs pl rows n bo arr tx log buf msg fence first packet stop hp frame key ptr more
(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)
Cold Storage SendCell Al (or_introl(or_intror(conj eq_refl eq_refl))) (proj1 Dest NZ)
PtrLow PtrEnd _ Heap (proj1 Init) HF Link).
intros b len Seg;exact(or_introl(or_introl(or_introl Seg))). }
assert(Names:forall k,List.In k [strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals after)k=FLOOKUP(globals en)k).
{ intros name [<-|[<-|[]]];apply OpenKeys;cbn;tauto. }
assert(SiteFrame:table_heap_frame site en packet stop)by(destruct Heap;constructor;assumption).
destruct(wrapper_scan_after_open site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp more
Seed Warm SiteFrame HF (fun name I=>Keys name (or_intror(or_intror I))) Names (proj1 Reg)
(or_intror(conj eq_refl eq_refl)))as(Scan0 & _).
pose proof Layout as(_ & _ & Ptr24 & _ & Geom & SkSite & LogSite & _).
assert(BSKey:w2n bs+80<=w2n(block_key_address bs)).
{ apply block_key_above_record;destruct(proj1 Init)as(hcap & _ & _ & _ & _ & _ & Cap & Bl & Tr & Fm & Mf & End & _);lia. }
assert(Recipient:ordinary_recipient_cells site msg bs)by(exists ptr;exact(conj PtrLow(conj PtrEnd(conj Ptr24(proj1 Dest NZ))))).
pose proof(ordinary_recipient_cells_frame site en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as HpStop;pose proof(table_heap_before _ _ _ _ HF)as HpBefore.
unfold heap_ptr_at in HpStop,HpBefore;rewrite HpStop in HpBefore;injection HpBefore as <-.
pose proof(ordinary_recipient_cells_frame en after msg bs stop stop InEn HF ltac:(lia))as InAfter.
pose proof(warmed_free_head site msg fence first packet Warm (table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(bounded_warm_target_frame site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(bounded_warm_target_frame en after msg stop stop EntryHead HF)as AfterHead.
assert(Limit:w2n stop<=scratchStart).
{ destruct(proj1 Init)as(h & _ & _ & _ & PtrH & _ & Max & _).
unfold heap_ptr_at in PtrH;rewrite HpStop in PtrH;injection PtrH as <-;exact Max. }
pose proof(proj2 Journal)as(BsLog & LogBo & BoArr & ArrTx & FloorBound).
pose proof(dispatch_loop_from_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after frame
D eq_refl U P NibOrder DigBefore Sponge (or_introl(or_introl(or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _))))
ltac:(lia) ltac:(lia) FloorBound KeyBo (system_builder_storage_key_bound _ _ _ _ _ _ Geom) ArrTx AfterOrigin
ltac:(intros b len [I|I];[left;left;now left|now right]) M AtAfter Layout0 InAfter AfterHead (or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl)) PlBs ltac:(pose proof(proj2 Journal)as(_ & _ & _ & BoundTx & _);lia) Scan0 Current
(proj2 Journal) Before (fun p z R=>JournalAt p z (reached_trans _ _ _ _ _ _ Visit R)) (wrapper_tx_rows s en after bs tx msg fence first packet stop stop owns Tables Cold Heap HF))as Joint.
destruct(split_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
BSKey KeyLog ltac:(pose proof(proj2 Journal)as(_ & LB & BA & AT & _);lia) Joint)as(Loop & ReplayLoop).
pose proof(dispatch_from_cache_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
M AtAfter (proj1 Layout0) InAfter AfterHead Handles (or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl)) PlBs ltac:(pose proof(proj2 Journal)as(_ & _ & _ & BoundTx & _);lia) Loop)as Dispatch.
pose proof(initialized_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame
D eq_refl U P NibOrder Sponge PlBs KeyBo ltac:(lia) (system_builder_storage_key_bound _ _ _ _ _ _ Geom)
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom) FloorBound
AfterOrigin AtAfter Layout0 (fun b len I=>or_introl(or_introl(or_introl I)))
(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) (or_intror(conj eq_refl eq_refl))
(path_mapped _ _ _ _ M AtAfter)(proj1 Layout0) Link Handles InAfter AfterHead Limit Exec T
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (conj Scan0(conj(conj Cold0 Current)Fields)) Dispatch)as Depth.
assert(InitialStorage:untouched_storage after tx fence).
{ refine(untouched_at_open s en after bs tx fence packet stop stop Cold Storage _ Heap HF).
pose proof Tables as(h0 & _ & _ & _ & Ph & _ & _ & _ & _ & Fm & Mf & End0 & _).
pose proof(eq_trans(eq_sym Ph)(table_heap_before _ _ _ _ Heap))as E0;injection E0 as ->;lia. }
assert(FeeAfter:fee_links tx log after).
{ destruct Owned as(world & item & _ & _ & _ & _ & G).
pose proof(fee_links_allocation site en bs tx log msg fence first packet stop _ G SiteFrame ltac:(lia) Count
(conj(caller_table_links_frame s site eq_refl (proj1 FeeStart))(admission_journal_frame s site tx log eq_refl (proj2 FeeStart))))as FeeEn.
refine(fee_links_allocation en after bs tx log msg fence first stop stop more (proj1 Init) HF ltac:(lia) _ FeeEn).
apply OpenKeys;unfold opening_catalog_names_jstor;cbn;tauto. }
pose proof(Sites FeeAfter InitialStorage Depth)as Drive.
pose proof(delegation_from_journal_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
M AtAfter (proj1 Layout0) InAfter AfterHead Handles (or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl)) ltac:(lia) ReplayLoop)as Replay.
assert(Children:child_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame).
{ split;[exact Depth|split].
1:{ refine(prepared_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame
D M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog (proj2 Journal)
(fun p st Hit=>JournalAt p st (reached_trans _ _ _ _ _ _ Visit Hit)) AfterOrigin AtAfter Before _ Drive).
intros b len [Region|Packet];[left;left;left;exact Region|right;exact Packet]. }
intros handler done To Eval TimeH MsgH EvH Saved Changed Nonempty RegH.
intros depth finish v Hit Same Md Active Rec Cells Data DepthBody DepthCut DepthFr Order.
pose proof(proj2 Journal)as(_ & LogEnd & BoEnd & ArrEnd & _).
destruct(depth_replay start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more frame more
ltac:(lia) after depth finish handler v (proj1 Reg) FeeAfter InitialStorage Hit Same Md Active Rec Cells Data
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) DepthBody DepthCut DepthFr
(journal_helpers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after depth frame
D eq_refl AtAfter AfterOrigin ltac:(intros b len [I|I];[left;left;now left|now right])
(system_builder_storage_key_bound _ _ _ _ _ _ Geom) ArrTx U P ltac:(lia) FloorBound
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)
Layout0 (proj1(proj2 Layout0)) Md Hit Same BSKey KeyLog ltac:(lia)
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) Order Depth Replay Nonempty))as((Links & Owner) & StH).
pose proof(owner_cache_clear handler bs arr tx log Owner)as Clear.
assert(ActiveH:runtime_message_tables handler bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ exact(runtime_table_restriction handler bs tx msg fence first more _
(fun b len I=>or_introl(or_introl(or_introl I))) (proj1(proj1 RegH))). }
destruct(untouched_storage_rows handler bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
ActiveH ltac:(lia) ltac:(lia) (JournalAt _ _ (reached_trans _ _ _ _ _ _ Visit To)) StH Owner)as(address & LiveH).
destruct Saved as(bank & Bank & _).
exact(replay_handler_cache start handler done frame msg bank _ bs pl rows n bo arr tx log buf address fence first floor packet
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M AtAfter) To) (proj1 Layout0) EvH MsgH Bank Links (proj2 Journal)
LiveH Clear Eval (proj2(proj2 RegH))). }
refine(child_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame D eq_refl U P Seeds (proj2 Journal) AfterOrigin (fun z R=>JournalAt _ z (reached_trans _ _ _ _ _ _ Visit R)) AtAfter Layout0 Link
(path_mapped _ _ _ _ M AtAfter) Named (proj1(proj2 Layout0)) Exec T
(or_intror(conj eq_refl eq_refl)) Before (conj Reg(conj Cold0 Current)) Fields (or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) Scan0 _ (system_builder_storage_key_bound _ _ _ _ _ _ Geom)
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom) Children).
intros b len [I|I];[left;left;now left|now right].
Qed.
End QbD1.

Module QbYa.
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
Import QaA QT Q0z QU QaAJ QaLX QZ QaI QaG QQ Qab Qaf QJ Qac Qeu Qbx QN QcD Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation clear_body:=(function_body guestFn_clear_account_preserving_balance).

Import HostMemory.
Import Qbfh Qans QeD QasH QmD Qdh Qb2 QbZ QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Clear.
Context (root:prog 64)(initial start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>entry_cache start x bs arr).
Local Abbreviation Found:=(after_receipt_lookup start bs arr).



End Clear.
End QbYa.

Module Qco5.
Import Qan.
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
Import QaA QT Q0z QaAJ QaG QQ Qab Qaf QJ Qac Qeu Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import QaLX QWl QeD Qrh QasH QmD Qdh Qb2 QbZ QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qans QbYa Qbvh Qi3 Qbt QbC Quk.
End Qco5.

Module QcEz.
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
Import QbV QT QaLX Qhn QdS QaG QQ Qab Qaf Qac QaN Qeu QdK QN Qq5 Qao.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation empty_body:=(function_body guestFn_acct_empty).
Local Abbreviation get_body:=(function_body guestFn_get_account).

Import HostMemory.
Import QbuY Qans QeD Qrh QbZ QdA QmD Qdh Qb2 ProtectedGlobal QaW Qah QaI QaC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Section Lookup.
Context (start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>entry_cache start x bs arr).
Local Abbreviation Found:=(after_receipt_lookup start bs arr).









End Lookup.
End QcEz.

Module QcEA.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaG QeT QdK Qbp Qcc Qac Qjg.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafY QQ Qag.
 
Section Effects.
Variable writer:funname->bool.
Fixpoint pure_callee (fuel:nat)(f:funname):bool:=
writer f || bool_decide(f=strlit "trap_with") || arithmetic_reader 8 f ||
match fuel with O=>false|S d=>match FLOOKUP guest_table f with
|Some(_, (b,_))=>checked_frame_control (fun _=>false)(pure_callee d)b|None=>false end end.



End Effects.
End QcEA.

Module QcEB.
Import Qan.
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
Import QaA QT Q0z QaAJ QaG QQ Qab Qaf QJ Qac Qeu Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import QaLX QWl QeD Qrh QasH QmD Qdh Qb2 QbZ QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qans QbYa Qbvh Qi3 Qbt QbC Quk.


Import Qco5 QcEz QcEA QafY QdK Qag.
Section Mutations.
Context (start caller:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>entry_cache start x bs arr).








End Mutations.
End QcEB.

Module QcZJ.
Import SourceSemantics.
Import Qe0.
Import Qb8.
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
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QaA Qrh QK1 Qkm Qao Qn1 Qaa.

Import Qm8 Qkt QfS Qbe QbW Qa2 Qcq Qam Qa3 Qbj QaG Qho Qlg Qbd.
Import ListNotations.

Import QT8 Qcp QFl Qi3 Quk QZ QmD Qb2.

Import QSQ Qaz Qbv QcP Qa5.
 
End QcZJ.

Module Q5W.
Import QkL.
Import QvT QbK Qar QbW Qdi.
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
Import Q2A Qiq Qkz QcA QkH QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZN Qap QaU Qak QQ QcZ Qtp Qp6 QNi Qab Qai QjV Qaf QJ Qde Qpr Qaa QFE QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QYe QTO QeD Qa5 Qcd Qbb Qbr QaV QbX Qke Qi3 QkS QZU Qhe QhY QjM QdU Qau QaL.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Theorem receipt_optional_cache input ctxt initial k caller s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start message_continuation caller ->
reached receipt_prefix caller(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.

Proof.
intros D start Root At.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst initial D).
destruct system_tail_dominance_checked as(Closed & Safe & _).
assert(Bad:before_cut tail_marker system_packet_site safe_before_init message_continuation=false)by(vm_compute;reflexivity).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
refine(root_optional_cache input ctxt initial k initialized_attempt_tail st s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first D _ Visit _).
- intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _
(path_code _ _ C _ _ Visit) Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt initial k st D Visit).
- destruct optional_query_origin as(Decl & Parents & Mark & Good & Off).
pose proof(path_code _ _ C _ _ Root)as Cc.
destruct(reached_incoming optional_query_entry (fun _=>false)optional_query_name Decl Parents receipt_prefix caller s query Cc Good Off At Mark)
as(p & u & Seen & _ & [No|(f & args & ls & rt & _ & Here & Enter & ->)]);[discriminate No|].
exact(reached_trans _ _ _ _ _ _ From (before_mark_call_origins tx_merge_marker message_continuation caller p u f args query ls rt Seen Here Enter)).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Q5W.

Module Qco6.
Import QkL.
Import QvT QbK Qar QbW Qdi.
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
Import Q2A Qiq Qkz QcA QkH QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZN Qap QaU Qak QQ QcZ Qtp Qp6 QNi Qab Qai QjV Qaf QJ Qde Qpr Qaa QFE QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QYe QTO QeD Qa5 Qcd Qbb Qbr QaV QbX Qke Qi3 QkS QZU Qhe QhY QjM QdU Qau QaL.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q5W Qans QmJ QaJ Qcq Qbe Qa3 Qa2 Qaw Qb8 QaX QaG Qbi Qbj Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qco6.

Module Q6c.
Import QkL.
Import QvT QbK Qar QbW Qdi.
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
Import Q2A Qiq Qkz QcA QkH QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZN Qap QaU Qak QQ QcZ Qtp Qp6 QNi Qab Qai QjV Qaf QJ Qde Qpr Qaa QFE QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QYe QTO QeD Qa5 Qcd Qbb Qbr QaV QbX Qke Qi3 QkS QZU Qhe QhY QjM QdU Qau QaL.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q5W Qans Qco6 QaLX Qdn Qm8.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Q6c.

Module QbYb.
Import QkL.
Import QvT QbK Qar QbW Qdi.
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
Import Q2A Qiq Qkz QcA QkH QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZN Qap QaU Qak QQ QcZ Qtp Qp6 QNi Qab Qai QjV Qaf QJ Qde Qpr Qaa QFE QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QYe QTO QeD Qa5 Qcd Qbb Qbr QaV QbX Qke Qi3 QkS QZU Qhe QhY QjM QdU Qau QaL.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q5W Qans QmJ QaJ Qcq Qbe Qa3 Qa2 Qaw Qb8 QaX QaG Qbi Qbj Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qco6 QbdE QgW Qlw Qlf QTF.


Import Qph Qjq QxA QJn Qb0 QlK.

Definition receipt_set_key r hp key:=
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
supported_set_key tab(array_order a)(array_capacity a)key hp size \/
resident_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key size.
End QbYb.

Module Qdy1.
Import QkL.
Import QvT QbK Qar QbW Qdi.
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
Import Q2A Qiq Qkz QcA QkH QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZN Qap QaU Qak QQ QcZ Qtp Qp6 QNi Qab Qai QjV Qaf QJ Qde Qpr Qaa QFE QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QYe QTO QeD Qa5 Qcd Qbb Qbr QaV QbX Qke Qi3 QkS QZU Qhe QhY QjM QdU Qau QaL.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q5W Qans QmJ QaJ Qcq Qbe Qa3 Qa2 Qaw Qb8 QaX QaG Qbi Qbj Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qco6 QbdE QgW Qlw Qlf QTF.
End Qdy1.

Module Qdy2.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.
Import QZI Qgd QfE QbY Qeo.
Import QY QG2 Qfb QagG QaM QjK QiQ Qih.
Import alignment.
Import QvT Qa5 QeW QaL Qb7 Qbu Qbp Qag Qbt Quk QeY Qan QbC Qbo QbH.
Import Qi3 Qbh Qao Qd9 QhT.
Import QalA Qtr QcL Qc8 Qab.
Import QFl Qpe.
Import Qf9 Qbr Qbb QdU QaV Qbv Qah QcP Qa8 Qaf.
Import Qarc QcK Qcl QaE QfL.
Import Qac QaNh Qbmg QafY QdK.
Local Opaque guestAst receipt_prefix.
Import QaPX QboF.

Import HostMemory.
Import QeD QWl QdK Qos QBA.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition journal_increment (p:prog 64):bool:=
match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.
End Qdy2.

Module Qdy3.
Import SourceSemantics.
Import Qe0.
Import Qb8.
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
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QaA Qrh QK1 Qkm Qao Qn1 Qaa.

Import Qm8 Qkt QfS Qbe QbW Qa2 Qcq Qam Qa3 Qbj QaG Qho Qlg Qbd.
Import ListNotations.

Import QT8 Qcp QFl Qi3 Quk QZ QmD Qb2.

Import QSQ Qaz Qbv QcP Qa5.
Import Qfw QaE Qos.
End Qdy3.

Module QcEC.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.
Import QZI Qgd QfE QbY Qeo.
Import QY QG2 Qfb QagG QaM QjK QiQ Qih.
Import alignment.
Import QvT Qa5 QeW QaL Qb7 Qbu Qbp Qag Qbt Quk QeY Qan QbC Qbo QbH.
Import Qi3 Qbh Qao Qd9 QhT.
Import QalA Qtr QcL Qc8 Qab.
Import QFl Qpe.
Import Qf9 Qbr Qbb QdU QaV Qbv Qah QcP Qa8 Qaf.
Import Qarc QcK Qcl QaE QfL.
Import Qac QaNh Qbmg QafY QdK.
Local Opaque guestAst receipt_prefix.
Import QaPX QboF.

Import HostMemory.
Import QeD QWl QdK Qos QBA.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qdy2 Qdy3 Qans Qho Qar0 Qbae Qfw.
End QcEC.

Module QalN.
Import QkL.
Import QvT QbK Qar QbW Qdi.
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
Import Q2A Qiq Qkz QcA QkH QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZN Qap QaU Qak QQ QcZ Qtp Qp6 QNi Qab Qai QjV Qaf QJ Qde Qpr Qaa QFE QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QYe QTO QeD Qa5 Qcd Qbb Qbr QaV QbX Qke Qi3 QkS QZU Qhe QhY QjM QdU Qau QaL.
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q5W Qans QmJ QaJ Qcq Qbe Qa3 Qa2 Qaw Qb8 QaX QaG Qbi Qbj Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qco6 QbdE QgW Qlw Qlf QTF.


Import Qph Qjq QxA QJn Qb0 QlK.


Import QbYb Qdy1 QaPX QcEC Qans QdK Qac Qdn Qm8 Q6c QbZ.
End QalN.

Module QcZK.
Import Qan.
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
Import QaA QT Q0z QaAJ QaG QQ Qab Qaf QJ Qac Qeu Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import QaLX QWl QeD Qrh QasH QmD Qdh Qb2 QbZ QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qans QbYa Qbvh Qi3 Qbt QbC Quk.


Import Qco5 QcEz QcEA QafY QdK Qag.

Import SourceSemantics.
Import QcEB QcZJ Qa5 QG.

Import Q6c Qai Qau QaL.
Import QalN QcEC QaPX QaNh QcK Qcl.
End QcZK.

Module QYU.
Import Qb8.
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
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QaA Qrh QK1 Qkm Qao Qn1 Qaa.

Import Qm8 Qkt QfS Qbe QbW Qa2 Qcq Qam Qa3 Qbj QaG Qho Qlg Qbd.
Import ListNotations.

 
Lemma descriptor_rows_frame {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
block_receipt_rows s bs bo arr ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo+88 \/ w2n arr<=w2n a) ->memory t a=memory s a) ->
represented_rows s bs property ->represented_rows t bs property.
Proof.
intros(_ & _ & Ix & _) H Sep Before Bound D B Keep Previous.
destruct Ix as(h & journal & buf & items & r & Ptr & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Bm:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a [L R];apply Keep;lia]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->instance_ready s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).
specialize(Sep hp items Bl R).
assert(Gm:instance_group t hp (buffer_block_regions bs pl rows n journal bo arr buf)items).
{ refine(group_data_frame s t hp hp _ items Gr (N.le_refl _) D B _).
intros item base len a I Seg [Left Right].
destruct(instance_span s hp item base len (R item I) Seg).
pose proof(Sep item I base len Seg)as Apart.
unfold segment_apart,receipt_region_size in Apart;apply Keep;lia. }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(bound_instance_list_unique t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.

Theorem descriptor_cache_frame (start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
block_receipt_rows s bs bo arr ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo+88 \/ w2n arr<=w2n a) ->memory t a=memory s a) ->
entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros Cat H T Grow Rows Before Bound D B Name Keep (h & world & item & Ptr & Work & Cache & Place & Gap).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame s t hp top world item Cache Grow Name D B _).
intros b len a Reg [L R];specialize(Fit b len Reg).
apply Keep;[lia|destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia]].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
pose proof(Fit (table_address item) 88 (or_intror (or_introl (conj eq_refl eq_refl))))as Span.
intros;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late R]];[now left|right].
split;[exact Late|exact(descriptor_rows_frame s t bs pl rows n bo arr c hp _ Cat H Rows Before Bound D B Keep R)].
Qed.
End QYU.

Module Qdy4.
Import QkF.
Import Qab Qae Qac.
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
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QaA Qrh QK1 Qkm Qao Qn1 Qaa.

Import Qax QVg QXo Qma Qo1 Qeu Qme Qlf.
Import ListNotations.

Import QZ QYU QHR Qqp QnZ Qkt Qdr.

Import Qi3 Qwx QTJ QLX QazC QXe Qbt Qb2 Qez Qtg Qbh Qa5 QmD.

 
End Qdy4.

Module Qdy5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhR Qmb Qq9 Qm8 QZ QqH Qde Qac QbK QkL QN Qam Qar Qh5 QoA Qad QbW Qdn.
Import QccG QeD Qah QbHB Qlf Q8N Qbz QU QT QJ QvG QbY Qaf QY QmJ QaX Qaa.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qay.

 
Theorem settlement_incorporation_cache (start before mark:state 64 HostMemory.HostMemory)bs arr:
code before=guest_table ->evaluate(system_incorporate_call,before)=(None,mark) ->
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=dimword 64 ->
entry_cache start before bs arr ->
(forall world, FLOOKUP(globals before)(strlit "ws")=Some(ValWord world) ->
witness_cache_after_workspaces start world ->
forall build mid,reached system_incorporate_call before builder_incorporation_call build ->
state_frame build=state_frame before ->evaluate(builder_incorporation_call,build)=(None,mid) ->
exists next,scan_cache_data mid world bs (n2w 88) (n2w(w2n arr-48))
(scan_high_arrays (n2w(w2n arr-48)) next) next /\
forall en z ret,reached system_incorporate_call before (function_body guestFn_merge_tx_into_block) en ->
state_frame en=state_frame mid ->
evaluate(function_body guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->
state_frame mark=state_frame z ->clock mark=clock z ->
exists w hp old others region tx,
region (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (n2w(w2n arr-48)) next c k ->region c k) /\
owns_kept region en z /\state_frame w=state_frame z /\top_state w hp region bs tx arr old others) ->
entry_cache start mark bs arr.
Proof.
intros M Inc Low BA Fit (_ & world & q & _ & Work & (Name & _) & _) Merge.
assert(W:FLOOKUP(globals mark)(strlit "ws")=Some(ValWord world)).
{ rewrite(run_keeps_key _ _ (proj1 decoder_keeps_ws)(system_incorporate_call,before) M
(eq_refl:keeps_key(strlit "ws")outside_state_init system_incorporate_call=true) _ _ Inc);exact Name. }
destruct(returning_merge_stages before mark M Inc)
as(build & mid & en & z & ret & Br & Run & Fb & Er & Fe & Done & Fz & Time).
destruct(Merge world Name Work build mid Br Fb Run)as(next & Data & Finish).
destruct(Finish en z ret Er Fe Done Fz Time)as(w & hp & old & others & region & tx & Early & Late & Keep & Fw & Top).
assert(Frame:owns_kept region mid mark).
{ intros c k a J K;exact(eq_trans(f_equal(fun x=>memory x a)Fz)(eq_trans(Keep c k a J K)(f_equal(fun x=>memory x a)Fe))). }
destruct(evaluate_invariants _ _ _ _ Done)as(D & _ & E & _).
assert(Dom:memaddrs mark=memaddrs mid)by
exact(eq_trans(f_equal (@memaddrs 64 HostMemory.HostMemory) Fz)(eq_trans D(f_equal (@memaddrs 64 HostMemory.HostMemory) Fe))).
assert(Byte:be mark=be mid)by
exact(eq_trans(f_equal (@be 64 HostMemory.HostMemory) Fz)(eq_trans E(f_equal (@be 64 HostMemory.HostMemory) Fe))).
assert(Bound:w2n(n2w(w2n arr-48):word 64)+176=w2n arr+128).
{ rewrite w2n_n2w,N.mod_small by lia;lia. }
refine(proj1(merge_cache_post start mid mark w bs (n2w 88) (n2w(w2n arr-48)) tx arr hp old others region world next arr
(N.le_refl 88) ltac:(lia) BA ltac:(lia) Work W Data _ Early Late Dom Byte Frame (eq_trans Fw(eq_sym Fz)) Top)).
intros c k (_ & L);unfold segment_apart;lia.
Qed.
End Qdy5.

Module QOx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhR Qmb Qq9 Qm8 QZ QqH Qde Qac QbK QkL QN Qam Qar Qh5 QoA Qad QbW Qdn.
Import QccG QeD Qah QbHB Qlf Q8N Qbz QU QT QJ QvG QbY Qaf QY QmJ QaX Qaa.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qay.

Import Qbj Qap Qdy5 QbZ Qi3 Qa5 QQ QG Qao QKx QS6.

 
Definition scan_seed (s:state 64 HostMemory.HostMemory) world bs (arr:word 64) item :=
scan_cache_data s world bs (n2w 88) (n2w(w2n arr-48))
(scan_high_arrays (n2w(w2n arr-48)) item) item /\
forall p k,scan_high_arrays (n2w(w2n arr-48)) item p k ->
represented_rows s bs (fun old=>forall r,List.In r old ->
forall c n,instance_segments r c n ->segment_apart p k c n).

Lemma entry_scan_seed (start s:state 64 HostMemory.HostMemory) world bs arr:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=dimword 64 ->
entry_cache start s bs arr ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->
exists hp item,heap_ptr_at s hp /\witness_storage_cache s hp world item /\scan_seed s world bs arr item.
Proof.
intros Low BA Fit (hp & w & item & Ptr & (Floor & _) & Cache & Place & Gap) Name.
pose proof Cache as(W & Slot & Size & Older & Ready).
rewrite Name in W;injection W as <-.
assert(Cut:w2n(n2w(w2n arr-48):word 64)+176=w2n arr+128).
{ rewrite w2n_n2w,N.mod_small by lia;lia. }
change(2701132496<=w2n world)in Floor.
exists hp,item;refine(conj Ptr(conj Cache(conj _ _))).
- refine(conj _(conj Place(conj Slot(conj Size(conj Older(conj(ex_intro _ hp Ready)(conj _ _))))))).
+ change(w2n(n2w 88:word 64))with 88;lia.
+ intros c k Seg;pose proof(instance_span s hp item c k Ready Seg).
specialize(Gap c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
+ exact(fun _ _ J=>J).
- intros p k (Seg & High);destruct(Gap p k Seg)as[Early|[_ Rows]];[lia|exact Rows].
Qed.

Definition builder_cache_steps (start before mark:state 64 HostMemory.HostMemory) bs arr :=
forall world,FLOOKUP(globals before)(strlit "ws")=Some(ValWord world) ->
witness_cache_after_workspaces start world ->
forall build mid,reached system_incorporate_call before builder_incorporation_call build ->
state_frame build=state_frame before ->evaluate(builder_incorporation_call,build)=(None,mid) ->
forall hp item,heap_ptr_at build hp ->witness_storage_cache build hp world item ->
scan_seed build world bs arr item ->
exists next,scan_cache_data mid world bs (n2w 88) (n2w(w2n arr-48))
(scan_high_arrays (n2w(w2n arr-48)) next) next /\
forall en z ret,reached system_incorporate_call before (function_body guestFn_merge_tx_into_block) en ->
state_frame en=state_frame mid ->
evaluate(function_body guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->
state_frame mark=state_frame z ->clock mark=clock z ->
exists w hp old others region tx,
region (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (n2w(w2n arr-48)) next c k ->region c k) /\
owns_kept region en z /\state_frame w=state_frame z /\top_state w hp region bs tx arr old others.

Theorem builder_cache_from_entry (start before mark:state 64 HostMemory.HostMemory) bs arr:
code before=guest_table ->evaluate(system_incorporate_call,before)=(None,mark) ->
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=dimword 64 ->
builder_cache_steps start before mark bs arr ->
entry_cache start before bs arr ->entry_cache start mark bs arr.
Proof.
intros M Inc Low BA Fit Steps Cache.
refine(settlement_incorporation_cache start before mark bs arr M Inc Low BA Fit Cache _).
intros world Key Work build mid Br Fb Run.
destruct(entry_scan_seed start before world bs arr Low BA Fit Cache Key)as(hp & item & H & Ready & Seed).
refine(Steps world Key Work build mid Br Fb Run hp item _ _ _).
- change(heap_ptr_at(state_frame build)hp);rewrite Fb;exact H.
- change(witness_storage_cache(state_frame build)hp world item);rewrite Fb;exact Ready.
- change(scan_seed(state_frame build)world bs arr item);rewrite Fb;exact Seed.
Qed.
End QOx.

Module Qbgq.
Import Qzi.
Import Qaf.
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
Import QaA QkF QY Qub QaL QQ QcZ Qbh Qab Q7i QJ Que Qtb Qeu Qa5 QN QG Qo1 Qkm Qao QvT Q7U.
Open Scope N_scope.

Local Example receipt_invoke_path:
prefix_target process_message_binding [] tx_body=Some invoke_message.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst message_wrapper descriptor_tail.

Import HostMemory.
Import Qjn QeD Qac Qn1 Qaa.

Local Example wrapper_lookup:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)).
Proof. vm_compute;reflexivity. Qed.
End Qbgq.

Module QYV.
Import Qb8.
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
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QaA Qrh QK1 Qkm Qao Qn1 Qaa.

Import Qm8 Qkt QfS Qbe QbW Qa2 Qcq Qam Qa3 Qbj QaG Qho Qlg Qbd.
Import ListNotations.

Import QjV.
 
Lemma sponge_rows_frame {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
w2n sponge_frontier<=w2n bs ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
represented_rows s bs property ->represented_rows t bs property.
Proof.
intros(_ & _ & Ix & _) H Before D B Keep Previous.
destruct Ix as(h & journal & buf & items & r & Ptr & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
assert(Bm:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a [L R];apply Keep;lia]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->instance_ready s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).

assert(Gm:instance_group t hp (buffer_block_regions bs pl rows n journal bo arr buf)items).
{ refine(group_data_frame s t hp hp _ items Gr (N.le_refl _) D B _).
intros item base len a I Seg [Left Right].
destruct(instance_span s hp item base len (R item I) Seg).
assert(Apart:segment_apart(n2w 88)(w2n bs+80-88)base len).
{ apply(proj2(proj1 Gr item I));[unfold buffer_block_regions,withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
assert(88<=w2n sponge_frontier)by(vm_compute;discriminate).
pose proof(proj1(R item I))as Min;unfold sourceBase in Min.
apply Keep;lia. }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(bound_instance_list_unique t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.

Lemma sponge_entry_cache (start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
prior_withdrawal_catalog s bo arr pl rows n bs c ->w2n sponge_frontier<=w2n bs ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->entry_cache start s bs arr ->entry_cache start t bs arr.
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
apply Keep;[|lia].
destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
pose proof Cat as(_ & _ & (h & log & buf & items & r & H0 & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl))).
intros a L R;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(sponge_rows_frame s t bs pl rows n bo arr c hp _ Cat H Before Dom Byte Keep Sep).
Qed.
End QYV.

Module QZa.
Import Qe0.
Import Qb8.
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
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QaA Qrh QK1 Qkm Qao Qn1 Qaa.

Import Qm8 Qkt QfS Qbe QbW Qa2 Qcq Qam Qa3 Qbj QaG Qho Qlg Qbd.
Import ListNotations.

Import QT8 Qcp QFl Qi3 Quk QZ QmD Qb2.

 
Lemma counter_rows_frame {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo \/ w2n bo+72<=w2n a) ->memory t a=memory s a) ->
represented_rows s bs property ->represented_rows t bs property.
Proof.
intros(_ & _ & Ix & _) H Before Bound D B Keep Previous.
destruct Ix as(h & journal & buf & items & r & Ptr & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Bm:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a [L R];apply Keep;lia]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->instance_ready s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).
assert(BoR:buffer_block_regions bs pl rows n journal bo arr buf bo 72)
by(unfold buffer_block_regions,withdrawal_block_regions,journal_output_regions,request_output_regions;auto 12).
assert(Gm:instance_group t hp (buffer_block_regions bs pl rows n journal bo arr buf)items).
{ refine(group_data_frame s t hp hp _ items Gr (N.le_refl _) D B _).
intros item base len a I Seg [Left Right].
destruct(instance_span s hp item base len (R item I) Seg).
pose proof(proj2(proj1 Gr item I) bo 72 base len BoR Seg)as Apart.
unfold segment_apart in Apart;apply Keep;lia. }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(bound_instance_list_unique t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.

Theorem counter_cache_frame (start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n bo \/ w2n bo+72<=w2n a) ->memory t a=memory s a) ->
entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros Cat H T Grow Before Bound D B Name Keep (h & world & item & Ptr & Work & Cache & Place & Gap).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame s t hp top world item Cache Grow Name D B _).
intros b len a Reg [L R];specialize(Fit b len Reg).
apply Keep;[lia|destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia]].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
pose proof(Fit (table_address item) 88 (or_intror (or_introl (conj eq_refl eq_refl))))as Span.
intros;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late R]];[now left|right].
split;[exact Late|exact(counter_rows_frame s t bs pl rows n bo arr c hp _ Cat H Before Bound D B Keep R)].
Qed.

Theorem receipt_counter_cache (start s t:state 64 HostMemory.HostMemory) bo arr pl rows n bs c p r:
List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_block_store p=true ->
prior_withdrawal_catalog s bo arr pl rows n bs c ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
evaluate(p,s)=(r,t) ->entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros In Site Cat Before Bound Run.
assert(Member:List.In p(filter receipt_block_store(invariant_sites receipt_leaf receipt_prefix)))by(apply filter_In;auto).
rewrite receipt_counter_sites_checked in Member;apply in_map_iff in Member as([off name] & <- & Choice).
assert(Small:off<=48)by(cbn[receipt_counters List.In]in Choice;destruct Choice as[E|[E|[E|[E|[]]]]];injection E as <- <-;lia).
pose proof Cat as(_ & (idx & Journal) & (hp & log & buf & items & tab & H & _) & _).
destruct Journal as(h & key & log0 & hdr & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & Fields & _).
destruct(receipt_counter_write s t bo off name r (proj1 Fields) Run)as(G & Word).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(counter_cache_frame start s t bs pl rows n bo arr c hp hp Cat H _ (N.le_refl _) Before Bound D B _ _).
- unfold heap_ptr_at;now rewrite G.
- now rewrite G.
- intros a High Away;apply Word;intro Eq;subst a;rewrite frame_slot_offset in Away by(pose proof(w2n_lt arr);lia);lia.
Qed.
End QZa.

Module QZb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import QWQ Qpc Qez Qah ProtectedGlobal Qbo Qs7 QhZ QdA Qat.
Import extra.
Import Qi3 QG3 QVi Qag QQ Qan Qbp Qcc QG QFl Quk Qbt QbC QaBF.

Import Qsw Qqs Qcx QbR Qgg QgU QaN Qa4 QZ.
Import QbrP QNW QbU Qap QwB QawF QI2.
Local Abbreviation body:=(function_body guestFn_encode_receipt).
Import HostMemory.
Import QUm QYV QWl QeD Qrh QZa Qap.

Example encoder_cache_key:forallb(Qah.entry_ok (strlit "ws") encode_calls)(functions guestAst) &&
keeps_key (strlit "ws") encode_calls body=true.
Proof. vm_compute;reflexivity. Qed.
End QZb.

Module QbwJ.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.
Import QZI Qgd QfE QbY Qeo.
Import QY QG2 Qfb QagG QaM QjK QiQ Qih.
Import alignment.
Import Qay QvT Qa5 QeW QaL Qb7 Qbp Qag Qbt Quk QeY Qan QbC Qbo QbH.
Import Qab Qao Qi3 Qch Qdx QcK Qgg Qjr Qcl QaN Qgd.
Import QbX Qck QalA.
Import Qi4.
Import Qaj Qci Qa0 Qg7 QhA QkT.
Import QLi Qah QaBF.
Import QOk QKq Qtj Qqs QYz QhZ Qs7 QbZ QJK QaI QZ QbQ Qc8 Qcy.
Import Qaha QS6 Qjn Q7w Qmf QJW Qtg Qez Qbu Qcp.
Definition stable_push:=match find_binding(strlit "rl")receipt_prefix with Some p=>p|None=>Skip end.


Definition receipt_before_stable:=before_mark stable_alloc_site receipt_prefix.




Import HostMemory.
Import QU3 Qrh QeD Qans Qlf Qbg Q7U Qaa QvT Qay Qbt QbC.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QbwJ.

Module QYE.
Import Qay.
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
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qrh QK1 Qkm Qn1.

Import Qkt Qa2 QaD Qar QaX Qam QY QaG QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg.

Import QS6 QKx.

Import QWQ Qpc Qez Qah ProtectedGlobal Qbo Qs7 QhZ QdA Qat.
Import extra.
Import Qi3 QG3 QVi Qag QQ Qan Qbp Qcc QG QFl Quk Qbt QbC QaBF.

Import QeY.

Import QTd QJK QLi QKq QWl QbwJ.
Definition allocation_leaf p:=stable_alloc_site p ||receipt_leaf p.
Definition outside_copy p:=negb(stable_write_mark p ||stable_element_mark p).
End QYE.

Module QcZL.
Import QDt.
Import Qaj QbZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import QWQ Qpc Qez Qah ProtectedGlobal Qbo Qs7 QhZ QdA Qat.
Import extra.
Import QG3 QVi Qag QQ Qan Qbp Qcc QG QFl Quk QbC QaBF.

Import Qsw Qqs Qcx QbR Qgg QgU QaN Qa4 QZ.
Import QbrP QNW QbU Qap QwB QawF QI2.

Import QTd QUm Qwx QzQ Qi3 Qbt QJK QLi.
Import Qcp QeY Qie.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import QRD QBd Qky Qbu QaBF QTd QKq.
Import QbGs Q4c QLX Qb1f Qqs QI2 QJW.
Import Qfu Qbvh.
Import Qbvi Qhf Qaj QtY Qwx.

Import HostMemory.
Import QGR Qtg Qans QeD QRN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QcZL.

Module QUV.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM8 QKk Qcj QL5 QFi QJd Qdv QdR QkF QwV QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM7 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCC Qbm QbX QbF Qoo QaI QaC Qaj QY Qap QbN Qbc Qf9 Qah QZ.
Import QLD Qb3 Qao QwV.
Import QNa QNQ QiQ Qab QNp QbU Qkm.
Import QdK QKy Qqs Qch Que QLV QN9 Qce Qcl QaN QLi QJK QeT.
Import QKr QgZ QNx QNq QaL Qac.
Import QgQ QOt QPc QOu Qma Qo1 QNf QLG QM9 Qd5.
Import Qub QB0 QsU Qxp QcD Qba.

Import QR4 QPD QJW Qpe Qfu QKq Qor QOk.

Import QQ7 QL9 Qtj.
Import QRG QRX QI5 QaD Qe6.
Import QSJ QaB Qmf QsB.
Import Qa0 QbQ.
Import QJR QcR Qci Qay.
Import Qbq.
Import QTf QVd QDt QFP QaG.
Import QRN QRD QQp QVK QlR.
Import QIs QRn QT1 QAj QTd Qi3 Qbu ProtectedGlobal QaW Qbh QU3 QVy Qbg QbZ.
Import QRp QH8.
Import HostMemory.
Import QeD QTn Qah.

Import QVL.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).













Local Lemma at_raw_binding {F}(s u:state 64 F)q:
code s=guest_table ->reached raw_log_row s q u ->raw_push_mark q=true ->u=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site raw_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 raw_push_closed) child v q u (child_code _ _ _ _ C E) Off Next);congruence. }
unfold raw_log_row in E;inversion E;subst;[eapply excluded_body;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
End QUV.

Module QWW.
Import Qdn.
Import Qb8.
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
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QaA Qrh QK1 Qkm Qao Qn1 Qaa.

Import Qm8 Qkt QfS Qbe QbW Qa2 Qcq Qam Qa3 Qbj QaG Qho Qlg Qbd.
Import ListNotations.

Import QjV.
Import QtY.

 
Inductive cache_row_read {F}(s:state 64 F)hp bs pl rows n bo arr :word 64 ->Prop:=
| cache_block a:contained_word bs 80 a ->cache_row_read s hp bs pl rows n bo arr a
| cache_segment log buf items tab b len a:
instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
List.In tab items ->instance_segments tab b len ->contained_word b len a ->
cache_row_read s hp bs pl rows n bo arr a.



Lemma catalog_rows_keep {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,cache_row_read s hp bs pl rows n bo arr a ->memory t a=memory s a) ->
represented_rows s bs property ->represented_rows t bs property.
Proof.
intros(_ & _ & Ix & _) H D B Keep Previous.
destruct Ix as(h & journal & buf & items & r & Ptr & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
assert(Bm:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros a R;apply Keep;now apply cache_block]|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(R:forall r,List.In r items ->instance_ready s hp r)by(intros row I;exact(proj1(proj1 Gr row I))).

assert(Gm:instance_group t hp (buffer_block_regions bs pl rows n journal bo arr buf)items).
{ refine(group_data_frame s t hp hp _ items Gr (N.le_refl _) D B _).
intros item base len a I Seg [Left Right].
apply Keep;exact(cache_segment s hp bs pl rows n bo arr journal buf items item base len a Gr Bl I Seg (conj Left Right)). }
intros h' xs Bl' Ready.
assert(Eq:xs=items).
{ apply(bound_instance_list_unique t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Previous hp items Bl R).
Qed.
End QWW.

Module QCy.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM8 QKk Qcj QL5 QFi QJd Qdv QdR QkF QwV QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM7 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCC Qbm QbX QbF Qoo QaI QaC Qaj QY Qap QbN Qbc Qf9 Qah QZ.
Import QLD Qb3 Qao QwV.
Import QNa QNQ QiQ Qab QNp QbU Qkm.
Import QdK QKy Qqs Qch Que QLV QN9 Qce Qcl QaN QLi QJK QeT.
Import QKr QgZ QNx QNq QaL Qac.
Import QgQ QOt QPc QOu Qma Qo1 QNf QLG QM9 Qd5.
Import Qub QB0 QsU Qxp QcD Qba.

Import QR4 QPD QJW Qpe Qfu QKq Qor QOk.

Import QQ7 QL9 Qtj.
Import QRG QRX QI5 QaD Qe6.
Import QSJ QaB Qmf QsB.
Import Qa0 QbQ.
Import QJR QcR Qci Qay.
Import Qbq.
Import QTf QVd QDt QFP QaG.
Import QRN QRD QQp QVK QlR.
Import QIs QRn QT1 QAj QTd Qi3 Qbu ProtectedGlobal QaW Qbh QU3 QVy Qbg QbZ.
Import QRp QH8.
Import HostMemory.
Import QeD QTn Qah.

Import QVL.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUV QWW Qam Qar QeD Qdn QtY.
Definition cache_loop_word (s:S)hp bs pl rows n bo arr a:=
cache_row_read s hp bs pl rows n bo arr a \/ w2n a+8<=w2n bs \/
exists world item b len,witness_storage_cache s hp world item /\instance_segments item b len /\
w2n arr+128<=w2n b /\contained_word b len a.

Definition loop_cache_layout (start caller:S)bo arr pl rows n bs:=
forall s,caller_path raw_loop_parent (Seq raw_log_loop after_raw_loop)s(receipt_part false)caller ->
exists c raw stable read hp,receipt_catalog_pair s bo arr pl rows n bs c raw stable read /\
heap_ptr_at s hp /\entry_cache start s bs arr /\
forall a,cache_loop_word s hp bs pl rows n bo arr a ->read a.
End QCy.

Module QWv.
Import Qay.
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
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qrh QK1 Qkm Qn1.

Import Qkt Qa2 QaD Qar QaX Qam QY QaG QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg.

Import QS6 QKx.

Import QWQ Qpc Qez Qah ProtectedGlobal Qbo Qs7 QhZ QdA Qat.
Import extra.
Import Qi3 QG3 QVi Qag QQ Qan Qbp Qcc QG QFl Quk Qbt QbC QaBF.

Import QeY.

Import QTd QJK QLi QKq QWl QbwJ.

Import QRN QcZL QYE QJW Qwx QRD.
Definition before_leaf p:=push_command p ||allocation_leaf p.

Import QRp Qxf Qans QIs QCy QUV QT1 QJR.
Definition no_push f:=receipt_callee f && negb(bool_decide(f=strlit "lst_push")).
Definition simple_site p:=negb(before_leaf p) || receipt_leaf p.
Fixpoint before_loop_check(p:prog 64):bool:=
if raw_loop_parent p then true else
negb(before_leaf p) &&
match p with
|Seq a b=>invariant_check before_leaf no_push a &&
forallb simple_site(invariant_sites before_leaf a) && before_loop_check b
|Dec _ _ _ b=>before_loop_check b
|DecCall _ _ f _ b=>no_push f &&before_loop_check b
|_=>false end.

Example checked_loop_prefix:before_loop_check receipt_prefix=true /\
replace_spine raw_loop_parent (Seq raw_log_loop after_receipt_rows)(receipt_part false)=Some receipt_prefix.
Proof. vm_compute;split;reflexivity. Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition loop_geometry (start caller:S)bo arr pl rows n bs:=
forall s,caller_path raw_loop_parent (Seq raw_log_loop after_raw_loop)s(receipt_part false)caller ->
entry_cache start s bs arr ->
exists c raw stable read hp,QAj.receipt_catalog_pair s bo arr pl rows n bs c raw stable read /\
heap_ptr_at s hp /\forall a,cache_loop_word s hp bs pl rows n bo arr a ->read a.
End QWv.

Module Qdy6.
Import Qay.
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
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qrh QK1 Qkm Qn1.

Import Qkt Qa2 QaD Qar QaX Qam QY QaG QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg.

Import QS6 QKx.

Import QWQ Qpc Qez Qah ProtectedGlobal Qbo Qs7 QhZ QdA Qat.
Import extra.
Import Qi3 QG3 QVi Qag QQ Qan Qbp Qcc QG QFl Quk Qbt QbC QaBF.

Import QeY.

Import QTd QJK QLi QKq QWl QbwJ.

Import QRN QcZL QYE QJW Qwx QRD.
Import QWv.


Definition tail_sites b:=invariant_sites receipt_leaf (vector_tail b).
End Qdy6.

Module Qdy7.
Import Qan.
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
Import QaA QT Q0z QaAJ QaG QQ Qab Qaf QJ Qac Qeu Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import QaLX QWl QeD Qrh QasH QmD Qdh Qb2 QbZ QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qans QbYa Qbvh Qi3 Qbt QbC Quk.


Import Qco5 QcEz QcEA QafY QdK Qag.

Import SourceSemantics.
Import QcEB QcZJ Qa5 QG.

Import Q6c Qai Qau QaL.
Import QalN QcEC QaPX QaNh QcK Qcl.

Import QcZK QY Qaz QaE.
 
End Qdy7.

Module Qaoo.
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
Import panLang.
Import Qb1 Qtk Qd4 QT Qah Qd2 Qby Qet QdM Qai Qaf QJ Qac QoC QN QG QOJ Qkv.
Open Scope N_scope.

Import QuE Qnw Qao QJL Qga QaZ QaL QcI Qbs Qb3 QQ QeO Qax Qae Qad QZ Qak Qa5 Qag Qab Qaa Qav QbZ Qcw Qho QbI QaN QaP.

Local Example setup_route:unique_route [seq_second;seq_second] beacon_site_mark bal_initialization_site first_system_site.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example keys_ok:
forallb(fun k=>forallb(Qah.entry_ok k after_builder_name)(functions guestAst) &&
keeps_key k after_builder_name first_system_site)
[strlit "bal_accounts";builder_key;builder_index_name true;builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Lemma transaction_setup_origin {F}(start en:state 64 F):
mapped start ->reached QG.entry_call start tx_body en ->
exists s b,reached QG.entry_call start bal_initialization_site s /\
evaluate(bal_call,s)=(None,b) /\reached first_system_site b tx_body en.
Proof.
intros M At.
destruct(reached_transaction_history_path start en M At)as(init & head & ordinal & ls & val & last & Seen & ToEn & _).
destruct(systems_before_loop start init M Seen)as(call & Root & ToInit).
destruct(recover_route _ _ _ _ start call setup_route (proj1 M) Root)as(s & Visit & Path).
exists s,call;split;[exact Visit|split].
- rewrite bal_site_shape in Path.
cbn[QaZ.follows_route descend]in Path.
destruct Path as(p & u & Eq & First & Rest);injection Eq as <-.
cbn[QaZ.follows_route descend]in Rest.
destruct Rest as(q & v & Eq & Second & _ & ->);injection Eq as <-.
inversion First;subst;inversion Second;subst.
match goal with H:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end;assumption.
- exact(reached_trans _ _ _ _ _ _ (route_reaches _ _ _ _ _ ToInit) ToEn).
Qed.
Lemma transaction_setup_tables {F}(start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start tx_body en ->lower<=clock en ->
exists b floor,installed_builder_regions b floor /\reached first_system_site b tx_body en /\code b=guest_table.
Proof.
intros M Base U P R Time.
destruct(transaction_setup_origin start en M R)as(s & b & Visit & Run & To).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(evaluate_clock _ _ _ _ Run)as T.
pose proof(bal_site_arenas start s lower M Base U P Visit
ltac:(pose proof(path_clock_bound _ _ _ _ To);lia))as A.
pose proof A as(h & fp & sp & (H & _) & _ & Hi & _).
exists b,(w2n h);refine(conj _ (conj To (proj1(mapped_preserved _ _ _ _ Run Ms)))).
exact(proj1(returning_builder_regions s b (w2n h) Ms A (ex_intro _ h(conj H(conj(N.le_refl _)Hi))) Run)).
Qed.

Definition setup_keys:=[strlit "bal_accounts";builder_key;builder_index_name true;builder_index_name false].
Lemma setup_key_frame {F}(s t:state 64 F)p:
code s=guest_table ->reached first_system_site s p t ->
forall key,List.In key setup_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C To key I.
pose proof keys_ok as K;apply forallb_forall with(x:=key)in K;[|exact I].
apply andb_true_iff in K;exact(proj2(reached_keeps_key _ _ (proj1 K) _ _ _ _ C (proj2 K) To)).
Qed.

Lemma transaction_setup_order {F}(start en:state 64 F) lower p (t:state 64 F) dir buf:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start tx_body en ->lower<=clock en ->
reached tx_body en p t ->
FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord dir) ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n dir<=w2n buf /\
(forall ix,FLOOKUP(globals en)(builder_index_name true)=Some(ValWord ix) ->
w2n dir+176<=w2n ix /\w2n ix+88<=w2n buf) /\
forall key,List.In key setup_keys ->FLOOKUP(globals t)key=FLOOKUP(globals en)key.
Proof.
intros M B U P R Time To Name Key.
destruct(transaction_setup_tables start en lower M B U P R Time)
as(b & floor & (tab & key & hp & _ & _ & _ & _ & Buf & Init) & Path & Code).
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(next & Tab & T & _ & stor & _ & Nxt & _ & last & Stor & Len & _ & High).
pose proof(setup_key_frame _ _ _ Code Path)as Keep.
rewrite(Keep _ (or_introl eq_refl))in Name.
rewrite(Keep _ (or_intror(or_introl eq_refl)))in Key.
change(FLOOKUP(globals b)builder_key=Some(ValWord key))in Buf.
change(FLOOKUP(globals b)(builder_index_name true)=Some(ValWord stor))in Stor.
rewrite Name in Tab;injection Tab as <-;rewrite Key in Buf;injection Buf as <-.
split;[lia|split].
- intros ix Ix;rewrite(Keep _ (or_intror(or_intror(or_introl eq_refl))))in Ix.
rewrite Ix in Stor;injection Stor as <-;lia.
- intros k I;rewrite(Keep k I);exact(setup_key_frame _ _ _ Code (reached_trans _ _ _ _ _ _ Path To) k I).
Qed.
End Qaoo.

Module QXz.
Import QXT QCR.
Import QVw.
Import Qac.
Import QvJ.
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
Import Qaw Qbj QcA QCR Qby Qd4 Qas QuI QY QT Qah Qcf Qbl QZ QabA QQ Qac2 Qaf QJ QUg QXT Qvh Qhy QN Qam Qar QG Qav2 Qaz Qp0 Qth QqW Qpp QoA Q8N Qgz.
Import QUq QLA QEL.
Import QlH.
Import QHx.
Import QID.
Import QgM.
Import Q3A.
Import Qab.
Import Qdf.
Import QcY2.
Import QMq.
Import QakV.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QX4 QauV Qmb Ql2 QnG Qtx Qto Qad.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QTy Qafz QqH QaX QXT.

Import QTI QEL QaFX Qaap Qaw Qae Qse Qag7 Qsu Qh5.


 
Definition scan_reserved {F}(s:state 64 F) hp tab rows R X (packet p:word 64) len :=
scan_private s hp tab rows R X p len \/(p=packet /\len=96).

Lemma scan_reserved_span {F} X (origin s:state 64 F) hp rows R out tab:
xgroup_inv X origin s hp rows R out ->accounts_inv s hp tab rows R X ->
forall p len,scan_reserved s hp tab rows R X out p len ->
88<=w2n p /\24<=len /\w2n p+len<=w2n hp /\forall c k,X c k ->segment_apart c k p len.
Proof.
intros G A p len [P|(-> & ->)];[exact(scan_private_span X origin s hp rows R out tab G A p len P)|].
destruct G as((_ & Sep & _) & (Below & _ & _ & _ & Out & _)).
destruct(Below out 96 Out)as(B1 & B2 & B3);do 3(split;[lia|]).
intros c k I;exact(proj1(proj2(proj2(proj2(Sep c k I))))out 96 Out).
Qed.

Lemma reserved_clear_private {F} X (s:state 64 F) hp rows R out tab(sys:state 64 HostMemory.HostMemory) bs tx arr:
accounts_inv s hp tab rows R X ->
clear_scan sys bs tx arr(scan_reserved s hp tab rows R X out) ->clear_scan sys bs tx arr(scan_private s hp tab rows R X).
Proof.
intros A(C1 & _ & (w & q & Live & C3) & C4).
split;[intros c l J;exact(C1 c l(or_introl J))|split;[|split]].
- destruct(accounts_at_intro _ _ _ _ _ (proj2(proj2 A)))as(ks & ns & ord & half & AT).
exists ns,((2*half+1)*32);split.
+ right;exact(accounts_at_table_piece _ _ _ _ _ _ _ _ _ _ _ AT (or_intror(or_intror(or_introl(conj eq_refl eq_refl))))).
+ destruct AT as[(_ & _ & _ & Min & _)|(pos & next & _ & _ & _ & _ & Min & _)];lia.
- exists w,q;split;[exact Live|intros b k c l Seg J;exact(C3 b k c l Seg(or_introl J))].
- intros u Q h old Rows Ready r I b k c l Seg J;exact(C4 u Q h old Rows Ready r I b k c l Seg(or_introl J)).
Qed.

Theorem reserved_scan_clear (last origin z sys:S) bs arr tx packet hp dir registry regions X ws pl msg item
h0 previous prior oldOwn oldTx world:
xgroup_inv X origin last hp registry regions packet ->
accounts_inv last hp dir registry regions X ->
scan_cache_data last ws bs pl msg X item ->
X (n2w 88)(w2n arr+128-88) ->w2n bs+80<=w2n arr+128 ->88<=w2n bs ->
w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->
top_state z h0 oldOwn bs oldTx arr previous prior ->
oldOwn packet 96 ->
(forall b k,scan_private last hp dir registry regions X b k ->oldOwn b k) ->
live_cache sys world item ->
(forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
clear_scan sys bs tx arr (scan_reserved last hp dir registry regions X packet).
Proof.
intros Group0 Accounts Data Prefix Order Low Floor Age Upper Top Packet Inc0 Live Write.
assert(Inc:forall c len,scan_reserved last hp dir registry regions X packet c len ->oldOwn c len)
by(intros c len [J|(-> & ->)];[exact(Inc0 c len J)|exact Packet]).
assert(Span:forall c len,scan_reserved last hp dir registry regions X packet c len ->
w2n arr+128<=w2n c /\24<=len /\w2n c+len<=w2n tx).
{ intros c len Part.
destruct(scan_reserved_span X origin last hp registry regions packet dir Group0 Accounts c len Part)as(A & B & C & Away).
specialize(Away _ _ Prefix);unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia. }
split;[exact Span|split].
- destruct(accounts_at_intro _ _ _ _ _ (proj2(proj2 Accounts)))as(ks & ns & ord & half & AT).
exists ns,((2*half+1)*32);split.
+ left;right;exact(accounts_at_table_piece _ _ _ _ _ _ _ _ _ _ _ AT (or_intror(or_intror(or_introl(conj eq_refl eq_refl))))).
+ destruct AT as[(_ & _ & _ & Min & _)|(pos & next & _ & _ & _ & _ & Min & _)];lia.
- split.
+ exists world,item;split;[exact Live|].
intros b k c len Seg Part;destruct Data as(_ & _ & _ & _ & _ & _ & Loc & High).
destruct(Loc b k Seg)as[(_ & End)|Late].
* left;specialize(Span c len Part);lia.
* exact(proj2(proj2(proj2(scan_reserved_span X origin last hp registry regions packet dir Group0 Accounts c len Part))) b k (High b k(conj Seg Late))).
+ intros build FromSys ht old Table Fresh r I b k c len Seg Part.
pose proof Top as(_ & _ & _ & _ & _ & Rows & _ & Ready & (Group & _) & _ & Gap & Bounds & _ & Key & _).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h0)as Cap.
assert(Slots:forall i,i<=72 ->gas_cell sys bs i=gas_cell z bs i).
{ intros i Bound;unfold gas_cell;apply Write.
- rewrite frame_slot_offset by lia;lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Kept:forall q,List.In q(previous++prior) ->instance_ready z h0 q ->owns_kept(instance_segments q)z sys).
{ intros q In R p width a Piece0 Cell.
pose proof(proj2(instance_span z h0 q p width R Piece0))as Fit.
pose proof(proj2(Group q In) packet 96 p width Packet Piece0)as Away.
unfold contained_word in Cell;unfold segment_apart in Away.
apply Write;[lia|]. intros ->;rewrite frame_slot_offset in Cell by lia;lia. }
pose proof(saved_account_snapshot z sys bs tx h0 previous Rows Ready Slots
(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
destruct(N.lt_ge_cases (w2n b) (w2n tx))as[Early|Late].
* destruct(account_snapshot_segments z build bs tx h0 previous Rows Ready
(account_snapshot_trans z sys build bs tx Seed FromSys) ht old Table Fresh r I b k Seg Early)
as(q & Q & Piece).
destruct(proj2(Group q (in_or_app _ _ _(or_introl Q))) c len b k (Inc c len Part) Piece);[now right|now left].
* right;specialize(Span c len Part);lia.
Qed.

Theorem recorded_reserved_scan (sys:S) bs arr buf item world txNow:
live_cache sys world item ->heap_ptr_at sys txNow ->w2n bs+80<=w2n arr+128 ->
recorded_beacon_merge sys bs arr buf item ->
exists last hp dir origin packet registry regions records zones X,
saved_scan sys bs arr item last hp dir origin packet registry regions records zones X /\
saved_scan_sources last sys hp dir packet bs arr buf records zones X /\
clear_scan sys bs txNow arr (scan_reserved last hp dir registry regions X packet).
Proof.
intros Live Current FrontNow (initial & last & en & z & finish & ret & pl & rows & n & bo & tx & log & cell & dir & floor & packet & stop & msg & fence & first & hp0 & outer & sources & X & ws0 & h & Facts).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
cbv zeta in Facts.
destruct Facts as(M & At & E & Run & Loop & W & Data & R & D & St & Peer & Protected & Rows & FieldsE & Room & Size & Order & Front & Low & Before & Fit & K & L & T & Floor & Pair & Late & Empty & S0 & Ptr & IxFinish & StoreLayout & Header & SameFinish & Key & Grow & High & Dom & Byte & Mark).
pose proof Loop as((Runtime & hp & parts & records & zones & old & fresh & index & A & Directory & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & (origin & registry & regions & Group & Accounts & Private) & Named) & IX) & Covered & _).
pose proof(indexed_storage_loop_frame last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp1 & os & fs & ws & _ & _ & _ & _ & TF & _ & _ & _ & _ & Ts & _).
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,gas_cell en bs 32=panSem.Word bw ->root_known_empty en bw).
{ change(forall bw,gas_cell(state_frame en)bs 32=panSem.Word bw ->root_known_empty(state_frame en)bw);now rewrite E. }
assert(Ac:accounts_inv en hp dir registry regions X)by(change(accounts_inv(state_frame en)hp dir registry regions X);now rewrite E).
pose proof(proj1 En)as(Reg & _).
pose proof(scan_private_runtime X origin en hp registry regions packet dir bs tx msg fence first owns
(xinv_frame X origin last en hp registry regions packet E Group) Ac Reg
(proj2(proj2(proj2(proj2(account_workspace_frame last en bs tx buf arr msg owns X E W))))))as Scan.
assert(Away:forall r,List.In r sources ->table_bytes r=32 ->apart_from(scan_private en hp dir registry regions X)r).
{ intros r I Width c k p len PrivatePart Part.
change(scan_private (state_frame en) hp dir registry regions X c k)in PrivatePart;rewrite E in PrivatePart.
destruct(scan_private_span X origin last hp registry regions packet dir Group Accounts c k PrivatePart)as(_ & _ & _ & Apart).
pose proof(Apart p len (proj2(R r I Width) p len Part));unfold segment_apart in *;tauto. }
destruct(merge_registered_catalog initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X (scan_private en hp dir registry regions X)
Room M At (proj1 En) (account_workspace_frame last en bs tx buf arr msg owns X E W)
(stable_source_frame last en bs tx sources E St)(builder_storage_peer_frame last en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T (represented_rows_frame last en bs _ E Rows) FieldsE
(storage_iterator_directory_snapshot last en tx hp0 outer sources D(storage_outer_snapshot_frame last last en tx E(storage_outer_snapshot_start last tx))Ts)
(storage_iterator_rows_frame last en hp0 sources X E R) Floor Pair EmptyEn Run
Scan Away)as(_ & (region & Inc & Keep & _) & _ & _ & _ & (_ & Catalog) & Carry & _).
assert(Kept:owns_kept (scan_private en hp dir registry regions X) en z).
{ intros b k a Part Word;exact(Keep b k a (Inc b k(or_intror(or_intror Part))) Word). }
assert(Final:carries_residents last sys dir).
{ destruct Catalog as(top & ps & rs & zs & os1 & fs1 & ix & Pt & Cat & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gap & _).
unfold heap_ptr_at in Pt;rewrite Ptr in Pt;injection Pt as <-.
assert(Pfinish:heap_ptr_at finish txNow).
{ change(heap_ptr_at(state_frame sys)txNow)in Current;now rewrite S0 in Current. }
assert(G:w2n h<=w2n txNow)by exact(High txNow Pfinish).
intros area Resident.
apply(carries_frame finish sys dir S0 area).
refine(carries_step z finish h txNow dir ps rs zs Cat
(mapped_preserved _ _ _ _ Run (path_mapped _ _ _ _ M At)) Dom Byte Pfinish G _ _ area
(Carry area (carries_frame last en dir E area Resident))).
- rewrite Key;exact(eq_sym(proj1(proj2 Cat))).
- intros p n0 P a0 C;apply Mark.
+ pose proof(directory_piece_bounds z h dir ps rs zs Cat p n0 P)as(_ & _ & U);unfold contained_word in C;lia.
+ specialize(Gap p n0 P);unfold segment_apart in Gap;unfold contained_word in C;intros ->.
rewrite frame_slot_offset in C by(pose proof(w2n_lt stop);lia);lia. }
change(owns_kept (scan_private (state_frame en) hp dir registry regions X) en z)in Kept.
rewrite E in Kept.
destruct(Grow hp A)as(Dir & Bound).
exists last,hp,dir,origin,packet,registry,regions,records,zones,X.
split.
2:{ split.
{ assert(IxOrigin:builder_index_origin last sys)by
exact(builder_index_origin_trans last finish sys IxFinish (builder_index_origin_frame finish sys S0)).
pose proof(same_storage_trans last finish sys SameFinish (same_storage_frame finish sys S0))as Same.
exists pl,rows,n,bo,tx,log,cell,floor,stop,msg,fence,first,parts.
refine(conj Loop(conj W(conj Directory (conj Protected (conj Final (conj IxOrigin(conj StoreLayout(conj Header(conj Same (conj Named _)))))))))).
intros bound HBound Cache.
destruct(evaluate_invariants _ _ _ _ Run)as(DomZ & _ & ByteZ & _).
pose proof Reg as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fence & _).
refine(merge_storage_reentry initial en z sys ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X h bound world item
Room M At (proj1 En) (account_workspace_frame last en bs tx buf arr msg owns X E W)
(stable_source_frame last en bs tx sources E St)(builder_storage_peer_frame last en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T (represented_rows_frame last en bs _ E Rows) FieldsE
(storage_iterator_directory_snapshot last en tx hp0 outer sources D(storage_outer_snapshot_frame last last en tx E(storage_outer_snapshot_start last tx))Ts)
(storage_iterator_rows_frame last en hp0 sources X E R) Floor Pair EmptyEn Run
(storage_index_protected_frame last en bs tx buf arr E Protected)
(scan_headers_frame last en msg E Header) (proj1(proj2 En)) Size Late FrontNow ltac:(lia)
Ptr _ _ _ _ Cache Live _).
- apply High;change(heap_ptr_at(state_frame sys)bound)in HBound;now rewrite S0 in HBound.
- change(memaddrs(state_frame sys)=memaddrs en);rewrite S0;change(memaddrs finish=memaddrs en);now rewrite Dom,DomZ.
- change(be(state_frame sys)=be en);rewrite S0;change(be finish=be en);now rewrite Byte,ByteZ.
- rewrite (f_equal (@globals 64 HostMemory.HostMemory)E:globals en=globals last);exact(proj1 Same).
- intros a End AwayWord;exact(eq_trans(f_equal(fun x=>memory x a)S0)(Mark a End AwayWord)). }
destruct(beacon_packet_registry initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X (scan_private en hp dir registry regions X)
Room M At (proj1 En) (account_workspace_frame last en bs tx buf arr msg owns X E W)
(stable_source_frame last en bs tx sources E St)(builder_storage_peer_frame last en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T (represented_rows_frame last en bs _ E Rows) FieldsE
(storage_iterator_directory_snapshot last en tx hp0 outer sources D(storage_outer_snapshot_frame last last en tx E(storage_outer_snapshot_start last tx))Ts)
(storage_iterator_rows_frame last en hp0 sources X E R) Floor Pair EmptyEn Run Scan Away Size Late)
as(top & previous & prior & oldOwn & Top & _ & Packet & More & _).
assert(top=h)by(pose proof(proj1 Top)as H;unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;now injection H);subst top.
pose proof Reg as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fence & _).
refine(reserved_scan_clear last origin z sys bs arr txNow packet hp dir registry regions X ws0 pl msg item h previous prior oldOwn tx world
Group Accounts Data (proj1(proj2(proj2 W))) FrontNow Low ltac:(lia) Bound _ Top Packet _ Live _).
- apply High;change(heap_ptr_at(state_frame sys)txNow)in Current;now rewrite S0 in Current.
- intros b k J;apply More;change(scan_private (state_frame en) hp dir registry regions X b k);now rewrite E.
- intros a End AwayWord;exact(eq_trans(f_equal(fun x=>memory x a)S0)(Mark a End AwayWord)). }
exists ws0,pl,msg.
refine(conj Group(conj Accounts(conj Private(conj Data(conj (proj1(proj2(proj2 W))) _))))).
destruct(evaluate_invariants _ _ _ _ Run)as(DomZ & _ & ByteZ & _).
split;[change(FLOOKUP(globals(state_frame sys))(strlit "bal_accounts")=Some(ValWord dir));now rewrite S0|].
split;[change(directory_floor(state_frame sys)bs hp);now rewrite S0|].
split.
- intros top H;apply(N.le_trans _ _ _ Bound);apply High;change(heap_ptr_at(state_frame sys)top)in H;now rewrite S0 in H.
- split;[change(memaddrs(state_frame sys)=memaddrs(state_frame last));rewrite S0,<-E;change(memaddrs finish=memaddrs en);now rewrite Dom,DomZ|].
split;[change(be(state_frame sys)=be(state_frame last));rewrite S0,<-E;change(be finish=be en);now rewrite Byte,ByteZ|].
exact(registry_through_mark X origin last en z finish sys hp registry regions packet dir h Group Accounts E Kept S0 Bound Mark).
Qed.
End QXz.

Module Qamt.
Import Base.
Import words.
Import panSem.
Import QF1 Qa1M QbE QaQ QY Qar Qbe QbK QbW Qbd QaJ QaR Qaz Qa2 Qam Qad QaD Qa3 Qgz QvJ Qvh Qa8A QV2 Qyl Qhy.
Open Scope N_scope.

Import finite_map.
Import QaH QK9 Qth QHF Qby Qtx QaX QHA QbrR.


Import QuF QgM QoO QdI QEh QKm QBS QiM.

 
Lemma scan_snapshot_lower {F}(s t:state 64 F)bs tx h:
account_snapshot s t bs tx ->w2n h<=w2n tx ->account_snapshot s t bs h.
Proof.
intros(S & Mark) L;split;[exact S|].
intros X Old hp r R Name b len Seg Early.
refine(Mark (fun c k=>w2n c<w2n h ->X c k) _ hp r R Name b len Seg ltac:(lia) Early).
intros top q Ready Field c k Piece _ H;exact(Old top q Ready Field c k Piece H).
Qed.

Definition archived_index (s:state 64 HostMemory.HostMemory) bs arr buf :=
forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->target_clear s bs h arr ix /\w2n arr+128<=w2n(table_address ix) /\
apart_from(fun b len=>b=buf /\len=64)ix.

Lemma scan_storage_protected (s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
transaction_fields_after_record t tx ->archived_index s bs arr buf ->
storage_index_origin s t ->(forall h,heap_ptr_at s h ->w2n h<=w2n tx) ->
account_snapshot s t bs tx ->storage_index_protected t bs tx buf arr.
Proof.
intros(_ & top & ps & rs & zs & os & fs & index & Top & _ & Bl & _ & Group & Fresh & _)
Fields Archive Origin Limit Snap hp old fresh ix Ptr Block Tr Members Name Ready.
destruct(Origin hp ix Ptr Name Ready)as(h & H & N & R).
destruct(Archive h ix H N R)as((Bounds & _ & _ & Old) & Low & Gap).
specialize(Limit h H).
refine(conj Low(conj _ Gap)).
intros b k c len J Seg;destruct(Bounds c len Seg)as(B & _ & U).
destruct J as[(-> & ->)|[(-> & ->)|(r & I & Part)]].
- pose proof(reusable_table_start t hp ix c len (fresh_instance_is_reusable t hp ix Ready) Seg).
left;change(w2n(n2w 88:word 64))with 88;lia.
- right;lia.
- destruct(in_app_or _ _ _ I)as[A|A].
+ assert(E:old=os).
{ apply(rows_unique t bs _ hp top old os Block Bl).
- intros q K;exact(Members q(in_or_app _ _ _(or_introl K))).
- intros q K;exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl K)))). }
subst old.
exact(Old t (scan_snapshot_lower s t bs tx h Snap Limit) top os Bl
(fun q K=>Fresh q (in_or_app _ _ _(or_introl K))(or_introl K)) r A b k c len Part Seg).
+ destruct(forall2_in_right _ _ _ _ Tr A)as(spec & J & (_ & Field) & _).
pose proof(Fields spec _ J Field).
pose proof(reusable_table_start t hp r b k (Members r I) Part).
right;lia.
Qed.
End Qamt.

Module QKg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import QuM QeL Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrd QbJ QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnj.
Import QMO.
Open Scope N_scope.
Import alignment.
Import Qfy Qcq.
Import Qarg QUG ProtectedGlobal QcD QaVu QHg QaG.
Import QCg Qai0 Qby.
Import Qac.
Import Qtc Qd7 QalD QfF QiP QnA Qk8 Qcw QSr QgA.

 
Definition any_region (b:word 64)(n:N):=True.
Definition low_record (a:word 64):=a=(n2w 88:word 64).
Definition region_zones (X:word 64->N->Prop):list_zones:=fun _ _ b n=>X b n.
Lemma region_separates X r:
catalog_separates_table any_region low_record(region_zones X)r ->apart_from X r.
Proof.
intros Sep b n c k In Seg;destruct(Sep c k Seg)as(_ & _ & Zone).
exact(Zone _ BalanceList b n eq_refl In).
Qed.
Definition region_words {F}(X:word 64->N->Prop)(m0:word 64->word_lab 64)(s:state 64 F):=
forall b n a,X b n ->contained_word b n a ->memory s a=m0 a.
Definition region_beside {F}(X:word 64->N->Prop)m0(s:state 64 F)bs pl rows n bo arr tx log buf:=
region_words X m0 s /\(forall b k,X b k ->segment_apart b k buf 64) /\
separated_builder_index s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf any_region low_record(region_zones X) /\
exists hp,heap_ptr_at s hp /\(forall b k,X b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp) /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)any_region low_record(region_zones X).

 
Theorem region_key_piece {F}X m0(s t:state 64 F)p buf bs pl rows n bo arr tx log:
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
evaluate(p,s)=(None,t) ->region_beside X m0 s bs pl rows n bo arr tx log buf ->
region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros Piece M K Low Hi Group Run (Words & Away & Index & hp & H & Fits & Snap).
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K ltac:(pose proof(w2n_lt tx);lia) Run)as(_ & Around).
split;[|split;[exact Away|split;[exact(separated_index_key_piece s t p buf bs pl rows n bo arr tx log _ _ _ Piece M K Low Hi Group Index Run)|]]].
- intros b k a In Cell;rewrite Around;[exact(Words b k a In Cell)|].
pose proof(Away b k In);unfold segment_apart,contained_word in *;lia.
- pose proof Group as(front & xs & ys & Ph & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(active_key_region bs pl rows n log bo arr (BuilderKeyBuffer buf) tx buf eq_refl Hi)as(base0 & size0 & Cover & Bl & Bh).
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf)tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
exists hp;split;[unfold heap_ptr_at;rewrite Same;exact H|split;[exact Fits|]].
refine(proj1(catalog_snapshot_after_growth s t hp hp bs pl rows n bo arr tx log _ _ _ _ _ _ _ Snap (directory_growth_refl hp _ _ _)
(N.le_refl _) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) D Byte _ _ _)).
+ split;[exact D|intros a Cell;apply Around;unfold contained_word in Cell;lia].
+ split;[exact D|intros a Cell;apply Around;unfold contained_word in Cell;lia].
+ intros old fresh B T Gr q b len a In Seg Cell;apply Around.
pose proof(proj2(proj1 Gr q In) _ _ _ _ Region Seg);unfold segment_apart in *;unfold contained_word in Cell;lia.
Qed.
End QKg.

Module QWm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import SourceSemantics.
Import Qas QuM QeL Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrd QbJ QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnj Qfy Qcq Qarg QHg Qaki Qdg Qabd QaXL QaG QbR Qgg QcX Qe9 Qan QcB Qcg Qcx Qax QaP Qap QgU QbY Qoj Qqg Qay Qbb Qdx QajB QZn Qag Qbab Qrn Qby QFZ QaVu QPK QsA QaH Qaw6 QasX QiM QSS QjC Qch Qa8l QaBb Qbi Qjd Qbg Qbs QaEm QaCa QaCb QaCc QdC QhL QGp Qg4 QanH QCg Qai0 QhU Qdf Qcw Qk8 Qva QfF QnA QiP QNR QNr QbG Qfk Qhj Qdp Qys QEo Qou QjZ QbrF Qbhs QiB QaY Qfp Qai QeA QfV QfN QaL Qce Qd9 Qeo QcL Qbz Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qaj QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qak QcH QdF Qbw Qdl QcF Qbc Qcr Qdh QdP Qb9 QdA Qav Qat QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr QaA Qek Qgp Qgi Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs Qb3 Qga Qfz QbF QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM Qaz QeH Qet Qcd Qd2 Qe0 QaE QcO Qey Qgx Qil Qcb Qb6 Qia Qvc QTH Qlp QTQ QnU Qds QMO QT7 QTR Qd4 QaPO QbrH Qbmq Qbva Qdu QUG QcD QgA QbBZ QnO Qbvb QboQ QSr Qbdy Qbfo Qff Qe3 QbW Qhw QalD Qd7 QKg.
Open Scope N_scope.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).

Lemma region_beside_same {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log buf:
state_frame t=state_frame s ->region_beside X m0 s bs pl rows n bo arr tx log buf ->region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof. intros E R;change(region_beside X m0(state_frame t)bs pl rows n bo arr tx log buf);rewrite E;exact R. Qed.
Lemma apart_separates (X:word 64->N->Prop) r (owns:word 64->N->Prop) k:
40<=k ->owns(n2w 88)k ->apart_from owns r ->apart_from X r ->catalog_separates_table any_region low_record(region_zones X)r.
Proof.
intros Wide Own Away Beside b len Seg;split;[exists b,len;split;[exact Logic.I|lia]|split].
- intros ad ->;pose proof(Away _ _ b len Own Seg);unfold segment_apart in *;lia.
- intros ad kind p m _ In;exact(Beside p m b len In Seg).
Qed.

 
Theorem region_table_set {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log buf (in_block:bool) row tab key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in 88<=w2n bs ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
region_beside X m0 s bs pl rows n bo arr tx log buf ->region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros owns Low G Member Slot M T K V Fit Query Run (Words & Away & Index & hp & H & Fits & Snap).
destruct Snap as(os & fs & B & Y & Group & Sep).
destruct(framed_owned_record_set_origin s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)in_block row tab key value ret X G Member Slot M T K V Fit)
as(top & old & fresh & P & _ & _ & Bl & Tx & New & Grow & Keep & _).
- intros h xs ys X1 Y1 Gr a Q;destruct(Query h xs ys X1 Y1 Gr a Q)as(b & len & In & C);exists b,len;split;[tauto|exact C].
- intros h Ph b len In;unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-;exact(Fits b len In).
- intros h xs ys _ X1 Y1 Gr q In.
destruct(record_groups_agree s hp h bs tx _ _ os fs xs ys _ _ B Y Group X1 Y1 Gr)as(<- & <-).
exact(region_separates X q(Sep q In)).
- exact Run.
- split;[|split;[exact Away|split]].
+ intros b len a In C;rewrite(Keep b len a(or_intror In)C);exact(Words b len a In C).
+ exact(catalog_index_peer_set s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)in_block row tab key value ret buf any_region any_region low_record(region_zones X)
G Member Slot M T K V Fit Query Index(fun _ _ I=>I)Run).
+ exists top;split;[exact P|split;[intros b len In;pose proof(Fits b len In);pose proof(Grow hp H);lia|]].
exists old,fresh;split;[exact Bl|split;[exact Tx|split]].
* split;[|exact(proj2 New)];intros q In;destruct(proj1 New q In)as(Rd & Ap);split;[exact Rd|intros b len c k O Sg;exact(Ap b len c k(or_introl O)Sg)].
* intros q In;pose proof(proj2(proj1 New q In))as Ap.
apply(apart_separates X q owns(w2n bs+80-88));[lia|left;unfold withdrawal_block_regions;auto 12| |];intros b len c k O Sg;[exact(Ap b len c k(or_introl O)Sg)|exact(Ap b len c k(or_intror O)Sg)].
Qed.

 
Theorem region_block_mark {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log buf addr ret:
let builder:=BuilderKeyBuffer buf in 88<=w2n bs ->
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->
transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
region_beside X m0 s bs pl rows n bo arr tx log buf ->region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder Low M G Addr Fit Query Run Beside.
pose proof Beside as(_ & _ & _ & hp & Hp & _).
pose proof G as(front & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
assert(Cover:forall h xs ys,List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row en tx)tx_rows ys ->instance_group en h(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(xs++ys) ->
forall x,query_words addr (record_key_size row)x ->exists b len,
(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len \/exists q,List.In q(xs++ys) /\table_address q<>table_address item /\instance_segments q b len) /\contained_word b len x).
{ intros h xs ys B' T' Gr' x Key.
destruct(Q h xs ys B' T' Gr' x Key)as(q & b & len & InQ & Seg & Cell).
assert(Gr0:instance_group en hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh))
by(change(instance_group(state_frame en)hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx) (old++fresh));rewrite Entry;exact Gr).
assert(B0:List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old)
by(change(List.Forall2(represents_block_row(state_frame en)bs)(block_rows++[account_index_table]) old);rewrite Entry;exact Block).
assert(T0:List.Forall2(represents_block_row en tx)tx_rows fresh)
by(change(List.Forall2(represents_block_row(state_frame en)tx)tx_rows fresh);rewrite Entry;exact Tx).
destruct(record_groups_agree en hp h bs tx _ _ old fresh xs ys _ _ B0 T0 Gr0 B' T' Gr')as(<- & <-).
exists b,len;split;[right;exists q;split;[apply in_or_app;right;exact InQ|split;[|exact Seg]]|exact Cell].
intros Eq;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address item) Unique).
apply in_or_app;right;rewrite <-Eq;apply in_map;apply in_or_app;right;exact InQ.
}
apply(region_beside_same X m0 fin t);[exact Exit|].
exact(region_table_set X m0 en fin bs pl rows n bo arr tx log buf true row(table_address item)addr(n2w 1)rv Low Ge Member Se Me T K V Fit Cover Body
(region_beside_same X m0 s en bs pl rows n bo arr tx log buf Entry Beside)).
Qed.

 
Theorem region_witness X m0 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n sponge_frontier<=w2n bs ->
(forall b len,X b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
region_beside X m0 en bs pl rows n bo arr tx log buf ->region_beside X m0 last bs pl rows n bo arr tx log buf.
Proof.
intros D start At Nib Nlo U P G Floor High Run Time (Words & Away & Index & hp & Hp & Fits & Snap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(front & _ & _ & Ph & _ & Hi & BsFit & TxFit & _).
unfold heap_ptr_at in Ph;rewrite Hp in Ph;injection Ph as <-.
assert(Low:88<=w2n bs)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
assert(Old:forall x,w2n nib+64<=w2n x ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L L' H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|split;[exact Away|split;[exact(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv buf _ _ _ D At Nib Nlo U P G Index Floor Run Time)|]]].
- intros b len a In Cell;pose proof(High b len In);pose proof(Fits b len In);unfold contained_word in Cell.
rewrite Old;[exact(Words b len a In Cell)|lia|lia|lia].
- exists next;split;[exact H|split;[intros b len In;pose proof(Fits b len In);lia|]].
refine(proj1(catalog_snapshot_after_growth en last hp next bs pl rows n bo arr tx log _ _ _ _ _ _ _ Snap(directory_growth_refl hp _ _ _)
(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
+ split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Old;lia].
+ split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Old;lia].
+ intros old fresh B T Gr q b len a In Seg Cell.
destruct(proj1 Gr q In)as(Ready & Ap);pose proof(instance_span en hp q b len Ready Seg)as Sp.
destruct Ready as(Base & Wd & Wide & Content);pose proof(table_contents_segments en hp _ _ _ _ Content Base Wide b len Seg)as Sz.
pose proof(Ap(n2w 88)(w2n bs+80-88)b len ltac:(left;unfold withdrawal_block_regions;auto 12)Seg)as Aw.
unfold segment_apart in Aw;change(w2n(n2w 88:word 64))with 88 in Aw;unfold contained_word in Cell;apply Old;lia.
Qed.

 
Theorem region_index_alloc {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf rv:
let region:=BuilderKeyBuffer buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial alloc_body s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
active_block_transaction_tables s bs pl rows n bo arr tx log region ->
evaluate(alloc_body,s)=(Some(panSem.Return rv),t) ->
region_beside X m0 s bs pl rows n bo arr tx log buf ->region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros region M Base Root Low Before Hi Align KB Group Run (Words0 & Gap & Index & hp & Hp & Fits & Snapshot).
destruct Group as(h & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct(Index hp old fresh Hp B T Gr)as(r & Global & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(pinned:=builder_protected_segments bs tx(old++fresh)).
set(owns:=fun b len=>pinned b len \/X b len).
assert(Sep:apart_from(with_builder_buffer owns buf)r).
{ intros b k c len [[O|Piece]|O] Seg.
- exact(Apart b k c len O Seg).
- exact(region_separates X r SeparatedRanges b k c len Piece Seg).
- exact(Scratch b k c len O Seg). }
assert(Range:forall b k,with_builder_buffer owns buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|Piece]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L & W & Wide & Content);exact(table_contents_segments s hp _ _ _ _ Content L Wide b k Seg).
- exact(Fits b k Piece).
- unfold sourceBase in Low;lia. }
destruct(index_allocation_updates_row_origin initial s t hp r buf rv owns M Base Root Hp A ltac:(lia) Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia) KB Global Run)
as(top & arrays & Ptr & Al & Span & New & Away & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros x [Bcell|[Tcell|(q & b & k & In & Seg & Cell)]].
- apply(Words (n2w 88)(w2n bs+80-88)x);[left;left;auto|unfold contained_word in *;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia|unfold contained_word in Bcell;lia].
- apply(Words tx 72 x);[left;right;left;auto|exact Tcell|unfold contained_word in Tcell;lia].
- apply(Words b k x);[left;right;right;exists q;auto|exact Cell|].
assert(Buf:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold withdrawal_block_regions,region;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold segment_apart in *;unfold contained_word in Cell;lia. }
split;[|split;[exact Gap|split]].
- intros b len a In Cell;rewrite(Words b len a(or_intror In)Cell);[exact(Words0 b len a In Cell)|].
pose proof(Gap b len In);unfold segment_apart,contained_word in *;lia.
- intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Ptr in Ph;injection Ph as <-.
destruct(sparse_frame_row_lists s t bs tx hp top _ old fresh xs ys ltac:(lia) TL (proj1 Span) B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists(replace_arrays r arrays);split.
{ rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(alloc_body,s)(path_code _ _ (proj1 M) _ _ Root)(proj2 fill_preserves_builder_index) _ _ Run);exact Global. }
split;[exact Width|split;[exact Order|split;[exact New|split;[|split]]]].
+ intros b len c k O Seg;exact(Away b len c k (or_introl(or_introl O)) Seg).
+ intros b len c k O Seg;exact(Away b len c k (or_intror O) Seg).
+ apply(apart_separates X _ pinned(w2n bs+80-88));[unfold sourceBase in Low;lia|left;split;reflexivity| |].
* intros b len c k O Seg;exact(Away b len c k (or_introl(or_introl O)) Seg).
* intros b len c k O Seg;exact(Away b len c k (or_introl(or_intror O)) Seg).
- exists top;split;[exact Ptr|split;[intros b len In;pose proof(Fits b len In);lia|]].
refine(proj1(catalog_snapshot_after_growth s t hp top bs pl rows n bo arr tx log region _ _ _ _ _ _ Snapshot(directory_growth_refl hp _ _ _)
(proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) D Byte _ _ _)).
+ split;[exact D|intros a C;apply Keep;left;exact C].
+ split;[exact D|intros a C;apply Keep;right;left;exact C].
+ intros xs ys X1 Y1 All q b len a In Seg Cell.
destruct(record_groups_agree s hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X1 Y1 All)as(<- & <-).
apply Keep;right;right;exists q,b,len;auto.
Qed.
End QWm.

Module QWX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import SourceSemantics.
Import QuM QeL Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrd QbJ QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnj Qfy Qcq Qarg QHg Qaki Qdg Qabd QaXL QaG QbR Qgg QcX Qe9 Qan QcB Qcg Qcx Qax QaP Qap QgU QbY Qoj Qqg Qay Qbb Qdx QajB QZn Qag Qbz QyJ QCg Qai0 Qh4 Qby QPK Qas Qapa Qdu Qap1 QfF Qcw QiP Qai1 Qao8 Q96 Qao9 QRc Qam5 QanG QEo QNr Qdp Qbw Qb9 Qeb Qei QcF Qe7 Qfq Qe4 Qgh QcE QhF Qt2 QcO QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QeN Qbx QaA QeZ Qat Qp5 QjZ QbG Qqk Qfe QaZ Qhk Qb6 Qs2 QcU QdP Qba Qao QOO QEk Qbp QcP QqB Qcv Qbn Qfx QFp Qi9 Qa8 QXa QIR Qxp QSR QfB QVT Qaz Qbyn QbGg QbGh Qvy QnA QiB Qqa Qk8 Qeu Qaxu QaY Qfp Qai QeA QfV QfN QaL Qce Qd9 Qeo Qch QcL Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv Qbr Qfa Qbm QbN QeG Qau Qa1 Qaj QbI QaV Qcz Qew Qfc QcI QdX Qbq Qa5 Qak QcH QdF Qdl Qbc Qdh QdA Qav QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs Qb3 Qga Qfz QbF QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet Qcd Qd2 QdC Qe0 QaE Qey Qgx Qfk Qhj Qbhs QMO QUG QcD QaVu Qil Qcb Qia QaqQ Qbab Qrn QFZ QsA QaH Qaw6 QasX QiM QSS QjC Qa8l QaBb Qbi Qjd Qbg Qbs QaEm QaCa QaCb QaCc QhL QGp Qg4 QanH QhU Qdf Qva QNR Qys Qou QbrF Qvc QTH Qlp QTQ QnU Qds QT7 QTR Qd4 QaPO QbrH Qbmq Qbva QgA QbBZ QnO Qbvb QboQ QSr Qbdy Qbfo Qff Qe3 QbW Qhw QalD Qd7 QKg QVa Qqx QbGi Qbu9 QbrG QZ7 QaRH QWm.
Open Scope N_scope.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Local Abbreviation getcode:=(function_body guestFn_get_code).

 
Theorem region_storage_key {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log kb:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->(forall b k,X b k ->segment_apart b k buf 52) ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer kb) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
region_beside X m0 s bs pl rows n bo arr tx log kb ->region_beside X m0 t bs pl rows n bo arr tx log kb.
Proof.
intros buf Lo End Early Apart G Gl Dom Byte W (Words & Away & Index & hp & Hp & Fits & Snap).
pose proof G as(front & _ & _ & Ph & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ph;rewrite Hp in Ph;injection Ph as <-.
split;[|split;[exact Away|split;[exact(separated_storage_key_index_frame s t bs pl rows n bo arr tx log(BuilderKeyBuffer kb)kb _ _ _ Lo End Early G Index Gl Dom Byte W)|]]].
- intros b k a In Cell;rewrite W;[exact(Words b k a In Cell)|].
pose proof(Apart b k In);unfold segment_apart,contained_word in *;lia.
- exists hp;split;[unfold heap_ptr_at;rewrite Gl;exact Hp|split;[exact Fits|]].
exact(proj1(catalog_snapshot_frame_with_write s t hp bs pl rows n bo arr tx log(BuilderKeyBuffer kb)_ _ _ Snap Lo End TxFit Dom Byte W)).
Qed.
 
Theorem region_code_mark {F}X m0(s t:state 64 F)bs pl rows n bo arr tx log kb:
let builder:=BuilderKeyBuffer kb in 88<=w2n bs ->
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
region_beside X m0 s bs pl rows n bo arr tx log kb ->region_beside X m0 t bs pl rows n bo arr tx log kb.
Proof.
intros builder Low M G addr FitKey Addr Run Beside.
pose proof G as(hp & old & fresh & _ & _ & _ & BsFit & TxFit & Bs & Ts & Block & Tx & _ & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,query_words addr(record_key_size row)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\contained_word b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply QfB.active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
apply(region_beside_same X m0 fin t);[exact Exit|].
refine(region_table_set X m0 en fin bs pl rows n bo arr tx log kb false row(table_address item)addr(n2w 1)rv Low Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia) _ Body(region_beside_same X m0 s en bs pl rows n bo arr tx log kb Entry Beside)).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b & len & R & C);exists b,len;auto.
Qed.
Theorem region_get_code {F}X m0(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log kb rv:
let buf:=block_key_address bs in let builder:=BuilderKeyBuffer kb in 88<=w2n bs ->mapped s ->catalog_directory s hp tab segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->(forall b k,X b k ->segment_apart b k buf 52) ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
region_beside X m0 s bs pl rows n bo arr tx log kb ->region_beside X m0 t bs pl rows n bo arr tx log kb.
Proof.
intros buf builder Low M Dir G Snapshot Sk Lo End Early Covered Away Apart Run Beside.
pose proof Dir as(P & _);pose proof G as(h & old & fresh & H & Al & High & BsFit & TxFit & Rest);unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
destruct(catalog_get_code s t hp tab segments records zones buf rv
(fun x stop more=>active_block_transaction_tables x bs pl rows n bo arr tx log builder /\region_beside X m0 x bs pl rows n bo arr tx log kb)
M Dir Sk ltac:(pose proof(w2n_lt tx);lia) Covered Away (conj G Beside))as(_ & _ & _ & _ & _ & _ & Out).
- intros x y stop more Grow Data Dom Byte (Gr & Be).
assert(Keep:unchanged_around_bytes x y(w2n buf)52)
by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
split;[exact(active_storage_key_frame x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep)|].
exact(region_storage_key X m0 x y bs pl rows n bo arr tx log kb Lo End Early Apart Gr Gl Dom Byte Keep Be).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(active_storage_key_frame s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(catalog_snapshot_frame_with_write s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)
as(TablesU & Retained).
destruct(catalog_code_mark u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split]]].
+ exact(proj1(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+ refine(region_code_mark X m0 u mid bs pl rows n bo arr tx log kb Low Me Gu Fit Key Mark _).
exact(region_storage_key X m0 s u bs pl rows n bo arr tx log kb Lo End Early Apart G Gl Dom Byte W Beside).
- exact Run.
- exact Out.
Qed.

 
Theorem region_vector {F}X m0(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f (vs:list(panSem.v 64)) cmd ls rt rv:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->
separated_builder_index u bs pl rows n bo arr tx log builder buf segments records zones ->pinned_sources u tx pins ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones bs 80 ->
catalog_protected_region segments records zones tx 72 ->
catalog_protected_region segments records zones cell 8 ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
(forall b len,X b len ->catalog_protected_region segments records zones b len) ->
region_beside X m0 u bs pl rows n bo arr tx log buf ->region_beside X m0 z bs pl rows n bo arr tx log buf.
Proof.
intros builder M Base Root Floor Before Off Names Look Bsite At Run Group Index Pin Dir Snapshot BlockOwned TxOwned CellOwned Operand Guard (Words0 & Gap & IndexX & front0 & Hp0 & Fits & SnapX).
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(path_code _ _ (proj1 Mb) _ _ At)as C.
assert(Vec:List.In f builder_vector_changes)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Full:List.In f QyJ.withdrawal_account_changes)by(cbn[QyJ.withdrawal_account_changes map List.In]in *;tauto).
pose proof(account_vector_body f vs cmd ls rt Full Vec Look)as Vbody.
assert(Safe:check_marks [] cmd=true /\writes_other_heap cmd=true /\excludes_site mem_init_mark after_memory_init cmd=true /\
keeps_key(strlit "bs")after_init_name cmd=true /\keeps_key(strlit "ts")preserves_transaction_pointer cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
first [lookup_merge_table_body Look (function_body guestFn_add_balance_change)
|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)
|lookup_merge_table_body Look (function_body guestFn_add_code_change)
|lookup_merge_table_body Look (function_body guestFn_add_storage_write)
|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)
|lookup_merge_table_body Look (function_body guestFn_remove_storage_write)];
repeat split;reflexivity. }
destruct Safe as(Marks & Pure & NoInit & Block & Tx).
pose proof Group as(front & old & fresh & H & A & Hi & BL & TL & _ & _ & B & T & _ & Gr & _).
unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as <-;pose proof(proj1 Dir)as H.
destruct(returning_marked_heap_floor cmd u z (w2n hp) rv C Marks Pure NoInit
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) Run)as(stop & Ptr & Grow).
assert(Range:heap_in_range u).
{ exists hp;split;[exact H|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi A)]]. }
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base (source_release_marks start M Base)(cmd,u)
(reached_trans _ _ _ _ _ _ ToB At) Pure _ _ Run Logic.I (N.le_0_l _) Range)as(h & P & _ & _ & Align).
rewrite Ptr in P;injection P as <-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
destruct(IndexX hp old fresh H B T Gr)as(r' & Name' & _ & _ & Ready' & Apart' & Scratch' & SepX).
assert(Er:r=r').
{ apply(ready_instance_unique u hp hp);[exact(fresh_instance_is_reusable u hp r Ready)|exact(fresh_instance_is_reusable u hp r' Ready')|].
rewrite Name in Name';injection Name' as E;exact E. }
subst r'.
unfold heap_ptr_at in Hp0;rewrite H in Hp0;injection Hp0 as <-.
set(held:=fun a=>active_record_cells bs tx(old++fresh)a \/instance_cell r a \/exists b len,X b len /\contained_word b len a).
set(frame:=sender_snapshot held(memory u)).
pose proof Snapshot as(os & fs & O & Fs & Both & SepC).
destruct(record_groups_agree u hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B T Gr)as(-> & ->).
assert(SafeWord:owned_below frame hp).
{ intros a [Inside|[(q & len & Seg & Cell)|(q & len & In & Cell)]].
- destruct Inside as[[_ Bound]|[[_ Bound]|(peer & base & len & R & Seg & _ & Bound)]];try lia.
pose proof(instance_span u hp peer base len (proj1(proj1 Gr peer R))Seg);lia.
- pose proof(instance_span u hp r q len Ready Seg);unfold contained_word in Cell;lia.
- pose proof(Fits q len In);unfold contained_word in Cell;lia. }
assert(Keep:forall a,cells frame a ->memory z a=memory u a).
{ assert(Key:exists key,has_word u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(vector_balance_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_nonce_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & _ & K & _ & _);eauto.
- destruct(vector_code_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_remove_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _);eauto. }
destruct Key as(key & K);destruct(Operand key K)as(Fit & Words).
assert(Bound:96<=w2n hp<=w2n heap_limit)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
assert(Geometry:forall a,cells frame a ->exists b len,catalog_protected_region segments records zones b len /\contained_word b len a).
{ intros a [[Bcell|[Tcell|(q & b' & len & R & Seg & Cw)]]|[(b' & len & Seg & Cw)|(b' & len & In & Cw)]].
- exists bs,80;auto.
- exists tx,72;auto.
- exists b',len;exact(conj(SepC q R b' len Seg) Cw).
- exists b',len;exact(conj(SeparatedRanges b' len Seg) Cw).
- exists b',len;exact(conj(Guard b' len In) Cw). }
assert(EntryDir:framed_directory_entry u frame).
{ refine(directory_from_iterator_key u hp directory key segments (catalog_regions records zones) frame bs pl rows n bo arr tx log builder old fresh
(catalog_directory_resident u hp directory segments records zones Dir) A Bound K Fit Words B T Gr _ _ _).
- intros peer b' len In Sg;assert(R:List.In peer(old++fresh))by(apply in_or_app;right;exact In);exact(proj1(SepC peer R b' len Sg)).
- intros a Ac;destruct(Geometry a Ac)as(b' & len & Pr & C0);exact(proj1(catalog_protected_word segments records zones b' len a Pr C0)).
- intros a Ac;destruct(Geometry a Ac)as(b' & len & Pr & C0);exact(proj2(catalog_protected_word segments records zones b' len a Pr C0)). }
assert(Setup:forall x,reached cmd u(function_body guestFn_bal_ensure_account)x ->framed_directory_entry x frame)by(intros x Here;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(removal_lookup false)x ->resident_directory_entry x frame)by(intros x Here;apply framed_directory_readable;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_intror eq_refl))).
refine(directory_vector_change start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run).
intros x Here;exact(directory_removal_layout cmd start en u x frame Vbody (proj1 M) Root (reached_trans _ _ _ _ _ _ Bsite At) Removal Here). }
split;[|split;[exact Gap|split]].
- intros q len a In Cell;rewrite Keep;[exact(Words0 q len a In Cell)|right;right;exists q,len;auto].
- intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Ptr in Ph;injection Ph as <-.
destruct(sparse_frame_row_lists u z bs tx hp stop _ old fresh xs ys ltac:(lia) TL (proj1 Grow) B T Gr Dom Byte (fun a Ow=>Keep a(or_introl Ow)) B' T' Gr')as(<- & <-).
exists r;split.
+ assert(KeyI:keeps_key (builder_index_name false)vector_index_family cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look (function_body guestFn_add_balance_change)|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)|lookup_merge_table_body Look (function_body guestFn_add_code_change)|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)];reflexivity. }
rewrite(run_keeps_key _ _ vector_index_closed (cmd,u) C KeyI _ _ Run);exact Name.
+ split;[exact Width|split;[exact Order|split;[|split;[exact Apart|split;[exact Scratch|exact SepX]]]]].
destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame u z hp stop _ _ _ (table_lanes r) _ Content (proj1 Grow) W eq_refl Dom Byte _).
intros base len a Seg Cell;apply Keep;right;left;exists base,len;auto.
- exists stop;split;[exact Ptr|split;[intros q len In;pose proof(Fits q len In);lia|]].
refine(proj1(catalog_snapshot_after_growth u z hp stop bs pl rows n bo arr tx log builder _ _ _ _ _ _ SnapX(directory_growth_refl hp _ _ _)
(proj1 Grow) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _)).
+ split;[exact Dom|intros a Own;apply Keep;left;left;exact Own].
+ split;[exact Dom|intros a Own;apply Keep;left;right;left;exact Own].
+ intros xs ys X1 Y1 All peer base len a Inside Seg Own.
destruct(record_groups_agree u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X1 Y1 All)as(<- & <-).
apply Keep;left;right;right;exists peer,base,len;auto.
Qed.
End QWX.

Module QXA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import QeL Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrd QbJ QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnj Qxz QP0 QSq QGt QRm QdH Qdu QfF Qcw Qas QaA QiP QNR QiM Qby QacR QhU Qdf QnA Qk8 Qva Qfy Qcq Qarg QHg Qaki Qdg Qabd QaXL QaG QbR Qgg QcX Qe9 Qan QcB Qcg Qcx Qax QaP Qap QgU QbY Qoj Qqg Qay Qbb Qdx QajB QZn Qag Qbab Qrn QFZ QaVu QPK QsA QaH Qaw6 QasX QSS QjC Qch Qa8l QaBb Qbi Qjd Qbg Qbs QaEm QaCa QaCb QaCc QdC QhL QGp Qg4 QanH QCg Qai0 QNr QbG Qfk Qhj Qdp Qys QEo Qou QjZ QbrF Qbhs QiB QaY Qfp Qai QeA QfV QfN QaL Qce Qd9 Qeo QcL Qbz Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qaj QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qak QcH QdF Qbw Qdl QcF Qbc Qcr Qdh QdP Qb9 QdA Qav Qat QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs Qb3 Qga Qfz QbF QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM Qaz QeH Qet Qcd Qd2 Qe0 QaE QcO Qey Qgx Qil Qcb Qb6 Qia Qvc QTH Qlp QTQ QnU Qds QMO QT7 QTR Qd4 QaPO QbrH Qbmq Qbva QUG QcD QgA QbBZ QnO Qbvb QboQ QSr Qbdy Qbfo Qff Qe3 QbW Qhw QalD Qd7 QKg QQl QBB QWf QuM QWm QWX.
Open Scope N_scope.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).

 
Theorem region_group_union {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf br tr dst src ret:
let builder:=BuilderKeyBuffer buf in let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
88<=w2n bs ->mapped initial ->reached QG.entry_call initial union_body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
region_beside X m0 s bs pl rows n bo arr tx log buf ->region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder owns Low88 M At (h & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique0 & Group & Bounds)
Bin Tin Sizes D S Dst Src Run (Words0 & Gap & IX & hp & H' & Fits & (bx & by_ & BR & TR & GR & SX)).
unfold heap_ptr_at in H,H';rewrite H' in H;injection H as <-.
destruct(record_groups_agree s hp hp bs tx _ _ old fresh bx by_ owns owns Block Tx Group BR TR GR)as(<- & <-).
destruct(IX hp old fresh H' Block Tx Group)as(index & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog).
set(extended:=fun b len=>owns b len \/(instance_segments index b len \/X b len)).
assert(WithIndex:instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|[IndexPart|InX]] Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))IndexPart)as Away.
unfold segment_apart in Away|-*;tauto.
- exact(region_separates X r(SX r I)b len p bytes InX Part). }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|[Part|InX]];[exact(Bounds b len O)| |exact(Fits b len InX)].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }

destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in WithIndex,Unique.
destruct(group_union_returns_with_origin initial s hp extended pre item(post++fresh)other
M At ltac:(congruence) ltac:(congruence) Peer ltac:(congruence) Unique ExtBounds t ret H' Al Limit WithIndex Run)
as(stop & arrays & Ptr & Align & Span & WideGroup & _ & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a R W;exact(Keep b len a (or_introl(or_introl R))W). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
pose proof(direct_union_global_frame s t ret Code Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c K;apply(W bs 80 c);[left;left;auto|exact K]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c K;apply(W tx 72 c);[right;auto|exact K]]. }
pose proof(replaced_binding_list pre item (post++fresh) arrays)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
assert(B':List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old').
{ refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity]. }
assert(T':List.Forall2(represents_block_row t tx)tx_rows fresh').
{ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
rewrite NewList in WideGroup.
assert(Group':instance_group t stop owns(old'++fresh')).
{ split;[|exact(proj2 WideGroup)].
intros r I;destruct(proj1 WideGroup r I)as(Ready & Away).
exact(conj Ready(fun b len p bytes O R=>Away b len p bytes (or_introl O)R)). }
assert(ND:List.NoDup(map table_address(old'++fresh'))).
{ rewrite <-NewList,map_app;rewrite map_app in Unique;exact Unique. }
assert(Active:active_block_transaction_tables t bs pl rows n bo arr tx log builder).
{ exists stop,old',fresh';split;[exact Ptr|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]].
split;[exact B'|split;[exact T'|split;[exact ND|split;[exact Group'|]]]].
intros b len R;specialize(Bounds b len R);lia. }
assert(IndexReady':instance_ready t stop index).
{ destruct IndexReady as(Lo & Width & Wide & Live);split;[exact Lo|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes index) _ Live (proj1 Span) Width eq_refl Dom Byte _).
intros b len a Seg Cell;exact(Keep b len a (or_introl(or_intror(or_introl Seg)))Cell). }
assert(IndexName':FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address index))).
{ rewrite(run_keeps_key _ _ (proj1 union_preserves_builder_index)(union_body,s)Code (proj2 union_preserves_builder_index) _ _ Run).
exact IndexName. }
split;[|split;[exact Gap|split]].
- intros b len a In Cell;rewrite(Keep b len a(or_introl(or_intror(or_intror In)))Cell);exact(Words0 b len a In Cell).
- intros top xs ys Ht Bx Tx' Gx;unfold heap_ptr_at in Ht,Ptr;rewrite Ptr in Ht;injection Ht as <-.
destruct(record_groups_agree t stop stop bs tx _ _ old' fresh' xs ys owns owns B' T' Group' Bx Tx' Gx)as(<- & <-).
exists index;split;[exact IndexName'|split;[exact IndexWidth|split;[exact IndexOrder|split;[exact IndexReady'|split;[|split;[exact IndexBuf|exact IndexCatalog]]]]]].
intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
+ exact(IndexApart b len p bytes (or_introl Prefix) Part).
+ exact(IndexApart b len p bytes (or_intror(or_introl TxPart)) Part).
+ pose proof(proj2(proj1 WideGroup r I)p bytes b len (or_intror(or_introl Part))R)as A.
unfold segment_apart in *;tauto.
- exists stop;split;[exact Ptr|split;[intros b len In;pose proof(Fits b len In);lia|]].
exists old',fresh';split;[exact B'|split;[exact T'|split;[exact Group'|]]].
intros r I;pose proof(proj2(proj1 WideGroup r I))as Away.
apply(apart_separates X r owns(w2n bs+80-88));[lia|left;unfold withdrawal_block_regions;auto 12| |];intros b len p bytes O R;
[exact(Away b len p bytes(or_introl O)R)|exact(Away b len p bytes(or_intror(or_intror O))R)].
Qed.
Theorem region_direct_union {F}X m0(initial s t:state 64 F)bs pl rows n bo arr tx log buf off:
let builder:=BuilderKeyBuffer buf in
88<=w2n bs ->mapped initial ->reached QG.entry_call initial (union_field_call off)s ->
List.In off [24;8;40;16;48] ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
evaluate(union_field_call off,s)=(None,t) ->
region_beside X m0 s bs pl rows n bo arr tx log buf ->region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder Low M At In G Run Beside.
pose proof G as(hp & old & fresh & Ptr & A & Max & BFit & TFit & B & T & Block & Tx & ND & Rest).
destruct(matched_withdrawal_rows off In)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[account_index_table]))by(apply in_or_app;auto).
destruct(row_binding_member s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(row_binding_member s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(direct_union_return s t off bs tx (table_address source)(table_address target)(path_code _ _ (proj1 M) _ _ At)
B T DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:gas_cell en bs(record_offset br)=Word(table_address target))
by(change(gas_cell(state_frame en)bs(record_offset br)=Word(table_address target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:gas_cell en tx(record_offset tr)=Word(table_address source))
by(change(gas_cell(state_frame en)tx(record_offset tr)=Word(table_address source));rewrite Entry,To;exact(proj2 SS)).
apply(region_beside_same X m0 end_ t);[exact Exit|].
exact(region_group_union X m0 initial en end_ bs pl rows n bo arr tx log buf br tr _ _ val Low M(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width De Se Dst Src Body
(region_beside_same X m0 s en bs pl rows n bo arr tx log buf Entry Beside)).
Qed.
End QXA.

Module QYr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics.
Import alignment.
Import Parameters.
Import QuM QeL Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrd QbJ QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnj QMO QbG Qfk Qhj Qdp Qys QEo Qou QjZ QHg QTH Qlp QPK QTQ Qb6 Qai Qap Qcb Qak QaY Qav QSS QT7 QTR Qd4 Qrn QFZ QV0 QPm QRJ QRC QSf QhY Qhe Qdg Qbz QbY Qh2 Qqg Qag Qbb Qid Qbmq QOH QCg Qas Qcw Qdu Qds QfF QNr QyJ QHh QWc QPL QdK QVZ Qw4 QvG QVD QGt Qqx QVa QWe QIH QbK Qaz QiB Qxz QP0 QSq QRm QBB QaA QnU Qdf QaPO QbrH QaEm Qa8l Qbva QUG QasX Qfy Qcq Qarg Qaki Qabd QaXL QaG QbR Qgg QcX Qe9 Qan QcB Qcg Qcx Qax QaP QgU Qoj Qay Qdx QajB QZn Qbab Qby QaVu QsA QaH Qaw6 QiM QjC Qch QaBb Qbi Qjd Qbg Qbs QaCa QaCb QaCc QdC QhL QGp Qg4 QanH Qai0 QhU Qk8 Qva QnA QiP QNR QbrF Qbhs Qfp QeA QfV QfN QaL Qce Qd9 Qeo QcL Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qaj QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 QcH QdF Qbw Qdl QcF Qbc Qcr Qdh QdP Qb9 QdA Qat QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs Qb3 Qga Qfz QbF QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet Qcd Qd2 Qe0 QaE QcO Qey Qgx Qil Qia Qvc QcD QgA QbBZ QnO QSr Qbdy Qbfo Qff Qe3 QbW Qhw QalD Qd7 QKg QWd QdH QWf Qbvb QboQ QWm QWX QXA.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).

 
Theorem region_account_read(X:word 64->N->Prop) m0 input ctxt s0 k entry s t bs pl rows n bo arr tx log buf addr nib lower rv:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->
FLOOKUP(globals entry)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
(forall b len,X b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
region_beside X m0 s bs pl rows n bo arr tx log buf ->region_beside X m0 t bs pl rows n bo arr tx log buf.
Proof.
intros builder D start Root At Nib Nlo Floor High G Addr Fit Query U P Run Cut Be.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cs.
assert(Low:88<=w2n bs)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr rv (reached_root _ _) Cs Addr Run)
as[Fr|(en & fin & before & last & val & Visit & Eq & Arg & Mark & Back & _ & Reach & Read & Exit)];[exact(region_beside_same X m0 s t bs pl rows n bo arr tx log buf Fr Be)|].
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit)))as Me.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
destruct(block_mark_from_peer_for_rows en fin bs pl rows n bo arr tx log builder addr(n2w 88)[] val Me Ge ltac:(change(w2n(n2w 88:word 64))with 88;lia) ltac:(change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in Floor;lia)
ltac:(intros off tab []) ltac:(intros off tab []) Arg Fit Q Mark)as(New & _).
pose proof(region_block_mark X m0 en fin bs pl rows n bo arr tx log buf addr val Low Me Ge Arg Fit Q Mark(region_beside_same X m0 s en bs pl rows n bo arr tx log buf Eq Be))as Bf.
assert(Gb:active_block_transaction_tables before bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as A;pose proof(reached_trans _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_ & _ & _ & Closed & Key).
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib))by(rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
apply(region_beside_same X m0 last t bs pl rows n bo arr tx log buf Exit).
exact(region_witness X m0 input ctxt s0 k before last lower bs pl rows n bo arr tx log buf nib rv D Full Nb Nlo U P Gb Floor High Read Time
(region_beside_same X m0 fin before bs pl rows n bo arr tx log buf Back Bf)).
Qed.
Theorem region_index_start(X:word 64->N->Prop) m0 input ctxt s0 k body en fin w pl rows n bo arr idx buf (cell:word 64) pins (nib:word 64) lower b x u z val hp directory segments records zones floor:
(forall b len,X b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->region_beside X m0 u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_withdrawals)body ->
reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(system_incorporate_call,en)=(None,fin) ->lower<=clock fin ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x index_body u ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x (w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
active_block_transaction_tables u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->pinned_sources u(w_ts w)pins ->
separated_builder_index u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
region_beside X m0 z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf.
Proof.
intros High Be D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ Cs _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)builder_key=Some(ValWord buf)).
{ rewrite(withdrawal_reached_builder_key body u _ Ce Full),<-(withdrawal_reached_builder_key body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cm (eq_refl:keeps_key nibble_key after_mpt_calls system_incorporate_call=true) Hit));exact Nib. }
destruct(withdrawal_key_at_merge en bo arr idx w W (initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(Id & First & Last).
destruct W as(frontier & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _).
rewrite <-Id in First.
assert(M0:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Full)as AtU.
assert(CutU:lower<=clock z).
{ pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia. }
assert(LowBs:w2n sponge_frontier<=w2n(w_bs w))by lia.
assert(Low88:88<=w2n(w_bs w))by(change(w2n sponge_frontier)with 2701132496 in LowBs;lia).
refine(proj1(initialized_catalog_index_transfer_invariant input ctxt s0 k u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w) buf nib cell pins lower val
hp directory segments records zones floor (fun x=>region_beside X m0 x (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf)
D (reached_trans _ _ _ _ _ _ Root Full) Key Ni NL Floor Before ltac:(lia) Align Hi (withdrawal_pinned_transaction_rows pins Off) G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _ Be _ _ _)).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
exact(iteration_index_item_operand start x u pre (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) buf M (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ B It))) Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia) HH).
- exact CutU.
- intros p x1 y1 Piece Mx Kb Gx Do Ix.
exact(region_key_piece X m0 x1 y1 p buf (w_bs w)pl rows n bo arr(w_ts w)(w_log w)Piece Mx Kb ltac:(lia) Hi Gx Do Ix).
- intros x1 y1 addr rv AtX Gx Addr Fit Q Do Ix.
refine(region_account_read X m0 input ctxt s0 k u x1 y1 (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf addr nib lower rv D AtU AtX Ni ltac:(lia) LowBs High Gx Addr Fit Q U P Do _ Ix).
pose proof(reached_return_time _ _ _ _ AtX)as T;rewrite Run,Do in T;cbn[snd]in T;lia.
- intros x1 y1 rv AtX Kb Gx _ Do Ix.
refine(region_index_alloc X m0 start x1 y1 (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf rv M0 (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ AtU AtX) _ ltac:(lia) Hi Align Kb Gx Do Ix).
change(w2n sponge_frontier)with 2701132496 in LowBs;unfold sourceBase;lia.
Qed.
End QYr.

Module QLK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qaxr Qfk Qys Qbj QT QU QQ QG Qad Qae Qcq Qar Qam QaG QaJ.
Open Scope N_scope.
Import Qb1z Qb9l Qawg QaR QY QaD QZ.
Import QaRI Qfw Qb2 QaE.

 
Definition kept_regions w bo arr (X:word 64->N->Prop) b n:=withdrawal_owned w bo arr b n \/X b n.
Definition kept_withdrawal {F}(X:word 64->N->Prop)(m0:word 64->word_lab 64)(s:state 64 F) w bo arr:=
(forall b n,X b n ->segment_apart (w_log w) journal_bytes b n) /\
(forall b n cell,X b n ->contained_word b n cell ->memory s cell=m0 cell) /\
exists hp a d e,heap_ptr_at s hp /\(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
instance_group s hp(kept_regions w bo arr X)(withdrawal_table_list w a d e).

Theorem withdrawal_set_kept {F} X m0 (s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->kept_withdrawal X m0 s w bo arr ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->kept_withdrawal X m0 t w bo arr.
Proof.
intros M State (Away & Same & hp & a & d & e & H & Fit & Group) Select L Bound T K V Run.
pose proof(withdrawal_set_bounds s bo arr idx w hp State H)as Size.
destruct(withdrawal_set_frames_owned s t bo arr idx w dest key val ret hp a d e (kept_regions w bo arr X) M State H Group
ltac:(intros;left;assumption) ltac:(intros b n [Old|New];[exact(Size _ _ Old)|exact(Fit _ _ New)]) Select L Bound T K V Run)
as(next & a' & d' & e' & N & Al & Span & G & Fm).
split;[exact Away|split].
- intros b n cell R C;rewrite(Fm b n cell(or_intror R)C);exact(Same b n cell R C).
- exists next,a',d',e';split;[exact N|split;[|exact G]].
intros b n R;destruct(Fit b n R)as(Lo & Len & Top);split;[exact Lo|split;[exact Len|lia]].
Qed.

Theorem journal_kept {F} X m0 (s t:state 64 F)w bo arr hp next:
kept_withdrawal X m0 s w bo arr ->
heap_ptr_at s hp ->heap_ptr_at t next ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
journal_older_frame s t hp(w_log w) ->kept_withdrawal X m0 t w bo arr.
Proof.
intros (Away & Same & h & a & d & e & Ph & Fit & Group) Hp Next Grow D B Frame.
unfold heap_ptr_at in Ph;rewrite Hp in Ph;injection Ph as <-.
split;[exact Away|split].
- intros b n cell R C;rewrite<-(Same b n cell R C);destruct(Fit b n R)as(_ & _ & Top);destruct C as(L & H).
apply Frame;[lia|intros(J1 & J2);destruct(Away b n R)as[Before|After];lia].
- exists next,a,d,e;split;[exact Next|split].
+ intros b n R;destruct(Fit b n R)as(Lo & Len & Top);split;[exact Lo|split;[exact Len|lia]].
+ eapply(group_older_frame s t hp next _ _ Group Grow D B);intros x Bound Out;apply(Frame x Bound).
apply(Out(w_log w)journal_bytes);left;unfold withdrawal_owned,withdrawal_regions,journal_output_regions;auto 8.
Qed.
End QLK.

Module QMo.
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
Import HostMemory.
Import QS5 QdY QtK Qqn Qb3 Qao Qcj Qab QaP QaY QdW Qdr QaN Qdu Qcw QnA Qac QMe Qbx Qcz Qbc QcV QdM Qc4.
Import Qkt QfS Qbe Qlg Qho QaG.
Import Qsm QmJ QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qaf QcC QJ QtA QN Qdh Qi6 Qau.
Import Qfk Qys Qbj Qar Qam Qcq QbW QbJ QbT Qbd QaR Qa3 Qa2 QaD Qfw QaE Qb2 QY QZ QbF Qas QG Qaa.
Import Qde Qdn QhR QTx QcA QeD Qm8 QaX Qad Qai QaJ Qpt Qbw.
Import QLK.
Open Scope N_scope.

 
Definition cache_region (world bs:word 64) item (rows:list table_instance) b n:=
(b=world /\n=w2n bs-w2n world) \/(b=bs /\n=80) \/instance_segments item b n \/
exists r,List.In r rows /\instance_segments r b n.

Definition cache_at (start s:state 64 HostMemory.HostMemory)(bs arr top:word 64) hp world item:=
heap_ptr_at s hp /\witness_cache_after_workspaces start world /\witness_storage_cache s hp world item /\
cache_placed s world bs /\
(forall b n,instance_segments item b n ->w2n b+n<=w2n top) /\
forall b len,instance_segments item b len ->
w2n b+len<=w2n bs \/(w2n arr+128<=w2n b /\
represented_rows s bs (fun old=>forall r,List.In r old ->forall c k,instance_segments r c k ->segment_apart b len c k)).

Definition withdrawal_block_split {F}(s:state 64 F)bs pl rows n bo arr ts log builder six index:=
exists hp fresh,heap_ptr_at s hp /\
List.Forall2(represents_block_row s bs)block_rows six /\represents_block_row s bs account_index_table index /\
List.Forall2(represents_block_row s ts)tx_rows fresh /\List.NoDup(map table_address((six++[index])++fresh)) /\
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder ts)ts)((six++[index])++fresh).

Lemma split_block_tables {F}(s:state 64 F)bs pl rows n bo arr ts log builder:
active_block_transaction_tables s bs pl rows n bo arr ts log builder ->
exists six index,withdrawal_block_split s bs pl rows n bo arr ts log builder six index.
Proof.
intros(hp & old & fresh & H & _ & _ & _ & _ & _ & _ & Old & Fresh & Dup & Group & _).
destruct(List.Forall2_app_inv_l _ _ Old)as(six & last & Six & Last & ->).
inversion Last as[|x index y rest Ix Nil];subst;inversion Nil;subst.
exists six,index,hp,fresh;exact(conj H(conj Six(conj Ix(conj Fresh(conj Dup Group))))).
Qed.

Lemma address_apart (xs:list table_instance) r q:List.NoDup(map table_address xs) ->
forall ys zs,xs=ys++zs ->List.In r ys ->List.In q zs ->table_address r<>table_address q.
Proof.
intros Dup ys zs -> R Q Eq;rewrite map_app in Dup;revert Dup R;induction ys as[|y ys IH];cbn[map List.app List.In];[tauto|].
intros Dup;inversion Dup as[|? ? Out Rest];subst;intros[->|R];[|exact(IH Rest R)].
apply Out;apply in_or_app;right;rewrite Eq;exact(List.in_map table_address zs q Q).
Qed.

Lemma cache_region_kept (start s:state 64 HostMemory.HostMemory)bo arr idx w pl rows n builder hp world item six index:
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n(w_log w) ->sourceBase<=w2n world ->
withdrawal_block_split s (w_bs w) pl rows n bo arr (w_ts w)(w_log w) builder six index ->
cache_at start s (w_bs w) arr (w_ts w) hp world item ->
kept_withdrawal(cache_region world (w_bs w) item six)(memory s) s w bo arr.
Proof.
intros St LogBs Base (h & fresh & H & Six & Ix & Fresh & Dup & Group)(Hp & Work & Cache & Place & Top & Gap).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
pose proof St as(h & a & d & e & H & _ & _ & _ & _ & _ & _ & _ & Low & Key & Past & Out & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _ & Bslot & Rd & Wr & _ & _ & Sep & Gr).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & _ & tab & _ & _ & _ & _ & Eq & Edge & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(WB:w2n world+40<=w2n(w_bs w))by lia.
assert(SixSpan:forall r b len,List.In r six ->instance_segments r b len ->w2n b+len<=w2n hp /\88<=w2n b /\24<=len).
{ intros r b len In Seg;pose proof(proj1(proj1 Group r ltac:(apply in_or_app;left;apply in_or_app;left;exact In)))as Rr.
destruct Rr as(Lo & _ & Wide & Contents);destruct(table_contents_segments _ _ _ _ _ _ Contents Lo Wide b len Seg)as(L & Z & R).
unfold sourceBase in Lo;lia. }
split;[|split].
- intros b len [(-> & ->)|[(-> & ->)|[Seg|(r & In & Seg)]]];unfold segment_apart.
+ right;lia.
+ destruct(Sep (w_log w) journal_bytes ltac:(unfold journal_output_regions;auto 8));unfold segment_apart in *;lia.
+ destruct(Gap b len Seg)as[Early|(Late & _)];[right;lia|left;lia].
+ refine(proj2(proj1 Group r ltac:(apply in_or_app;left;apply in_or_app;left;exact In))(w_log w)journal_bytes b len _ Seg).
left;unfold withdrawal_block_regions,journal_output_regions;auto 12.
- intros b len cell _ _;reflexivity.
- exists hp,a,d,e;split;[exact Hp|split].
+ intros b len [(-> & ->)|[(-> & ->)|[Seg|(r & In & Seg)]]].
* unfold sourceBase in Base;lia.
* unfold sourceBase in Base;lia.
* destruct Ready as(Lo & _ & Wide & Contents);destruct(table_contents_segments _ _ _ _ _ _ Contents Lo Wide b len Seg)as(L & Z & R);unfold sourceBase in Lo;lia.
* destruct(SixSpan r b len In Seg);lia.
+ split;[|exact(proj2 Gr)].
intros q Q;split;[exact(proj1(proj1 Gr q Q))|].
intros b len c k [Old|New] SegQ;[exact(proj2(proj1 Gr q Q)b len c k Old SegQ)|].
pose proof(instance_span s hp q c k(proj1(proj1 Gr q Q))SegQ)as(Lq & Rq).
assert(Index:index=address_table(w_bt w)a).
{ assert(E:[index]=[address_table(w_bt w)a]);[|injection E as E;exact E].
eapply(bound_instance_list_unique s hp hp (w_bs w)[account_index_table]);
[constructor;[exact Ix|constructor]|constructor;[split;[exact Bslot|split;reflexivity]|constructor]| |].
- intros r [<-|[]];exact(proj1(proj1 Group index ltac:(apply in_or_app;left;apply in_or_app;right;left;reflexivity))).
- intros r [<-|[]];exact(proj1(proj1 Gr _ ltac:(left;reflexivity))). }
assert(QLow:w2n(w_bs w)+80<=w2n(table_address q))by(destruct Q as[<-|[<-|[<-|[]]]];cbn[table_address address_table];lia).
destruct New as[(-> & ->)|[(-> & ->)|[Seg|(r & In & Seg)]]].
* left;lia.
* left;lia.
* destruct(Gap b len Seg)as[Early|(Late & Rows)];[left;lia|].
destruct Q as[<-|Q];[|left;specialize(Top b len Seg);destruct Q as[<-|[<-|[]]];cbn[table_address address_table]in Lq;lia].
rewrite <-Index in SegQ.
refine(Rows hp(six++[index])_ _ index ltac:(apply in_or_app;right;left;reflexivity)c k SegQ).
{ apply List.Forall2_app;[exact Six|constructor;[exact Ix|constructor]]. }
{ intros z Z;exact(proj1(proj1 Group z ltac:(apply in_or_app;left;exact Z))). }
* destruct Q as[<-|Q].
{ rewrite <-Index in SegQ.
refine(proj2 Group index r ltac:(apply in_or_app;left;apply in_or_app;right;left;reflexivity)ltac:(apply in_or_app;left;apply in_or_app;left;exact In)_ b len c k Seg SegQ).
intro E;symmetry in E;revert E;apply(address_apart _ r index Dup six([index]++fresh)ltac:(now rewrite<-app_assoc)In);left;reflexivity. }
assert(Which:exists z,List.In z fresh /\table_address z=table_address q /\z=q).
{ assert(Two:List.Forall2(represents_block_row s (w_ts w))(List.firstn 2 tx_rows)[address_table(w_rd w)d;address_table(w_wr w)e]).
{ constructor;[split;[exact Rd|split;reflexivity]|constructor;[split;[exact Wr|split;reflexivity]|constructor]]. }
rewrite<-(List.firstn_skipn 2 tx_rows)in Fresh.
destruct(List.Forall2_app_inv_l _ _ Fresh)as(two & more & Fr2 & _ & ->).
assert(E:two=[address_table(w_rd w)d;address_table(w_wr w)e]).
{ refine(bound_instance_list_unique s hp hp (w_ts w)_ _ _ Fr2 Two _ _).
- intros z Z;exact(proj1(proj1 Group z ltac:(apply in_or_app;right;apply in_or_app;left;exact Z))).
- intros z Z;exact(proj1(proj1 Gr z ltac:(right;exact Z))). }
subst two;exists q;split;[apply in_or_app;left;exact Q|split;reflexivity]. }
destruct Which as(z & Z & _ & ->).
refine(proj2 Group q r ltac:(apply in_or_app;right;exact Z)ltac:(apply in_or_app;left;apply in_or_app;left;exact In)_ b len c k Seg SegQ).
intro E;symmetry in E;revert E;exact(address_apart _ r q Dup(six++[index])fresh eq_refl ltac:(apply in_or_app;left;exact In)Z).
Qed.

 
Lemma cache_after_kept (start s t:state 64 HostMemory.HostMemory)bo arr idx w pl rows n builder hp top world item six index:
withdrawal_tables t bo arr idx w ->sourceBase<=w2n world ->
withdrawal_block_split s (w_bs w) pl rows n bo arr (w_ts w)(w_log w) builder six index ->
cache_at start s (w_bs w) arr (w_ts w) hp world item ->
kept_withdrawal(cache_region world (w_bs w) item six)(memory s) t w bo arr ->
heap_ptr_at t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
entry_cache start t (w_bs w) arr.
Proof.
intros Tt Base (h & fresh & H & Six & Ix & Fresh & Dup & Group)(Hp & Work & Cache & Place & Top & Gap)(_ & Same & h' & a & d & e & Ht & Fit & Gt) Ptr Grow Dom Byte Name.
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
unfold heap_ptr_at in Ht;rewrite Ptr in Ht;injection Ht as <-.
pose proof Tt as(h & at_ & dt & et & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bgap & _ & _ & _ & _ & _ & _ & Bslot & _).
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Edge & _).
pose proof Slot as Slot0;unfold gas_cell in Slot0;rewrite Eq in Slot0;injection Slot0 as Et.
assert(WB:w2n world+40<=w2n(w_bs w))by(rewrite Et in Edge;lia).
pose proof(w2n_lt(w_bs w))as BsMax.
assert(Sixt:forall r b len x,List.In r six ->instance_segments r b len ->contained_word b len x ->memory t x=memory s x).
{ intros r b len x In Seg C;apply(Same b len x);[right;right;right;exists r;exact(conj In Seg)|exact C]. }
assert(HeadT:forall off,off+8<=80 ->gas_cell t(w_bs w)off=gas_cell s(w_bs w)off).
{ intros off B;unfold gas_cell;apply(Same(w_bs w)80);[right;left;split;reflexivity|].
destruct(Fit(w_bs w)80 ltac:(right;left;split;reflexivity))as(_ & _ & R).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia. }
exists top,world,item;split;[exact Ptr|split;[exact Work|split;[|split]]].
- refine(cache_regions_frame s t hp top world item Cache Grow Name Dom Byte _).
intros b len x [(-> & ->)|Seg] C.
+ apply(Same world(w2n(w_bs w)-w2n world));[left;split;reflexivity|unfold contained_word in *;lia].
+ apply(Same b len);[right;right;left;exact Seg|exact C].
- exists lo,hi;split;[exact Min|].
refine(cache_bounded_frame s t world(w_bs w)lo hi tab Forest Eq ltac:(rewrite Et;lia)_).
intros x L R;apply(Same world(w2n(w_bs w)-w2n world));[left;split;reflexivity|unfold contained_word;lia].
- intros b len Seg;destruct(Gap b len Seg)as[Early|(Late & Rows)];[left;exact Early|right;split;[exact Late|]].
assert(SixRep:List.Forall2(represents_block_row t(w_bs w))block_rows six).
{ assert(Offs:forall row,List.In row block_rows ->record_offset row+8<=80).
{ intros row In;cbn[block_rows List.In]in In;repeat destruct In as[<-|In];cbn[record_offset];try lia;contradiction. }
clear -Six HeadT Dom Offs;revert Offs;induction Six as[|row r rs xs R Rest IH];intro Offs;constructor.
- destruct R as((D & W) & By & St);split;[split;[rewrite Dom;exact D|rewrite HeadT by(apply Offs;left;reflexivity);exact W]|exact(conj By St)].
- apply IH;intros q Q;apply Offs;right;exact Q. }
assert(SixReady:instance_group t top(fun _ _=>False)six).
{ refine(group_data_frame s t hp top _ six _ Grow Dom Byte _).
- split;[intros r In;split;[exact(proj1(proj1 Group r ltac:(apply in_or_app;left;apply in_or_app;left;exact In)))|intros ? ? ? ? []]|].
intros r q R Q;apply(proj2 Group);apply in_or_app;left;apply in_or_app;left;assumption.
- intros r c k x In SegR C;exact(Sixt r c k x In SegR C). }
intros top' items Rep ItemsReady.
assert(E:items=six++[address_table(w_bt w)a]).
{ refine(bound_instance_list_unique t top' top (w_bs w)_ items _ Rep _ ItemsReady _).
- apply List.Forall2_app;[exact SixRep|constructor;[split;[exact Bslot|split;reflexivity]|constructor]].
- intros r R;apply in_app_or in R as[R|[<-|[]]];[exact(proj1(proj1 SixReady r R))|exact(proj1(proj1 Gt _ ltac:(left;reflexivity)))]. }
subst items;intros r R c k SegR;apply in_app_or in R as[R|[<-|[]]].
+ refine(Rows hp(six++[index])_ _ r ltac:(apply in_or_app;left;exact R)c k SegR).
* apply List.Forall2_app;[exact Six|constructor;[exact Ix|constructor]].
* intros z Z;exact(proj1(proj1 Group z ltac:(apply in_or_app;left;exact Z))).
+ refine(proj2(proj1 Gt _ ltac:(left;reflexivity))b len c k _ SegR).
right;right;right;left;exact Seg.
Qed.
End QMo.

Module QcZM.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa QG Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qbc Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import Qav QY Qat QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr QaA Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz.
Import Qgs Qb3.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqO QqB Qr4 Qb6.
Import QY3 QYK Qfy QsV.
Import QZx QLt QGs QJV QKY Qvy QcU.
Import Qk3 QFk Q86 Q2h Qr6 QmE QuB.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QrP QYv QzI Qh0 Qd3 QGr Qe2 QbA.
Import QPJ.
Import Q9M QiI QtC Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW QaK.
Import Q6f.
Import QaiZ QajE QgK Qct.
Import Q7z Qaav Qabu QdN QN5 Qd6.
Import Qaje.
Import Qaim.
Import Q9N.
Import QakL.
Import QGS Qcu.
Import Qajf Qna.
Import QajF.
Import Qaq QRH.
Import Qad5.

Import QER Q2K.

Import Qmz QaiK QRT Qco Qjn Q2g QfC QUw.
Import Qakf.
Import QsI Qai4 Qk4 QbL QbS.
Import Qakl QB7.
Import Qakm QkY.
Import QadI.
Import extra.
Import option.
Import QaF QaO QgT QmZ Qcy.
Import QaG QbH Qbo.
Import Q7A Qcm Qbl Q4w QRK QbZ QdH Qas Qh1 Qeu Qpw.
Import QoG.
Import QZ8 Q6v Qact.
Import QadZ Qxc Qcf.
Import QadJ.
Import Qa9 QaI QgN QhE Q8z QaC.
Import asm.
Import list.
Import alist.
Import Qdn Qdb QdO Qvd Qjy Qee Qlu QfH QsO Qfd QrT QWK.
Import Qaam Qef.
Import Qb0 Qd1 Qh3 Qht QtD Q1C.
Import Q55 QadK Q06.

Import Q5m.
Import QagH.
Import QrJ Qrj.
Import QajV.
Import Q1b.
Import QbX QeX.
Import Qck.
Import QgH QeQ.
Import QkN.
Import QaM QbD Qa6 Qfe QgO Qlq Qm3 Qa8 Qnb.
Import Qk7 Qdj QhX Qda.
Import QcD Qk0 Qjb QeZ.
Import Qn3.
Import Qej.
Import Qaju.
Import QaiW Qod Qgd.
Import QNo.

Import QoS Qdk Qfb.
Import Q6P.

Import QaB QbQ QaT QfG Qci QgZ.
Import QnC.
Import Qkk Qih.
Import Qgb QSw.
Import QSF Qcc.
Import Qem Qer.
Import QwJ Qcs.
Import Qada.
Import Qu0 QUl Qv5 QR0 Qjo Qyr Qev.
Import Qg8.
Import QbE Qi7 QdT.
Import QajT.
Import Qft.
Import Qbs QpO.
Import Q1o Q8x.

Import Qvx.
Import Q56.
Import Qqd.
Import Qfn QG1.
Import QP5 QdG QgF.
Import QoL.
Import Qu1 Qns.
Import QagW Qajt QsU.
Import QakG Qajc QNU QN6.
Import QMp QW1.
Import Qpd.
Import Qc6 Q7x.

Import Qafb.
Import QAn QTX.
Import QEk QadF.
Import QhT.
Import Qaij Qoj.
Import Qakn QIR QaiY QakM QakN QakO QFp.
Import QsP QhN.
Import QrZ Qrv Qnq QkS.
Import QJa Qcb QhY Qhe.
Import QLs.
Import QWD.
Import Q7j.
Import QaeF.
Import QEt Qa0 Qnt.
Import QIt Qahe QagV.
Import Qf1 QGp QfE.
Import Qoi.
Import ffi.
Import QiQ.
Import QzO QadU.
Import Qajd.
Import Q84 QcC QJ2 Qaau.
Import Qe4.
Import QabS.
Import Qabb.
Import Qadp.
Import Qs2 Qqk.
Import Qahf Q3T.
Import QaiI Qad4 QIE.
Import Qw0 Qaah Qly QafU.
Import Qh8 QjB.
Import QaiX.
Import Qake QU9.
Import QakF.
Import QXm.
Import QeU QkU QgP QbP QdS QbV.

Import Qhn QjG Qiv Qig.
Import Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7 Qez.
Import Qj6.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qd0 Qld QjD Qjh.
Import QlZ QlT.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qie QbU Qit Qkr.
Import Qjl Qjs.
Import QhL QcB Qcx.
Import Qe9 QgY.
Import Qnd Ql4 QnQ.
Import Qrs QhO Qgg QuT Qn2.
Import QmK.
Import Qq4 QrI.

Import Qj7 QcX Qes.
Import QEB Qy9 QiT QpF.
Import QGd QDm QvY.
Import QFR QFa Qkf.
Import QF3.

Import Qi6.
Import QvU.
Import QWM.
Import QfZ Qdg.
Import Qjc.

Import QjC Qj9 Qka QhF Qe7 QcE QcS.
Import QjE Qg4 Qib.
Import Qfq.
Import Qg3 QeN.
Import Qkb Qg2.
Import QjQ.
Import Qkg Qeb Qgh.
Import QiK QjN.
Import Qkh Qki.
Import QjS Qei.
Import QcQ Qdt.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 QQi QPZ.
Import Qjq QCZ.
Import QVA.

Import Qi8.


Import Qnj.
Import QzE.
Import Qahj Qay0.
Import QFj.
Import Qil Qe3 Qff Qia.
Import Qajw Qakc.
Import Qakd.

Import QFO.
Import QK0.

Import QaH Qg6 Qh2 QpH.
Import Q1G.
Import Qalm.
Import Qlg QboO QiM Qby.

Import Qcw QhU Qdf Qds QjV Qp4 Qho QJH QEP QkO Qdy QcM Qpt Qi9 QHm.
Import Qdu QfL QnA.
Import QHZ.
Import QCg.
Import QbGq.

Import Qa2L.
Import QbW QbK.
Import QaJj.
Import Q6M QMe.
Import QlX QbKu.
Import QS5 Qcj.
Import Qsm.
Import QaP6 Qqn QtK QEK.

Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).

 



 



 



Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

 



 



 
End QcZM.

Module QXW.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa QG Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qbc Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import Qav QY Qat QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr QaA Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz.
Import Qgs Qb3.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqO QqB Qr4 Qb6.
Import QY3 QYK Qfy QsV.
Import QZx QLt QGs QJV QKY Qvy QcU.
Import Qk3 QFk Q86 Q2h Qr6 QmE QuB.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QrP QYv QzI Qh0 Qd3 QGr Qe2 QbA.
Import QPJ.
Import Q9M QiI QtC Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW QaK.
Import Q6f.
Import QaiZ QajE QgK Qct.
Import Q7z Qaav Qabu QdN QN5 Qd6.
Import Qaje.
Import Qaim.
Import Q9N.
Import QakL.
Import QGS Qcu.
Import Qajf Qna.
Import QajF.
Import Qaq QRH.
Import Qad5.

Import QER Q2K.

Import Qmz QaiK QRT Qco Qjn Q2g QfC QUw.
Import Qakf.
Import QsI Qai4 Qk4 QbL QbS.
Import Qakl QB7.
Import Qakm QkY.
Import QadI.
Import extra.
Import option.
Import QaF QaO QgT QmZ Qcy.
Import QaG QbH Qbo.
Import Q7A Qcm Qbl Q4w QRK QbZ QdH Qas Qh1 Qeu Qpw.
Import QoG.
Import QZ8 Q6v Qact.
Import QadZ Qxc Qcf.
Import QadJ.
Import Qa9 QaI QgN QhE Q8z QaC.
Import asm.
Import list.
Import alist.
Import Qdn Qdb QdO Qvd Qjy Qee Qlu QfH QsO Qfd QrT QWK.
Import Qaam Qef.
Import Qb0 Qd1 Qh3 Qht QtD Q1C.
Import Q55 QadK Q06.

Import Q5m.
Import QagH.
Import QrJ Qrj.
Import QajV.
Import Q1b.
Import QbX QeX.
Import Qck.
Import QgH QeQ.
Import QkN.
Import QaM QbD Qa6 Qfe QgO Qlq Qm3 Qa8 Qnb.
Import Qk7 Qdj QhX Qda.
Import QcD Qk0 Qjb QeZ.
Import Qn3.
Import Qej.
Import Qaju.
Import QaiW Qod Qgd.
Import QNo.

Import QoS Qdk Qfb.
Import Q6P.

Import QaB QbQ QaT QfG Qci QgZ.
Import QnC.
Import Qkk Qih.
Import Qgb QSw.
Import QSF Qcc.
Import Qem Qer.
Import QwJ Qcs.
Import Qada.
Import Qu0 QUl Qv5 QR0 Qjo Qyr Qev.
Import Qg8.
Import QbE Qi7 QdT.
Import QajT.
Import Qft.
Import Qbs QpO.
Import Q1o Q8x.

Import Qvx.
Import Q56.
Import Qqd.
Import Qfn QG1.
Import QP5 QdG QgF.
Import QoL.
Import Qu1 Qns.
Import QagW Qajt QsU.
Import QakG Qajc QNU QN6.
Import QMp QW1.
Import Qpd.
Import Qc6 Q7x.

Import Qafb.
Import QAn QTX.
Import QEk QadF.
Import QhT.
Import Qaij Qoj.
Import Qakn QIR QaiY QakM QakN QakO QFp.
Import QsP QhN.
Import QrZ Qrv Qnq QkS.
Import QJa Qcb QhY Qhe.
Import QLs.
Import QWD.
Import Q7j.
Import QaeF.
Import QEt Qa0 Qnt.
Import QIt Qahe QagV.
Import Qf1 QGp QfE.
Import Qoi.
Import ffi.
Import QiQ.
Import QzO QadU.
Import Qajd.
Import Q84 QcC QJ2 Qaau.
Import Qe4.
Import QabS.
Import Qabb.
Import Qadp.
Import Qs2 Qqk.
Import Qahf Q3T.
Import QaiI Qad4 QIE.
Import Qw0 Qaah Qly QafU.
Import Qh8 QjB.
Import QaiX.
Import Qake QU9.
Import QakF.
Import QXm.
Import QeU QkU QgP QbP QdS QbV.

Import Qhn QjG Qiv Qig.
Import Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7 Qez.
Import Qj6.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qd0 Qld QjD Qjh.
Import QlZ QlT.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qie QbU Qit Qkr.
Import Qjl Qjs.
Import QhL QcB Qcx.
Import Qe9 QgY.
Import Qnd Ql4 QnQ.
Import Qrs QhO Qgg QuT Qn2.
Import QmK.
Import Qq4 QrI.

Import Qj7 QcX Qes.
Import QEB Qy9 QiT QpF.
Import QGd QDm QvY.
Import QFR QFa Qkf.
Import QF3.

Import Qi6.
Import QvU.
Import QWM.
Import QfZ Qdg.
Import Qjc.

Import QjC Qj9 Qka QhF Qe7 QcE QcS.
Import QjE Qg4 Qib.
Import Qfq.
Import Qg3 QeN.
Import Qkb Qg2.
Import QjQ.
Import Qkg Qeb Qgh.
Import QiK QjN.
Import Qkh Qki.
Import QjS Qei.
Import QcQ Qdt.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 QQi QPZ.
Import Qjq QCZ.
Import QVA.

Import Qi8.


Import Qnj.
Import QzE.
Import Qahj Qay0.
Import QFj.
Import Qil Qe3 Qff Qia.
Import Qajw Qakc.
Import Qakd.

Import QFO.
Import QK0.

Import QaH Qg6 Qh2 QpH.
Import Q1G.
Import Qalm.
Import Qlg QboO QiM Qby.

Import Qcw QhU Qdf Qds QjV Qp4 Qho QJH QEP QkO Qdy QcM Qpt Qi9 QHm.
Import Qdu QfL QnA.
Import QHZ.
Import QCg.
Import QbGq.

Import Qa2L.
Import QbW QbK.
Import QaJj.
Import Q6M QMe.
Import QlX QbKu.
Import QS5 Qqn Qcj.
Import QtK Qsm.
Import QaP6 QEK.

Import Q0l Q4K.
Import Qkv Qakh Qaal QqA.
Import Qd7 QgA QiB.
Import Qt2.
Import Qe8 QmU QmF Qi2.
Import Qp5.
Import QjZ.


Import QU8 QWn.
Import QVB.
Import QRS QWA.
Import QSQ.
Import QmD Qak6.
Import QayV QaxO.
Import QayF Qawg.
Import Qys.
Import Qfw.
Import Qatt Qaxr Qhq.
Import QaHM QaFx QarG.
Import Qtv.
Import QLQ QMR Qbp.
Import QaRI Qb2m QaPU.
Import QaQU.
Import QbVZ QaQP.
Import Qb2n.
Import QcxD QbV0 QUC.
Import QasH Q0z.
Import QaAJ QbG2.
Import QbLt QaBd Qa8k Qgu Q5J QcR.
Import QVI QcxF QVV.
Import QMO.
Import Qv0 Qhw.
Import QaOT.
Import Qbfn Qpx.
Import Qbmp QwG Qmw.
Import QaoC QDe Qfj QcP Qha QlC.
Import QG3.
Import QbrD.
Import Qbu6 QbrE Qbu7.
Import QbKN.
Import QbKO.
Import QVs.
Import Qn5.
Import QPm QWS.
Import QWp.
Import QSf Qd4.

Import QH3 QWq QHg Qa6I.


Import Qpv QV1.
Import QcZM Qbyq QUZ.
Import QMJ.
Import QZU QcJ.
Import QWT QjM Qhe.
Open Scope N_scope.
Local Opaque guest_table guestAst.

Example tail_keeps_nibble:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true /\
keeps_key nibble_key after_mpt_calls withdrawal_stmt=true.
Proof. vm_compute;split;reflexivity. Qed.

 



 
End QXW.

Module QWH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k ws_member)(functions guestAst)&&keeps_key k ws_member after_block_read)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Import Qak.
Local Opaque guestAst guest_table.
Import QaRI.
Import QbF QLK.
 
Definition kept_floor {F}(start:state 64 F)(X:word 64->N->Prop):=
forall out p en nib b n,reached QG.entry_call start output_init out ->reached output_init out p en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->X b n ->w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b.
Theorem withdrawal_witness_kept X m0 input ctxt s0 k en last bo arr idx w nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->kept_withdrawal X m0 en w bo arr ->
(forall b n,X b n ->w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->kept_withdrawal X m0 last w bo arr.
Proof.
intros D start At St (Away & Same & h & aa & dd & ee & P0 & FitX & Group) Above Order Nib Nlo U P Run Time.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D);pose proof(path_code _ _ Code _ _ At)as C.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Old:forall x,w2n sponge_frontier<=w2n x ->w2n nib+64<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L N H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
unfold heap_ptr_at in P0;rewrite Hp in P0;injection P0 as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact Away|split].
- intros b n x R [Lo Hx];destruct(Above b n R)as(A1 & A2);destruct(FitX b n R)as(_ & _ & Top).
rewrite(Old x)by lia;exact(Same b n x R(conj Lo Hx)).
- exists next,aa,dd,ee;split;[exact H|split].
+ intros b n R;destruct(FitX b n R)as(L & Z & Top);split;[exact L|split;[exact Z|lia]].
+ apply(group_data_frame en last hp next _ _ Group (proj1 Span) Dom Byte).
intros row b n x In Seg [Lo Hx];destruct(instance_span en hp row b n (proj1(proj1 Group row In))Seg)as(L & R).
apply Old;[| |lia];destruct In as[<-|[<-|[<-|[]]]];cbn[table_address address_table]in L;lia.
Qed.
End QWH.

Module Qdy8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav Qbx.
Import Qpt QmD Qak6 Qdr QfQ QY QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaRI QaPU Qtv QarG Qau.
Import QLK.
Theorem withdrawal_jset_kept {F} X m0 (s t:state 64 F)bo arr idx w dest key val ret :
mapped s ->withdrawal_tables s bo arr idx w ->kept_withdrawal X m0 s w bo arr ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->kept_withdrawal X m0 t w bo arr.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(journal_kept X m0 s en w bo arr hp next Passive H Hn (proj1 Span) D B Write)as Entry.
pose proof(withdrawal_set_kept X m0 en fin bo arr idx w dest key val rv (path_mapped _ _ _ _ M Site)In Entry Dest Lo Bound Te Ke Ve Call)as Out.
change(kept_withdrawal X m0 (state_frame t) w bo arr);rewrite Frame;exact Out.
Qed.
Lemma withdraw_write_kept {F} X m0 (s t:state 64 F)bo arr idx w f key v addr val :
mapped s ->withdrawal_tables s bo arr idx w ->kept_withdrawal X m0 s w bo arr ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
kept_withdrawal X m0 t w bo arr.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:kept_withdrawal X m0 en w bo arr)by(exact Pass).
change(kept_withdrawal X m0 z w bo arr);destruct f;
first[exact(withdrawal_set_kept X m0 en z bo arr idx w _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)|
exact(withdrawal_jset_kept X m0 en z bo arr idx w _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qdy8.

Module Qco7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import QaRI Qb2m QaPU.
Import QaQU.
Import QbVZ QaQP QbJ.
Import Qb2n Qas.
Import QLK Qdy8.
Section PassiveCommit.
Context (X:word 64->N->Prop)(m0:word 64->word_lab 64).
Definition withdrawal_complete_tables_layout {F}(s:state 64 F)bo arr idx w:=
withdrawal_tables s bo arr idx w /\kept_withdrawal X m0 s w bo arr.
Lemma complete_tables_at_frame_layout {F}(s t:state 64 F)bo arr idx w:state_frame t=state_frame s ->withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros E S;change(withdrawal_complete_tables_layout(state_frame t)bo arr idx w);rewrite E;exact S. Qed.
Lemma complete_tables_same_layout {F} bo arr idx w:@data_stable F(fun s=>withdrawal_complete_tables_layout s bo arr idx w).
Proof.
intros s t Mem G D B (St & Pass);split;[exact(withdrawal_tables_same bo arr idx w s t Mem G D B St)|].
destruct St as(hp & a & d & e & H & Rest);assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
exact(journal_kept X m0 s t w bo arr hp hp Pass H Ht (N.le_refl _) D B (fun x _ _=>f_equal (fun m=>m x) Mem)).
Qed.
Lemma write_complete_return_layout {F}(s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M (W & P) L H K V Run;split;[exact(withdraw_write_return s t bo arr idx w f key v addr val M W L H K V Run)|exact(withdraw_write_kept X m0 s t bo arr idx w f key v addr val M W P L H K V Run)].
Qed.
Lemma set_account_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ s t ret eq_refl Run)as(u & Call & End).
apply(complete_tables_at_frame_layout u t _ _ _ _ (direct_return_frame _ _ _ _ End));exact(write_complete_return_layout s u bo arr idx w TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a")) addr val M W Lo Hi A V Call).
Qed.
Lemma set_account_call_complete_layout {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
exact(complete_tables_at_frame_layout fin t _ _ _ _ Exit(set_account_complete_layout en fin bo arr idx w addr val rv Me(complete_tables_at_frame_layout s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
Lemma withdraw_empty_complete_layout {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
evaluate(function_body guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Run;pose proof(destroy_storage_empty_frame s t ret M(withdrawal_tables_empty _ _ _ _ _ (proj1 S))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(complete_tables_same_layout bo arr idx w s t Mem Gl D B S).
Qed.
Lemma withdrawal_destroy_complete_layout {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(returning_sequence(withdraw_call(strlit "destroy_storage")[Var Local(strlit "addr")]) _ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(withdraw_unary s u (strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_storage) addr (proj1 M)ltac:(vm_compute;reflexivity) A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(complete_tables_at_frame_layout fin u _ _ _ _ Exit(withdraw_empty_complete_layout en fin bo arr idx w v Me(complete_tables_at_frame_layout s en _ _ _ _ Entry S)E))as U.
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Clear);exact A).
destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)]) _ u t ret eq_refl Rest)as(z & SetIt & End).
apply(complete_tables_at_frame_layout z t _ _ _ _(direct_return_frame _ _ _ _ End));exact(set_account_call_complete_layout u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (mapped_preserved _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem withdrawal_commit_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(set_account_call_complete_layout s u bo arr idx w addr val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S Lo Hi A V Write)as U.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:withdrawal_complete_tables_layout b bo arr idx w)by(exact(complete_tables_same_layout bo arr idx w u b Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
change(withdrawal_complete_tables_layout last bo arr idx w);apply(complete_tables_at_frame_layout z last _ _ _ _(direct_return_frame _ _ _ _ End)).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
exact(complete_tables_at_frame_layout fin z _ _ _ _ Exit(withdrawal_destroy_complete_layout en fin bo arr idx w addr v0 Me(complete_tables_at_frame_layout b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.

End PassiveCommit.
End Qco7.
