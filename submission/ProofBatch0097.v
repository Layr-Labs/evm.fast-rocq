From Candidate Require Import ProofBatch0006 ProofBatch0043 ProofBatch0080 ProofBatch0084 ProofBatch0092 ProofBatch0091 ProofBatch0053 ProofBatch0000 ProofBatch0057 ProofBatch0034 ProofBatch0023 ProofBatch0071 ProofBatch0013 ProofBatch0014 ProofBatch0007 ProofBatch0062 ProofBatch0021 ProofBatch0022 ProofBatch0001 ProofBatch0077 ProofBatch0056 ProofBatch0012 ProofBatch0003 ProofBatch0064 ProofBatch0002 ProofBatch0078 ProofBatch0039 ProofBatch0011 ProofBatch0051 ProofBatch0082 ProofBatch0089 ProofBatch0085 ProofBatch0067 ProofBatch0054 ProofBatch0028 ProofBatch0035 ProofBatch0061 ProofBatch0079 ProofBatch0063 ProofBatch0066 ProofBatch0055 ProofBatch0019 ProofBatch0081 ProofBatch0094 ProofBatch0046 ProofBatch0096 ProofBatch0073 ProofBatch0072 ProofBatch0070 ProofBatch0036 ProofBatch0010 ProofBatch0026 ProofBatch0018 ProofBatch0083 ProofBatch0095 ProofBatch0045 ProofBatch0040 ProofBatch0044 ProofBatch0009 ProofBatch0024 ProofBatch0004 ProofBatch0008 ProofBatch0037 ProofBatch0041 ProofBatch0005 ProofBatch0076 ProofBatch0090 ProofBatch0059 ProofBatch0075 ProofBatch0058 ProofBatch0088 ProofBatch0033 ProofBatch0025 ProofBatch0069 ProofBatch0038 ProofBatch0042 ProofBatch0032 ProofBatch0052 ProofBatch0074 ProofBatch0093 ProofBatch0068 ProofBatch0047 ProofBatch0048 ProofBatch0031 ProofBatch0049 ProofBatch0029.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module Qz2300.
Import Qzdb.
Import asm.
Import Qz843.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ace Qz1cb6 Qz1cba Qz20ce Qz20b5 Qz2068 Qz20cd Qz20db Qzd62 Qz3 Qzf3a Qz455 Qz2f5 Qz456 Qz1 Qz160b Qz1bf Qz1c5 Qz1c6 Qze5 Qz1c2 Qz45a Qzf43 Qz11fa Qzf Qz17 Qzf3f Qz2a3 Qz2c4 Qz2ff Qz3c Qz1911 Qzef9 Qz19d Qz7e Qz12f9 Qz50 Qz1985 Qz197d Qz1a3 Qz160c Qz5 Qz67b Qz1d Qz162 Qzc31.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import Qz2062 Qz1bec Qz20fd Qz1f41 Qz1cc4 Qz1d6e Qz1925 Qzd57 Qz1403 Qz1402.

Import Qz5 Qz1 Qze5 Qz17 Qz7e Qz46 Qzd8a Qz39b Qz2b7 Qz47f Qzf0a Qz1ad0 Qz11f8 Qz113c Qz2a5 Qz2be Qz11f1 Qz2bf Qz2b8 Qz1f4b Qz1a55 Qz1218 Qz13e8 Qz13e7 Qzd62.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qzde9 Qze5f Qz47a Qz260 Qz4b.
Import Qz2016 Qz1f52 Qz1a85 Qz1b0a Qz21af Qzefa Qz9fd Qzd6c.
Lemma switch_packet_live {F}(a b:state 64 F)parent previous bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
state_frame b=state_frame(switch_parent a parent previous) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
packet_live a a parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
packet_live b b parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Eq Before After Live.
destruct(packet_live_rows a a parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live)
as(L & Rows & Clear).
assert(Mem:memory b=memory a)by exact(f_equal (@memory _ _) Eq).
assert(Keep:forall k,List.In k storage_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k).
{ intros k InK;rewrite(f_equal (@globals _ _) Eq : globals b=globals(switch_parent a parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold storage_keys,table_global_keys,rollback_counter_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Keys:forall k,List.In k table_global_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k)
by(intros k I;apply Keep;right;apply in_or_app;now left).
assert(Post:floored_rows b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L).
{ pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & wm & Ptr & Al & Max & _) & _) & _).
refine(rows_heap_step a b hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys;[exact Ptr|cbn;tauto]|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact(f_equal (@memaddrs _ _) Eq)|exact(f_equal (@be _ _) Eq)|intros;now rewrite Mem].
- intros k I;apply Keep;right;apply in_or_app;now right. }
destruct Post as(prior & (rn & State) & Low).
exists prior;split;[exists rn,L;exact State|split;[exact Low|]].
intros hp r P R Reg.
destruct State as(_ & _ & _ & _ & (top & os & fs & wm & Lay) & _ & Ext & Cv).
destruct(Cv _ Reg)as(q & J & Addr).
pose proof(proj1(proj1(proj1(Ext top os fs wm Lay))q(in_or_app _ _ _(or_introl J))))as Q.
assert(q=r)by exact(reusable_address_unique b top hp q r Q R Addr);subst q.
intros base len c k Alloc;apply(Clear r J base len c k).
unfold packet_allocations,relocated_segment,gas_cell in *;now rewrite Mem in Alloc.
Qed.
End Qz2300.

Module Qz2301.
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
Import Qzd6b Qz1cba Qz1cc4 Qz1f40 Qz20b9 Qz20fd Qz1f39 Qz1f1f Qz1f41 Qz1f4e Qz22fe Qzd62 Qzdb Qz2a5 Qz1 Qz2bc Qz1714 Qz16f4 Qz1a85 Qz1f52 Qze5 Qz1b09 Qz11f8 Qzd57 Qz260 Qz11fa Qz17 Qz1af8 Qz12f9 Qz1b90 Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1ad8 Qz162 Qz4b.
Open Scope N_scope.
Import Qz22ff Qz1f49 Qz22f7 Qz2016 Qz191d Qz191e Qzefa Qz15e6 Qzf0b.
Lemma packet_storage_meet {F}(start s:state 64 F)parent bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
(forall ws item,cache_placed s ws bs ->cache_locations pl bs msg item ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
apart_from(packet_allocations s parent)item) ->
packet_storage_layout start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder (ws & item & L & Work & PW & Pl & Loc & C & Gap & prior & (rn & State) & Floor)
(other & Live & _ & Clear) Sep.
destruct(intersect_storage s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior other
(ex_intro _ rn(ex_intro _ L State)) Live)as(small & Meet & Spec).
assert(Low:pointer_floor lo small)by(intros p R;exact(Floor p(proj1(proj1(Spec p)R)))).
destruct(registered_replay_rows s bs pl rows n bo arr tx log address builder msg fence first lo small Meet Low)
as(L' & Rows & Only).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & os & fs & wm & Layout) & _ & ExtY & _) & _).
pose proof(proj1(proj1(ExtY top os fs wm Layout)))as Each.
exists ws,item,L';refine(conj Work(conj PW(conj Pl(conj Loc(conj C(conj _(conj Rows(conj (Sep ws item Pl Loc C) _)))))))).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r & I & Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
destruct State as(_ & _ & _ & _ & _ & _ & Ext & Cv).
destruct(Cv _ (proj1(proj1(Spec _)(Only r I))))as(q & J & Eq).
pose proof(proj1(proj1(proj1(Ext top os fs wm Layout))q(in_or_app _ _ _(or_introl J))))as Q.
pose proof(proj1(Each r(in_or_app _ _ _(or_introl I))))as R.
assert(q=r)by exact(reusable_address_unique s top top q r Q R Eq);subst q.
apply(Gap b len c k);[do 7 right;exists r;auto|exact S].
- intros r I;exact(Clear top r(proj1 Layout)(proj1(Each r(in_or_app _ _ _(or_introl I))))
(proj2(proj1(Spec _)(Only r I)))).
Qed.
End Qz2301.

Module Qz2302.
Import Qz120d.
Import Qz50 Qz1 Qzd8a Qz7e Qz487 Qz47f.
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
Import Qz5 Qze5 Qz17 Qz39b Qzf0a Qz1ad0 Qz11f8 Qz113c Qz1a55 Qz1218 Qzd62 Qz1f4d Qz1197 Qzdb Qz3 Qz2052 Qz1f4e Qz2053 Qz47a Qz150 Qz1208 Qz34d Qz1b90 Qz1b09 Qz1af8 Qzef9 Qz1a42 Qz1a45 Qz13e8 Qze5f Qz13e7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz21af Qz1f41 Qzd57 Qz151 Qz2bc.
Import Qz204f Qz22f9 Qz22fd Qz22fa Qz1f4f Qz2be Qz1ad9 Qz485.
Import Qz22ff Qz1f52.
Import Qz2300 Qz2301 Qz2016 Qz9fd Qz1f40 Qz1f39 Qz1cc4.
Section Child.
Context {F:Type}(initial head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=fun a=>storage_layout initial a bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb.

Definition storage_incorporation (s:state 64 F):Prop:=
forall child rec parent previous kind message,
startup_stack s child rec ->frame_link s rec parent previous kind message ->kind<>n2w 2 ->
w2n child+280<=w2n parent ->frame_record parent ->reserved_log s bs tx msg fence first parent ->
forall u,state_frame u=state_frame(switch_parent s parent previous) ->
reached finish_body s incorporate_success_call u ->active_child u parent ->has_word u(strlit "child")child ->
mapped u ->G u ->C u ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->reserved_chain u bs tx msg fence first [(parent,previous)] ->
full_packet u parent previous ->log_above u parent fence ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->
forall c,evaluate(incorporate_success_call,u)=(None,c) ->
forall ws item,cache_placed u ws bs ->cache_locations pl bs msg item ->
cache_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first ->
~apart_from(packet_allocations u parent)item ->C c.

Theorem storage_message_entry (s t:state 64 F) result:
mapped s ->G s ->C s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(function_body guestFn_finish_child,s)=(Some result,t) ->
(forall rec parent,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->memory s rec=panSem.Word parent ->
packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)) ->
storage_incorporation s ->C t.
Proof.
intros M Gs Cs BL LT Pl Bo (Joint & child & rec & parent & previous & kind & message & Stack & Link & Kind &
Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & Floor & Rlog) Flow Run Live Merge.
refine(storage_message_arms head s t child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop initial address kb
M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo Chain Pk Logs Floor Flow Run BL LT Cs _).
intros u Frame At Ev Ki Ch Ms Mu Gu Lu Iu Bu Cu Pu Fu p v o Which Site Arm Ok.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Byte:be u=be s)by exact(f_equal (@be _ _) Frame).
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(storage_failed_arm initial s u v child parent previous o bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
BL LT Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu Zero ltac:(now rewrite Mem,Dom,Byte) Lu Arm Ok).
- unfold returned_message_arm in Arm,Site.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & End).
pose proof(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)as LogsU.
assert(Lc:C c).
{ destruct(classic(C c))as[Done|Bad];[exact Done|].
pose proof(switch_packet_live s u parent previous bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(w2n packet+96) Frame BL LT (Live rec parent (proj1(proj2 Stack)) (proj1 Link)))as Safe.
assert(Layout:packet_storage_layout initial u parent bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb).
{ refine(packet_storage_meet initial u parent bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Lu Safe _).
intros ws item Placed Loc Prefix;apply NNPP;intro Conflict;apply Bad.
exact(Merge child rec parent previous kind message Stack Link Kind Above Fr Rlog u Frame
(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _)) Ev Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU c Succ ws item Placed Loc Prefix Conflict). }
exact(storage_success initial u c child parent previous bs pl rows n bo arr tx log buf address msg fence first
(w2n packet+96) kb Mu Fr Above Ch Iu Cu Pu LogsU Fu LT Layout Succ). }
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu LogsU Fu)as Sites.
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(ZeroC:gas_cell c parent 216=Word(n2w 0))by(rewrite Fields by(unfold success_parent_fields;cbn;tauto);exact Zero).
exact(storage_message_result initial bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb BL LT
c v cleanup_result parent previous o (or_intror eq_refl) (mapped_preserved _ _ _ _ Succ Mu) Fr Ic ZeroC Lc End Ok).
Qed.
End Child.
End Qz2302.

Module Qz2303.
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
Section StorageFinish.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=storage_layout start (F:=F).
Let Layout := (fun x=>C x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb).
Definition storage_parent_fields (x:state 64 F):Prop:=
forall child rec parent previous kind message rest,
current_chain x child rec ((parent,previous)::rest) ->
frame_link x rec parent previous kind message ->kind<>n2w 2 ->
child_message_links x parent msg /\holds(suspended_output parent rec)(memory x) /\
reserved_log x bs tx msg fence first parent.

Definition storage_child_exit (x y:state 64 F):Prop:=
forall ep en z result,evaluate(epilogue_call,x)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select x child_arm ep ->
evaluate(child_arm,ep)=(None,y) ->state_frame en=state_frame ep ->reached child_arm ep Qz34d.finish_body en ->
mapped en ->G en ->Layout en ->epilogue_protected x en ->
((exists rv,result=panSem.Return rv /\state_frame y=state_frame z) \/
(exists exn,result=Exception(strlit "EvmErr")exn /\exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u)) ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
Layout z \/
(storage_parent_fields x /\
(forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->gas_cell en ptr 16=panSem.Word(n2w 2) ->Layout z) /\
(beacon_message_entry bs pl rows n bo arr tx log buf msg fence first en ->
(exists child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) /\parked_cache_overlap x parent msg) ->
storage_incorporation start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb en)).

Theorem storage_finish (x y:state 64 F):
mapped x ->G x ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->has_word x(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,x)=(None,y) ->~has_word y(strlit "go")(n2w 0) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(exists pre,state_frame x=state_frame(dec_clock pre) /\clock x<=clock pre /\
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre /\
banked_buffer_head start pre /\
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre)) ->
driver_stack_placed y ->Layout x ->storage_child_exit x y ->Layout y.
Proof.
intros M Gx Lx Fit Before After Low Addr Done Run Go Pl Bo (pre & X & Cut & Sep & Buffer & Joint) Stack Cx Child.
destruct(finish_branches_root x y Done Run)as(ep & _ & Epi & [(Stop & _)|(Test & At & Arm)]);[contradiction|].
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(storage_epilogue start x ep bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
M Low Before After Addr Epi High Pass Pres Cx)as(Ce & ws & item & Old & New & Loc).
pose proof(mapped_preserved _ _ _ _ Epi M)as Me.
destruct(beacon_child_exit ep y Me Arm)as(en & z & Same & Visit & Exit).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Same;exact Me).
pose proof(epilogue_trans x ep en High(epilogue_frame ep en Same))as Hentry.
assert(Move:forall a b:state 64 F,state_frame b=state_frame a ->Layout a ->Layout b).
{ intros a b;apply(storage_layout_frame start a b bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After). }
assert(Cen:Layout en)by exact(Move ep en Same Ce).
assert(Body:forall result,
((exists rv,result=panSem.Return rv /\state_frame y=state_frame z) \/
(exists exn,result=Exception(strlit "EvmErr")exn /\exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u)) ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->Layout z).
{ intros result Flow Eval.
destruct(Child ep en z result Epi Test At Arm Same Visit Men Gen Cen Hentry Flow Eval)as[Direct|(Fields & Create & Msg)];[exact Direct|].
pose proof(selected_buffer start pre x X Cut Buffer)as Bank.
destruct(separated_selection start start pre x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
X Bank Sep)as(Head & _ & All).
assert(Saved:saved_head_fields bs pl rows n bo arr tx log buf msg fence first x address (w2n packet+96)).
{ split;[exact(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) x X Joint)|].
intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields child rec parent prev kind message rest Chain Link Kind)as(L & O & R).
refine(conj L(conj O(conj R _)));intros Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))). }
pose proof(replay_trans x ep en bs tx msg Replay(replay_frame ep en bs tx msg Same))as Ext.
pose proof(runtime_tables_with_packet en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(preserve_reservations_trans x ep en bs tx msg fence first Pres(preserve_reservations_frame ep en bs tx msg fence first Same))as Reservations.
pose proof(undo_words_frame x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:packet_seed bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(group_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) owns b len Lx RT O S). }
destruct(parked_message bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt
(proj1(proj1(proj2 Gen))) ReservedWords (pass_end x ep en log Same Pass) Seed
(saved_head_restore bs pl rows n bo arr tx log buf msg fence first x address (w2n packet+96) Lx Saved))
as[(Entry & Back)|(ptr & Cur & Tag)];[|exact(Create ptr Cur Tag)].
refine(storage_message_entry start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
en z result Men Gen Cen Before After Pl Bo Entry _ Eval _ _).
3:{ intros child rec parent previous kind message St Link Kind Above Fr Rlog u Frame Site Act Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU
c Succ w q Place Where Prefix Conflict.
pose proof(proj1(proj2 St))as Cur.
destruct(Back rec parent Cur (proj1 Link))as((kid & prev & rest & Chain) & Preserved).
assert(BeforeMsg:w2n bs<=w2n msg).
{ pose proof Prefix as(_ & _ & _ & hp & os & fs & wm & (_ & _ & _ & BT & TF & FM & _) & _);lia. }
assert(Bad:parked_cache_overlap x parent msg).
{ exact(overlap_before_switch x ep en u parent previous bs tx msg fence first pl ws item Same Frame Old New Loc BeforeMsg Rlog Cu
(fun b len A=>proj1(Preserved b len A)) w q (proj1 Prefix) Conflict). }
exact(Msg Entry (ex_intro _ kid(ex_intro _ rec(ex_intro _ parent(ex_intro _ prev(ex_intro _ rest(conj Chain Bad))))))
child rec parent previous kind message St Link Kind Above Fr Rlog u Frame Site Act Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU
c Succ w q Place Where Prefix Conflict). }
2:{ intros rec parent Cur Word.
destruct(Back rec parent Cur Word)as((child & prev & rest & Chain) & Preserved).
assert(Reg:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
exact(packet_replay x ep en parent bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)
M ltac:(lia) Addr Low Reg Before After Epi Same (pass_end x ep en log Same Pass) Preserved
(All child rec _ Chain parent prev(or_introl eq_refl))). }
destruct Flow as[(v & E & _)|(v & E & _)];[left|right];exists v;exact E. }
destruct Exit as[(rv & Return & Frame)|(exn & Throw & h & u & H & Catch & U)].
- exact(Move z y Frame (Body _ (or_introl(ex_intro _ rv(conj eq_refl Frame))) Return)).
- pose proof(Body _ (or_intror(ex_intro _ exn(conj eq_refl(ex_intro _ h(ex_intro _ u(conj H(conj Catch U))))))) Throw)as Cz.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact(mapped_preserved _ _ _ _ Throw Men)).
apply(Move u y U).
refine(storage_catch start h u bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After Mh _ Catch(Move z h H Cz)).
destruct Stack as(ev & rec & Fr & Lo & Gap & St).
exists ev,rec;refine(conj Fr(conj Lo(conj Gap _))).
apply(startup_stack_data y u ev rec);[|exact St].
change(memory_globals(state_frame u)=memory_globals(state_frame y));now rewrite U.
Qed.
End StorageFinish.
End Qz2303.

Module Qz2304.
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



Import Qz20b8 Qz1f4f Qz1a6b Qz2303 Qz1f55 Qzf0a Qzdb Qz44c Qz150 Qz46 Qze5 Qz7f Qz2e3 Qzd8a Qz39b Qz1c3f Qz50 Qz5 Qz2032 Qz1218 Qz4b.
Import Qz21e4 Qz21c8.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition parent_ready {F}(x:state 64 F)bs tx msg fence first parent rec:Prop:=
child_message_links x parent msg /\holds(suspended_output parent rec)(memory x) /\
reserved_log x bs tx msg fence first parent.

(* The frame link identifies the immediate caller uniquely. No facts
   about other suspended frames are needed to invoke the return proof. *)



Definition return_parent {F}(s en:state 64 F) child rec parent prev kind message rest:Prop:=
current_chain s child rec ((parent,prev)::rest) /\frame_link s rec parent prev kind message /\
kind<>n2w 0 /\frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\
w2n child+280<=w2n prev /\frame_record parent /\w2n prev+104<=w2n parent /\
active_child en child /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
frame_link en rec parent prev kind message.

Lemma selected_parent {F}(start x ep s:state 64 F):
banked_buffer_head start x ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame s=state_frame ep ->epilogue_protected x s ->
exists child rec parent prev kind message rest,return_parent x s child rec parent prev kind message rest.
Proof.
intros(child & rec & tail & root & stack & Ex & N & Ch & Launch & Pk & ActiveBuf & fp & Fm & Buf)
Test Same Protection.
pose proof Protection as(Hi & Keys & _).
pose proof Ex as((Act & Cur & (ew & Empty) & Pl) & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi & _)).
unfold active_child in Act,Act1;rewrite Act in Act1;injection Act1 as <-;rewrite Cur in Cur1;injection Cur1 as <-.
assert(Keys4:forall k,List.In k [strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals s)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Cs:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Ce:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(
change(FLOOKUP(globals(state_frame ep))(strlit "cur_cont")=Some(ValWord rec));rewrite <-Same;exact Cs).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_ & End & _);lia).
assert(R:forall i,i<=104 ->gas_cell s rec i=gas_cell x rec i).
{ intros i L;unfold gas_cell;apply Hi;change(w2n heap_limit)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite frame_slot_offset by lia;lia. }
assert(Nz:gas_cell x rec 16<>panSem.Word(n2w 0)).
{ unfold kind_test in Test;cbn[eval]in Test.
destruct(eval ep (gas_load(strlit "cur_cont")16)) as [[[tag]| | ]|] eqn:L;try discriminate Test.
pose proof(read_cell_word _ _ _ _ (gas_address_eval ep _ rec 16 Ce) L)as E.
change(gas_cell(state_frame ep)rec 16=panSem.Word tag)in E;rewrite <-Same in E.
change(gas_cell s rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as <-;discriminate Test. }
destruct(parked_link_parent2 x root stack child rec tail N Ch Pk Nz)
as(parent & prev & kind & message & rest & -> & Link & Nk & Fc & Ord & Gap & Fp & Gp & Bank).
exists child,rec,parent,prev,kind,message,rest.
refine(conj(conj Act(conj Cur Ch))(conj Link(conj Nk(conj Fc(conj Rlo(conj Ord(conj Gap(conj Fp(conj Gp _))))))))).
split;[unfold active_child;rewrite Keys by(cbn;tauto);exact Act|split;[exact Cs|]].
unfold frame_link;rewrite !R by lia;rewrite Hi by exact Rlo;exact Link.
Qed.

Lemma parent_at_head {F}(s x en:state 64 F) child rec parent prev kind message rest:
state_frame x=state_frame s ->return_parent x en child rec parent prev kind message rest ->
return_parent s en child rec parent prev kind message rest.
Proof.
intros Frame ((Ev & Cur & Chain) & Link & More).
pose proof(f_equal (@memory _ _)Frame:memory x=memory s)as Mem.
rewrite(f_equal (@globals _ _)Frame:globals x=globals s)in Ev,Cur.
split;[exact(conj Ev(conj Cur(spill_chain_memory x s _ _ _ (eq_sym Mem) Chain)))|].
unfold frame_link,gas_cell in Link;rewrite Mem in Link;exact(conj Link More).
Qed.

Lemma restored_target (s x en:state 64 HostMemory.HostMemory) parent tx msg bs:
state_frame x=state_frame s ->frame_record parent ->epilogue_protected x en ->
call_records s en tx msg ->target_location s parent msg bs ->target_location en parent msg bs.
Proof.
intros Frame (Low & Roof & _) (High & _) (Root & _) (pm & addr & Slot & Field & Key & Where).
assert(Keep:forall p,w2n parent<=w2n p ->memory en p=memory s p).
{ intros p P;rewrite High;[exact(f_equal(fun z=>memory z p)Frame)|change(w2n heap_limit)with scratchStart;lia]. }
exists pm,addr;split;[|split;[|exact(conj Key Where)]].
- unfold gas_cell;rewrite Keep;[exact Slot|].
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia.
- destruct Where as[->|Top];[now rewrite Root|].
unfold gas_cell;rewrite Keep by lia;exact Field.
Qed.
End Qz2304.

Module Qz2305.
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
Import Qz2217 Qz1f4e Qz1af6 Qzdb Qz1afe Qz1af9 Qz1 Qz1ab6 Qz1ac6 Qz1afa Qz2bc Qz46 Qze5 Qz1b09 Qz11f8 Qz11fc Qz17 Qz1aff Qz1ae6 Qz1adc Qz1b00 Qz1b03 Qz1af8 Qz843 Qz1c2c Qz1b90 Qz5 Qz1ae7 Qz479 Qz1c8 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

(* The suspended parent's target is above the deletion table and the log
   vector, including when either moves into the heap. *)
Theorem success_target_words {F}(u t:state 64 F) child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(incorporate_success_call,u)=(None,t) ->
forall a,destruct_watch parent a ->memory t a=memory u a.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor Run.
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & _ & Limit & _).
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
set(P:=fun a=>a=(parent+n2w 88)%w \/destruct_watch parent a).
assert(Where:forall a,P a ->w2n a=w2n parent+88 \/w2n a=w2n parent+112 \/w2n parent+280<=w2n a).
{ intros a [->|[->|Hi]];try rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);tauto. }
assert(High:forall a,P a ->w2n parent<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a A;specialize(Where a A);split;[intros i J Eq|intro Eq];subst a.
- destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Log:owned_merge_log u parent P).
{ destruct(Logs u eq_refl hp old fresh warm L)as(l & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a A [(i & J & ->)|Span];specialize(High _ A).
- cbn in J;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- lia. }
assert(Union:repayment_union_sites u P).
{ pose proof(pair_owned u parent previous(full_pair u parent previous Pk))as Own0.
destruct Pk as(tab & kk & nn & oo & cc & sz & st & Htab & _).
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold gas_cell in Htab;now rewrite Htab).
assert(D0:Qz1afe.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(owned_sites_from_loop u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(owned_packet_parts u u parent Own0 eq_refl eq_refl (fun _ A=>A))as(Own & keys & nodes & ord & cap & size & stride & R & Order).
split;[exact Own|split;[exact(refund_obligation2 u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R |- *;intros ns Ns Lo a A.
exact(pop_reserved_clear u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride R ns Ns Lo a A). }
intros en dst src At D S;right;right;right.
destruct(deletion_destination u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(D0 caller Call Dom2)as(Field & keys & nodes & ord & cap & size & stride & R & Order & Keep & _).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite <-Etab;unfold load_table;now rewrite Field).
rewrite E in D |- *;rewrite Etab in R,Order,Keep.
destruct(union_entry_floor u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop & Ptr' & Lo & Hi).
assert(Re:deletion_ready en tab keys nodes ord cap size stride).
{ refine(bounded_deletion_frame u en tab keys nodes ord cap size stride R(reached_domain _ _ _ _ At)_ _).
- intros low(h & H & B & _);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists keys,nodes,ord,cap,size,stride;split;[exact Re|].
intros a A;specialize(High _ A).
destruct Order as(Floor0 & O & N & Kt & Tab).
split;[change(w2n heap_limit)with scratchStart;lia|unfold table_apart,seg_apart;lia]. }
intros a W.
exact(success_call_owned_log_frame u t parent child hp P Mu Fr Above (proj1(proj1 I)) Ch Ptr Limit
(fun p H=>or_intror(High p H)) (or_introl eq_refl) Away Log Union Run a (or_intror W)).
Qed.
End Qz2305.

Module Qz2306.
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
Import Qzed7 Qz2217 Qz4f8 Qzdb Qz3 Qz485 Qz95e Qz120d Qz2be Qze5 Qz11f4 Qz4f4 Qzf21 Qzd8a Qz11f8 Qz45b Qz7 Qz17 Qz1210 Qz961 Qz487 Qzf20 Qzedb Qz47f Qz1211 Qz1c51 Qzef9 Qz7e Qz1c50 Qzed3 Qz5 Qz1216 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma watch_position ev a:frame_record ev ->destruct_watch ev a ->
w2n ev<=w2n a /\(forall i,i<=232 ->i<>112 ->a<>(ev+n2w i)%w).
Proof.
intros Fr Where.
assert(Offset:w2n a=w2n ev+112 \/w2n ev+280<=w2n a).
{ destruct Where as[->|Hi];[left;apply frame_offset;[exact Fr|lia]|now right]. }
split;[lia|intros i I Ne Eq;apply(f_equal w2n)in Eq;rewrite (frame_offset ev i Fr ltac:(lia)) in Eq;lia].
Qed.

Lemma push_target {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall a,destruct_watch ev a ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
intros a Watch;destruct(watch_position ev a Fr Watch)as(Above & Off).
assert(Free:away_stack_fields ev a)by(intros i I;apply Off;cbn in I;lia).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run);[right;lia|apply Free;cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) a ltac:(lia) Free).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma discard_push_target {F}(s t:state 64 F)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,destruct_watch ev a ->memory t a=memory s a.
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
exact(push_target en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(push_target en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Lemma retdata_target {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
forall a,destruct_watch ev a ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
intros a Watch;destruct(watch_position ev a Fr Watch)as(Above & Off).
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Off;cbn in J;lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(retdata_parent_read s ev 216 (n2w 0) M Fr Ev ltac:(cbn;auto) Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(fresh_message_retdata s t ev hp len (n2w 0) (proj1 M) Ev Ptr ltac:(lia) Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(_ & Room & _ & _ & _ & Keep).
apply Keep;[right;change(w2n heap_limit<=w2n ev)in Low;lia|exact Sep].
Qed.

Theorem message_result_target {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,destruct_watch ev a ->memory t a=memory s a.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) E Flow)as(u & SetData & Push).
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I (or_introl V) SetData)as(Iu & Vu).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
intros a W;rewrite <-(retdata_target s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData a W).
destruct Q as[->| ->];[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
eapply(discard_push_target u t _ ev rec r Mu Fr (proj1 Iu));eassumption.
Qed.
End Qz2306.

Module Qz2307.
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
Import Qz21e4 Qz21e8 Qzd62 Qzdb Qz485 Qz95e Qz120c Qz120d Qz2be Qze5 Qz11f4 Qz11f8 Qz45f Qz17 Qz1210 Qz487 Qzed4 Qz47f Qz1211 Qz1c50 Qzd6c Qz5 Qz13e9 Qz162 Qz1216 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Records.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let Tables:=fun s:state 64 F=>runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first.

Definition record_room (s:state 64 F):Prop:=exists hp,heap_ptr_at s hp /\w2n hp<=scratchStart /\
w2n msg+176<=w2n hp /\w2n tx+72<=w2n hp.

End Records.

Section Low.
Context {F:Type}(tx msg:word 64).
Lemma low_return_records (s t:state 64 F):
record_room tx msg s ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
call_records s t tx msg /\record_room tx msg t.
Proof.
intros(hp & H & Max & Msg & Tx) D B K W.
assert(P:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite K;exact H).
split;[|exists hp;auto].
refine(records_from_words s t tx msg hp hp H P (N.le_refl _) D B _).
intros p I;apply W.
exact(N.le_trans _ _ _ (record_word_bound s tx msg hp H ltac:(lia) ltac:(lia) p I)Max).
Qed.

End Low.

Section Result.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let Tables:=fun s:state 64 F=>runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first.

Lemma tables_room (s:state 64 F):Tables s ->record_room tx msg s.
Proof.
intros(hp & o & f & w & H & _ & Max & _ & T & Fm & L & A & _).
exists hp;split;[exact H|split;[exact Max|split;lia]].
Qed.

Lemma retdata_records (s t:state 64 F) ev rec:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
call_records s t tx msg.
Proof.
intros M Fr Ix Zero Run.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1(proj2 Ix)))as(h & o & f & w & H & _ & Max & _ & T & Fm & L & A & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
refine(records_from_words s t tx msg hp top Ptr Hst (proj1 Span) D B _).
intros a WordAt.
pose proof(record_word_bound s tx msg hp Ptr ltac:(lia) ltac:(lia) a WordAt)as Bound.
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

Theorem result_records (s t:state 64 F) p ev rec r:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->call_records s t tx msg /\record_room tx msg t.
Proof.
intros Q M Fr Ix Zero Run Flow.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
pose proof(retdata_records s u ev rec M Fr Ix Zero SetData)as GU.
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
destruct(low_return_records tx msg u t (tables_room u (proj1(proj1(proj2 Iu)))) D B ltac:(apply Keys;cbn;tauto) Low)as(K & R).
exact(conj(call_records_trans s u t tx msg GU K)R).
Qed.
End Result.
End Qz2307.

Module Qz2308.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz21e4 Qz21e8 Qz1f4d Qzd62 Qzefc Qzf0a Qz3 Qz2a5 Qz1 Qz2bc Qz46 Qze5 Qz11f8 Qz11fc Qz11fa Qz17 Qz1c2f Qz1ae6 Qz1adc Qz10 Qz1adf Qzefa Qz170c Qzd6c Qz5 Qz67b Qzc Qz6b0 Qz1ae7 Qz1ad9 Qz1ad8 Qz479 Qz162 Qzd66 Qz889.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate guest_table.

(* Rollback may truncate either warm row. The transaction marks are
   entirely within the part of the layout shared by both return paths. *)
Lemma cold_record_word {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns:
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
forall p,record_word s tx msg p ->lookup_layout_cell bs tx msg (old++fresh) p.
Proof.
intros(H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Gr & ND & Bounds)
p [->|(spec & Kind & [->|(h & r & b & len & Ptr & Slot & Tr & Seg & Cell)])].
- right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;left;unfold contained_word;destruct Kind as[->| ->];cbn[record_offset];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Gr q (in_or_app _ _ _ (or_introl I))))as Ready.
pose proof(reusable_address_unique s h hp r q (proj1 Tr) Ready Same)as Id;subst q.
right;right;right;exists r,b,len;auto.
Qed.

Lemma rollback_records {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage ret:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
call_records s t tx msg.
Proof.
intros M Ch Fr Access Links Tables Run.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(source_work_total statement_steps (function_body guestFn_rollback_child_access)s)as(k & Debit).
destruct(owned_access_rollback s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Debit)
as(_ & _ & _ & _ & hp & o & f & Initial & Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Ptr:heap_ptr_at t hp).
{ assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ s t _ (proj1 M) Run);vm_compute;reflexivity. }
unfold heap_ptr_at;rewrite Keys;exact(proj1 Initial). }
refine(records_from_words s t tx msg hp hp (proj1 Initial) Ptr (N.le_refl _) D B _).
intros p W;apply Cold;exact(cold_record_word s bs tx msg fence first hp o f _ O Initial p W).
Qed.

Theorem success_records {F}(s t:state 64 F) child parent previous bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
(forall hp old fresh warm,indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence in
owned_merge_log s parent P /\repayment_union_sites s P) ->
evaluate(incorporate_success_call,s)=(None,t) ->
call_records s t tx msg.
Proof.
intros builder M Fr Gap Ch (Stack & Handles) Sites E.
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp & old & fresh & warm & L).
destruct(Sites hp old fresh warm L)as(Own & Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
destruct(success_heap_growth s t hp M Ptr Al Limit E)as(top & P & A & Span).
pose proof(success_layout_away s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a [B|B];[exact(parent_log_band s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(success_call_owned_log_frame s t parent child hp R M Fr Gap (proj1 Stack) Ch Ptr Limit Band (or_introl(or_intror eq_refl)) Away Own Union E)as All.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
refine(records_from_words s t tx msg hp top Ptr P (proj1 Span) D B _).
intros p W;apply All;left;left;left.
pose proof(cold_record_word s bs tx msg fence first hp old fresh warm
(message_table_regions bs pl rows n bo arr tx log builder fence first) Layout p W)as Cell.
destruct Cell as[X|[X|[X|(r & b & len & I & Seg & C)]]];[now left|right;now left|right;right;now left|].
do 3 right;exists r,b,len;split;[apply in_or_app;now left|auto].
Qed.
End Qz2308.

Module Qz2309.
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
Import Qz2217 Qz2306 Qz21e4 Qz2307 Qz2308 Qzd62 Qzefc Qzf0a Qz47e Qzdb Qz3 Qz485 Qz1ac8 Qz1 Qzf16 Qz120d Qz46 Qze5 Qzd8a Qz113c Qz11f8 Qz1ad0 Qz17 Qzed4 Qz47f Qz10 Qz1161 Qzd6c Qz5 Qzc Qz1ad4 Qze1d Qz1216.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Lemma rollback_call_records {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first child bound account storage:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->call_records s t tx msg.
Proof.
intros M Ch Fr Access Links Call L.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
refine(call_records_trans s en (set_locals(locals s)last) tx msg(call_records_frame s en tx msg eq_refl) _).
refine(call_records_trans en last (set_locals(locals s)last) tx msg _ (call_records_frame last (set_locals(locals s)last) tx msg eq_refl)).
exact(rollback_records en last bs pl rows n bo arr tx log builder msg fence first child bound account storage ret M Name Fr
(child_access_rows_frame s en bound child account storage eq_refl Access) Links (runtime_tables_data s en _ _ _ _ _ _ _ _ _ _ _ _ L eq_refl eq_refl eq_refl) Body).
Qed.

Theorem failed_arm_records {F}(s u t:state 64 F) child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->call_records u t tx msg /\record_room tx msg t /\
(forall p,destruct_watch parent p ->memory t p=memory u p).
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Zero View Run Flow.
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
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(rollback_call_records u a bs pl rows n bo arr tx log builder msg fence first child bound x y
M Name Fc Ru (child_message_links_frame s u child msg Mem Links) Roll (proj1(proj1(proj2 Active))))as Ka.
destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
assert(Kc:call_records a c tx msg).
{ refine(proj1(low_return_records tx msg a c
(tables_room bs pl rows n bo arr tx log builder msg fence first a (proj1(proj1(proj2 Ia)))) D B
(failed_accounting_key a c None _ (proj1 Ma) Account) _)).
intros p L;apply(failed_accounting_frame a c parent None(proj1 Ma)Act Account).
intros i I;apply scratch_frame_slot_disjoint;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia]. }
destruct(result_records bs pl rows n bo arr tx log builder msg fence first
c t failed_message_result parent previous r (or_introl eq_refl) Mc Fr Ic FC End Flow)as(Kt & Room).
refine(conj(call_records_trans u a t tx msg Ka(call_records_trans a c t tx msg Kc Kt))(conj Room _)).
intros p Watch;destruct(watch_position parent p Fr Watch)as(Above & Off).
rewrite(message_result_target c t failed_message_result parent previous r bs pl rows n bo arr tx log builder msg fence first (or_introl eq_refl) Mc Fr Ic FC End Flow p Watch).
rewrite(failed_accounting_frame a c parent None (proj1 Ma) Act Account p).
- rewrite High;[now rewrite Mem|pose proof(proj1 Fr);lia].
- intros i I;apply Off;unfold accounting_slots in I;cbn in I;lia.
Qed.
End Qz2309.

Module Qz230a.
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




Import Qz2217 Qz2306 Qz21e4 Qz2307 Qz21af Qz485 Qz2f5 Qz2a5 Qz1 Qz352 Qz151 Qz2be Qz2bc Qz46 Qze5 Qz2bf Qz2b8 Qzd8a Qz47d Qz17 Qz487 Qz47f Qz7e Qz5 Qz47c Qz11f1 Qz2b7 Qz131.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Dispatch.
Context {F:Type}(base:state 64 F)(tx msg parent:word 64).
Let Good:=fun s=>call_records base s tx msg /\record_room tx msg s /\
(forall p,destruct_watch parent p ->memory s p=memory base p).

Lemma records_low_step (s t:state 64 F):
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall p,w2n p+8<=scratchStart ->memory t p=memory s p) ->
(forall p,destruct_watch parent p ->memory t p=memory s p) ->Good s ->Good t.
Proof.
intros D B K W High (Known & Room & Old).
destruct(low_return_records tx msg s t Room D B (K _ (or_intror(or_introl eq_refl))) W)as(Step & New).
refine(conj(call_records_trans base s t tx msg Known Step)(conj New _)).
intros p Wp;rewrite(High p Wp);exact(Old p Wp).
Qed.

Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma records_copy(s t:state 64 F):
frame_record parent ->mapped s ->(w2n parent)+32<dimword 64 ->selected_output_range s scratchStart (w2n parent) ->
evaluate(cleanup_copy,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(selected_copy_frame s t scratchStart (w2n parent)(proj1 M) End Range Run)as K.
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))copy_registered _ Kk) s t _ (proj1 M) Run). }
eapply records_low_step;[exact Dom|exact Be|exact Keys|intros;apply K;now left| |exact Gi].
intros p W;apply K;right;exact(proj1(watch_position parent p Fr W)).
Qed.
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.
Lemma records_release(s t:state 64 F) r:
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
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_registered _ Kk) s t _ (proj1 M) Run). }

eapply records_low_step;[exact Dom|exact Be|exact Keys|intros;apply HK;lia| |exact Gi].
intros p [->|Hi];apply HK;[rewrite Off by lia;lia|lia].
Qed.
Lemma records_before_release root(start s t:state 64 F) kind r:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart (w2n parent))) ->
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
(o=None ->selected_output_range u scratchStart (w2n parent))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms failed_message_arm u o (or_introl eq_refl)Arm Pick OK)|apply(Arms returned_message_arm u o (or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u (Some q) Pick Flow)).

- destruct(Transfer u None Pick (or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(records_copy u t Fr
(mapped_preserved _ _ _ _ Pick M) End (Imp eq_refl) Run Gu).
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run).
Qed.


Theorem records_message_dispatch root(start s t:state 64 F) kind r:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record parent ->active_child s parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart (w2n parent))) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>records_before_release root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(records_release u t _
Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.



End Dispatch.
End Qz230a.

Module Qz230b.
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
Import Qz2217 Qz2305 Qz2306 Qz352 Qzd8a Qz21e4 Qz2309 Qz2052 Qz1a55 Qz204f Qz230a Qz2307 Qz2308 Qz1f4d Qz1f4e Qz13e7 Qzd62 Qzdb Qz3 Qz485 Qz120d Qz34d Qz2be Qz2bc Qz1b09 Qz113c Qz11f8 Qz17 Qz1208 Qz2053 Qz47a Qz487 Qz1af8 Qz13e8 Qz1b90 Qz5 Qze5f Qz1197 Qz1ad9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem message_entry_records {F}(head s t:state 64 F) result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(function_body guestFn_finish_child,s)=(Some result,t) ->
call_records s t tx msg /\
(forall p,active_child t p ->forall a,destruct_watch p a ->memory t a=memory s a).
Proof.
intros builder G M Gs Pl Bo (Joint & child & rec & parent & previous & kind & message & Stack & Link & Kind &
Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & Floor & Rlog) Flow Run.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words s t child rec parent previous kind message result OK (proj1(proj2 Stack))(proj1 Stack) Link Kind Run)
as(u & last & At & Ev & Cur & Ch & Ki & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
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
{ eapply reserved_chain_frame;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu (parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu)as Sites.
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Ku:call_records s u tx msg).
{ pose proof(tables_room bs pl rows n bo arr tx log builder msg fence first s (proj1(proj1(proj1 Joint))))as Room.
refine(proj1(low_return_records tx msg s u Room Dom Byte _ _)).
- apply Keys;unfold catalog_opcode_keys,table_global_keys;cbn;tauto.
- intros;now rewrite Mem. }
assert(Post:call_records s last tx msg /\record_room tx msg last /\
(forall p,destruct_watch parent p ->memory last p=memory s p)).
2:{ destruct Post as(K & _ & Hi).
split;[exact(call_records_trans s last t tx msg K(call_records_frame last t tx msg(eq_sym End)))|].
intros q A a W;unfold active_child in A.
rewrite <-(f_equal globals End:globals last=globals t),(proj1(finish_dispatch_globals u last _ (proj1 Mu) Dispatch)),Ev in A;injection A as <-.
rewrite <-(f_equal (@memory _ _) End:memory last=memory t);exact(Hi a W). }
refine(records_message_dispatch s tx msg parent finish_body s u last kind result Mu Ki Kind At Fr Ev
ltac:(change(dimword 64)with 18446744073709551616;lia) _ Flow Dispatch).
intros p v o Which Site Arm Ok.
split.
2:{ intro Eq;subst o;exact(beacon_output_range head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- destruct(failed_arm_records s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu Zero View Arm Ok)as(Kv & Rv & Hv).
refine(conj(call_records_trans s u v tx msg Ku Kv)(conj Rv _)).
intros a W;now rewrite(Hv a W),Mem.
- unfold returned_message_arm in Arm.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
pose proof(success_records u c child parent previous bs pl rows n bo arr tx log buf msg fence first Mu Fr Above Ch Iu Sites Succ)as Kc.
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(ZeroC:gas_cell c parent 216=Word(n2w 0))by(rewrite Fields by(unfold success_parent_fields;cbn;tauto);exact Zero).
destruct(result_records bs pl rows n bo arr tx log builder msg fence first
c v cleanup_result parent previous o (or_intror eq_refl) (mapped_preserved _ _ _ _ Succ Mu) Fr Ic ZeroC Tail Ok)as(Kv & Rv).
refine(conj(call_records_trans s u v tx msg Ku (call_records_trans u c v tx msg Kc Kv))(conj Rv _)).
intros a W.
rewrite(message_result_target c v cleanup_result parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_intror eq_refl) (mapped_preserved _ _ _ _ Succ Mu) Fr Ic ZeroC Tail Ok a W).
rewrite(success_target_words u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu (parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Succ a W).
now rewrite Mem.
Qed.
End Qz230b.

Module Qz230c.
Import Qz2304 Qz2218 Qz21c8 Qz2053 Qz352 Qzd8a.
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
Import Qz21e4 Qz1924 Qz1a7d Qz1979 Qz230b Qz2064 Qz2063 Qz1a55 Qz204f Qz22f6 Qz1a59 Qz1a6b Qz2303 Qz1f42 Qz1a57 Qz1f55 Qzd62 Qzdb Qz454 Qz34d Qz25f Qz1c5 Qz31c Qzd57 Qz1ad0 Qz17 Qz2ff Qz7e Qz50 Qzf0b Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64).
(* Both losses are observed on the very same finish_child invocation.
   A message return with the three parent fields keeps the links and
   restores the target of the suspended parent. *)





End Pop.
End Qz230c.

Module Qz230d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qz2304 Qz21c8 Qz2218 Qz230c Qz1f42 Qz1c3f Qz20b8 Qzf0a Qz50 Qz2e3 Qz2cd Qzdb Qz1100 Qz84d Qz2c4 Qzf43 Qz1c5 Qzf Qz1c6 Qzd8a.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Each child continuation saves the output window of the next frame up.
   Match adjacent entries, so the record and caller cannot come from
   different levels of the stack. *)
Fixpoint saved_pairs (rec:word 64)(tail:list(word 64*word 64)):list(word 64*word 64):=
match tail with
| []=>[]
| (p,r)::rest=>(rec,p)::saved_pairs r rest
end.

Definition parked_edge (s:S) rec p:Prop:=
exists ev top tail,current_chain s ev top tail /\List.In(rec,p)(saved_pairs top tail).

Section Saved.
Context (bs tx msg fence first:word 64).
Definition saved_callers (s:S):Prop:=
forall rec p,parked_edge s rec p ->
parent_ready s bs tx msg fence first p rec /\target_location s p msg bs.

Lemma seed_saved_callers head n:reflected_potential 1 head=Some n ->
saved_callers(dec_clock(initial_frames head)).
Proof.
intros Meter rec p(ev & top & tail & (A & B & Ch) & Edge).
destruct(singleton_meter_structure head n Meter)as(e & r & E & R & Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root(dec_clock(initial_frames head))e r Tag))as Eq.
injection Eq as ->;exfalso;exact Edge.
Qed.

Lemma saved_frame s t:state_frame t=state_frame s ->saved_callers s ->saved_callers t.
Proof.
intros Frame Keep rec p(ev & top & tail & Chain & Edge).
destruct Chain as(A & B & Ch).
pose proof(f_equal (@memory _ _)Frame:memory t=memory s)as M.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
assert(C:current_chain s ev top tail)by exact(conj A(conj B(spill_chain_memory t s _ _ _ (eq_sym M) Ch))).
destruct(Keep rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj C Edge)))))as((L & Out & Res) & Target).
split.
- split;[exact(child_message_links_frame s t p msg M L)|split;[now rewrite M|exact(reserved_log_transfer s t _ _ _ _ _ _ Frame Res)]].
- unfold target_location,gas_cell;rewrite M;exact Target.
Qed.

Definition saved_loss (head:S) (Filter:S->S->Prop) cut (C G:S->Prop):Prop:=
exists x y rec p,Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
located_target (dec_clock x) msg bs /\remaining_links (dec_clock x) tx /\
saved_callers(dec_clock x) /\Filter (dec_clock x) y /\parked_edge y rec p /\
~(parent_ready y bs tx msg fence first p rec /\target_location y p msg bs).

Lemma saved_failure y:~saved_callers(dec_clock y) ->
exists rec p,parked_edge y rec p /\
~(parent_ready y bs tx msg fence first p rec /\target_location y p msg bs).
Proof.
intros Bad;apply NNPP;intro None;apply Bad;apply(saved_frame y(dec_clock y)eq_refl).
intros rec p E;apply NNPP;intro Lost;apply None;now exists rec,p.
Qed.



End Saved.
End Qz230d.

Module Qz230e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qz230d Qz2304 Qz21c8 Qz1f4f Qz1a59 Qzf0a Qzdb Qz39b Qz1218 Qz1b09 Qz13a3 Qze5 Qz46 Qzf61 Qz843 Qz2e3 Qz2cd Qz1b08.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma saved_position root stack ev top tail rec p:
nested_frames root stack ((ev,top)::tail) ->List.In(rec,p)(saved_pairs top tail) ->
exists prev,List.In(p,prev)tail /\w2n prev+104<=w2n p /\w2n rec+104<=w2n p /\
(rec=top \/w2n ev+280<=w2n rec).
Proof.
revert ev top stack;induction tail as[|(q,r) rest IH];intros ev top stack Nest Edge;[contradiction|].
inversion Nest as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
destruct Edge as[E|More].
- injection E as <- <-;exists r;split;[now left|].
inversion Sub;subst. all:split;[assumption|split;[lia|now left]].
- destruct(IH q r stack0 Sub More)as(prev & InP & Fit & Bound & Pos).
destruct(nested_frame_geometry _ _ _ Sub)as((_ & Floor & _) & _).
exists prev;split;[now right|];split;[exact Fit|split;[exact Bound|right;destruct Pos;subst;lia]].
Qed.

(* The log vector may move into the heap. Its header stays above the
   active frame, so we can recover the same reservation at the exit. *)
Lemma parked_log_frame (s t:S) ev p prev bs tx msg fence first:
above_active_frame s t ev ->frame_record p ->w2n ev+280<=w2n prev ->
full_packet s p prev ->preserves_reservations s t bs tx msg fence first ->
reserved_log s bs tx msg fence first p ->reserved_log t bs tx msg fence first p.
Proof.
intros Hi (_ & Roof & _) Gap (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) Pres R.
specialize(Above l L);change(w2n p+280<=2965299200)in Roof.
assert(High:forall b i,w2n prev<=w2n b ->w2n b+i<=w2n p+280 ->gas_cell t b i=gas_cell s b i).
{ intros b i H Bound;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros l' a c Slot Ptr Cap Small Low.
rewrite(High p 88 ltac:(lia)ltac:(lia)),L in Slot;injection Slot as <-.
rewrite(High l 0 ltac:(lia)ltac:(lia))in Ptr;rewrite(High l 16 ltac:(lia)ltac:(lia))in Cap.
destruct(R l a c L Ptr Cap Small Low)as(Fit & owns & Rt & O).
exact(conj Fit(ex_intro _ owns(conj(Pres owns Rt)O))).
Qed.

Theorem saved_dispatch_frame (s t:S) ev top tail root stack bs tx msg fence first:
current_chain s ev top tail ->current_chain t ev top tail ->
nested_frames root stack ((ev,top)::tail) ->tail_full s tail ->
above_active_frame s t ev ->preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(forall p,List.In(top,p)(saved_pairs top tail) ->
holds(suspended_output p top)(memory s) ->holds(suspended_output p top)(memory t)) ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros Cs (At & Bt & Ct) N Full Hi Pres Msg Output Old rec p(e & r & fs & (A & B & Ch) & Edge).
rewrite At in A;injection A as <-;rewrite Bt in B;injection B as <-.
pose proof(chain_determined t ev top _ Ct _ Ch)as Eq;injection Eq as <-.
destruct(Old rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj Cs Edge)))))
as((Links & Out & R) & pm & addr & Slot & Field & Key & Place).
destruct(saved_position root stack ev top tail rec p N Edge)as(prev & I & Fit & Bound & Pos).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Gap & Fr).
pose proof Fr as(_ & Roof & _);change(w2n p+280<=2965299200)in Roof.
assert(P:forall i,i<=216 ->gas_cell t p i=gas_cell s p i).
{ intros i Small;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+ unfold child_message_links,load_table in Links |- *;unfold gas_cell in P,Msg.
rewrite !P by lia;rewrite !Msg by(cbn;tauto);exact Links.
+ split;[|exact(parked_log_frame s t ev p prev bs tx msg fence first Hi Fr Gap (Full p prev I) Pres R)].
destruct Pos as[->|Up];[exact(Output p Edge Out)|].
refine(holds_local _ _ _ _ Out).
intros a [(i & Off & ->)|(i & Off & ->)];apply Hi;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- exists pm,addr;split;[now rewrite P by lia|split;[|exact(conj Key Place)]].
destruct Place as[->|High];[now rewrite Msg by now left|].
unfold gas_cell;rewrite Hi by lia;exact Field.
Qed.
End Qz230e.

Module Qz230f.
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
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import asm.
Import lemmas.
Import Qzf28 Qz11aa Qz11a8 Qz11ac Qzf07 Qz11ab.
Import Qz13d4 Qz13c4 Qz18ff Qz1900 Qz250 Qz1c2 Qzf08 Qzf2b.
Lemma suspended_swap_call {F}(s t:state 64 F)ev rec parent item sp r:
mapped s ->frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->has_word s(strlit "item")item ->gas_cell s ev 16=panSem.Word sp ->w2n item<w2n sp ->
suspended_stack_state s ev rec parent ->evaluate(swap_call,s)=(r,t) ->launch_flow r ->
suspended_stack_state t ev rec parent.
Proof.
intros M Fr Fp Gap Above Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
exact(suspended_swap_return en u ev rec parent (n2w 0) item sp _ M Fr Fp Gap Above eq_refl eq_refl Height ltac:(change(0<w2n sp);lia) Fits Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
Theorem suspended_swap_body {F}(s t:state 64 F)ev rec parent item r:
mapped s ->frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->has_word s(strlit "item")item ->
suspended_stack_state s ev rec parent ->evaluate(function_body guestFn_op_swap,s)=(r,t) ->finish_or_error r ->
suspended_stack_state t ev rec parent.
Proof.
intros M Fr Fp Gap Above Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(suspended_phrase_flow _ s x ev rec parent 1 _ (push_charge_checked _) M Fr Fp Gap Above (proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live)) Charge Flow).
- pose proof(suspended_phrase_flow _ s x ev rec parent 1 _ (push_charge_checked _) M Fr Fp Gap Above (proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live)) Charge Logic.I)as Lx.
pose proof(mapped_preserved _ _ _ _ Charge M)as Mx.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(It:has_word x(strlit "item")item)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Charge);exact Item).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item") with Some(Val(panSem.Word a))=>match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64 (if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;exact Lx.
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(suspended_swap_call x u ev rec parent item sp _ Mx Fr Fp Gap Above It Height Test Lx Swap Flow).
* pose proof(suspended_swap_call x u ev rec parent item sp _ Mx Fr Fp Gap Above It Height Test Lx Swap Logic.I)as Lu.
exact(suspended_phrase_flow swap_end u t ev rec parent 1 r eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Fp Gap Above (proj1 Lu)(proj1(proj2 Lu))(proj2(proj2 Lu)) Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem suspended_swap_dispatch {F} b (s t:state 64 F)ev rec parent r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
suspended_stack_state s ev rec parent ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
suspended_stack_state t ev rec parent.
Proof.
intros Range O M Fr Fp Gap Above Live Run Good;pose proof(swap_byte_route b Range)as L.
unfold Qzf07.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(swap_locals(n2w(b-143)))(dec_clock s)).
assert(A:has_word en(strlit "item")(n2w(b-143)))by(unfold has_word,en,swap_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(function_body guestFn_op_swap,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(swap_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(swap_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(suspended_swap_body en u ev rec parent _ result M Fr Fp Gap Above A Live Body G)as Lu.
exact(stack_state_data u t ev rec parent End Lu).
Qed.

Lemma suspended_dispatch_call {F}(s t:state 64 F)ev rec parent b:
eval s frame_opcode_fetch=Some(ValWord b) ->mapped s ->frame_record ev ->frame_record parent ->
w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
(forall z r,evaluate(dispatcher,dispatch_entry s b)=(r,z) ->finish_or_error r ->suspended_stack_state z ev rec parent) ->
evaluate(frame_dispatch_call,s)=(None,t) ->suspended_stack_state t ev rec parent.
Proof.
intros Fetch M Fr Fp Gap Above Transfer Call;set(en:=dispatch_entry s b)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t b k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(stack_state_data u t ev rec parent (f_equal (@memory_globals _)End)).
exact(suspended_exception entry u ev rec parent err v Mz Fr Fp Gap Above Lz Arg Body).
Qed.
End Qz230f.

Module Qz2310.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzdb Qz3 Qz1402 Qz13fa Qz1bf Qze5 Qz13ff Qz45f Qz17 Qz90 Qz484 Qz5 Qz13d4 Qz13c4 Qz230f Qz18ff.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Import SourceSemantics.

Lemma saved_positioned_call {F}(s t:state 64 F)ev rec parent left_arg right_arg i j sp r:
frame_record parent ->w2n ev+280<=w2n parent ->w2n rec+104<=w2n ev ->mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
suspended_stack_state s ev rec parent ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
suspended_stack_state t ev rec parent.
Proof.
intros Fp Above Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
exact(suspended_swap_return en u ev rec parent i j sp v M Fr Fp Gap Above eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.


Theorem saved_exchange {F} exchange(s t:state 64 F) ev rec parent:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->frame_record ev ->
frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
suspended_stack_state s ev rec parent ->evaluate(frame_dispatch_call,s)=(None,t) ->
suspended_stack_state t ev rec parent.
Proof.
intros Fetch M Fr Fp Gap Above Live Call.
refine(suspended_dispatch_call s t ev rec parent _ Fetch M Fr Fp Gap Above _ Call).
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange))).
intros z r Run Good;destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>suspended_stack_state x ev rec parent) r Route Look eq_refl M
(fun x y=>stack_state_data x y ev rec parent));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
destruct exchange;
[refine(op_exchange_preserves ev rec (fun x=>suspended_stack_state x ev rec parent) _ _ _ _ entry u out M Fr Live Body Flow)|
refine(op_swapn_preserves ev rec (fun x=>suspended_stack_state x ev rec parent) _ _ _ _ entry u out M Fr Live Body Flow)];
first [exact(fun x (w:suspended_stack_state x ev rec parent)=>proj1 w)
|exact(fun x y=>stack_state_data x y ev rec parent)
|exact(fun x y a b i j sp r=>saved_positioned_call x y ev rec parent a b i j sp r Fp Above Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx (St & Bk & Out) E Fw;
exact(suspended_phrase_flow stmt x y ev rec parent fuel rr Checked Mx Fx Fp Gap Above St Bk Out E Fw).
Qed.

Import Qz4b Qz1403 Qz1900 Qz13d4 Qz1402 Qzf2b.
Theorem saved_bank_dispatch {F}(s t:state 64 F)ev rec parent hp b:
extended_bank_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->frame_record parent ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
suspended_stack_state s ev rec parent ->evaluate(frame_dispatch_call,s)=(None,t) ->
suspended_stack_state t ev rec parent.
Proof.
intros Check Fetch M Fr Fp Low Gap Above Hp Max Live Call.
apply Bool.orb_true_iff in Check as[Ext|Sw].
- apply Bool.orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(saved_exchange false s t ev rec parent Fetch M Fr Fp Gap Above Live Call).
+ exact(saved_exchange true s t ev rec parent Fetch M Fr Fp Gap Above Live Call).
- apply Bool.orb_true_iff in Sw as[Range|Test].
+ apply Bool.andb_true_iff in Range as(A & B);apply N.leb_le in A,B.
refine(suspended_dispatch_call s t ev rec parent _ Fetch M Fr Fp Gap Above _ Call).
intros z r E G;exact(suspended_swap_dispatch b (dispatch_entry s(n2w b)) z ev rec parent r
(conj A B) eq_refl M Fr Fp Gap Above Live E G).
+ exact(suspended_placed_byte_frame s t ev rec parent hp b Test Fetch M Fr Fp Low Gap Above Hp Max Live Call).
Qed.
End Qz2310.

Module Qz2311.
Import Qz9ec.
Import Qz250.
Import Qzd57 Qz13a3 Qzd8a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz5 Qz17 Qzd8a Qz2a3 Qz7e Qz1a3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2ff Qz1c2 Qz1c5 Qz51.
Import Parameters.
Import SourceSemantics.

Import Qz1c55 Qzf0b Qz1a51 Qz1915 Qz1911 Qz1bf Qz46 Qz13ce Qz13d6 Qzef9 Qze5 Qzd6b Qzdb Qz162 Qz4b.

Import Qz230d Qz230e Qz2310 Qz13d4 Qz205f Qz2062 Qz1a59 Qz2063 Qz13cd Qz1403 Qz1b66 Qzf2b Qz230f Qz2e3 Qzf61 Qz250 Qz7f Qz5f Qz1bec Qz2cd Qz60f Qz1b08.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma saved_placed_step (start s t:S) bs pl rows n bo arr tx log buf address msg fence first lo k:
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
guest_arenas s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
saved_callers bs tx msg fence first s ->
unplaced_iteration s t k \/saved_callers bs tx msg fence first t.
Proof.
intros M (((B & X) & _) & (P & Rt & Prefix & _) & _) Arena Run Work Saved.
destruct(classic(unplaced_iteration s t k))as[Bad|Clean];[now left|right].
pose proof B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(placed_step_observations s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next & Keep)].
{ exact(False_rect _ (Clean Other)). }
destruct(preserve_driver_chains start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp & _).
destruct(frame_iteration_split s t k(proj1 M)Run Work)as[Finish|(pc & u & b & j & Pc & Fetch & Call & Grade & End & Cost)];[exfalso;apply Clean;now left|].
pose proof(proj1 Next)as(Et & Ct & _).
pose proof Rt as(h & _ & _ & _ & H & A & Max & _ & _ & _ & Msg & Bound & _).
destruct(extended_bank_byte(w2n b))eqn:Cb.
2:{ exfalso;apply Clean;right;exists pc,b;auto. }
set(en:=frame_call_state(before_selection s)pc)in *.
destruct(priced_dispatch_footprint en u ev rec h b (or_introl(bank_priced b Cb)) Fetch M Fr
(executing_stack_floor s ev rec Live) Gap (proj1 Live) H Max Call)as(_ & Keys & Low).
assert(Old:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal (@memory _ _) End:memory t=memory u);exact(Low a Small). }
refine(saved_dispatch_frame s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))(conj Et(conj Ct Sp))Nest Full _ _ _ _ Saved).
- pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
intros a High;apply Keep;split;[right;exact High|].
intro Eq;subst a;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros owns R;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
apply(arith_runtime s t bs tx msg fence first owns P(w2n bs)R Rt Prefix (N.le_refl _));
[rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto
|rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto
|rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto|exact D|exact Be|].
intros hp Hp a _ Small;unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-;exact(Old a Small).
- intros i I;unfold gas_cell;apply Old;assert(i<=160)by(cbn in I;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- intros p Edge Out.
destruct(saved_position root stack ev rec tail rec p Nest Edge)as(prev & I & Fit & _).
destruct(nested_records_above _ _ _ _ _ Nest p prev I)as(Above & Fp).
pose proof(saved_bank_dispatch en u ev rec p h (w2n b) Cb Fetch M Fr Fp
(executing_stack_floor s ev rec Live) Gap ltac:(lia) H Max
(conj(proj1 Live)(conj(proj1(proj2 Live)) Out)) Call)as Su.
exact(proj2(proj2(stack_state_data u t ev rec p (f_equal (@memory_globals _)End) Su))).
Qed.
End Qz2311.

Module Qz2312.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz1d6d Qz2063 Qz1a59 Qz230d Qz230e Qzdb Qz2da Qz13d2 Qz13cd Qz1403 Qz13d6 Qz1bf Qz46 Qze5 Qz1b09 Qz2e3 Qzd8a Qz39b Qz17 Qz13a3 Qz90 Qz1911 Qzef9 Qz13e8 Qz1a51 Qz5 Qz1fcd Qz190e Qz2db Qz1b08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.

(* For non-switching dispatches the chain observation already protects
   the first 64 bytes of the continuation except its done field.
   Only the two output bounds beyond this prefix need separate proofs. *)
Lemma saved_observed (s t:S) ev rec tail root stack bs tx msg fence first:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->
startup_stack t ev rec ->observed_equal s t ev rec ->
preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(forall i,i=72 \/i=80 ->gas_cell t rec i=gas_cell s rec i) ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros C N Full (Et & Ct & _) Obs Pres Msg Words Saved.
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(saved_dispatch_frame s t ev rec tail root stack bs tx msg fence first C
(conj Et(conj Ct Sp)) N Full High Pres Msg _ Saved).
intros p Edge Out.
destruct(saved_position root stack ev rec tail rec p N Edge)as(prev & I & Fit & _).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Above & _ & Top & _).
change scratchEnd with 2965299200 in Top.
refine(holds_local _ _ _ _ Out).
intros a [(i & Off & ->)|(i & Off & ->)].
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- destruct Off as[<-|Off].
+ apply Obs;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Words;cbn in Off;lia.
Qed.

Lemma short_saved_words ev rec i:
frame_record ev ->w2n rec+104<=w2n ev ->(i=72 \/i=80) ->
operand_untouched ev(rec+n2w i)%w /\handler_outside ev rec(rec+n2w i)%w.
Proof.
intros(_ & Roof & _) Gap Choice;change(w2n ev+280<=2965299200)in Roof.
assert(R:forall j,j<=80 ->w2n(rec+n2w j)%w=w2n rec+j)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(E:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;split.
- intro Eq;apply(f_equal w2n)in Eq;rewrite R,E in Eq by lia;lia.
- rewrite R by lia;lia.
- intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite R,E in Eq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !R in Eq by lia;lia.
Qed.

Lemma saved_short_dispatch (start s t:S) bs pl rows n bo arr tx log buf address msg fence first lo (op:word 8):
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
(early_dispatch_exit s op \/short_stack_at s op) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros M (((B & X) & _) & (P & Rt & Prefix & _) & _) Short Fetch Run Saved.
destruct B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
assert(Bank:bank_words s t ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(early_bank s t ev rec op E Fetch M Fr Gap Live Run).
- unfold active_child in Active;rewrite Ev in Active;injection Active as <-.
exact(short_operand_dispatch_bank s t ev rec op M Fr Gap Live Test Fetch Run). }
assert(Foot:(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
{ destruct Short as[E|S0].
- exact(proj2(early_exit_frame_catalog s t ev rec op E Fetch M Fr Low Gap(proj1 Live)Run)).
- exact(proj2(short_stack_frame_catalog s t ev rec op S0 Fetch M Fr Low Gap(proj1 Live)Run)). }
destruct Foot as(Keys & W).
refine(saved_observed s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest Full (proj1(proj1 Bank)) (proj2 Bank) _ _ _ Saved).
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
intros owns R;exact(runtime_tables_heap_frame s t bs tx msg fence first owns R D Byte Keys W).
- destruct Rt as(h & _ & _ & _ & _ & _ & Max & _ & _ & _ & Msg & Bound & _).
change(w2n h<=scratchStart)in Max.
intros i I;unfold gas_cell;apply W;assert(i<=160)by(cbn in I;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- intros i I;destruct(short_saved_words ev rec i Fr Gap I)as(A & B).
exact(proj2(short_keeps_headers s t ev rec op Short Fetch M Fr Gap(proj1 Live)Run) _ A B).
Qed.

Import Qz1c5 Qz250 Qz1c2 Qz7f Qz50 Qz7e Qzc Qz1c6 Qz5f Qz10 Qz2311 Qz2064 Qz1f55 Qz20a0 Qz1c5e Qz1be8.
Definition saved_pending (s t:S) k (R:S->word 8->Prop):Prop:=
cleanup_step s t k \/exists pc (op:word 8) u,let en:=frame_call_state(before_selection s)pc in
eval s(gas_load(strlit "ev")0)=Some pc /\eval en frame_opcode_fetch=Some(ValWord(w2w op)) /\
reached frame_iteration s frame_dispatch_call en /\evaluate(frame_dispatch_call,en)=(None,u) /\
state_frame t=state_frame u /\R en op.

Definition saved_long (en:S)(op:word 8):Prop:=
List.In(w2n op)remaining_bank_bytes /\~early_dispatch_exit en op /\~short_stack_at en op.

Theorem saved_after_short (start s t:S) bs pl rows n bo arr tx log buf address msg fence first lo k:
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->guest_arenas s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
saved_callers bs tx msg fence first s ->
~saved_callers bs tx msg fence first (dec_clock t) ->saved_pending s t k saved_long.
Proof.
intros M Sep Bank Arena Run Work Saved Bad.
assert(Stop:~saved_callers bs tx msg fence first t)
by(intro Keep;exact(Bad(saved_frame bs tx msg fence first t(dec_clock t)eq_refl Keep))).
destruct(classic(cleanup_step s t k))as[Finish|Go];[now left|right].
destruct(saved_placed_step start s t bs pl rows n bo arr tx log buf address msg fence first lo k
M Sep Arena Run Work Saved)as[[Clean|(pc & op & Pc & Fetch & Other)]|Keep];try contradiction.
destruct(frame_iteration_split s t k(proj1 M)Run Work)as[Finish|(q & u & byte & j & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj
(reached_iteration_dispatch _ _ _ _ k pc(proj1 M)(reached_root _ _)Run Work Go Pc)
(conj Call(conj End(conj (outside_bank op Other) _)))))).
assert(Reject:~(early_dispatch_exit en op \/short_stack_at en op)).
{ intro Early;apply Stop;apply(saved_frame bs tx msg fence first u t End).
exact(saved_short_dispatch start en u bs pl rows n bo arr tx log buf address msg fence first lo op M
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
Early Fetch Call (saved_frame bs tx msg fence first s en eq_refl Saved)). }
exact(conj(fun E=>Reject(or_introl E))(fun E=>Reject(or_intror E))).
Qed.
End Qz2312.

Module Qz2313.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qz1f55.
Import Qz1c53 Qz150 Qzdb Qz13d2 Qz13cd Qz46 Qz2e3 Qzd8a Qz1100 Qz13a3 Qz2c4 Qz84d Qz2cd Qz2db Qz1b08.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


(* A creation return can only witness first loss if its continuation
   names a different message from the active child. *)
Definition creation_mismatch (before:S):Prop:=
exists child rec parent prev message rest,
current_chain before child rec ((parent,prev)::rest) /\
frame_link before rec parent prev (n2w 2) message /\
gas_cell before child 112<>panSem.Word message.

(* Include suspended frames so the property can be recovered on a pop. *)
Definition creation_pairs (s:S) (frames:list(word 64*word 64)):Prop:=
forall p r,List.In(p,r)frames ->gas_cell s r 16=panSem.Word(n2w 2) ->
gas_cell s p 112=gas_cell s r 40.

Definition creation_links (s:S):Prop:=
forall ev rec tail,current_chain s ev rec tail ->creation_pairs s ((ev,rec)::tail).

Lemma creation_matches s:creation_links s ->~creation_mismatch s.
Proof.
intros Keep (e & r & p & prev & m & tail & C & (_ & _ & Tag & Msg) & Bad).
apply Bad;exact(eq_trans(Keep e r _ C e r (or_introl eq_refl) Tag)Msg).
Qed.

Lemma creation_seed head n:reflected_potential 1 head=Some n ->
creation_links(dec_clock(initial_frames head)).
Proof.
intros Meter ev top tail (A & B & Ch).
destruct(singleton_meter_structure head n Meter)as(e & r & E & R & Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root(dec_clock(initial_frames head))e r Tag))as Eq.
injection Eq as ->;intros p q [Z|[]] T;injection Z as <- <-.
change(gas_cell head r 16=panSem.Word(n2w 2))in T;rewrite Tag in T;discriminate.
Qed.

Lemma creation_chain (s:S) ev rec tail:
current_chain s ev rec tail ->creation_pairs s ((ev,rec)::tail) ->creation_links s.
Proof.
intros (A & B & Chain) Good e r fs (E & R & Other).
rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Chain _ Other)as Eq;injection Eq as <-;exact Good.
Qed.

Lemma nested_pair_gap root stack frames:
nested_frames root stack frames ->forall p r,List.In(p,r)frames ->w2n r+104<=w2n p.
Proof.
intro N;induction N;intros p r [Eq|I];try(injection Eq as <- <-;assumption).
- contradiction.
- exact(IHN p r I).
Qed.

Lemma creation_pairs_observed (s t:S) ev rec tail root stack:
nested_frames root stack ((ev,rec)::tail) ->
observed_equal s t ev rec ->gas_cell t ev 112=gas_cell s ev 112 ->
creation_pairs s ((ev,rec)::tail) ->creation_pairs t ((ev,rec)::tail).
Proof.
intros N Obs Msg Old.
pose proof(proj1(nested_link_cells _ _ _ _ _ N))as Links.
intros p r I Tag.
assert(Keep:forall i,List.In i link_offsets ->gas_cell t r i=gas_cell s r i)
by(intros i W;exact(Obs _ (Links (p,r) I i W))).
rewrite Keep in Tag by(cbn;tauto);rewrite Keep by(cbn;tauto).
refine(eq_trans _ (Old p r I Tag)).
destruct I as[Eq|InTail];[injection Eq as <- <-;exact Msg|].
destruct(nested_records_above _ _ _ _ _ N p r InTail)as(Above & _ & Roof & _).
pose proof(nested_pair_gap _ _ _ N p r (or_intror InTail)).
pose proof(nested_pair_gap _ _ _ N ev rec (or_introl eq_refl)).
change scratchEnd with 2965299200 in Roof.
unfold gas_cell;apply Obs;split.
- right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma creation_observed (s t:S) ev rec tail root stack:
spill_chain s ev rec ((ev,rec)::tail) ->nested_frames root stack ((ev,rec)::tail) ->
active_child t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
observed_equal s t ev rec ->gas_cell t ev 112=gas_cell s ev 112 ->
creation_pairs s ((ev,rec)::tail) ->creation_links t.
Proof.
intros Chain N A R Obs Msg Old.
pose proof(proj1(nested_link_cells _ _ _ _ _ N))as Links.
apply(creation_chain t ev rec tail(conj A(conj R(transport_spill_links s t ev rec _ _ Chain Links Obs)))).
exact(creation_pairs_observed s t ev rec tail root stack N Obs Msg Old).
Qed.

Lemma creation_pop (s t:S) child top parent prev tail root stack:
current_chain s child top ((parent,prev)::tail) ->
nested_frames root stack ((parent,prev)::tail) ->
active_child t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
observed_equal s t parent prev ->gas_cell t parent 112=gas_cell s parent 112 ->
creation_links s ->creation_links t.
Proof.
intros C N A R Obs Msg Old.
refine(creation_observed s t parent prev tail root stack _ N A R Obs Msg _).
- destruct C as(_ & _ & Sp);inversion Sp as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest & Eq);injection Eq as <- <- <-;exact Sub.
- intros p r I;exact(Old child top _ C p r (or_intror I)).
Qed.

(* On a push, the new child stores its own message and the suspended
   chain only needs the same observed words as on an ordinary dispatch. *)
Lemma creation_push (s t:S) ev rec tail root stack child top:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
current_chain t child top ((ev,rec)::tail) ->
observed_equal s t ev rec ->gas_cell t ev 112=gas_cell s ev 112 ->
(gas_cell t top 16=panSem.Word(n2w 2) ->gas_cell t child 112=gas_cell t top 40) ->
creation_links s ->creation_links t.
Proof.
intros C N Ct Obs Msg New Old.
apply(creation_chain t child top _ Ct).
intros p r [Eq|I];[injection Eq as <- <-;exact New|].
exact(creation_pairs_observed s t ev rec tail root stack N Obs Msg (Old ev rec tail C) p r I).
Qed.

Lemma creation_return (start s t:S) child top parent prev tail:
banked_buffer_head start s ->current_chain s child top ((parent,prev)::tail) ->
active_child t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
observed_equal s t parent prev ->gas_cell t parent 112=gas_cell s parent 112 ->
creation_links s ->creation_links t.
Proof.
intros (ev & r & fs & root & stack & Ex & N & Spill & _) Chain.
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
exact(creation_pop s t child top parent prev tail root stack0 Chain Sub).
Qed.
End Qz2313.

Module Qz2314.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz1d6d Qz2063 Qz1a59 Qz230d Qz230e Qzdb Qz2da Qz13d2 Qz13cd Qz1403 Qz13d6 Qz1bf Qz46 Qze5 Qz1b09 Qz2e3 Qzd8a Qz39b Qz17 Qz13a3 Qz90 Qz1911 Qzef9 Qz13e8 Qz1a51 Qz5 Qz1fcd Qz190e Qz2db Qz1b08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.

Import Qz1c5 Qz250 Qz1c2 Qz7f Qz50 Qz7e Qzc Qz1c6 Qz10 Qz2312 Qz22d9 Qz22da Qz22dc Qz2313 Qz2064 Qz1f55 Qz20a0 Qz1c5e Qz1be8.

Import Qz2cd Qz1c3f.
Lemma creation_frame (s t:S):state_frame t=state_frame s ->creation_links s ->creation_links t.
Proof.
intros Frame Keep ev rec tail (A & B & Ch).
pose proof(f_equal (@memory _ _)Frame:memory t=memory s)as Mem.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
pose proof(spill_chain_memory t s _ _ _ (eq_sym Mem) Ch)as Sp.
unfold creation_pairs,gas_cell;rewrite Mem;exact(Keep ev rec tail(conj A(conj B Sp))).
Qed.

Definition creation_dispatch (s t:S):Prop:=
exists pc (op:word 8) u,let en:=frame_call_state(before_selection s)pc in
eval s(gas_load(strlit "ev")0)=Some pc /\eval en frame_opcode_fetch=Some(ValWord(w2w op)) /\
reached frame_iteration s frame_dispatch_call en /\evaluate(frame_dispatch_call,en)=(None,u) /\
state_frame t=state_frame u /\saved_long en op.

Lemma creation_after_short (start s t:S) bs pl rows n bo arr tx log buf address msg fence first lo k:
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
creation_links s ->~creation_links(dec_clock t) ->
cleanup_step s t k \/creation_dispatch s t.
Proof.
intros M ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & _) & (Own & Rt & _) & _) Run W Old Bad.
destruct(classic(cleanup_step s t k))as[Finish|Go];[now left|right].
destruct(frame_iteration_split s t k(proj1 M)Run W)as[Finish|(pc & u & op & j & Pc & Fetch & Call & Grade & End & Cost)];[contradiction|].
set(en:=frame_call_state(before_selection s)pc)in *.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
assert(Block:bank_words en u ev rec ->gas_cell u ev 112=gas_cell s ev 112 ->False).
{ intros (((A & R & _) & _) & Obs) Msg;apply Bad.
apply(creation_frame u (dec_clock t) End).
exact(creation_observed s u ev rec tail root stack Spill Nest A R Obs Msg(Old ev rec tail(conj Ev(conj Cur Spill)))). }
exists pc,op,u;refine(conj Pc(conj Fetch(conj
(reached_iteration_dispatch _ _ _ _ k pc(proj1 M)(reached_root _ _)Run W Go Pc)
(conj Call(conj End _))))).
split.
- destruct(extended_bank_byte(w2n op))eqn:Test;[exfalso|exact(outside_bank op Test)].
destruct Rt as(hp & _ & _ & _ & H & _ & Max & _).
apply(Block(extended_bank_byte_frame en u ev rec hp (w2n op) Test Fetch M Fr Low Gap H Max Live Call)).
exact(proj1(proj2(xinv_extended_bank_byteLog s en u root stack ev rec tail l hp(w2n op) Test Fetch M Nest H Max
(conj Xs(logFields_refl s ev))Call))).
- enough(Reject:~(early_dispatch_exit en op \/short_stack_at en op))
by(exact(conj(fun E=>Reject(or_introl E))(fun E=>Reject(or_intror E)))).
intro Short;refine(Block _ (proj1(proj2(short_target_words en u ev rec op Short Fetch M Fr Gap (proj1 Xs) Call)))).
destruct Short as[E|(other & Active & Test)].
+ exact(early_bank en u ev rec op E Fetch M Fr Gap Live Call).
+ change(active_child s other)in Active;unfold active_child in Active;rewrite Ev in Active;injection Active as <-.
exact(short_operand_dispatch_bank en u ev rec op M Fr Gap Live Test Fetch Call).
Qed.
End Qz2314.

Module Qz2315.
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

Import Qz21e4 Qz2314 Qz2313 Qz21c8 Qz1a59 Qz230d Qz2312 Qz2218 Qz1f42 Qzdb Qz13d2 Qz16f4 Qz46 Qz1b09 Qz2e3 Qzd8a Qz13a3 Qzef9 Qz50 Qzdea Qz5 Qz67b Qz6b0 Qz162 Qz1173 Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Definition launcher_state bs tx msg fence first (s:S):Prop:=
located_target s msg bs /\remaining_links s tx /\
saved_callers bs tx msg fence first s /\creation_links s.

Lemma launcher_same bs tx msg fence first (s t:S):
state_frame t=state_frame s ->launcher_state bs tx msg fence first s ->launcher_state bs tx msg fence first t.
Proof.
intros Frame (Loc & Marks & Saved & Links).
refine(conj _(conj (proj2(call_records_frame s t tx msg Frame)Marks)
(conj(saved_frame bs tx msg fence first s t Frame Saved)(creation_frame s t Frame Links)))).
intros ev Act;unfold active_child in Act;rewrite(f_equal globals Frame:globals t=globals s)in Act.
unfold target_location,gas_cell;rewrite(f_equal (@memory _ _)Frame:memory t=memory s);exact(Loc ev Act).
Qed.

(* Use the post-handler heap pointer. The two linked rows include their
   own segment bounds, so no pre-handler catalog is needed. *)
Lemma launcher_low_marks (s t:S) tx hp:
heap_ptr_at t hp ->w2n tx+72<=w2n hp ->w2n hp<=scratchStart ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
remaining_links s tx ->remaining_links t tx.
Proof.
intros Hp Bound Hi Key Dom Be Words (A & B).
assert(Pass:forall spec,record_offset spec<=56 ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec Small (h & r & H & Slot & Tr).
assert(He:heap_ptr_at s hp)by(unfold heap_ptr_at;rewrite <-Key;exact Hp).
pose proof(heap_fold s hp h He H)as Eq;subst h.
exists hp,r;split;[exact Hp|split].
- unfold gas_cell;rewrite Words;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- refine(truncate_row_segments s t hp r Tr Dom Be _).
intros b len a Seg Cell;apply Words.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold contained_word in Cell;lia. }
split;[apply Pass;[cbn;lia|exact A]|apply Pass;[cbn;lia|exact B]].
Qed.

Lemma launcher_local (s t:S) ev rec tail root stack bs tx msg fence first:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->
startup_stack t ev rec ->observed_equal s t ev rec ->
preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(forall i,i=72 \/i=80 ->gas_cell t rec i=gas_cell s rec i) ->
gas_cell t ev 112=gas_cell s ev 112 ->(remaining_links s tx ->remaining_links t tx) ->
launcher_state bs tx msg fence first s ->launcher_state bs tx msg fence first t.
Proof.
intros C N Full St Obs Pres Msg Extra Slot Mark (Loc & Marks & Saved & Links).
pose proof St as(A & B & _).
refine(conj _(conj (Mark Marks)(conj
(saved_observed s t ev rec tail root stack bs tx msg fence first C N Full St Obs Pres Msg Extra Saved)
(creation_observed s t ev rec tail root stack (proj2(proj2 C)) N A B Obs Slot (Links ev rec tail C))))).
intros e E;unfold active_child in E,A;rewrite A in E;injection E as <-.
destruct(Loc ev(proj1 C))as(pm & addr & Ptr & Field & K & Place).
exists pm,addr;refine(conj(eq_trans Slot Ptr)(conj _(conj K Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
refine(eq_trans (Obs _ _) Field);split;[right;exact High|].
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
intro Eq;rewrite Eq,frame_slot_offset in High by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qz2315.

Module Qz2316.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d6d Qz2da Qz1bed Qz46 Qze5 Qz13ce Qz1b14 Qzdb.
Import Parameters.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_site (s:S) ev rec i:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
(i=112) ->let a:=(ev+n2w i)%w in
kept_class ev rec a /\handler_outside ev rec a /\operand_untouched ev a /\
w2n rec<=w2n a /\cellP s ev rec a(memory s a).
Proof.
intros(_ & Roof & _) Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)
by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_ & _ & _ & base & sp & cap & fp & top & B & _ & C & _ & _ & _ & Fit & _) & _).
intros b c Hb Hc;rewrite B in Hb;injection Hb as <-;rewrite C in Hc;injection Hc as <-;right;lia.
Qed.
End Qz2316.

Module Qz2317.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qzed7 Qz1219 Qz4f8 Qzdff Qzdb Qz3 Qz2cb Qz13c7 Qz13cb Qz46 Qze5 Qz2bf Qz4f4 Qzf21 Qz2b8 Qzd8a Qz45b Qz45f Qz17 Qz90 Qzed6 Qzdef Qzf20 Qz4eb Qzedb Qz2ff Qz4fa Qzef9 Qz31f Qz7e Qz461 Qz51 Qzed3 Qz5 Qz4e9 Qz1a8 Qz1a2.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
(* The output offsets 72 and 80 require the full 104-byte exclusion from
   bank_excludes_record. The 64-byte link prefix alone does not suffice. *)
Theorem saved_push_cells {F}(s t:state 64 F) ev rec r:
mapped s ->frame_record ev ->active_child s ev ->w2n rec+104<=w2n ev ->placed_stack s ev ->
bank_excludes_record s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall off,off<=96 ->gas_cell t rec off=gas_cell s rec off.
Proof.
intros M Fr Ev Gap (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & High & Hptr & Bottom & Floor & Ordered & Top)
(b & c & cursor & B' & C' & T & Ceiling & Side) Width Run Flow off Small.
rewrite B in B';injection B' as <-;rewrite Cap in C';injection C' as <-.
rewrite Hptr in T;injection T as <-.
set(a:=(rec+n2w off)%w).
assert(A:w2n a=w2n rec+off)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
destruct Fr as(Lo & Hi & Al);assert(Fr:frame_record ev)by(exact(conj Lo(conj Hi Al))).
change(w2n ev+280<=2965299200)in Hi.
assert(Free:away_stack_fields ev a).
{ intros i I Eq;assert(Sm:i<280)by(cbn[List.In]in I;intuition lia).
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(memory t a=memory s a).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run a).
* unfold outside_interval;destruct Side;[right|left];lia.
* apply Free;cbn;auto.
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) a ltac:(lia) Free).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Definition saved_observation(ev rec a:word 64):=(exists off,off<=96 /\ a=(rec+n2w off)%w) \/w2n ev+280<=w2n a.
Lemma saved_outside ev rec a:w2n rec+104<=w2n ev ->saved_observation ev rec a ->outside_live_frame ev a.
Proof.
intros Gap [(off & L & ->)|Hi];[left;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia|now right].
Qed.
Lemma saved_writer_cell {F} stmt (s:state 64 F) ev rec a value:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt s (fun x=>executing_stack_words x ev rec /\memory x a=value) site f args.
Proof.
intros M Fr Gap Watch site f args Check Here x p ls rt o z At (Words & Old) Enter Body Good.
split;[exact(executing_stack_writer stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite <-Old;destruct Words as((Ex & Cur & Empty & St) & Bank & Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Away:forall i,i<280 ->a<>(ev+n2w i)%w).
{ intros i Small;apply separated_live_slot;[exact(saved_outside ev rec a Gap Watch)|change(dimword 64)with 18446744073709551616;lia|exact Small]. }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(frame_slots_separate p en ev _ _ a (proj1 Mx) Ex (slot_globals_checked _ _ Globals)
(slot_calls_checked _ _ Calls) Foot ltac:(intros i I;apply Away;destruct I as[<-|[<-|[<-|[<-|[]]]]];lia))as Safe.
exact(run_memory_cell p en a (proj1 Mx) Safe (p,en)(reached_root _ _)(Qz2b8.checked_callee _ _ _ _ _ _ (proj1 Mx) Enter) o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Qz4e9.stack_lookup L)as ->.
set(en:=set_locals ls(dec_clock x))in *;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(active_frame_read en ev 16 Mx Fr Ex ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp rv Ex Read Body)as(_ & _ & K);exact(K a (Away 16 ltac:(lia))).
+ exact(f_equal (fun d=>fst d a)(pop_exception_memory en z tag ex (proj1 Mx) Body)).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt(proj1 Mx) Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *;destruct Watch as[(off & Small & ->)|High].
+ exact(saved_push_cells en z ev rec o Mx Fr Ex Gap St Bank Width Body Good off Small).
+ exact(push_above_frame en z ev o Mx Fr Ex St Width Body Good a High).
Qed.

Theorem saved_phrase_cells {F}stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_words s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
forall a,saved_observation ev rec a ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Run Flow a Watch.
set(P:=fun x:state 64 F=>executing_stack_words x ev rec /\memory x a=memory s a).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B ((Stack & Bank & Record) & Old);split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(ProofBatch0066.Qz13c7.same_record x y Eq Record)]]|now rewrite(f_equal fst Eq:memory y=memory x)]. }
exact(proj2(checked_effects_sound stmt s P Transfer _ (checked_function_invocation stmt s P Transfer stack_effect
(saved_writer_cell stmt s ev rec a (memory s a) M Fr Gap Watch) M fuel) M stmt Check s r t (reached_root _ _) (conj Live eq_refl) Run Flow)).
Qed.
End Qz2317.

Module Qz2318.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz2a0 Qz2316 Qz223d Qz2317 Qzdff Qz47e Qzdb Qz3 Qz2a5 Qz253 Qz1403 Qz13ce Qzd91 Qz46 Qze5 Qz4d Qz4c Qz2bf Qz7f Qzdf8 Qz1c39 Qz1c32 Qz1c35 Qz45f Qz1f24 Qz17 Qzed6 Qzed4 Qz47f Qz2ff Qz2e4 Qz50 Qz51 Qz2d7 Qz1957 Qz5 Qz13e9 Qz1b14 Qz64.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section LocalRefund.
Context (ev rec:word 64).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev).

(* Keep the live message and the two output bounds as well as the
   continuation links. Refund and stack operations can change the bank. *)
Definition local_refund (s t:S):Prop:=
bank_words s t ev rec /\
gas_cell t ev 112=gas_cell s ev 112 /\
(forall i,i=72 \/i=80 ->gas_cell t rec i=gas_cell s rec i) /\
memaddrs t=memaddrs s /\be t=be s /\
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t) k=FLOOKUP(globals s) k) /\
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a).

Lemma refund_join s t u:local_refund s t ->local_refund t u ->local_refund s u.
Proof.
intros((_ & O) & A & B & D & E & G & L)((X & O') & A' & B' & D' & E' & G' & L').
exact(conj(conj X(fun a H=>eq_trans(O' a H)(O a H)))(conj(eq_trans A' A)
(conj(fun i H=>eq_trans(B' i H)(B i H))(conj(eq_trans D' D)(conj(eq_trans E' E)
(conj(fun k H=>eq_trans(G' k H)(G k H))(fun a H=>eq_trans(L' a H)(L a H)))))))).
Qed.

Lemma refund_equal s t:state_frame t=state_frame s ->executing_stack_state s ev rec ->local_refund s t.
Proof.
intros F Live.
pose proof(f_equal (@memory _ _)F:memory t=memory s)as Mem.
refine(conj (bank_words_data s s t ev rec (f_equal (@memory_globals _)F)(conj Live(fun _ _=>eq_refl)))
(conj _(conj _(conj (f_equal memaddrs F)(conj (f_equal be F)(conj _ _)))))).
- unfold gas_cell;now rewrite Mem.
- unfold gas_cell;now rewrite Mem.
- now rewrite (f_equal globals F:globals t=globals s).
- now rewrite Mem.
Qed.

Lemma refund_phrase_step stmt s t fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
executing_stack_state s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->local_refund s t.
Proof.
intros Check M Live Run Flow.
destruct(creation_site s ev rec 112 Fr Gap Live eq_refl)as(Cls & _ & _ & _ & _ & Apart & _).
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Check M Fr (proj1 Live) Run Flow)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj (light_checked_stack_keep s t s ev rec stmt fuel r Check M Fr Gap (conj Live(fun _ _=>eq_refl)) Run Flow)
(conj (stack_phrase_kept stmt s t ev rec fuel r _ Check M Fr Gap Live Apart Cls Run Flow)
(conj _(conj D(conj B(conj _ W)))))).
- intros i I;refine(saved_phrase_cells stmt s t ev rec fuel r Check M Fr Gap Live Run Flow _ _).
left;exists i;split;[lia|reflexivity].
- intros k I;apply K;apply in_or_app;now right.
Qed.

Lemma refund_fields_step (s t:S):
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,(forall i,List.In i refund_frame_fields ->x<>(ev+n2w i)%w) ->memory t x=memory s x) ->
executing_stack_state s ev rec ->local_refund s t.
Proof.
intros G D B Keep Live.
refine(conj (light_refund_keep s t s ev rec Fr Gap G Keep(conj Live(fun _ _=>eq_refl)))
(conj _(conj _(conj D(conj B(conj _ _)))))).
- unfold gas_cell;apply Keep;intros i I Eq;apply offset_equal in Eq;
cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia.
- intros i I;unfold gas_cell;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
cbn[refund_frame_fields List.In]in J;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- now rewrite G.
- intros a H;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;lia|lia].
Qed.

Lemma refund_store_step (s t:S) dst val:
slot_write refund_frame_fields dst val=true ->executing_stack_state s ev rec ->evaluate(panLang.Store dst val,s)=(None,t) ->local_refund s t.
Proof.
intros Safe Q Run;pose proof(proj1(proj1 Q))as Ev.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s dst)as[[[ptr]| |]|]eqn:A,(eval s val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word _ _ _ s ev ptr v Safe Ev A V)as(i & scalar & In & -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(refund_fields_step s t(proj2(store_keeps_bindings _ _ _ _ Run))D B
(fun addr NotWritten=>proj2(proj2(stored_word _ _ _ _ _ _ A V Run))addr(NotWritten i In))Q).
Qed.

Lemma refund_optional_step (s t:S):
mapped s ->executing_stack_state s ev rec ->evaluate(refund_if_charged,s)=(None,t) ->local_refund s t.
Proof.
intros M Q Run;pose proof(proj1(proj1 Q))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(full_globals_sound k _(preserves_key_sound k 3)(refund_if_charged)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(refund_fields_step s t Gl D B);[|exact Q].
rewrite evaluate_eqn in Run;cbn[refund_if_charged evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(function_body guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(scalar_frame_access s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(refund_frame_credit entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(load_cell_word entry ev 64)(load_cell_word entry ev 72)(load_cell_word entry ev 192)Call)as(_ & _ & _ & Other).
intros addr Free;apply Other;apply Free;cbn[refund_frame_fields List.In];auto 8.
Qed.


Lemma refund_depth (s t:S) flag:
mapped s ->executing_stack_state s ev rec ->rejected_depth s t ev flag ->local_refund s t.
Proof.
intros M Live (_ & x & last & cm & depth & Site & Run & End & G & K & _).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Wx:local_refund s x).
{ apply(refund_fields_step s x G);[now rewrite(proj2 Mx),(proj2 M)|exact(Qzdf8.reached_byte_order _ _ _ _ Site)| |exact Live].
intros addr Safe;apply K;intros i I;apply Safe;cbn[refund_frame_fields List.In]in *;tauto. }
rewrite reject_refund_shape in Run.
destruct(returning_sequence(refund_slot 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence(refund_slot 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & Final).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl Final)as(w & Cond & Push).
pose proof(refund_store_step x u (gas_addr(strlit "ev")64)(Op asm.Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl (proj1(proj1 Wx)) A)as Wu.
pose proof(refund_store_step u v (gas_addr(strlit "ev")72)(Op asm.Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl (proj1(proj1 Wu)) B)as Wv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A Mx))as Mv.
pose proof(refund_optional_step v w Mv (proj1(proj1 Wv)) Cond)as Ww.
pose proof(refund_phrase_step reject_push_tail w last 2 _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv)
(proj1(proj1 Ww)) Push Logic.I)as Wl.
exact(refund_join _ _ _ (refund_join _ _ _ (refund_join _ _ _ Wx Wu) Wv)
(refund_join _ _ _ Ww(refund_join _ _ _ Wl(refund_equal last t End(proj1(proj1 Wl)))))).
Qed.

Lemma refund_normal (en mid post fin y:S) flag value:
mapped en ->executing_stack_state en ev rec ->rejected_depth en mid ev flag ->
state_frame post=state_frame mid ->mapped post ->
evaluate(Qz1c39.after_started,post)=(Some(panSem.Return value),fin) ->
state_frame y=state_frame fin ->local_refund en y.
Proof.
intros M Live Depth Fp Mp Tail Fy.
pose proof(refund_depth en mid flag M Live Depth)as A.
pose proof(refund_equal mid post Fp (proj1(proj1 A)))as B.
pose proof(refund_phrase_step _ post fin 1 _ started_tail_checked Mp (proj1(proj1 B)) Tail Logic.I)as C.
exact(refund_join _ _ _ (refund_join _ _ _ A B)(refund_join _ _ _ C(refund_equal fin y Fy (proj1(proj1 C))))).
Qed.
End LocalRefund.
End Qz2318.

Module Qz2319.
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

Import Qz2318 Qz2315 Qz2063 Qz2312 Qzdb Qz2f5 Qz2cb Qz2df Qz2da Qz2d9 Qz13d2 Qz13cc Qz13cd Qz13d6 Qz1bf Qz46 Qz2b2 Qz1b09 Qz2e3 Qzd8a Qz17 Qz13a3 Qz50 Qz13e8 Qz1957 Qz1a51 Qz5 Qz2db Qzed0 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




(* The active bank may move, but the older packet data, continuation
   fields, message pointer and heap stay fixed on these local exits. *)
Lemma launcher_recover (start s t:S) ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo t ->
active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
active_child t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
observed_equal s t ev rec ->
gas_cell t ev 112=gas_cell s ev 112 ->
(forall i,i=72 \/i=80 ->gas_cell t rec i=gas_cell s rec i) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t) k=FLOOKUP(globals s) k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
launcher_state bs tx msg fence first s ->launcher_state bs tx msg fence first t.
Proof.
intros (((B & Xs) & _) & (owns & Rt & _) & _) A C Et Ct Obs Ptr Extra Dom Be Glob Low Old.
destruct B as(e & r & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
unfold active_child in Ev,Et;rewrite Et in Ev;injection Ev as <-.
rewrite Ct in Cur;injection Cur as <-.
destruct(Xs ev rec tail(conj Et(conj Ct Spill)))as((l & X) & _).
pose proof(proj1(proj2(proj1(proj2 X))))as Full.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct Rt as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi.
assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by(apply Glob;now left).
assert(Chain:current_chain s ev rec tail).
{ exact(conj A(conj C(transport_spill_links t s ev rec _ _ Spill
(proj1(nested_link_cells _ _ _ _ _ N))(fun a H=>eq_sym(Obs a H))))). }
assert(Prev:tail_full s tail).
{ refine(tail_full_frame t s root stack ev rec tail hp N Full Hp (eq_sym Dom) _ _ _).
- intros low (h & PH & Bound);exists h;rewrite <-Key;auto.
- intros a Above;symmetry;apply Obs;split;[now right|].
intro Eq;rewrite Eq,frame_slot_offset in Above by(pose proof(w2n_lt ev);lia);lia.
- intros p r a _ _ Bound;symmetry;apply Low;lia. }
refine(launcher_local s t ev rec tail root stack bs tx msg fence first Chain N Prev (proj1 Live) Obs _ _ Extra Ptr
(launcher_low_marks s t tx hp Hp ltac:(lia) Hi Key Dom Be Low) Old).
- intros region R;exact(runtime_tables_heap_frame s t _ _ _ _ _ region R Dom Be Glob Low).
- intros i I;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.

(* When the handler catches EvmErr the only driver invariant needed is
   at the next loop head. Recover the old spill links and suspended
   packets backwards through its write footprint. *)
Lemma catch_refund (start s t z u:S) exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->state_frame z=state_frame s ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,u) ->state_frame t=state_frame u ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo t ->
exists ev rec,active_child s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
local_refund ev rec s t.
Proof.
intros M Z Err Call T Post.
pose proof Post as(((B & _) & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & (ew & Empty) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor t ev rec Live)as Lo.
assert(Mz:mapped z)by(change(mapped(state_frame z));rewrite Z;exact M).
destruct(caught_handler_body z u exn(proj1 Mz)Err Call)as(err & ls & last & v & _ & Arg & Body & End).
set(en:=set_locals ls(dec_clock z))in *.
assert(E:state_frame en=state_frame s)by exact Z.
assert(Fin:state_frame t=state_frame last)by exact(eq_trans T End).
pose proof(f_equal globals Fin:globals t=globals last)as FT.
pose proof(f_equal globals E:globals en=globals s)as FE.
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty"] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Mz) _ _ _ Body);
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);rewrite <-FT;exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);now rewrite <-FT).
assert(Em:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);now rewrite <-FT).
destruct(exception_catalog_footprint en last ev rec err v Mz Em A Fr C Lo Gap Arg Body)as(Keys & Words).
destruct(exception_frame_keys en last ev rec err v [] eq_refl Mz Em A C Fr Gap Arg Body)as(_ & Away).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).
assert(Dom:memaddrs t=memaddrs s)by(now rewrite(f_equal (@memaddrs _ _) Fin:memaddrs t=memaddrs last),D,(f_equal (@memaddrs _ _) E:memaddrs en=memaddrs s)).
assert(Be:be t=be s)by(now rewrite(f_equal (@be _ _) Fin:be t=be last),Byte,(f_equal (@be _ _) E:be en=be s)).
assert(Glob:forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite FT,<-FE;exact(Keys k I). }
assert(Low:forall a,w2n a<scratchStart ->memory t a=memory s a).
{ intros a H;rewrite(f_equal (@memory _ _) Fin:memory t=memory last),<- (f_equal (@memory _ _) E:memory en=memory s);now apply Words. }
assert(High:forall a,handler_outside ev rec a ->memory t a=memory s a).
{ intros a H;rewrite(f_equal (@memory _ _) Fin:memory t=memory last),<- (f_equal (@memory _ _) E:memory en=memory s);now apply Away. }
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Obs:observed_equal s t ev rec).
{ intros a (Watch & Done);apply High;split;[|exact Done].
intros i I;apply separated_live_slot;[exact(observation_outside ev rec a Gap Watch)| |].
- change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;lia. }
unfold active_child in A;rewrite FE in A,C.
exists ev,rec;refine(conj A(conj C(conj(conj Live Obs)(conj _(conj _(conj Dom(conj Be(conj Glob _)))))))).
3:{ intros a B;apply Low;lia. }
2:{ intros i I;exact(High _ (proj2(short_saved_words ev rec i Fr Gap I))). }
- unfold gas_cell;apply High;split.
+ intros i I Eq;apply offset_equal in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in *;lia.
+ intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma refund_launcher (start s t:S) ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo t ->
active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
local_refund ev rec s t ->launcher_state bs tx msg fence first s ->launcher_state bs tx msg fence first t.
Proof.
intros Post A C ((((Et & Ct & _) & _) & Obs) & Ptr & Extra & Dom & Be & Glob & Low).
exact(launcher_recover start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C Et Ct Obs Ptr Extra Dom Be Glob Low).
Qed.

Lemma launcher_catch (start s t z u:S) exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->state_frame z=state_frame s ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,u) ->state_frame t=state_frame u ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo t ->
launcher_state bs tx msg fence first s ->launcher_state bs tx msg fence first t.
Proof.
intros M Z Err Call T Post.
destruct(catch_refund start s t z u exn bs pl rows n bo arr tx log buf address msg fence first lo
M Z Err Call T Post)as(ev & rec & A & C & W).
exact(refund_launcher start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C W).
Qed.
End Qz2319.

Module Qz231a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz101c Qzdb Qz1 Qzf67 Qz971 Qz255 Qz5.
Open Scope N_scope.

Definition quiet_recipient {F}(en:state 64 F) ev pm:Prop:=
exists sender recipient,has_word en(strlit "caller")sender /\has_word en(strlit "to")recipient /\
(recipient=(ev+n2w 240)%w \/gas_cell en pm 32=panSem.Word recipient).

Lemma quiet_actuals {F}(s:state 64 F) op ev pm vs p ls rt:
(op=244 \/op=250) ->has_word s(strlit "msg")pm ->
(op=250 ->has_word s(strlit "to")(ev+n2w 240)%w) ->
extra.OPT_MMAP(eval s)(fst(started_parts(operand_suffix op)))=Some vs ->
lookup_code guest_table(strlit "generic_call")vs=Some(p,(ls,rt)) ->
quiet_recipient (set_locals ls(dec_clock s)) ev pm.
Proof.
intros Op PM To Eval L.
assert(Fourth:List.nth_error (fst(started_parts(operand_suffix op))) 4=Some
(if op=?244 then panLang.Load One (increment(strlit "msg")(n2w 32)) else Var Local(strlit "to")))
by(destruct Op as[->| ->];reflexivity).
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_ && _)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types;unfold generic_formals in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as <- <- <-.
destruct v3 as[[sender]| |];try discriminate ty3.
destruct v4 as[[recipient]| |];try discriminate ty4.
exists sender,recipient;split;[reflexivity|split;[reflexivity|]].
destruct(Qz101c.mmap_nth _ _ _ _ _ Eval Fourth)as(rv & [= <-] & Value).
destruct Op as[->| ->].
- right;change(eval s(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord recipient))in Value.
cbn [eval] in Value;rewrite(increment_eval _ _ _ _ PM)in Value.
cbn[ValWord mem_load mem_load_f]in Value.
destruct(classical_dec _)in Value;destruct(is_wf_shape _ _)in Value;try discriminate Value.
injection Value as H;exact H.
- left;specialize(To eq_refl);change(has_word s(strlit "to")recipient)in Value.
unfold has_word in *;rewrite To in Value;now injection Value.
Qed.
End Qz231a.

Module Qz231b.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f43 Qzdb Qz1c2a Qz3 Qz1 Qz1853 Qz46 Qze5 Qzd8a Qz473 Qz191 Qz17 Qz971 Qz94d Qz2e4 Qz1a5 Qz255 Qz5 Qz152 Qzda Qzf70 Qz342.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma quiet_chain_frame {F} ev name tgt (u:state 64 F) n:
forall p tail s bound,paid_chain n p=Some tail ->caller_path started_mark tgt u p s ->
mapped s ->frame_record ev ->active_child s ev ->
(bound=true ->has_word s name(ev+n2w 240)%w) ->
exists z,caller_path started_mark tgt u tail z /\mapped z /\active_child z ev /\
(forall a,operand_safe ev a ->memory z a=memory s a) /\
(scanned_to name n p bound=true ->has_word z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Path M Fr Ev Prev.
- injection Cut as <-;exists s;exact(conj Path(conj M(conj Ev(conj (fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
lazymatch type of Path with caller_path _ _ _ (DecCall ?key ?sh ?f ?args ?q) _=>
destruct(operand_binding_price f)as[cost|]eqn:Price;[|discriminate Cut];
assert(Off:started_mark(DecCall key sh f args q)=false)by
(cbn[ started_mark ];destruct(bool_decide(f=strlit "generic_call"))eqn:Bad;[|reflexivity];apply bool_decide_spec in Bad;rewrite Bad in Price;discriminate Price);
destruct(path_binding_result _ _ _ _ _ _ _ _ _ Off Path)as(pc & ls & rt & val & mid & (vs & Args & Look & _) & Run & Next);
set(y:=set_var key val(set_locals(locals s)mid))in *;
assert(Bind:binding_reaches s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);
destruct(paid_binding_frame s y key f args ev cost Price M Fr Ev Bind)as(Ey & Keep);
pose proof(binding_tracks_to name s y ev bound key f args M Ev Bind Prev)as Track;
destruct(IH q tail y (tracks_to name bound key f) Cut Next (mapped_preserved _ _ _ _ Run M) Fr Ey Track)
as(z & PathZ & Mz & Ez & KeepZ & KeyZ);
exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _))));
[intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]
end.
Qed.

Definition quiet_after_msg op:=match operand_suffix op with Dec _ _ _ q=>q|p=>p end.

Lemma quiet_scan op:(op=244 \/op=250) ->
paid_chain 7(function_body(opcode_decl op))=Some(operand_suffix op) /\
operand_suffix op=Dec(strlit "msg")One(frame_slot 112)(quiet_after_msg op) /\
spine_keeps(strlit "msg")started_mark(quiet_after_msg op)=true /\
(op=250 ->scanned_to(strlit "to")7(function_body(opcode_decl op))false=true /\
spine_keeps(strlit "to")started_mark(quiet_after_msg op)=true).
Proof. intros[->| ->];vm_compute;repeat split;intros;try reflexivity;discriminate. Qed.

Lemma quiet_message_safe ev:frame_record ev ->operand_safe ev(ev+n2w 112)%w.
Proof.
intros(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
assert(L:w2n ev+112<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intro E;apply(f_equal (@w2n 64))in E;rewrite !frame_slot_offset in E by lia;lia.
- left;rewrite frame_slot_offset by lia;lia.
Qed.

Lemma quiet_operands {F}(h u:state 64 F)ev op tgt:
(op=244 \/op=250) ->mapped h ->frame_record ev ->active_child h ev ->
caller_path started_mark tgt u(function_body(opcode_decl op))h ->
exists pm,gas_cell h ev 112=panSem.Word pm /\has_word u(strlit "msg")pm /\
(op=250 ->has_word u(strlit "to")(ev+n2w 240)%w).
Proof.
intros Op M Fr Ev Path.
destruct(quiet_scan op Op)as(Cut & Sh & KeepMsg & Scan).
destruct(quiet_chain_frame ev (strlit "to")tgt u 7 _ _ h false Cut Path M Fr Ev ltac:(discriminate))
as(z & Here & Mz & Ez & Keep & Mask).
rewrite Sh in Here.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Here eq_refl)as(v & Read & Rest).
destruct(gas_cell h ev 112)as[pm]eqn:Ptr.
assert(Cell:gas_cell z ev 112=panSem.Word pm)by(unfold gas_cell;rewrite Keep by exact(quiet_message_safe ev Fr);exact Ptr).
rewrite(frame_slot_read z ev 112 pm Ez (scalar_frame_access z ev 112 Mz Fr ltac:(lia) eq_refl) Cell)in Read.
injection Read as <-.
exists pm;split;[reflexivity|split].
- unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest KeepMsg);apply lk_same.
- intro Static;destruct(Scan Static)as(Test & Kept).
unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest Kept).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Mask Test).
Qed.
End Qz231b.

Module Qz231c.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz231a Qz231b Qz2c8 Qz256 Qzd95 Qzdb Qz3 Qz1 Qze5 Qzd8a Qzf67 Qz473 Qz1c39 Qz191 Qz17 Qz971 Qz63 Qz2ff Qz10 Qzf54 Qz7e Qz50 Qz51 Qz255 Qz19b Qz5.
Open Scope N_scope.
Import finite_map.
Local Opaque evaluate source_work guest_table function_body.
Import asm.


Theorem checked_recipient_post {F} op(p:prog 64)(s t:state 64 F)ret:
p=function_body(opcode_decl op) ->(op=244 \/op=250) ->fst(started_parts p)=fst(started_parts(operand_suffix op)) ->
prefix_target started_mark [] p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts p))after_started) ->
mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre en mid flag post fin,evaluate(started_prefix p,s)=(None,pre) /\memory_globals pre=memory_globals en /\
reached p s(function_body guestFn_generic_call)en /\evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\
(forall ev,frame_record ev ->active_child s ev ->exists pm,gas_cell s ev 112=panSem.Word pm /\quiet_recipient en ev pm) /\
quiet_generic_arguments en /\ (flag=ValWord(n2w 1) ->state_frame t=state_frame mid) /\
state_frame post=state_frame mid /\mapped post /\evaluate(after_started,post)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros Decl Kind Actual Cut M Run.
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs & b & ls & rt & flag & mid & fin & Args & Look & R & Body & Reach & Tail).
assert(Q:quiet_generic_arguments(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code guest_table(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(reached_code _ _ _ _ Site)).
rewrite Actual in Args;pose proof(handler_generic_arguments op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(reached_code _ _ _ _ Site),(proj1 M)in Fn;apply generic_body_lookup in Fn;subst b.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(End:state_frame t=state_frame fin).
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind)as(vs' & b' & ls' & rt' & val & z & u & A & L & B & T & E).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-;rewrite Body in B;injection B as <- <-;rewrite Tail in T;injection T as <-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in *.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
exists pre,(set_locals ls(dec_clock site)),mid,flag,post,fin.
split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[|split;[exact Q|split]]]]]].
- intros ev Fr Active.
rewrite Decl in Path.
destruct(quiet_operands s site ev op _ Kind M Fr Active Path)as(pm & Slot & Key & To).
exists pm;split;[exact Slot|].
rewrite Actual in Args;rewrite(reached_code _ _ _ _ Site),(proj1 M)in Look.
exact(quiet_actuals site op ev pm vs _ ls rt Kind Key To Args Look).
- intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
- split;[reflexivity|split;[exact Mp|split;[exact Tail|exact End]]].
Qed.
End Qz231c.

Module Qz231d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2318 Qz2242 Qzdb Qz2b0 Qz253 Qz254 Qz13ce Qz46 Qze5 Qz7f Qzdf8 Qz1c32 Qz1c35 Qz1f24 Qz17 Qz944 Qz47f Qz2ff Qz5 Qz96d Qz1c3c Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Raised.
Context (ev rec:word 64).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev).

Lemma refund_raised (s t:S) err:
mapped s ->executing_stack_state s ev rec ->
evaluate(reject_branch,s)=(Some(Exception evm_tag err),t) ->local_refund ev rec s t.
Proof.
intros M Live Run;rewrite reject_refund_shape in Run.
destruct(quiet_before_throw(refund_slot 64 "gas")_ s t err(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw(refund_slot 72 "reservoir")_ u t err(proj1(mapped_preserved _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(quiet_before_throw refund_if_charged _ v t err(proj1(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M)))ltac:(vm_compute;reflexivity) End)as(w & Cond & Push).
pose proof(refund_store_step ev rec Fr Gap s u (gas_addr(strlit "ev")64)(Op asm.Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Live A)as Wu.
pose proof(refund_store_step ev rec Fr Gap u v (gas_addr(strlit "ev")72)(Op asm.Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl (proj1(proj1 Wu)) B)as Wv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(refund_optional_step ev rec Fr Gap v w Mv (proj1(proj1 Wv)) Cond)as Ww.
pose proof(refund_phrase_step ev rec Fr Gap reject_push_tail w t 2 _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv)
(proj1(proj1 Ww)) Push eq_refl)as Wl.
exact(refund_join ev rec _ _ _ (refund_join ev rec _ _ _ Wu Wv)(refund_join ev rec _ _ _ Ww Wl)).
Qed.

Lemma refund_throw (s t:S) err:
mapped s ->guest_arenas s ->executing_stack_state s ev rec ->
evaluate(begin_generic,s)=(Some(Exception evm_tag err),t) ->local_refund ev rec s t.
Proof.
intros M Ga Live Run.
pose proof Live as((Ev & Cur & (empty & Empty) & _) & _).
destruct(throwing_call_before_message s t ev empty err(proj1 M)Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Wu:local_refund ev rec s u).
{ apply(refund_fields_step ev rec Fr Gap s u Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qzdf8.reached_byte_order _ _ _ _ At)| |exact Live].
intros addr Safe;apply Mem;intros i I;apply Safe;cbn[refund_frame_fields List.In]in *;tauto. }
enough(W:local_refund ev rec u last).
{ exact(refund_join ev rec _ _ _ Wu(refund_join ev rec _ _ _ W(refund_equal ev rec last t End(proj1(proj1 W))))). }
destruct Cases as[->| ->];[exact(refund_raised u last err Mu (proj1(proj1 Wu)) Branch)|].
assert(Gu:guest_arenas u)by(unfold guest_arenas,arena_pointers in *;rewrite Gl;exact Ga).
pose proof(proj1(proj1 Wu))as Sx.
assert(Ar:child_arena u rec).
{ destruct Sx as((_ & _ & _ & b & sp & c & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Low & Ord & _) &
(b1 & c1 & t1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto. }
destruct(throw_launch_writes u last rec err Mu Gu Ar Branch)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Branch)as(Dom & _ & Be & _).
refine(conj(light_launch_throw_keep u last u ev rec err Mu Fr Gap Gu Ar(conj Sx(fun _ _=>eq_refl))Branch)
(conj _(conj _(conj Dom(conj Be(conj _ _)))))).
- unfold gas_cell;apply Words;right;pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;unfold gas_cell;apply Words;right;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros a H;apply Words;left;lia.
Qed.
End Raised.
End Qz231d.

Module Qz231e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz231c Qz231a Qz231d Qz5f Qz1bf Qz46 Qz2221 Qz2313 Qz2319 Qz2315 Qz2318 Qz21e3 Qz2063 Qz21c8 Qz223d Qzf0a Qzdb Qz3 Qz13ce Qze5 Qzdf8 Qzd8a Qz473 Qz1c39 Qz1c3b Qz191 Qz17 Qz971 Qz90 Qz2ff Qz1c3f Qzf54 Qz7e Qz50 Qz51 Qz255 Qz5 Qz96d.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition prefix_ready bs tx msg fence first (s:S):Prop:=
launcher_state bs tx msg fence first s /\
exists ev rec,frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state s ev rec.

Lemma prefix_ready_data bs tx msg fence first (s t:S):
memory_globals s=memory_globals t ->memaddrs t=memaddrs s ->be t=be s ->
prefix_ready bs tx msg fence first s ->prefix_ready bs tx msg fence first t.
Proof.
intros Eq D B (Old & e & r & Fr & Gap & Stack).
split.
- pose proof(f_equal fst(eq_sym Eq):memory t=memory s)as Mem.
pose proof(f_equal snd(eq_sym Eq):globals t=globals s)as Gl.
destruct Old as(Loc & Marks & Saved & Links).
refine(conj _(conj (mark_links_data s t tx (eq_sym Eq) D B Marks)(conj _ _))).
+ intros ev A;unfold active_child in A;rewrite Gl in A.
unfold target_location,gas_cell;rewrite Mem;exact(Loc ev A).
+ intros rec p(ev & top & tail & (A & C & Ch) & Edge).
rewrite Gl in A,C.
pose proof(spill_chain_memory t s _ _ _ (eq_sym Mem) Ch)as Sp.
destruct(Saved rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj (conj A(conj C Sp)) Edge)))))as((L & Out & Res) & Target).
split;[|unfold target_location,gas_cell;rewrite Mem;exact Target].
split;[exact(child_message_links_frame s t p msg Mem L)|split;[now rewrite Mem|]].
intros l data cap;unfold gas_cell;rewrite Mem;intros Slot Ptr Size Fit Low.
destruct(Res l data cap Slot Ptr Size Fit Low)as(Above & owns & Rt & O).
exact(conj Above(ex_intro _ owns(conj(owning_data_same s t _ _ _ _ _ _ Rt (eq_sym Eq) D B)O))).
+ intros ev top tail(A & C & Ch);rewrite Gl in A,C.
unfold creation_pairs,gas_cell;rewrite Mem.
exact(Links ev top tail(conj A(conj C(spill_chain_memory t s _ _ _ (eq_sym Mem) Ch)))).
- exists e,r;exact(conj Fr(conj Gap(executing_stack_data s t e r (eq_sym Eq) Stack))).
Qed.

(* On a normal zero-result call, depth rejection and the post-call tail
   cannot be the first cause of damage. On success retain the real push. *)
Definition quiet_normal_gap bs tx msg fence first (h y:S) op:Prop:=
let body:=function_body(opcode_decl op) in
exists pre en mid flag,evaluate(started_prefix body,h)=(None,pre) /\
memory_globals pre=memory_globals en /\reached body h begin_generic en /\
evaluate(begin_generic,en)=(Some(panSem.Return flag),mid) /\
(forall ev,frame_record ev ->active_child h ev ->exists pm,gas_cell h ev 112=panSem.Word pm /\quiet_recipient en ev pm) /\
quiet_generic_arguments en /\
(~prefix_ready bs tx msg fence first pre \/
(flag=ValWord(n2w 1) /\state_frame y=state_frame mid /\prefix_ready bs tx msg fence first en /\
~launcher_state bs tx msg fence first mid)).

Lemma quiet_normal_loss (start h t y:S) op value bs pl rows n bo arr tx log buf address msg fence first lo:
mapped h ->(op=244 \/op=250) ->
evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return value),t) ->
state_frame y=state_frame t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
~launcher_state bs tx msg fence first y ->quiet_normal_gap bs tx msg fence first h y op.
Proof.
intros M Op Run Exit Post Bad.
set(body:=function_body(opcode_decl op))in *.
assert(Args:fst(started_parts body)=fst(started_parts(operand_suffix op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target started_mark [] body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts body))Qz1c39.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(checked_recipient_post op body h t value eq_refl Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & R & Call & Recipient & Qg & One & Fp & Mp & Tail & End).
exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Recipient(conj Qg _)))))).
destruct(classic(prefix_ready bs tx msg fence first pre))as[Ready|Missing];[right|now left].
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(prefix_ready_data bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qzdf8.reached_byte_order _ _ _ _ R)(eq_sym B)) Ready)as New.
destruct(classic(flag=ValWord(n2w 1)))as[H|Reject].
- pose proof(eq_trans Exit(One H))as F.
exact(conj H(conj F(conj New(fun Ok=>Bad(launcher_same bs tx msg fence first mid y F Ok))))).
- exfalso;apply Bad.
destruct New as(Old & ev & rec & Fr & Gap & Live).
pose proof(proj1 Live)as(A & C & (empty & Empty) & _).
pose proof(reject_depth en mid ev empty flag(proj1 Me) A Empty Call Reject)as Depth.
destruct(refund_normal ev rec Fr Gap en mid post fin y flag value Me Live Depth Fp Mp Tail (eq_trans Exit End))
as((((Et & Ct & _) & _) & Obs) & Ptr & Extra & Dom & Be & Glob & Low).
exact(launcher_recover start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C Et Ct Obs Ptr Extra Dom Be Glob Low Old).
Qed.

Definition quiet_throw_gap bs tx msg fence first (h t:S) op exn:Prop:=
let body:=function_body(opcode_decl op) in
let err:=Some(Exception(strlit "EvmErr")exn) in
(evaluate(started_prefix body,h)=(err,t) /\~prefix_ready bs tx msg fence first t) \/
exists pre en mid,evaluate(started_prefix body,h)=(None,pre) /\
memory_globals pre=memory_globals en /\reached body h begin_generic en /\
quiet_generic_arguments en /\evaluate(begin_generic,en)=(err,mid) /\
state_frame t=state_frame mid /\~prefix_ready bs tx msg fence first pre.

Lemma quiet_throw_loss (start h t y z u:S) op exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped h ->(op=244 \/op=250) ->
evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) ->
(forall en,reached (function_body(opcode_decl op)) h begin_generic en ->guest_arenas en) ->
state_frame z=state_frame t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,u) ->state_frame y=state_frame u ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
~launcher_state bs tx msg fence first y ->quiet_throw_gap bs tx msg fence first h t op exn.
Proof.
intros M Op Run Arena Z Err Catch Fin Post Bad.
pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
set(body:=function_body(opcode_decl op))in *.
assert(Args:fst(started_parts body)=fst(started_parts(operand_suffix op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target started_mark [] body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts body))Qz1c39.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(checked_throw op body h t exn Op Args Cut M Run)as[Early|(pre & en & mid & Pre & Data & R & Qg & Call & End)].
- left;split;[exact Early|].
intros(Old & _);apply Bad.
exact(launcher_catch start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post Old).
- right;exists pre,en,mid;refine(conj Pre(conj Data(conj R(conj Qg(conj Call(conj End _)))))).
intro Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(prefix_ready_data bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qzdf8.reached_byte_order _ _ _ _ R)(eq_sym B)) Ready)as New.
destruct New as(Old & ev & rec & Fr & Gap & Live).
pose proof(proj1 Live)as(A & C & _).
pose proof(refund_throw ev rec Fr Gap en mid exn Me (Arena en R) Live Call)as W.
pose proof(refund_equal ev rec mid t End (proj1(proj1 W)))as Wt.
destruct(catch_refund start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
Mt Z Err Catch Fin Post)as(e & r & Et & Ct & Wy).
pose proof(proj1(proj1(proj1 Wt)))as(Ev & Cur & _).
unfold active_child in Et,Ev;rewrite Ev in Et;injection Et as <-;rewrite Cur in Ct;injection Ct as <-.
apply Bad;exact(refund_launcher start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C (refund_join ev rec _ _ _ W (refund_join ev rec _ _ _ Wt Wy)) Old).
Qed.
End Qz231e.

Module Qz231f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22f6 Qz3 Qz1 Qz1caf Qz1bf Qz1c5 Qz1c2 Qz7f Qz473 Qz1ca8 Qz17 Qz90 Qz10 Qz1911 Qz7e Qz50 Qz1919 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition launch_handler (s y:S)(Q:N->S->S->option(result 64)->Prop):Prop:=
exists pc (b:word 8) h t r,let en:=frame_call_state(before_selection s)pc in
let op:=w2n b in let body:=function_body(opcode_decl op) in
eval s(gas_load(strlit "ev")0)=Some pc /\
eval en frame_opcode_fetch=Some(ValWord(w2w b)) /\ ~priced_stack_at en b /\
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) /\
reached frame_iteration s frame_dispatch_call en /\reached frame_dispatch_call en body h /\
state_frame h=state_frame s /\evaluate(body,h)=(r,t) /\Q op h t r /\
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)).

Lemma launch_handler_run (x y:S):mapped x ->record_launch x y ->launch_handler x y (fun _ _ _ _=>True).
Proof.
intros M (pc & b & u & Pc & Fetch & Price & Kind & Site & Call & End).
set(s:=frame_call_state(before_selection x)pc)in *.
set(op:=w2n b)in *.
change(mapped s)in M.
assert(K:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by tauto.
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
exists pc,b,h,t,(Some(panSem.Return v)).
refine(conj Pc(conj Fetch(conj Price(conj K(conj Site(conj At(conj En(conj Hr (conj I _))))))))).
left;exists v;split;[reflexivity|now rewrite End].
- assert(Body:exists h t,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_exception _ s _ z op exn C Cen Hop DL Run)|exact(call_handler_exception4 _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
exists pc,b,h,t,(Some(Exception(strlit "EvmErr")exn)).
refine(conj Pc(conj Fetch(conj Price(conj K(conj Site(conj At(conj En(conj Hr (conj I _))))))))).
right;exists exn,(set_var(strlit "err")exn(set_locals(locals s)z)),u.
exact(conj eq_refl(conj Fin(conj eq_refl(conj Handler End)))).
Qed.

Import Qz2315 Qz2319 Qz2063 Qz51.

Import Qz231e Qz96d Qz5f Qz1a3.

Definition handler_gap bs tx msg fence first (y:S) op (h t:S) (r:option(result 64)):Prop:=
let P:=launcher_state bs tx msg fence first in
P h /\~P t /\
((op=244 \/op=250) ->
(exists value,r=Some(panSem.Return value) /\quiet_normal_gap bs tx msg fence first h y op) \/
(exists exn,r=Some(Exception(strlit "EvmErr")exn) /\quiet_throw_gap bs tx msg fence first h t op exn)).

Lemma launch_handler_loss (start x y:S) bs pl rows n bo arr tx log buf address msg fence first lo:
mapped x ->record_launch x y ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached frame_iteration x begin_generic en ->guest_arenas en) ->
let P:=launcher_state bs tx msg fence first in
P x ->~P y ->launch_handler x y (handler_gap bs tx msg fence first y).
Proof.
intros M Launch Post Arena P Good Bad.
destruct(launch_handler_run x y M Launch)as(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & En & Hr & _ & Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj _ Suffix))))))))).
split;[exact(launcher_same bs tx msg fence first x h En Good)|].
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
assert(Lost:~P t).
{ intro Ok;apply Bad.
destruct Suffix as[(v & _ & Fin)|(exn & z & u & _ & Z & Err & Catch & Fin)].
- exact(launcher_same bs tx msg fence first t y Fin Ok).
- exact(launcher_catch start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
(mapped_preserved _ _ _ _ Hr Mh) Z Err Catch Fin Post Ok). }
split;[exact Lost|intro Op].
destruct Suffix as[(v & -> & Fin)|(exn & z & u & -> & Z & Err & Catch & Fin)].
- left;exists v;split;[reflexivity|].
exact(quiet_normal_loss start h t y (w2n b) v bs pl rows n bo arr tx log buf address msg fence first lo Mh Op Hr Fin Post Bad).
- right;exists exn;split;[reflexivity|].
exact(quiet_throw_loss start h t y z u (w2n b) exn bs pl rows n bo arr tx log buf address msg fence first lo Mh Op Hr
(fun en R=>Arena en (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path R))) Z Err Catch Fin Post Bad).
Qed.
End Qz231f.

Module Qz2320.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1be Qz1ca3 Qzdb Qz3 Qz1 Qze5 Qzd8a Qz191 Qz17 Qz94d Qz2e4 Qz1a5 Qz5 Qz1a8 Qz152 Qzda Qzf70 Qz1a2 Qz342.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1f43.
Fixpoint chain_clear (mark:prog 64->bool) (n:nat)(p:prog 64):bool:=
match n,p with
|O,_=>true
|S k,DecCall _ _ _ _ q=>negb(mark p)&&chain_clear mark k q
|_,_=>false end.

Lemma marked_chain_frame {F} mark ev name tgt (u:state 64 F) n:
forall p tail s bound,paid_chain n p=Some tail ->chain_clear mark n p=true ->caller_path mark tgt u p s ->
mapped s ->frame_record ev ->active_child s ev ->
(bound=true ->has_word s name(ev+n2w 240)%w) ->
exists z,caller_path mark tgt u tail z /\mapped z /\active_child z ev /\
(forall a,operand_safe ev a ->memory z a=memory s a) /\
(scanned_to name n p bound=true ->has_word z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Clean Path M Fr Ev Prev.
- injection Cut as <-;exists s;exact(conj Path(conj M(conj Ev(conj (fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
cbn[chain_clear]in Clean;apply andb_true_iff in Clean as[Off Clean];apply negb_true_iff in Off.
lazymatch type of Path with caller_path _ _ _ (DecCall ?key ?sh ?f ?args ?q) _=>
destruct(operand_binding_price f)as[cost|]eqn:Price;[|discriminate Cut];
destruct(path_binding_result _ _ _ _ _ _ _ _ _ Off Path)as(pc & ls & rt & val & mid & (vs & Args & Look & _) & Run & Next);
set(y:=set_var key val(set_locals(locals s)mid))in *;
assert(Bind:binding_reaches s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);
destruct(paid_binding_frame s y key f args ev cost Price M Fr Ev Bind)as(Ey & Keep);
pose proof(binding_tracks_to name s y ev bound key f args M Ev Bind Prev)as Track;
destruct(IH q tail y (tracks_to name bound key f) Cut Clean Next (mapped_preserved _ _ _ _ Run M) Fr Ey Track)
as(z & PathZ & Mz & Ez & KeepZ & KeyZ);
exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _))));
[intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]
end.
Qed.
End Qz2320.

Module Qz2321.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f43 Qz1f44 Qz1ca3 Qzdb Qz1c2a Qz3 Qz1 Qz1853 Qz46 Qze5 Qzd8a Qz473 Qz191 Qz17 Qz971 Qz2e4 Qz5 Qz152 Qzda Qzf70.
Import Qz2320 Qz2257 Qz2252.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.



Definition sender_after_message op:=match funds_rest op with Dec _ _ _ q=>q|p=>p end.
Definition sender_after_target op:=match sender_after_message op with Dec _ _ _ q=>q|p=>p end.

Lemma sender_scan op:(op=241 \/op=242) ->
chain_clear sender_site 8(funds_setup op)=true /\
paid_chain 8(funds_setup op)=Some(funds_rest op) /\
scanned_to(masked_operand_name op)8(funds_setup op)false=true /\
funds_rest op=Dec(strlit "msg")One(frame_slot 112)(sender_after_message op) /\
spine_keeps(strlit "msg")sender_site(sender_after_message op)=true.
Proof. intros[->| ->];vm_compute;repeat split;reflexivity. Qed.

Lemma sender_targets:
spine_keeps(strlit "to")sender_site(sender_after_message 241)=true /\
sender_after_message 242=Dec(strlit "to")One from_target(sender_after_target 242) /\
spine_keeps(strlit "to")sender_site(sender_after_target 242)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz1f45.
Definition sender_addresses {F}(h u:state 64 F) ev (op:N):Prop:=
exists pm to,gas_cell h ev 112=panSem.Word pm /\has_word u(strlit "msg")pm /\
has_word u(strlit "to")to /\
(op=241 \/(operand_safe ev(pm+n2w 32)%w ->gas_cell h pm 32=panSem.Word to)).

Theorem sender_addresses_at {F}(h u:state 64 F)ev op tgt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
caller_path sender_site tgt u(funds_setup op)h ->
sender_addresses h u ev op.
Proof.
intros Op M Fr Ev Path.
destruct(sender_scan op Op)as(Clean & Cut & Scan & Sh & KeepMsg).
destruct(marked_chain_frame sender_site ev (masked_operand_name op)tgt u 8 _ _ h false Cut Clean Path M Fr Ev ltac:(discriminate))
as(z & Here & Mz & Ez & Keep & Mask).
specialize(Mask Scan);rewrite Sh in Here.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Here eq_refl)as(v & Read & Rest).
destruct(gas_cell h ev 112)as[pm]eqn:Ptr.
assert(Cell:gas_cell z ev 112=panSem.Word pm)by(unfold gas_cell;rewrite Keep by exact(message_safe ev Fr);exact Ptr).
rewrite(frame_slot_read z ev 112 pm Ez (scalar_frame_access z ev 112 Mz Fr ltac:(lia) eq_refl) Cell)in Read.
injection Read as <-.
assert(Msg:has_word u(strlit "msg")pm)by(unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest KeepMsg);apply lk_same).
destruct sender_targets as(KeepCall & Code & KeepCode).
destruct Op as[->| ->].
- exists pm,(ev+n2w 240)%w;refine(conj Ptr(conj Msg(conj _ (or_introl eq_refl)))).
unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest KeepCall).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mask.
- rewrite Code in Rest.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Rest eq_refl)as(rv & ReadTo & Tail).
set(x:=set_var(strlit "msg")(ValWord pm)z)in *.
assert(Key:has_word x(strlit "msg")pm)by apply lk_same.
unfold from_target in ReadTo;cbn[eval]in ReadTo;rewrite(increment_eval _ _ _ _ Key)in ReadTo.
cbn[ValWord mem_load mem_load_f]in ReadTo.
destruct(classical_dec _)in ReadTo;destruct(is_wf_shape _ _)in ReadTo;try discriminate ReadTo.
injection ReadTo as <-.
destruct(gas_cell z pm 32)as[to]eqn:At.
exists pm,to;refine(conj Ptr(conj Msg(conj _ (or_intror _)))).
+ unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Tail KeepCode),lk_same.
change(Some(Val(gas_cell z pm 32))=Some(ValWord to));now rewrite At.
+ intro Safe;unfold gas_cell in At;rewrite Keep in At by exact Safe;exact At.
Qed.
End Qz2321.

Module Qz2322.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf61 Qzed7 Qz464 Qz1be Qz21c4 Qz21c5 Qz1d6f Qz2317 Qz21c7 Qz223a Qz1bbd Qzdb Qz3 Qzfc9 Qz2da Qzd91 Qz46 Qze5 Qz4c Qz2bf Qzd8a Qz113c Qz1bed Qz45f Qz1c9a Qz1f24 Qz1c15 Qz17 Qz971 Qz944 Qzed6 Qz2ff Qz31f Qz7e Qz461 Qz51 Qz843 Qz484 Qz255 Qz5 Qz1a2 Qz5f.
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


Definition record_words (b t:state 64 F) (ptr:word 64):Prop:=
forall i,i<=96 ->gas_cell t ptr i=gas_cell b ptr i.

Lemma record_low i:i<=96 ->w2n(rec+n2w i)%w+8<=w2n ev.
Proof. intros Small;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. Qed.

Lemma record_store (x z:state 64 F) dst val r:
slot_write[72;184]dst val=true ->active_child x ev ->
evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->record_words x z rec.
Proof.
intros Sq Ev Run Flow.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev ptr v Sq Ev A V)as(i & wv & In & -> & ->).

intros j J;unfold gas_cell;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
intro Eq;pose proof(record_low j J)as L;rewrite Eq,Off in L by(cbn in In;lia);lia.
Qed.

Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).
Local Abbreviation Inv:=(fun x=>Live x /\record_words o x rec).

Lemma record_step (e y:state 64 F) f0 r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,member_name setup_writers f=true ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e Inv site f args) ->
Inv e ->evaluate(started_prefix(function_body f0),e)=(r,y) ->launch_flow r ->Inv y.
Proof.
intros Kind M Writers Ie Run Flow.
assert(Check:checked_extra_effects launch_store(effect_function launch_bnd 5)(started_prefix(function_body f0))=true)
by(destruct Kind as[->| ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B (((Reg & Cell) & Px) & Bf & Ga).
assert(H:operand_heap x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(regions_operand o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold above_active_frame;intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }

assert(T0:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B (Base & W);split;[exact(T x z E D B Base)|].
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact(W i I). }
refine(checked_extra_effects_sound _ e Inv T0 _(checked_function_invocation _ _ Inv T0 launch_bnd _ M 5)M launch_store _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix & W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:stack_effect f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(saved_writer_cell _ e ev rec (rec+n2w i)%w _ M Fr Gap (or_introl(ex_intro _ i(conj I eq_refl)))
site f args Test Here x p ls rt r0 z At (conj Sx(W i I)) Enter Body Fl)). }
unfold launch_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+ apply bool_decide_spec in Chg;split;[split|apply Step;rewrite Chg;reflexivity].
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
+ apply bool_decide_spec in Pop;split;[split|apply Step;rewrite Pop;reflexivity].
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
2:{ intros i I;rewrite <- (W i I);unfold gas_cell.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
apply Mem;left;pose proof(record_low i I);lia. }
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
+ exact(Writers site f args Wr Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At (Ix & W0) Body Fl;destruct q;try discriminate Sp.
split.
2:{ intros i I;rewrite <- (W0 i I).
exact(record_store x z _ _ r0 Sp (proj1(proj1(proj1(proj2(proj1(proj1 Ix)))))) Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W & Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(light_launch_store_keep x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

End Prefix.
End Qz2322.

Module Qz2323.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf61 Qzed7 Qz464 Qz1be Qz21c4 Qz21c5 Qz223b Qz1d6f Qz2322 Qz2317 Qz2258 Qz2257 Qz21c7 Qz223a Qz1ca3 Qz1bbd Qzdb Qz3 Qzfc9 Qz2da Qzd91 Qz46 Qze5 Qz2bf Qz248 Qz113c Qz1bed Qz1ca7 Qz1ca5 Qz45f Qz1c9a Qz1f24 Qz1c15 Qz17 Qz971 Qz944 Qzed6 Qz2ff Qz48b Qz31f Qz7e Qz461 Qz51 Qz843 Qz484 Qz5 Qz1a2 Qz5f.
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
Local Abbreviation Inv:=(fun x=>Live x /\record_words o x rec).

Theorem checked_record_boundary (e y:state 64 F) stmt bnd extra special r:
checked_extra_effects special(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->launch_bnd f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(member_name setup_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation stmt e Inv site f args) ->
(forall q,special q=true ->launch_store q=false ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
preserves_phrase stmt e Inv q) ->
Inv e ->evaluate(stmt,e)=(r,y) ->launch_flow r ->Inv y.
Proof.
intros Check Class M Writers Special Ie Run Flow.
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B (((Reg & Cell) & Px) & Bf & Ga).
assert(H:operand_heap x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(regions_operand o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold above_active_frame;intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }

assert(T0:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B (Base & W);split;[exact(T x z E D B Base)|].
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact(W i I). }
refine(checked_extra_effects_sound _ e Inv T0 _(checked_function_invocation _ _ Inv T0 bnd _ M 5)M special _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix & W).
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
+ apply bool_decide_spec in Chg;split;[split|apply Step;rewrite Chg;reflexivity].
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
+ apply bool_decide_spec in Pop;split;[split|apply Step;rewrite Pop;reflexivity].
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
destruct Full as(Ix & W0);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split.
2:{ intros i I;rewrite <- (W0 i I).
exact(record_store ev rec Fr Gap x z _ _ r0 Sp (proj1(proj1(proj1(proj2(proj1(proj1 Ix)))))) Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W & Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(light_launch_store_keep x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

Theorem checked_record_special (e y:state 64 F) stmt bnd extra special r:
checked_extra_effects special(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->launch_bnd f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,(member_name setup_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation stmt e Inv site f args) ->
(forall q,special q=true ->launch_store q=false ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
preserves_phrase stmt e Inv q) ->
Inv e ->evaluate(stmt,e)=(r,y) ->launch_flow r ->Inv y.
Proof.
intros Check Class M Writers.
exact(checked_record_boundary e y stmt bnd extra special r Check Class M
(fun site f args _=>Writers site f args)).
Qed.

Theorem paid_record_watch (e y:state 64 F) f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
preserves_invocation(before_mark funds_mark(function_body f0))e Inv site f args) ->
Inv e ->evaluate(before_mark funds_mark(function_body f0),e)=(r,y) ->launch_flow r ->Inv y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(checked_record_special e y _ no_getter extra sender_special r _ _ M _ _).
- destruct Kind as[->| ->];[exact(proj2(sender_check 241(or_introl eq_refl)))|exact(proj2(sender_check 242(or_intror eq_refl)))].
- intros f B;unfold no_getter in B;apply andb_true_iff in B as[B Ne].
unfold call_bnd,cc_bnd in B;unfold extra;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+ apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args[Wr|Ext] Here.
+ refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+ unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
* apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
* apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At (Ix & W) En Body Flow.
split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1ca7.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K & Fw).
pose proof(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r0 (proj1 Mx) Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite <-(W i I);unfold gas_cell;apply Keep;intros j J Eq.
pose proof(record_low ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No T;refine(sender_leaf _ e Inv q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End Qz2323.

Module Qz2324.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf61 Qzed7 Qz464 Qz1be Qz21c4 Qz21c5 Qz223b Qz1d6f Qz2322 Qz2317 Qz2258 Qz2257 Qz21c7 Qz223a Qz1ca3 Qz1bbd Qzdb Qz3 Qzfc9 Qz2da Qzd91 Qz46 Qze5 Qz2bf Qz248 Qz113c Qz1bed Qz1ca7 Qz1ca5 Qz45f Qz1c9a Qz1f24 Qz1c15 Qz17 Qz971 Qz944 Qzed6 Qz2ff Qz48b Qz31f Qz7e Qz461 Qz51 Qz843 Qz484 Qz5 Qz1a2 Qz5f.
Import Qz2323 Qz1cab Qz1cac Qz1cb0.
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
Local Abbreviation Inv:=(fun x=>Live x /\record_words o x rec).


Definition create_extras (second:bool) f :=
if second then create2_wr f else create_wr f ||bool_decide(f=strlit "get_account").
Definition creation_writers (second:bool) f :=bool_decide(f=strlit "extend_memory") ||create_extras second f.
Definition creation_prefix (second:bool):=
before_mark create_mark(function_body(if second then guestFn_op_create2 else guestFn_op_create)).
Definition creation_boundary second f :=
(launch_bnd f &&negb(member_name setup_writers f)) ||create_rd f ||creation_writers second f.






End Prefix.
End Qz2324.

Module Qz2325.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1f45 Qz21bf Qz1f43 Qz1ca3 Qzdb Qz3 Qz1 Qz46 Qze5 Qzd8a Qz1ebf Qz191 Qz17 Qz90 Qz5 Qz1181 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.





Import Qz21c0 Qz2321 Qz2252 Qz2257 Qz1f44 Qz31f Qz2ff Qz181b Qz7e Qz461 Qz473 Qz1c2a.
Import extra.

Fixpoint binding_args (mark:prog 64->bool) (q:prog 64):option(list(exp 64)):=
if mark q then match q with DecCall _ _ _ args _=>Some args|_=>None end
else match q with
|Dec _ _ _ b|DecCall _ _ _ _ b|Seq _ b=>binding_args mark b
|_=>None end.

Lemma binding_args_path {F} mark site (x h:state 64 F) q:
caller_path mark site x q h ->binding_args mark q=binding_args mark site.
Proof.
intros Path;induction Path;[reflexivity|..];cbn[binding_args];rewrite H;assumption.
Qed.

Lemma sender_argument op (h x:S) ev bs site args p ls rt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
reached(funds_setup op)h site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
Qz7e.entry_call x(strlit "get_account")args p ls rt ->current_key h x ev bs ->
exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\separated_block_account_key bs addr.
Proof.
intros Op M Fr Ev At Site Here (vs & Av & Look & _) (pm & addr & Ptr & Safe & Old & Now & Key).
pose proof(binding_spine_path sender_site sender_clear sender_closed _ (proj1(sender_check op Op)) h x site (proj1 M) At Site)as Path.
destruct(sender_addresses_at h x ev op site Op M Fr Ev Path)as(pm' & to & Ptr' & Msg & To & Mode).
rewrite Ptr in Ptr';injection Ptr' as <-.
assert(Args:binding_args sender_site (funds_setup op)=Some args).
{ rewrite(binding_args_path _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_ & <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[from_target]=Some args)in Args;injection Args as <-.
cbn[extra.OPT_MMAP]in Av;unfold from_target in Av;cbn[eval]in Av;rewrite(increment_eval _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
unfold gas_cell in Now;rewrite Now in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as <-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as <-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs;exists addr;split;[|exact Key].
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
End Qz2325.

Module Qz2326.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1f45 Qz21bf Qz1f43 Qz1ca3 Qzdb Qz3 Qz1 Qz46 Qze5 Qzd8a Qz1ebf Qz191 Qz17 Qz90 Qz5 Qz1181 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.





Import Qz21c0 Qz2321 Qz2252 Qz2257 Qz1f44 Qz31f Qz2ff Qz181b Qz7e Qz461 Qz473 Qz1c2a.
Import extra.


Import Qz2324 Qz2325 Qzda Qz2bf Qz2075 Qz431 Qz2f4 Qz51 Qz7f Qz2e4.
Definition account_mark(q:prog 64):bool:=
match q with
|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "get_account")
|_=>false end.
Definition account_bad:=Eval vm_compute in grow_bad account_mark [] 20.
Definition account_clear f:=negb(member_name account_bad f).
Example account_closed:forallb(excluded_entry account_mark account_clear)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Fixpoint preceding (q:prog 64):option(prog 64):=
if account_mark q then None else
match q with
|Dec _ _ _ b|DecCall _ _ _ _ b|Seq _ b=>if account_mark b then Some q else preceding b
|_=>None end.

Definition account_site:=match preceding(creation_prefix false)with
|Some(Dec _ _ _ b)=>b|_=>panLang.Skip end.
Lemma account_shape:
checked_binding_spine account_mark account_clear(creation_prefix false)=true /\
preceding(creation_prefix false)=Some(Dec(strlit "msg")One(frame_slot 112)account_site) /\
account_mark account_site=true /\binding_args account_mark(creation_prefix false)=Some[from_target].
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz2326.

Module Qz2327.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2326 Qzd95 Qz1cad Qz248 Qz191 Qz17 Qz90 Qz7e Qz50 Qz484 Qz5 Qzfbf Qz1c3a.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Definition size_test:=match gc_body with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Definition size_guard:=If size_test (Raise(strlit "EvmErr")(panLang.Const(n2w 4))) panLang.Skip.
Definition until_sender:=match before_mark account_mark gc_body with Seq _ b=>b|_=>panLang.Skip end.
Definition sender_site:=match prefix_target account_mark [] gc_body with Some q=>q|_=>panLang.Skip end.
Lemma sender_cut:prefix_target account_mark [] gc_body=Some sender_site /\
before_mark account_mark gc_body=Seq size_guard until_sender.
Proof. split;reflexivity. Qed.

Lemma size_error (s t:S) ex:
code s=guest_table ->
evaluate(before_mark account_mark gc_body,s)=(Some(Exception(strlit "EvmErr")ex),t) ->
state_frame t=state_frame s.
Proof.
intros C Run;rewrite(proj2 sender_cut),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(size_guard,s))as[[o|] u]eqn:Guard.
2:{ pose proof(if_raise_skip _ _ _ _ _ Guard)as ->.
exact(False_rect _(evm_error_free_sound _ (@evm_safe_callee_sound HostMemory.HostMemory 8)
until_sender ltac:(vm_compute;reflexivity)s t ex C Run)). }
injection Run as -> ->.
unfold size_guard in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s size_test)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;try discriminate Guard.
destruct(FLOOKUP _ _)in Guard;try discriminate Guard.
cbn[eval]in Guard;destruct(andb _ _)in Guard;try discriminate Guard;injection Guard as <- <-;reflexivity.
Qed.

Definition sender_run (en mid:S) r:Prop:=
exists x last,caller_path account_mark sender_site x gc_body en /\
reached gc_body en sender_site x /\evaluate(sender_site,x)=(r,last) /\state_frame mid=state_frame last.

Lemma find_sender (en mid:S) r:
mapped en ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(gc_body,en)=(r,mid) ->
(state_frame mid=state_frame en /\exists ex,r=Some(Exception(strlit "EvmErr")ex)) \/sender_run en mid r.
Proof.
intros M Shape Run.
enough((exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(before_mark account_mark gc_body,en)=(r,mid)) \/
exists x last,caller_path account_mark sender_site x gc_body en /\
reached gc_body en sender_site x /\evaluate(sender_site,x)=(r,last))
as[(ex & -> & Early)|(x & last & Path & Site & Bind)].
- left;split;[exact(size_error _ _ _ (proj1 M) Early)|now exists ex].
- right;exists x,last;destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit).
rewrite Run in Back;injection Back as <-;auto.
- destruct Shape as[(v & ->)|(ex & ->)].
+ destruct(checked_prefix_path _ _ _ _ (proj1 sender_cut) _ _ _ _ _(reached_root _ en)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
+ destruct(throwing_prefix_path _ _ _ (proj1 sender_cut) _ _ _ _ _ _(reached_root _ en)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.
End Qz2327.

Module Qz2328.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz51 Qz50 Qz3c.

Import Qz45b.
Import Qz352 Qz2f5 Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Import Qz45f.
Import Qz460.
Import Qz46f.
Import Qz470.
Import Qz471 Qz472.
Import Qz473 Qz475.
Import Qz2cd Qz2c1.
Import Qz2d4 Qz2bf Qzd9 Qz152 Qz2ce Qz2cb Qz2e4 Qze5 Qz4c Qz7f Qz2e3.
Import lemmas.
Import Qz479 Qzda.
Import Qz47b Qz47c Qz2be Qz2bc Qz44a.
Import Qz47d.
Import Qz47f.
Import Qz488 Qz352 Qz2f1.
Definition create_success_tail:=match successful_create_result with Seq _ q=>q|_=>panLang.Skip end.
Example create_success_structure:successful_create_result=Seq incorporate_success_call create_success_tail.
Proof. reflexivity. Qed.
End Qz2328.

Module Qz2329.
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
Import extra.
Import Qz3 Qz95d Qz1 Qz201d Qz120d Qzd8a Qz7 Qz17 Qz50 Qz484 Qz5 Qz2328 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition push_address:=discard "stack_push"[Var Local(strlit "av")].
Definition address_tail:=DecCall (strlit "av") (Comb [One;One;One;One]) (strlit "address_to_u256")
[Var Local(strlit "contract_address")] push_address.
Lemma address_tail_run {F}(s t:state 64 F)r:
code s=guest_table ->evaluate(address_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
exists x z,memory x=memory s /\globals x=globals s /\memaddrs x=memaddrs s /\be x=be s /\code x=code s /\evaluate(push_address,x)=(r,z) /\state_frame t=state_frame z.
Proof.
intros C E Flow;unfold address_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;try solve[injection E as <- <-;destruct Flow as[Bad|[v Bad]];discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;try solve[injection E as <- <-;destruct Flow as[Bad|[v Bad]];discriminate].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct Flow as[Bad|[v Bad]];discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|].
1-4,7-8:injection E as <- <-;destruct Flow as[Bad|[w Bad]];discriminate.
- destruct(_ && _)%bool in E;[|injection E as <- <-;destruct Flow as[Bad|[w Bad]];discriminate].
destruct(evaluate(push_address,_))as[o z]eqn:Z in E;injection E as <- <-.
destruct(address_call_data s u [Var Local(strlit "contract_address")] b ls rt v C ltac:(exists vs;auto) B)as(M & G).
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & By & _).
eexists;exists z;refine(conj _(conj _(conj _(conj _(conj _(conj Z eq_refl)))))).
all:first[exact M|exact G|exact D|exact By|exact(evaluate_code_invariant _ _ _ _ B)].
- injection E as <- <-;destruct Flow as[Bad|(w & Eq)];[discriminate|injection Eq as -> ->].
rewrite C in L;exfalso.
exact(evm_safe_callee_sound 6 (strlit "address_to_u256") ltac:(vm_compute;reflexivity) vs b ls rt L (set_locals ls(dec_clock s)) u w C B).
Qed.

Lemma creation_clear_data {F}(s t:state 64 F) ev empty:
code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(creation_set_retdata,s)=(None,t) ->
globals t=globals s /\forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros C Ev Empty Run;rewrite creation_set_retdata_shape in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & out & z & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "empty"))as[ptr|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(clear_return_footprint entry z ev empty out)end;try assumption.
unfold has_word;cbn[set_locals locals];vm_compute;reflexivity.
Qed.

Lemma creation_tail_run {F}(s t:state 64 F) r ev empty:
code s=guest_table ->active_child s ev ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(create_success_tail,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
mapped s ->exists x z,mapped x /\globals x=globals s /\memaddrs x=memaddrs s /\be x=be s /\
(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory x a=memory s a) /\
evaluate(push_address,x)=(r,z) /\state_frame t=state_frame z.
Proof.
intros C Ev Emp Run Flow.
change(evaluate(Seq creation_set_retdata address_tail,s)=(r,t))in Run.
destruct(cleanup_step_then creation_set_retdata address_tail s t r
ltac:(apply(evm_error_free_sound _ (@evm_safe_callee_sound F 16));vm_compute;reflexivity) C Run Flow)as(y & Clear & Tail).
destruct(creation_clear_data s y ev empty C Ev Emp Clear)as(G & W).
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _).
destruct(address_tail_run y t r (eq_trans(evaluate_code_invariant _ _ _ _ Clear) C) Tail Flow)as(x & z & Mem & Gl & Dx & Bx & Cx & Push & End).
intros M;exists x,z.
assert(Mx:mapped x)by(split;[rewrite Cx;exact(proj1(mapped_preserved _ _ _ _ Clear M))|rewrite Dx;exact(proj2(mapped_preserved _ _ _ _ Clear M))]).
refine(conj Mx(conj _(conj _(conj _(conj _(conj Push End)))))).
- exact(eq_trans Gl G).
- exact(eq_trans Dx D).
- exact(eq_trans Bx B).
- intros a I;rewrite Mem;exact(W a I).
Qed.
End Qz2329.

Module Qz232a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2327 Qz2326 Qz2329 Qz1f44 Qz21c8 Qzdb Qz1c2a Qz1 Qz1cad Qz201d Qz18c1 Qz46 Qz2b2 Qze5 Qz7f Qzd8a Qz1ebf Qz1a8a Qz191 Qz90 Qz5 Qzfbf Qzda Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.
Import lemmas.

Definition call_data_exp:exp 64:=match gc_body with Seq _ (Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Definition sender_read:=Dec(strlit "msg")One(frame_slot 112)
(Dec(strlit "sender_address")One from_target sender_site).
Lemma sender_shape:gc_body=Seq size_guard
(Dec(strlit "call_data")One call_data_exp
(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))(Seq creation_set_retdata sender_read))).
Proof. reflexivity. Qed.

Definition clear_step (en x:S) ev:Prop:=
globals x=globals en /\memaddrs x=memaddrs en /\be x=be en /\
(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory x a=memory en a).

Lemma sender_path (en x:S) ev bs msg:
code en=guest_table ->frame_record ev ->active_child en ev ->empty_word en ->
target_location en ev msg bs ->w2n msg+176<=scratchStart ->
caller_path account_mark sender_site x gc_body en ->
clear_step en x ev /\exists addr,has_word x(strlit "sender_address")addr /\separated_block_account_key bs addr.
Proof.
intros C Fr Ev (w & Empty) (pm & addr & Ptr & Field & Key & Loc) Bound Path.
rewrite sender_shape in Path.
destruct(Qz18c1.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
pose proof(if_raise_skip _ _ _ _ _ Guard)as ->.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & _ & P1).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & Emp & P2).
destruct(Qz18c1.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
unfold sender_read in P3.
destruct(caller_path_dec _ _ _ _ _ _ _ _ P3 eq_refl)as(m & Read & P4).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P4 eq_refl)as(v & ReadAddr & Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
subst x.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _).
destruct(creation_clear_data (set_var(strlit "empty")empty(set_var(strlit "call_data")cd en)) y ev w C Ev Empty Clear)as(G & W).
change(globals y=globals en)in G.
change(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory y a=memory en a)in W.
split;[exact(conj G(conj D(conj B W)))|].
assert(Ey:active_child y ev)by(unfold active_child;rewrite G;exact Ev).
assert(P:gas_cell y ev 112=panSem.Word pm).
{ unfold gas_cell;rewrite W;[exact Ptr|].
intros i I Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia. }
assert(A:gas_cell y pm 32=panSem.Word addr).
{ unfold gas_cell;rewrite W;[exact Field|].
intros i I Eq;apply(f_equal (@w2n 64))in Eq.
destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;cbn in I.
rewrite (frame_slot_offset ev i)in Eq by(change(dimword 64)with 18446744073709551616;lia).
destruct Loc as[->|Top];[rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;change(scratchStart)with 2952790016 in Bound;lia)|];lia. }
pose proof(Qz1a8a.loaded_word y _ _ pm m (gas_address_eval y _ _ 112 Ey) P Read)as ->.
set(z:=set_var(strlit "msg")(ValWord pm)y)in *.
assert(M:has_word z(strlit "msg")pm)by(unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Qz1a8a.loaded_word z _ _ addr v (increment_eval z _ _ (n2w 32) M) A ReadAddr)as ->.
exists addr;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Key].
Qed.
End Qz232a.

Module Qz232b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2326 Qz191 Qz248 Qz2327 Qz232a Qz21c8 Qz3 Qz1 Qz1cad Qz1cae Qz2b2 Qze5 Qzd8a Qz1ebf Qz17 Qz944 Qz90 Qz2ff Qz7e Qz50 Qz5 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.
Definition after_sender:=match sender_site with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition sender_args:=[Var Local(strlit "sender_address"):exp 64].
Lemma sender_binding:sender_site=DecCall(strlit "sender")One(strlit "get_account")sender_args after_sender.
Proof. reflexivity. Qed.

Definition sender_getter (en mid:S) ev bs r:Prop:=
exists x ls rt z val last addr,
caller_path account_mark sender_site x gc_body en /\reached gc_body en sender_site x /\clear_step en x ev /\
Qz7e.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt /\
reached gc_body en(function_body guestFn_get_account)(set_locals ls(dec_clock x)) /\
has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\separated_block_account_key bs addr /\
evaluate(function_body guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
reached gc_body en after_sender(set_var(strlit "sender")val(set_locals(locals x)z)) /\
evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\
state_frame mid=state_frame last.

Lemma sender_getter_run (en mid:S) ev msg bs r:
mapped en ->frame_record ev ->active_child en ev ->empty_word en ->
target_location en ev msg bs ->w2n msg+176<=scratchStart ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
sender_run en mid r ->sender_getter en mid ev bs r.
Proof.
intros M Fr Ev Emp Target Bound Flow (x & y & Path & Site & Bind & Exit).
destruct(sender_path en x ev bs msg(proj1 M)Fr Ev Emp Target Bound Path)as(Clear & addr & A & Key).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
rewrite sender_binding in Bind.
enough(exists b ls rt z val last,Qz7e.entry_call x(strlit "get_account")sender_args b ls rt /\
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
shape_of val=One /\shape_of val=rt /\
evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\
state_frame y=state_frame last)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
{ pose proof Entry as(vs & Args & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
exists x,ls,rt,z,val,last,addr.
refine(conj Path(conj Site(conj Clear(conj Entry(conj _ (conj _ (conj Key(conj Run(conj _ (conj Tail(eq_trans Exit End))))))))))).
- rewrite sender_binding in Site;exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ x _ _ _ Entry)).
- cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-;reflexivity|discriminate Look].
- rewrite sender_binding in Site;exact(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Run Shape Ty)). }
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(Qz1cae.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(Qz1cae.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:evm_quiet_fn(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(b,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ sender_args b ls rt(proj1 Mx)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.
End Qz232b.

Module Qz232c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2326 Qz191 Qz248 Qz2327 Qz232a Qz21c8 Qz3 Qz1 Qz1cad Qz1cae Qz2b2 Qze5 Qzd8a Qz1ebf Qz17 Qz944 Qz90 Qz2ff Qz7e Qz50 Qz5 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Import Qz232b Qz944 Qz1c13.

Definition compare_args:=match after_sender with DecCall _ _ _ a _=>a|_=>[] end.
Lemma compare_shape:after_sender=DecCall(strlit "insufficient")One(strlit "u256_lt")compare_args gc_t1.
Proof. reflexivity. Qed.

Lemma compare_frame (s z:S) b ls rt r:
code s=guest_table ->Qz7e.entry_call s(strlit "u256_lt")compare_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,z) ->state_frame z=state_frame s.
Proof.
intros C (vs & A & Look & _) Run.
assert(Fn:FLOOKUP guest_table(strlit "u256_lt")=Some(
[(strlit "a",Comb [One;One;One;One]);(strlit "b",Comb [One;One;One;One])],
(function_body guestFn_u256_lt,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(read_only_observation (fun x:S=>x) (fun _=>false) ltac:(intros f B;discriminate B)
(function_body guestFn_u256_lt) eq_refl (set_locals ls(dec_clock s)) z r C Run).
Qed.

Lemma compare_run (s t:S) r:
mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) ->
exists u last,reached after_sender s gc_t1 u /\state_frame u=state_frame s /\
(forall key,key<>strlit "insufficient" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\
evaluate(gc_t1,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Flow Bind;rewrite compare_shape in Bind|-*.
enough(exists b ls rt z val last,Qz7e.entry_call s(strlit "u256_lt")compare_args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=One /\shape_of val=rt /\
evaluate(gc_t1,set_var(strlit "insufficient")val(set_locals(locals s)z))=(r,last) /\
state_frame t=state_frame last)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
{ exists(set_var(strlit "insufficient")val(set_locals(locals s)z)),last.
refine(conj _(conj (compare_frame _ _ _ _ _ _ (proj1 M) Entry Run)(conj _(conj Tail End)))).
- exact(reached_child _ _ _ _ _ _ (reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(Qz1cae.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(Qz1cae.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:evm_quiet_fn(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(b,set_locals ls(dec_clock s))(proj1 M)(quiet_callee s _ compare_args b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.

Import Qz1f26.
Lemma rejected_creation_shape:
gc_rej1=Seq cr_push(panLang.Return(panLang.Const(n2w 0))).
Proof. reflexivity. Qed.

Lemma rejected_creation_stops (s t:S):evaluate(gc_rej1,s)<>(None,t).
Proof.
rewrite rejected_creation_shape;intro E.
destruct(seq_split _ _ _ _ _ E)as[(m & _ & Run)|(Bad & _)];[|contradiction].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
Qed.

Definition creation_warming (s t:S) r:Prop:=
exists u last,reached after_sender s gc_rest1 u /\state_frame u=state_frame s /\
(forall key,key<>strlit "insufficient" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\
evaluate(gc_rest1,u)=(r,last) /\state_frame t=state_frame last.

Lemma split_comparison (s t:S) r:
mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) ->
(exists u last,state_frame u=state_frame s /\evaluate(gc_rej1,u)=(r,last) /\state_frame t=state_frame last) \/
creation_warming s t r.
Proof.
intros M F E;destruct(compare_run s t r M F E)as(u & last & Visit & Eq & Keys & Run & Exit).
rewrite(proj2 gc_cut1)in Visit,Run.
destruct(seq_split _ _ _ _ _ Run)as[(m & Guard & Tail)|(_ & Guard)].
- pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Guard))as R.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u gc_c1)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;[exact(False_rect _(rejected_creation_stops u m Guard))|].
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-.
right;exists u,last;exact(conj R(conj Eq(conj Keys(conj Tail Exit)))).
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct F as[(v & ->)|(v & ->)];destruct(eval u gc_c1)as[[[w]| |]|]in Guard;try discriminate Guard;
destruct(negb _)in Guard;try solve[rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;discriminate Guard];
left;exists u,last;exact(conj Eq(conj Guard Exit)).
Qed.
End Qz232c.

Module Qz232d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz224e Qz1ca3 Qz2078 Qz3 Qzf6c Qzf91 Qz2f4 Qze5 Qz248 Qz473 Qz17 Qz971 Qzf87 Qzf88 Qz2076 Qz2ff ReachKey Qz31f Qz7e Qz5 Qzf70 Qz2075.
Import Qz2bf Qz1 Qz4b Qz2252 Qzf8d Qz225a Qz46.
Import extra.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.

Definition cost_call(q:prog 64):bool:=match q with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost")
|_=>false end.
Definition cost_bad:=Eval vm_compute in grow_bad cost_call [] 20.
Definition cost_clear f:=negb(member_name cost_bad f).
Definition unexpected_cost op q:=cost_call q && match q with
|panLang.DecCall _ _ _ [Var Local name] _=>negb(bool_decide(name=masked_operand_name op))
|_=>true end.

Example cost_closed:forallb(excluded_entry cost_call cost_clear)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Example funds_cost_scan op:(op=241 \/op=242) ->
donly cost_call cost_clear 8(funds_setup op)=true /\
rrk_check cost_call cost_clear (fun _=>true)(fun _=>true)(masked_operand_name op)(funds_rest op)=true /\
forallb(excluded_entry(unexpected_cost op)cost_clear)(functions guestAst)=true /\
excludes_site(unexpected_cost op)cost_clear(funds_setup op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Lemma funds_cost_operand {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->frame_record ev ->
message_setup_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
forall site x args p ls rt,reached(funds_setup op)e site x ->calls_here site(strlit "calculate_delegation_cost")args ->
Qz7e.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Enter.
destruct(funds_scan op Op)as(Cut & _ & Scan & _).
destruct(funds_cost_scan op Op)as(Only & Check & Closed & No).
assert(Mk:cost_call site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(chain_reach cost_call cost_clear(masked_operand_name op)cost_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr (or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & Kz).
pose proof(proj2(rrk_sound cost_call cost_clear (fun _=>true)(fun _=>true)(masked_operand_name op)(funds_rest op)z
(fun _=>True)(ev+n2w 240)%w (fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold operand_invocation;intros;exact I)cost_closed(funds_rest op)Check
z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)No At)as E.
unfold unexpected_cost in E;rewrite Mk in E.
assert(Args:args=[Var Local(masked_operand_name op)]).
{ destruct site;try discriminate E;destruct Here as(_ & <-).
repeat match type of E with context[match ?u with _=>_ end]=>destruct u;try discriminate E end.
cbn[andb]in E;apply Bool.negb_false_iff in E;apply bool_decide_spec in E;now subst. }
subst args;destruct Enter as(vs & Av & Look & _).
cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.

Lemma cost_lookup_arg (e:state 64 HostMemory.HostMemory) ev bs tx p ls rt:
mapped e ->frame_record ev ->has_word e(strlit "addr")(ev+n2w 240)%w ->
Qz7e.entry_call e(strlit "ext_code_of")[Var Local(strlit "addr")]p ls rt ->
lookup_arg bs tx(set_locals ls(dec_clock e)).
Proof.
intros M (Floor & Roof & _) Key (vs & Av & Look & _).
exists(ev+n2w 240)%w;split.
- cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
- left;change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qz232d.

Module Qz232e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz1cba Qz21c5 Qz2255 Qz224f Qz224c Qz1d6e Qzd62 Qz3 Qzf91 Qzf8d Qz2da Qz13d6 Qz46 Qze5 Qzf8a Qzd8a Qz473 Qzd57 Qz1bed Qz11fa Qz17 Qz1aab Qz2ff Qz31f Qz7e Qz50 Qz51 Qz255 Qz5 Qz67b Qz1d Qz1197 Qz162 Qz1a2.
Import Qz232d Qz1 Qzf42 Qz5f Qz1ca3 Qz248 Qz225a Qz2256 Qz2238 Qz2237 Qz21c1 Qz21c8 Qzdea Qz11f5 Qz11d3 Qz11da Qz843 Qz11a3.
Import Qz2257.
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

Lemma paid_fresh ev rec a (x y:S):
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fresh_step x y ->Live ev rec a x ->Live ev rec a y.
Proof.
intros Fr Gap Clear Before After Step ((Wa & Lx & (((Rt & Cache & Idx) & Handles) & O & L) & Saved) & Bg).
destruct(setup_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y
Fr Gap Clear Before After Step (conj(conj Wa Lx)Bg))as((Wy & Ly) & By).
destruct Step as(hp & stop & Frame & Keys & Hi).
pose proof(runtime_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop Rt Frame)as Ry.
destruct Frame as[H P Al Bounds _ _ D B Keep].
destruct(proj2(paid_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rt Ry H D B
(fun q _=>Keep q)) O L)as(Low & Rest).
refine(conj(conj Wy(conj Ly(conj(conj(conj(conj Ry _) _) Rest) (target_trans s x y ev msg Saved(conj Low _)))))By).
- exact(bounded_message_indexes x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop Rt H P (proj1 Bounds) Cache Idx D B(fun q End _=>Keep q End)).
- pose proof Rt as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Top & End & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Slots:forall j,j+8<=176 ->load_table(memory y)msg j=load_table(memory x)msg j).
{ intros j Off;unfold load_table;rewrite Keep;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles.
- intros q High;apply Hi;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
Qed.

Lemma paid_data ev rec a (x y:S):
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Live ev rec a x ->Live ev rec a y.
Proof.
intros Fr Gap Clear Before After E D B ((Wa & Lx & (Ix & Rest) & Saved) & Bg).
destruct(setup_read s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Fr Gap Clear Before After x y E D B (conj(conj Wa Lx)Bg))as((Wy & Ly) & By).
destruct(paid_fields_data x x y tx msg(conj eq_refl Rest) E D B)as(Low & More).
refine(conj(conj Wy(conj Ly(conj(conj(lookup_handles_data x y _ _ _ _ _ _ _ _ _ _ _ _ Ix E D B)More)
(target_trans s x y ev msg Saved(conj Low _)))))By).
intros q _;exact(f_equal(fun m=>m q)(f_equal fst E)).
Qed.
Definition paid_leaf_failure (h:S) f0 ev:Prop:=
exists u a site f args x p ls rt val z,
frame_record ev /\w2n u+104<=w2n ev /\
copy_clear ev u a /\handler_outside ev u a /\cellP s ev u a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive") /\calls_here site f args /\
reached(before_mark funds_mark(function_body f0))h site x /\Live ev u a x /\
Qz7e.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\
(f=strlit "ext_code_of" ->~lookup_arg bs tx (set_locals ls(dec_clock x))) /\(f=strlit "get_account" ->sender_site site=true) /\
~Live ev u a z.

Theorem reduce_paid_price h op ev:
(op=241 \/op=242) ->let f0:=opcode_decl op in
state_frame h=state_frame s ->guest_arenas s ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
mapped h ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
paid_failure s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
paid_leaf_failure h f0 ev.
Proof.
intros Op f0 E Ga Root Mh Before After Safe (rec & a & site & f & args & x & p & ls & rt & val & z &
Fr & Gap & Clear & Hand & Cell & Names & Here & At & LiveX & Enter & Run & Cold & Site & Ext & Sender & Lost).
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Other].
2:{ assert(N:f=strlit "warm_address" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive")by tauto.
exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split]. }
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark funds_mark(function_body f0))h cost_program en).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Addr:has_word en(strlit "addr")(ev+n2w 240)%w).
{ exact(funds_cost_operand op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga (proj1 Cell) Root)
site x args _ ls rt At Here Enter). }
exfalso;apply Lost.
refine(price_suffix en z val (Live ev rec a) Mx Run
(fun u v=>paid_data ev rec a u v Fr Gap Clear Before After) (fun u I=>proj2(proj2 I))
(fun u v=>paid_fresh ev rec a u v Fr Gap Clear Before After) _).
intros b l ty v y Ent Body.
assert(AtEn:Live ev rec a en)by exact(paid_data ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX).
assert(Call:calls_here cost_program(strlit "ext_code_of")[Var Local(strlit "addr")])by(split;reflexivity).
exact(Safe rec a _ _ en b l ty v y Fr Gap Clear Call Path AtEn Ent Body
(cost_lookup_arg en ev bs tx b l ty Mx Fr Addr Ent)).
Qed.
End Loss.
End Qz232e.

Module Qz232f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz21c5 Qz21b1 Qz224f Qz2253 Qz224c Qz1f41 Qzd62 Qz3 Qz2f5 Qz1 Qz13d6 Qz119e Qz119d Qz436 Qze5 Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz11d3 Qz2ff Qz60f Qz7e Qz9ff Qz1a3 Qz5 Qz1d2e Qz1d33 Qz1d Qz9ec.
Import Qz2237 Qz1f42 Qz1175 Qzf61.
Import Qz11da Qz45b Qz31f Qz1a2 Qz2322 Qz1918 Qzf95 Qz1bb9 Qz1c0b Qz46 Qz13ce Qz1569 Qz255 Qz113c Qz5f Qzdb Qz45f Qz944 Qz225a Qz248.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma record_scratch (s t:S) ev rec:
executing_stack_state s ev rec ->w2n rec+104<=w2n ev ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->record_words s t rec.
Proof.
intros St Gap Keep i I;unfold gas_cell;apply Keep.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);pose proof(executing_stack_floor s ev rec St);lia.
Qed.
Lemma record_trans (s x t:S) rec:record_words s x rec ->record_words x t rec ->record_words s t rec.
Proof. intros A B i H;exact(eq_trans(B i H)(A i H)). Qed.

Lemma record_extend (start x z:S) site ev rec args p ls rt r:
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
record_words x z rec.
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

intros i I;unfold gas_cell;apply Hz.
all: pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
try (intro Eq;apply(f_equal w2n)in Eq);
rewrite ?frame_slot_offset in * by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma record_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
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
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec.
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
intros i I;unfold gas_cell.
assert(Bound:w2n rec<=w2n(rec+n2w i)%w)by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys en z target v (rec+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Path U P Time Sponge Idx Order Addr Mode Sp (N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound) Run).
Qed.
End Qz232f.

Module Qz2330.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz232c Qz232b Qz2316 Qz21c8 Qz225a Qz232e Qz2251 Qz2322 Qz232f Qz224f Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qze5 Qzd57 Qz7 Qz1c13 Qz17 Qz944 Qz2ff Qz7e Qz50 Qz51 Qz843 Qzf83 Qz5 Qz64.
Import Qz21c2 Qz1aa7 Qzf0b.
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

Definition warm_args:=[Var Local(strlit "contract_address"):exp 64].
Definition warm_call:=panLang.Call(Some(None,None))(strlit "warm_address")warm_args.
Definition after_warm:=match gc_rest1 with Seq _ rest=>rest|_=>panLang.Skip end.
Lemma warm_shape:gc_rest1=Seq warm_call after_warm.
Proof. reflexivity. Qed.

Theorem run_warm (x t:S) ev rec a ca:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word x(strlit "contract_address")ca ->
warm_relative_key x(load_table(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(warm_call,x)=(None,t) ->
preserves_regions x t bs tx msg fence first /\Live ev rec a t /\record_words x t rec /\
(forall q,scratchStart<=w2n q ->memory t q=memory x q).
Proof.
intros M Fr Gap Cls Before After Key Safe ((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga) Write.
unfold warm_call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:Qz7e.entry_call x(strlit "warm_address")warm_args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
assert(Arg:has_word(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[warm_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look]. }
destruct(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a warm_args p l sh _
M Fr Gap Cls Before After (conj(conj Wa(conj Da Lx))(conj Bf Ga)) Enter Body I
(ex_intro _ ca(conj Arg Safe)))as((Wz & Dz & Lz) & Bg).
destruct(paid_warm_call x z ev warm_args p l sh val bs pl rows n bo arr tx log buf msg fence first ca
M Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
split.
{ assert(Self:setup_context x bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x).
{ split;[split;[split|split]|exact(conj Bf Ga)].
- intros owns R;exists owns;auto.
- exact(conj(proj1(proj2 Wa))(conj(proj1(proj2(proj2 Wa)))eq_refl)).
- split;intros;assumption.
- exact Lx. }
pose proof(setup_warm_call x bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a warm_args p l sh _
M Fr Gap Cls Before After Self Enter Body I(ex_intro _ ca(conj Arg Safe)))as Back.
intros owns R;destruct(proj1(proj1(proj1 Back)) owns R)as(more & Rz & Ext).
exists more;exact(conj(owning_state_frame z (set_locals(locals x)z) bs tx msg fence first more eq_refl Rz)Ext). }
split;[|exact(conj(record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)High)].
refine(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a z (set_locals(locals x)z)
Fr Gap Cls Before After eq_refl eq_refl eq_refl _).
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.
Qed.

Definition warmed_run (post last:S) ev rec ca o:Prop:=
exists u w final,
reached after_sender post gc_rest1 u /\state_frame u=state_frame post /\
evaluate(warm_call,u)=(None,w) /\reached after_sender post after_warm w /\
has_word w(strlit "contract_address")ca /\Live ev rec (ev+n2w 112)%w w /\
record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,runtime_tables_owning w bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_warm,w)=(o,final) /\state_frame last=state_frame final.

Theorem reach_warm (post last:S) ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word post(strlit "contract_address")ca ->warm_relative_key post(load_table(memory post)ev 168)ca ->
Live ev rec (ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,runtime_tables_owning post bs tx msg fence first owns /\owns ca 24) ->
creation_warming post last o ->warmed_run post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow (owns & R & Own) (u & final & At & Eq & Loc & Run & Exit).
pose proof(path_mapped _ _ _ _ M At)as Mu.
rewrite warm_shape in Run.
destruct(seq_split _ _ _ _ _ Run)as[(w & Warm & Tail)|(_ & Bad)].
2:{ exfalso;pose proof Bad as B.
unfold warm_call in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(evm_free_sound(warm_call,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:has_word u(strlit "contract_address")ca)by(unfold has_word;rewrite Loc by discriminate;exact Key).
assert(SafeU:warm_relative_key u(load_table(memory u)ev 168)ca).
{ change(warm_relative_key(state_frame u)(load_table(memory(state_frame u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After (f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)L)as Lu.
destruct(run_warm u w ev rec _ ca Mu Fr Gap Cls Before After KeyU SafeU Lu Warm)as(Pres & Lw & Rec & High).
destruct(Pres owns(owning_state_frame post u bs tx msg fence first owns Eq R))as(more & Rw & Ext).
exists u,w,final;refine(conj At(conj Eq(conj Warm(conj _(conj _(conj Lw(conj _(conj _(conj (ex_intro _ more(conj Rw(Ext ca 24 Own)))(conj Tail Exit)))))))))).
- rewrite warm_shape in At;exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Warm)).
- unfold has_word;rewrite(discard_call_locals _ _ _ _ Warm);exact KeyU.
- intros i I;
unfold gas_cell;rewrite <-(f_equal memory Eq:memory u=memory post);exact(Rec i I).
- intros q Q;rewrite <-(f_equal memory Eq:memory u=memory post);exact(High q Q).
Qed.
End Loss.
End Qz2330.

Module Qz2331.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2330 Qz3 Qz1 Qz1cae Qz17 Qz944 Qz90 Qz7e Qz50 Qz5 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Definition after_alive:=match after_warm with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma alive_shape:after_warm=DecCall(strlit "alive")One(strlit "is_account_alive")warm_args after_alive.
Proof. reflexivity. Qed.

Theorem run_alive (s t:S) r ca:
mapped s ->has_word s(strlit "contract_address")ca ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_warm,s)=(r,t) ->
exists ls z val last,
let en:=set_locals ls(dec_clock s)in
let post:=set_var(strlit "alive")val(set_locals(locals s)z)in
reached after_warm s(function_body guestFn_is_account_alive)en /\
has_word en(strlit "addr")ca /\
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return val),z) /\
reached after_warm s after_alive post /\has_word post(strlit "contract_address")ca /\
evaluate(after_alive,post)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Key Flow Bind;rewrite alive_shape in Bind|-*.
enough(exists b ls rt z val last,Qz7e.entry_call s(strlit "is_account_alive")warm_args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=One /\shape_of val=rt /\
evaluate(after_alive,set_var(strlit "alive")val(set_locals(locals s)z))=(r,last) /\
state_frame t=state_frame last)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
{ pose proof Entry as(vs & Args & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
exists ls,z,val,last.
refine(conj _(conj _(conj Run(conj _(conj _(conj Tail End)))))).
- exact(reached_child _ _ _ _ _ _ (reached_root _ _)(bound_run _ _ _ _ _ s _ _ _ Entry)).
- cbn[warm_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-;reflexivity|discriminate Look].
- exact(reached_child _ _ _ _ _ _ (reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key. }
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(Qz1cae.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(Qz1cae.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:evm_quiet_fn(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(b,set_locals ls(dec_clock s))(proj1 M)(quiet_callee s _ warm_args b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.
End Qz2331.

Module Qz2332.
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
Import Qz72 Qz3 Qz2a5 Qz2f4 Qz119d Qz356 Qz31a Qz316 Qz17 Qz5dd Qz78e Qz390 Qz40a Qzc77 Qz119b Qz5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* get_account keeps ev, cur_cont, evm_empty and frame_mem_ptr. *)
Example paid_opt_frame_globals:
call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_get_account_optional)=true /\
call_global_check(strlit "cur_cont")(enabled(checked_keys(strlit "cur_cont")))(function_body guestFn_get_account_optional)=true /\
call_global_check(strlit "evm_empty")(enabled(checked_keys(strlit "evm_empty")))(function_body guestFn_get_account_optional)=true /\
call_global_check(strlit "frame_mem_ptr")(enabled(checked_keys(strlit "frame_mem_ptr")))(function_body guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example paid_opt_scratch_check:arena_check ext_scratch_calls(function_body guestFn_get_account_optional)=true.
Proof. vm_compute;reflexivity. Qed.
Example paid_opt_heap_checks:
check_marks [] (function_body guestFn_get_account_optional)=true /\writes_other_heap(function_body guestFn_get_account_optional)=true /\
excludes_site mem_init_mark after_memory_init(function_body guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem paid_opt_returns_scratch {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return v),t) ->scratch_value sp(globals t).
Proof.
intros M Sp Run.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) ext_scratch_helpers ext_scratch_seed (ext_scratch_seed_env sp))as Env.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ paid_opt_scratch_check s t _ M Sp Run Logic.I).
Qed.

Theorem paid_opt_frame_keys {F}(s t:state 64 F) r:
code s=guest_table ->evaluate(function_body guestFn_get_account_optional,s)=(r,t) ->
forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct paid_opt_frame_globals as(G1 & G2 & G3 & G4).
destruct K as[->|[->|[->| ->]]].
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G1 s t r C Run).
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G2 s t r C Run).
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G3 s t r C Run).
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G4 s t r C Run).
Qed.

Theorem paid_opt_heap_grows {F}(s t:state 64 F) low ret:
code s=guest_table ->allocated_through low(globals s) ->evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->allocated_through low(globals t).
Proof.
intros C Init Run;destruct paid_opt_heap_checks as(A & B & Cc).
exact(returning_marked_heap_floor _ s t low ret C A B Cc Init Run).
Qed.
End Qz2332.

Module Qz2333.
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
Import Qz993 Qz2a0 Qz9b7 Qzd62 Qz3 Qz1 Qz17 Qz1aa4 Qze93 Qz2ff Qzcfa Qz7e Qzf17 Qz50 Qz2041 Qzd6c Qz5 Qz6b0 Qz22ad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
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

Lemma resident_frame (s t:S):RM s ->state_frame t=state_frame s ->P s ->RM t /\P t.
Proof.
intros R E I;exact(conj(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ E R)(Frame s t R E I)).
Qed.

Lemma resident_mark (s t:S) key:
RM s ->mapped s ->TK s key ->BK s key ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->P s ->
RM t /\TK t key /\BK t key /\P t.
Proof.
intros R M K B A Run I.
destruct(returning_transaction_mark_keeps_resident_key s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 key (or_introl eq_refl) ltac:(cbn;lia) M R K A Run)as(T & Kt).
exact(conj T(conj Kt(conj(transaction_read_keeps_block_repeat s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key R B (or_introl eq_refl) M A Run)(Tx s t key R T M K A Run I)))).
Qed.

Lemma resident_block (s t:S)key ret:
reached root start block_lookup_tail s ->RM s ->BK s key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->P s ->RM t /\P t.
Proof.
intros Visit Tables Phase Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Same|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(resident_frame s t Tables Same I).
- destruct(resident_frame s mark Tables Entry I)as(Rm & Im).
pose proof(path_mapped _ _ _ _ Map AtMark)as Mm.
pose proof(table_resident_key_frame s mark bs 72 20 key Entry Phase)as Bm.
destruct(returning_block_mark_keeps_resident_key mark marked bs pl rows n bo arr tx log builder msg fence first
key value Mm Rm Bm Key Write)as(Rz & _).
destruct(resident_frame marked before Rz Next(Block mark marked key value Rm Rz Mm Bm Key Write Im))as(Rb & Ib).
destruct(Witness before done_ ret AtWitness Rb Read Ib)as(Rd & Id).
exact(resident_frame done_ t Rd Exit Id).
Qed.

Theorem resident_optional (s t:S)key ret:
reached root start(function_body guestFn_get_account_optional)s ->RM s ->
TK s key ->BK s key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->P s ->RM t /\P t.
Proof.
intros Visit Tables Phase B Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(resident_mark s u key Tables Ms Phase B Addr Mark I)as(Ru & Ku & Bu & Iu).
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(resident_frame u t Ru Same Iu).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
destruct(resident_frame u mark Ru Entry Iu)as(Rm & Im).
destruct(resident_mark mark marked key Rm Mm (table_resident_key_frame u mark tx 8 20 key Entry Ku)
(table_resident_key_frame u mark bs 72 20 key Entry Bu) AddrM MarkM Im)as(Rz & _ & Bz & Iz).
destruct(resident_block marked last key value AtBlock Rz Bz
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read Iz)as(Rl & Il).
exact(resident_frame last t Rl Exit Il).
Qed.
End Account.
End Qz2333.

Module Qz2334.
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
Import Qz993 Qz1ef5 Qz1ef6 Qz1ef7 Qz2333 Qz9b7 Qzd62 Qzdb Qz3 Qz1 Qz994 Qz183 Qz17 Qz7e Qz50 Qz2041 Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz179f Qz6b0 Qz162 Qze1d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.


Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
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

Lemma owner_set (s t en fin:S)base off key ret:
mapped s ->state_frame en=state_frame s ->state_frame t=state_frame fin ->
table_resident_key_at s base off 20 key ->
(forall tab,leaf_table_slot s base off tab ->mark_slot en bs tx tab /\has_word en(strlit "t")tab) ->
has_word en(strlit "key")key ->has_word en(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
Own s /\P s ->Own t /\P t.
Proof.
intros M Entry Exit (hp & r & H & Slot & R & W & Q) Pick Key V Body (Tables & I).
destruct(Pick _ Slot)as(A & T).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Target:mark_key en(table_address r)key).
{ exists hp,r;split;[change(heap_ptr_at(state_frame en)hp);now rewrite Entry|].
exact(conj eq_refl(conj(truncate_row_frame s en hp r Entry R)(or_intror Q))). }
destruct(mark_tables en fin bs tx msg fence first _ key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) A (linked_mark_support en O _ key Target) T Key V Body)
as(Final & Protected & _).
split;[exact(runtime_tables_frame fin t bs tx msg fence first O Exit Final)|].
refine(Carry s t _ I);intros b len a B C.
rewrite(f_equal memory Exit:memory t=memory fin), (Protected b len a B C), (f_equal memory Entry:memory en=memory s);reflexivity.
Qed.

Theorem resident_owner root (start s t:S)key ret:
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->RM s ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached root start after_block_read x ->RM x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x /\P x ->RM y /\Own y /\P y) ->
Own s /\P s ->RM t /\Own t /\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(resident_optional bs pl rows n bo arr tx log builder msg fence first root start Map
(fun x=>Own x /\P x) _ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E (O0 & I0);split;[exact(runtime_tables_frame x y bs tx msg fence first O E O0)|].
exact(Carry x y (fun b len a _ _=>f_equal(fun st:S=>memory st a)E)I0).
- intros x y addr (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _) _ M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(returning_mark_read x y 8 "addr" tx (table_address row)addr
(proj1 M)Ts Slot A Mark)as(en & fin & rv & T & Arg & V & Entry & Body & Exit).
refine(owner_set x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(gas_cell(state_frame en)tx 8=Word(table_address row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _) _ M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(returning_block_mark x y bs (table_address row) val (proj1 M) Bs Slot Mark)
as(en & fin & rv & arg & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in A,Input;rewrite A in Input;injection Input as <-.
refine(owner_set x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[left|exact T].
change(gas_cell(state_frame en)bs 72=Word(table_address row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
End Qz2334.

Module Qz2335.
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
Import Qz2334 Qz3 Qz1 Qz17 Qz1aa8 Qz7e Qz2041 Qzd6c Qzf0b Qz5 Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Theorem resident_frozen {F} root(start s t s0:state 64 F)base key ret bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u /\frozen owns base s0 u) ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
refine(resident_owner bs pl rows n bo arr tx log builder msg fence first owns BsR TxR MsgR
(frozen owns base s0) (frozen_owned owns base s0) root start s t key ret Map Visit Tables Phase Block Addr Run _ (conj TablesO Fz)).
intros x y v Hit Rx Read Own;exact(Witness x y v Hit (conj Rx Own) Read).
Qed.
End Qz2335.

Module Qz2336.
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
Import Qz1eee Qz1cb6 Qz1eef Qz1cba Qz1cc4 Qz212b Qz2335 Qz9b7 Qz3 Qz2f5 Qz1 Qz436 Qz22 Qzea5 Qz186f Qz17 Qz946 Qz1aa8 Qz1aad Qz2ff Qz60f Qz14f4 Qz19d Qz7e Qz12f9 Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz1d Qz162 Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem resident_paid_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz22.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qz1a3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(q' & oo & ff & ww & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,Hq;rewrite Hq in Hh;injection Hh as <-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
destruct(Qz186f.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nb & B & Nb & Prior).
rewrite Bs in B;injection B as <-.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia) Hq Aq ltac:(lia) Sponge Nb Prior Read)
as(other & Hother & _ & _ & _ & _ & _ & _ & BK).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(resident_frozen (function_body guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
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
End Qz2336.

Module Qz2337.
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
Import Qz993 Qz2a0 Qz3 Qz1 Qz1cb3 Qz22 Qz17 Qz946 Qze93 Qz2ff Qz60f Qz7e Qzf17 Qz50 Qz684 Qz2041 Qz1a3 Qzd6c Qz5 Qzf76 Qz1d Qz6b0 Qz115f Qz1194.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Local Definition optional_tail_h:=after_account_mark(function_body guestFn_get_account_optional).
Theorem resident_high input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->table_resident_key_at en tx 8 20 target ->
has_word en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->
memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail_h en result rv eq_refl Run)as(after & Mark & Tail).
destruct(returning_transaction_mark_keeps_resident_key en after bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 target (or_introl eq_refl) ltac:(cbn;lia) M R Phase Key Mark)as(Ra & Next).
pose proof(transaction_read_mark_high en after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark addr Floor)as H1.
pose proof(transaction_read_mark_layout en after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")setter_layout_keys)by(unfold setter_layout_keys;cbn[List.map List.In];tauto).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call en after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Key).
assert(AtTail:reached(function_body guestFn_get_account_optional)en optional_tail_h after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(optional_mark_branches _ _ after result target rv AtTail (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- rewrite <-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(returning_transaction_mark_keeps_resident_key m z bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 target (or_introl eq_refl) ltac:(cbn;lia) M2 Rm
(table_resident_key_frame after m tx 8 20 target Fm Next) K2 Write)as(Rz & _).
pose proof(transaction_read_mark_high m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write addr Floor)as H2.
pose proof(transaction_read_mark_layout m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(state_frame m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(block_lookup_high_ga input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ Visit Where) Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite <-H1;change(memory(state_frame result)addr=memory(state_frame after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qz2337.

Module Qz2338.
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
Import Qz993 Qz2238 Qz2333 Qz3 Qz1 Qz436 Qz22 Qz186f Qz17 Qz946 Qz2ff Qz60f Qz7e Qz2041 Qz1a3 Qzd6c Qz1183 Qz5 Qz9fd Qz1d Qz6b0 Qzd66 Qz889.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem resident_paid_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
paid_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=paid_effect bs pl rows n bo arr tx log builder msg fence first).
pose proof(@paid_trans HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_account_optional) s Ms (Q s) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run (paid_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(paid_frame bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
refine(Join s x y I _).
pose proof R as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx & _).
destruct(row_binding_member x tx tx_rows fresh (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))as(pre & item & post & Eq & (Slot & _)).
destruct(returning_mark_read x y 8 "addr" tx (table_address item)addr (proj1 Mx) TG Slot A Mark)
as(en & fin & ret0 & Tab & Key & V & Entry & Body & Exit).
exact(paid_set bs pl rows n bo arr tx log builder msg fence first x y en fin _ _ _ R T Mx Entry Exit (or_intror(or_introl(proj2 Slot))) Tab Key V Body).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(paid_block_mark bs pl rows n bo arr tx log builder msg fence first x y v R T Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(paid_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End Qz2338.

Module Qz2339.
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
Import Qz1157 Qz2333 Qz1185 Qz3 Qz1 Qz436 Qz22 Qz1192 Qz1155 Qz17 Qz2ff Qz60f Qz7e Qz9ff Qz115a Qz2041 Qz5 Qz1d Qz9ec Qz6b0 Qz116c Qz1188.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.





Theorem resident_indexes input ctxt s0 k sys s t rv key lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n bs<=w2n(block_key_address bs) ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor Low (R & C & Idx) Tk Bk Addr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
set(buf:=block_key_address bs).
refine(resident_optional bs pl rows n bo arr tx log builder msg fence first main sys Ms
(fun x=>linked_code_cache x tx buf /\read_indexes x bs tx) _ _ _ _ s t key rv Site R Tk Bk Addr Run (conj C Idx)).
- intros x y _ E (A & B);exact(conj(linked_cache_state_frame x y _ _ E A)(read_indexes_state_frame x y _ _ E B)).
- intros x y a Rm _ Mx Q A Mark (Cache & _ & Bl).
pose proof(account_read_mark_keeps_code_cache x y bs pl rows n bo arr tx log builder msg fence first buf
(Build_record_table 8 20 24 32) "addr" a Rm Cache (or_introl eq_refl) eq_refl Mx A Mark)as Cy.
pose proof(transaction_read_keeps_block_index x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" a Rm Bl (or_introl eq_refl) Mx A Mark)as By.
destruct(returning_transaction_mark_keeps_resident_key x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 a (or_introl eq_refl) ltac:(cbn;lia) Mx Rm Q A Mark)as(_ & hp & r & H & Slot & Row & Size & _).
split;[exact Cy|split;[exists hp,r;auto|exact By]].
- intros x y a v Rm _ Mx Q A Mark (Cache & Ac & _).
pose proof(block_mark_keeps_account_index x y bs pl rows n bo arr tx log builder msg fence first v Rm Ac Mx Mark)as Ay.
pose proof(block_account_mark_keeps_code_cache x y bs pl rows n bo arr tx log builder msg fence first buf v Rm Cache Mx Mark)as Cy.
destruct(returning_block_mark_keeps_resident_key x y bs pl rows n bo arr tx log builder msg fence first
a v Mx Rm Q A Mark)as(_ & hp & r & H & Slot & Row & Size & _).
split;[exact Cy|split;[exact Ay|exists hp,r;auto]].
- intros x y v Hit Rx Read (Cache & Index).
pose proof(reached_return_time _ _ _ _ Hit)as End;rewrite Read in End;cbn[snd]in End.
exact(runtime_witness_read_indexes input ctxt s0 k sys x y lower bs pl rows n bo arr tx log builder msg fence first buf v
D Sys Hit U P Rx Index Cache Low Floor Read ltac:(lia)).
Qed.
End Qz2339.

Module Qz233a.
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
Import Qzd6b Qz1a59 Qz2335 Qz3 Qz1 Qz436 Qz22 Qz186f Qz17 Qz946 Qz1aa8 Qz1aad Qz2ff Qz60f Qz7e Qz18bb Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz1d Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.



Theorem resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall O:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first O ->
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->O(n2w 88)(w2n bs+80-88) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88.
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
exact(resident_frozen (function_body guestFn_get_account_optional)s s t s bs key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run).
Qed.

Theorem resident_reservations input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
exact(proj1(proj2(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88))).
Qed.
End Qz233a.

Module Qz233b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd6b Qz2337 Qz2339 Qz233a Qzf0a Qz3 Qz1 Qz436 Qz46 Qze5 Qz11a3 Qzf1e Qzdfe Qz11d3 Qz22ae Qz60f Qz7e Qz9ff Qz843 Qz2041 Qz1a3 Qz5 Qz67b Qz1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Local Opaque guestAst guest_table evaluate.
Theorem resident_read_post input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let opt:=function_body guestFn_get_account_optional in
reached Qz1d.entry_call start main sys ->reached main sys opt en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->has_word en(strlit "addr")target ->table_resident_key_at en tx 8 20 target ->table_resident_key_at en bs 72 20 target ->
frame_record child ->linked_driver_memory en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first /\
exists a b,linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros D start main opt Sys Site U P Time Floor Order (Ix & Handles) Key Tk Bk Fr (_ & (floor & Rows) & Links) Sp Cap Run.
pose proof(proj1 Ix)as R.
pose proof(resident_indexes input ctxt s0 k sys en t rv target lower bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Time Floor ltac:(pose proof(proj1 Order);lia) Ix Tk Bk Key Run)as It.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
pose proof(reached_return_time _ _ _ _ Site)as End;rewrite Run in End;cbn[snd]in End.
assert(Low:lower<=clock t)by lia.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Low Floor target Tk Bk Key R O R BsR TxR MsgR P88)as(_ & _ & Keep).
pose proof R as(hp & _ & _ & _ & Hp & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
assert(W:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory en)msg off).
{ intros off Fit;unfold load_table;apply f_equal;apply Keep;split.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- exists fence,(w2n first-w2n fence);split;[exact MsgR|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[split;[exact It|unfold Qz11a3.ordered_message_handles;rewrite !W by lia;exact Handles]|].
destruct Fr as(F & B & Align);change scratchEnd with 2965299200 in B.
assert(Fit:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(optional_child_rows_from_entry input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first child target sp
D At U P Low (conj F(conj B Align)) (conj R(conj Links(ex_intro _ floor(ex_intro _ rowA(ex_intro _ rowB(conj Fit Rows))))))
(or_intror Tk) Key (or_intror Bk) Sp Cap Run)as(_ & stop & a & b & _ & New).
exists a,b;split;[exact(proj1 It)|split;[exists stop;exact New|]].
assert(High:forall off,off<=176 ->load_table(memory t)child off=load_table(memory en)child off).
{ intros off Bound;unfold load_table;apply f_equal.
apply(resident_high input ctxt s0 k en t target rv (child+n2w off)%w sp lower bs pl rows n bo arr tx log builder msg fence first
D At R Tk Key Sp);try assumption;rewrite frame_slot_offset by lia;lia. }
unfold child_message_links;rewrite !High by lia;rewrite !W by lia;exact Links.
Qed.
End Qz233b.

Module Qz233c.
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
Import Qzd6b Qz1a80 Qz212b Qz233a Qz3 Qz1 Qz1a88 Qz1715 Qz1713 Qz436 Qz60f Qz19d Qz7e Qz2041 Qzd6c Qz5 Qz67b Qz1d Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Theorem resident_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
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
destruct(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88)
as(Post & Own & Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & _ & Lim & _).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(stop & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
End Qz233c.

Module Qz233d.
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
Import Qzd6b Qz1a92 Qz1efb Qz2333 Qz3 Qz1 Qz436 Qz22 Qz186f Qz17 Qz946 Qz2ff Qz60f Qz7e Qz2041 Qz1a3 Qzd6c Qz1183 Qz5 Qz1d Qz6b0 Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem resident_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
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
refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_account_optional) s Ms (Q s) _ _ _ _ s t key ret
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
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
End Qz233d.

Module Qz233e.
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
Import Qz212b Qz212c Qz1a87 Qz233c Qz233d Qz3 Qz1 Qz1a88 Qz16f4 Qz436 Qz1a85 Qzd57 Qz60f Qz19d Qz7e Qz2041 Qz5 Qz67b Qz1d Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem resident_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
heap_ptr_at s hp ->mutable_cells s t tx hp ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
destruct(resident_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L
D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop & old' & fresh' & warm' & New) & Et & Keep).
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_ & _ & Lim & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof New as(Pt & _ & _ & _ & _ & _ & _ & _ & Bs' & Ts' & _).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & Ptr & Grow & _).
pose proof(heap_fold t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(optional_journal_globals s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists log,journal_bytes;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
Theorem resident_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(resident_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_ & _ & _ & _ & Keep).
destruct RM as(hp & _ & _ & _ & H & _).
exact(resident_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp
D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H (Keep hp H)).
Qed.
End Qz233e.

Module Qz233f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz21c5 Qz21b1 Qz2332 Qz21c8 Qz225a Qz1a59 Qz2336 Qz2337 Qz2338 Qz233b Qz233a Qz233e Qz224c Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz436 Qz46 Qze5 Qz22 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz2041 Qz1a3 Qz5 Qz1d6a Qz1d Qz1197 Qz162.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem resident_getter input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->table_resident_key_at en tx 8 20 target ->table_resident_key_at en bs 72 20 target ->
C en ->evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->
preserves_reservations en z bs tx msg fence first /\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Kp Kb
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(resident_read_post input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Visit U P Time Sponge Order Ix Addr Kp Kb Fr Linked Sp ltac:(lia) Run)as(Iz & aa' & ak' & Lz).
pose proof(resident_reservations input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)as Own.
assert(R:preserves_regions en z bs tx msg fence first).
{ intros owns Rx;exists owns;split;[|auto].
exact(Own owns Rx). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(resident_high input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia) ltac:(lia) U P Run T). }
destruct(proj2(resident_paid_effect input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W & Rest).
split;[exact Own|split;[exact High|]].
pose proof(paid_opt_frame_keys en z _ (proj1 M)Run)as Keys.
pose proof(paid_opt_returns_scratch en z sp ret M Sp Run)as Sz.
split.
- split.
+ split;[exact(regions_compose o en z _ _ _ _ _ Reg R)|].
refine(read_cell_high en z ev rec a _ Fr Fit (proj1(proj2(proj2 Clear))) Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+ split.
2:{ refine(conj(conj Iz Rest)(target_trans o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa',ak';exact Lz];split.
* intros L I;exact(resident_rows input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L
D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
* intros ws item key I.
destruct Layout as(w & row & L & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(resident_paid_cache input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+ refine(buffer_fields_transfer en z ev (Keys _ (or_intror(or_intror(or_intror eq_refl)))) _ Bf).
intros i Off;unfold gas_cell;apply High;pose proof Fr as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof;unfold buffer_offset in Off.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Ga as(hp & fp & top & (H & Fp & St) & Base & Hi & L & Le & Up & _ & Af & As).
rewrite Sp in St;injection St as <-.
destruct(proj1(proj1 Iz))as(stop & _ & _ & _ & Hz & Al & Lim & _).
destruct(paid_opt_heap_grows en z (w2n hp) ret (proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)
as(next & Ptr & Grow & _).
unfold heap_ptr_at in Hz;rewrite Hz in Ptr;injection Ptr as <-.
exists stop,fp,sp;split.
* split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
* exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End Qz233f.

Module Qz2340.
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
Import Qz464 Qz21c5 Qz22b0 Qz225a Qz232e Qz233f Qz1f41 Qzd62 Qz3 Qz1 Qz436 Qze5 Qz22 Qzd57 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz7e Qz51 Qz1a3 Qz1a51 Qzf0b Qz5 Qz1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.
Theorem resident_alive input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
Held en ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Held z /\C z /\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held (owns & R & Own) Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_ & _ & ((Ix & _) & _) & _) & _).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:runtime_tables_owning x bs tx msg fence first owns)
by(exact(runtime_tables_heap_frame en x _ _ _ _ _ _ R eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(address_queries x bs tx msg fence first target (ex_intro _ owns(conj Rx Own)) Al Read)as(Tk & Bk).
destruct(resident_getter input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Tk Bk Lx B)as(Res & High & Mid).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
{ exists owns;split;[|exact Own].
refine(owning_state_frame last _ bs tx msg fence first owns _ _);[reflexivity|].
refine(runtime_tables_heap_frame y last bs tx msg fence first owns (Res owns Rx) Dom Byte _ _).
- intros key _;rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- intros q _;exact(f_equal (fun m=>m q)(f_equal fst Data)). }
split;[apply(Move y);assumption|].
intros q Small;transitivity(memory y q);[exact(f_equal (fun m=>m q)(f_equal fst Data))|exact(High q Small)].
Qed.
End Qz2340.

Module Qz2341.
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
Import Qz21c5 Qz2331 Qz232b Qz2330 Qz2316 Qz225a Qz232e Qz2340 Qz1f41 Qzd62 Qz3 Qz1 Qz13d6 Qz13ce Qz436 Qze5 Qzd57 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qzf0b Qz5 Qz1d Qz64.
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


Definition alive_run (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post after_alive v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_alive,v)=(o,final) /\state_frame last=state_frame final.

Theorem reach_alive input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
warmed_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
alive_run post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(u & w & fin & _ & _ & _ & At & Key & L & _ & High & (owns & R & Own) & Run & Exit).
destruct(run_alive w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(resident_alive input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as((more & Rz & Oz) & Lz & Keep).
exists v,final;refine(conj (reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj Eval(eq_trans Exit End))))))).
- exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- intros q Q;exact(eq_trans(Keep q Q)(High q (N.le_trans _ _ _ (executing_stack_floor s ev rec St) Q))).
- exists more;exact(conj(owning_state_frame z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qz2341.

Module Qz2342.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf61 Qz21c8 Qz225a Qz21c1 Qz21c6 Qz223e Qz223f Qz224f Qzd62 Qzdb Qz3 Qze5 Qz4d Qz4c Qz2bf Qzd8a Qz113c Qz1c32 Qzd57 Qz1ca7 Qzf1e Qzed4 Qz48b Qz843 Qz1a51 Qzf0b Qz5 Qz5f Qz64.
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



Definition gas_step (x z:S) ev:Prop:=
globals z=globals x /\memaddrs z=memaddrs x /\be z=be x /\
(forall a,(forall i,List.In i [64;72;192] ->a<>(ev+n2w i)%w) ->memory z a=memory x a).

Lemma charge_step (x z:S) ev r:
code x=guest_table ->active_child x ev ->
evaluate(function_body guestFn_charge_state_gas,x)=(r,z) ->gas_step x z ev.
Proof.
intros M A Run;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(conj(charge_globals x z r M Run)(conj D(conj B(slot3_body_keep x z ev _ state_charge_leaves r M A
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked)) charge_cw Run)))).
Qed.

Lemma gas_store (x z:S) ev dst val:
slot_write [64;72;192] dst val=true ->active_child x ev ->
evaluate(panLang.Store dst val,x)=(None,z) ->gas_step x z ev.
Proof.
intros Safe Ev Run.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word _ _ _ x ev ptr v Safe Ev A V)as(i & scalar & In & -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(conj(proj2(store_keeps_bindings _ _ _ _ Run))(conj D(conj B
(fun addr Far=>proj2(proj2(stored_word _ _ _ _ _ _ A V Run))addr(Far i In))))).
Qed.

Lemma gas_context ev rec (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_step x z ev ->Live ev rec (ev+n2w 112)%w x ->
Live ev rec (ev+n2w 112)%w z /\
(forall q,w2n rec<=w2n q ->(forall i,List.In i [64;72;192] ->q<>(ev+n2w i)%w) ->memory z q=memory x q) /\
(forall owns,runtime_tables_owning x bs tx msg fence first owns ->runtime_tables_owning z bs tx msg fence first owns).
Proof.
intros Fr Gap Before After (G & D & B & W) ((Wa & ((Rows & Cache) & aa & ak & Linked) & Tx & Saved) & Bf & Ga).
assert(Low:forall a,w2n a+8<=scratchStart ->memory z a=memory x a).
{ intros a A;apply W;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
assert(Slots:forall i,i<=232 ->i<>64 ->i<>72 ->i<>192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i Bound N1 N2 N3;unfold gas_cell;apply W;intros j J Eq.
apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
assert(High:above_active_frame x z ev).
{ intros a A;apply W;intros i I;apply above_field_disjoint;[exact A|cbn in I;lia]. }
assert(Handles:forall i,i=168 \/i=176 ->gas_cell z ev i=gas_cell x ev i)by(intros;apply Slots;lia).
assert(Path:refund_path x z)by exact(refund_memory x z(conj G(conj D(conj B Low)))).
split.
2:{ split;[intros q _;exact(W q)|].
intros owns R;exact(runtime_tables_heap_frame x z bs tx msg fence first owns R D B ltac:(intros;now rewrite G) Low). }
split.
2:{ split.
- unfold placed_frame_buffer,load_table in Bf|-*;unfold gas_cell in Slots;rewrite G,!Slots by lia;exact Bf.
- unfold guest_arenas,arena_pointers;rewrite G;exact Ga. }
split.
- refine(proj1(watch_refund s x bs tx msg fence first ev rec (ev+n2w 112)%w Fr Gap _ x z G D B _ (conj Wa(refund_same x x eq_refl)))).
+ intros i I Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn[refund_frame_fields List.In]in I;lia.
+ intros a Away;apply W;intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto.
- split.
+ split.
* split.
-- intros L Seed;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(Rows L Seed)).
-- intros w item kb Seed;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(Cache w item kb Seed)).
* exists aa,ak;exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) D B Low Handles).
+ split;[exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G) D B Low)|].
exact(target_trans s x z ev msg Saved(target_plain x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx
(conj(conj G(conj D(conj B Low)))(conj Handles High)))).
Qed.
End Loss.
End Qz2342.

Module Qz2343.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2331 Qz2342 Qz2330 Qz3 Qz1cad Qz4d Qz2bf Qzd8a Qz7 Qz1c13 Qz1ca7 Qz17 Qz90 Qz2ff Qz7e Qz50 Qz5 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.


Import ListNotations.

Definition deploy_site:=DecCall(strlit "deployable")One(strlit "account_deployable")warm_args gc_t2.
Definition gas_name k:=k=strlit "contract_address" \/k=strlit "sender_address".
Definition gas_locals (s t:S):=forall k,gas_name k ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Definition through_gas (s t:S) ev r:=
gas_step s t ev \/
exists u last,reached after_alive s deploy_site u /\gas_step s u ev /\gas_locals s u /\
evaluate(deploy_site,u)=(r,last) /\state_frame t=state_frame last.

Lemma gas_chain (s u t:S) ev:gas_step s u ev ->gas_step u t ev ->gas_step s t ev.
Proof.
intros(G & D & B & W)(G' & D' & B' & W').
exact(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)(fun q I=>eq_trans(W' q I)(W q I))))).
Qed.

Definition gas_phrase ev (p:prog 64):=forall (s t:S) r,mapped s ->active_child s ev ->
(r=None \/ (exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(p,s)=(r,t) ->gas_step s t ev /\(r=None ->gas_locals s t).

Lemma gas_charge ev args:gas_phrase ev(panLang.Call(Some(None,None))(strlit "charge_state_gas")args).
Proof.
intros s t r M Act F E;split.
2:{ intro Eq;subst r;intros k _;now rewrite(discard_call_locals _ _ _ _ E). }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
destruct(clock s=?0)in E;[(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)|];rewrite fix_clock_evaluate in E.
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 M) charge_lookup L)as ->.
destruct(evaluate(function_body guestFn_charge_state_gas,set_locals ls(dec_clock s)))as[o z]eqn:Body in E.
pose proof(charge_step (set_locals ls(dec_clock s)) z ev o (proj1 M) Act Body)as Step.
destruct o as[[| | | |v|tag ex|evt]|];try (destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E).
- destruct(negb _)in E;[(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)|];injection E as _ <-;exact Step.
- injection E as _ <-;exact Step.
Qed.

Lemma gas_assign ev k e:~gas_name k ->gas_phrase ev(Assign Local k e).
Proof.
intros Ne s t r M Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]in E;[|(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
repeat match type of E with context[if ?b then _ else _]=>destruct b eqn:? in E;try (destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E) end.
injection E as <- <-;split;[repeat split;intros;reflexivity|].
intros _ name H;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.

Lemma gas_write ev dst val:slot_write [64;72;192] dst val=true ->gas_phrase ev(panLang.Store dst val).
Proof.
intros Safe s t r M Act F E.
assert(r=None).
{ pose proof E as B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval s dst)as[[[ptr]| |]|],(eval s val)as[v|];try (destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate B).
destruct(mem_stores _ _ _ _)in B;[injection B as <- <-;reflexivity|destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate B]. }
subst r;split;[exact(gas_store s t ev dst val Safe Act E)|].
intros _ k _;now rewrite(proj1(store_keeps_bindings _ _ _ _ E)).
Qed.

Lemma gas_seq ev p q:gas_phrase ev p ->gas_phrase ev q ->gas_phrase ev(Seq p q).
Proof.
intros P Q s t r M Act F E.
destruct(seq_split _ _ _ _ _ E)as[(u & A & B)|(N & A)].
- destruct(P s u _ M Act(or_introl eq_refl) A)as(U & L).
assert(Au:active_child u ev)by(unfold active_child;rewrite(proj1 U);exact Act).
destruct(Q u t r(mapped_preserved _ _ _ _ A M)Au F B)as(V & K).
split;[exact(gas_chain _ _ _ ev U V)|].
intros Eq k H;exact(eq_trans(K Eq k H)(L eq_refl k H)).
- exact(P s t r M Act F A).
Qed.

Lemma gas_if ev c p:gas_phrase ev p ->gas_phrase ev(If c p panLang.Skip).
Proof.
intros P s t r M Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[[[w]| |]|]in E;try (destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E).
destruct(negb _)in E;[exact(P s t r M Act F E)|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;repeat split;intros;reflexivity.
Qed.

Definition gas_route ev (p:prog 64):=forall (s x t:S) r,mapped s ->active_child s ev ->
reached after_alive s p x ->gas_step s x ev ->gas_locals s x ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(p,x)=(r,t) ->through_gas s t ev r.

Lemma gas_before ev p q:gas_phrase ev p ->gas_route ev q ->gas_route ev(Seq p q).
Proof.
intros P Q s x t r M Act Site X K F E.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ax:active_child x ev)by(unfold active_child;rewrite(proj1 X);exact Act).
destruct(seq_split _ _ _ _ _ E)as[(u & A & B)|(N & A)].
- destruct(P x u _ Mx Ax(or_introl eq_refl) A)as(U & L).
exact(Q s u t r M Act (reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))
(gas_chain _ _ _ ev X U)(fun k H=>eq_trans(L eq_refl k H)(K k H)) F B).
- left;exact(gas_chain _ _ _ ev X (proj1(P x t r Mx Ax(or_intror F)A))).
Qed.

Lemma gas_decl ev k sh e q:~gas_name k ->gas_route ev q ->gas_route ev(Dec k sh e q).
Proof.
intros Ne Q s x t r M Act Site X K F E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|]eqn:A in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
destruct(bool_decide _)eqn:H in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(u:=st)in E end.
destruct(evaluate(q,u))as[o z]eqn:Run in E;injection E as -> <-.
assert(Loc:gas_locals s u).
{ intros name I;unfold u;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|exact(K name I)]. }
destruct(Q s u z r M Act (reached_child _ _ _ _ _ _ Site(dec_run _ _ _ _ _ _ A (proj1(bool_decide_spec _)H))) X Loc F Run)
as[G|(m & last & Visit & V & L & R & End)].
- left;exact G.
- right;exists m,last;exact(conj Visit(conj V(conj L(conj R End)))).
Qed.

Theorem gas_cut ev:gas_route ev after_alive.
Proof.
apply gas_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply gas_before.
- apply gas_if,gas_seq;[apply gas_assign;unfold gas_name;intros [H|H];discriminate H|apply gas_charge].
- apply gas_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply gas_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply gas_before;[apply gas_write;vm_compute;reflexivity|].
change(gas_route ev deploy_site).
intros s x t r M Act Site X K F E;right;exists x,t;exact(conj Site(conj X(conj K(conj E eq_refl)))).
Qed.
End Qz2343.

Module Qz2344.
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
Import Qz2341 Qz2342 Qz232b Qz2343 Qz2318 Qz225a Qz2322 Qzd62 Qzdb Qz1 Qz46 Qze5 Qz1c32 Qzd57 Qz17 Qz2ff Qz7e Qz50 Qz1a3 Qzf0b Qz5 Qz64.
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



Definition deploy_run (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post deploy_site v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_site,v)=(o,final) /\state_frame last=state_frame final.

Lemma gas_positions (post v t:S) ev (rec:word 64):
frame_record ev ->w2n rec+104<=w2n ev ->
(forall q,w2n rec<=w2n q ->memory v q=memory post q) ->gas_step v t ev ->
(forall q,w2n rec<=w2n q<w2n ev ->memory t q=memory post q) /\(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell t ev i=gas_cell post ev i).
Proof.
intros(_ & End & _) Gap High (_ & _ & _ & Keep).
change(w2n ev+280<=2965299200)in End.
assert(Top:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intros q I;rewrite Keep.
+ apply High;lia.
+ intros j J Eq;subst q;cbn in J;rewrite frame_slot_offset in I by lia;lia.
- intros i I;unfold gas_cell;rewrite Keep.
+ apply High;rewrite frame_slot_offset by lia;lia.
+ intros j J Eq;apply Qz64.offset_equal in Eq;cbn in J;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.

Theorem reach_deploy post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
(exists v,Live ev rec (ev+n2w 112)%w v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\local_refund ev rec v last) \/
deploy_run post last ev rec ca o.
Proof.
intros M Fr Gap Before After F (v & final & At & Key & L & High & (owns & R & Own) & Run & Exit).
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
destruct(gas_positions post v u ev rec Fr Gap High Move)as(Rec & Fields).
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj Rec(conj Fields(conj _ (conj Tail(eq_trans Exit End)))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qz2344.

Module Qz2345.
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
Import Qzd6b Qz20b3 Qz20b6 Qz1f4f Qzdb Qz1715 Qz1714 Qz16f4 Qz1a85 Qz1f52 Qz1b3c Qz1b09 Qzd57 Qz260 Qz11fa Qzdea Qzd6c Qz5 Qz67b Qz9fd.
Import Qz20b9 Qz21c5 Qz21c1 Qz21c8 Qz21c2 Qz2322 Qz1a59 Qz223f Qz1cba Qz1cc4 Qz1f42 Qzd62 Qze5 Qz45b Qzd8a Qz436 Qz162 Qz1cb1 Qz13ce Qz13cb Qz1bed Qz1b14 Qz113c Qz5f Qz1ccc Qz11fc Qz11fb Qz6b0 Qz889 Qz1175 Qz1173 Qzd66 Qzc30 Qzf42 Qz2316 Qz4b Qzef9 Qz46 Qz843.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Record fresh_output {F}(x z:state 64 F)(hp stop:word 64):Prop:={
fresh_old : heap_ptr_at x hp;
fresh_new : heap_ptr_at z stop;
fresh_aligned : aligned 3 stop;
fresh_span : w2n hp<=w2n stop<=w2n heap_limit;
fresh_globals : forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals z)k=FLOOKUP(globals x)k;
fresh_domain : memaddrs z=memaddrs x;
fresh_byte : be z=be x;
fresh_low : forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a;
fresh_high : forall a,scratchStart<=w2n a ->memory z a=memory x a
}.

Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Hypotheses (Out:fresh_output x z hp stop)(Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev).

Lemma fresh_slots i:i<=232 ->gas_cell z ev i=gas_cell x ev i.
Proof.
intros Bound;unfold gas_cell;apply(fresh_high _ _ _ _ Out).
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma fresh_stack (s:state 64 F):
forall a,w2n rec<=w2n a ->
cellP x ev rec a(memory s a) ->placed_frame_buffer x ev ->guest_arenas x ->
cellP z ev rec a(memory s a) /\placed_frame_buffer z ev /\guest_arenas z /\record_words x z rec.
Proof.
intros a LevelA (Stack & Bank & Cell) Buffer (h & fp & sp & (H & Fp & Sp) & L & _ & A & B & C & _ & Al & Als).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)H)as Eq;subst h.
pose proof(fresh_globals _ _ _ _ Out)as G.
assert(Level:scratchStart<=w2n rec).
{ destruct Stack as((V & R & _) & _ & e & r & E & T & _ & Low & _).
unfold active_child in V,E;rewrite R in T;now injection T as <-. }
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)
by(intros;apply(fresh_high _ _ _ _ Out);lia).
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k I;apply G;intro Bad;subst k;destruct I as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];discriminate Eq. }
split.
- split;[exact(executing_stack_high_keys x z ev rec Fr Gap Keys High Stack)|].
split;[intros b cap;rewrite !fresh_slots by lia;exact(Bank b cap)|].
rewrite <-Cell;exact(High a LevelA).
- split.
+ unfold placed_frame_buffer,load_table in Buffer|-*;pose proof fresh_slots as Slots;unfold gas_cell in Slots;rewrite !Slots by lia.
rewrite G by discriminate;exact Buffer.
+ split.
* exists stop,fp,sp;split.
-- unfold arena_pointers;rewrite (G (strlit "frame_mem_ptr")ltac:(discriminate)),(G (strlit "scratch_ptr")ltac:(discriminate)).
exact(conj(fresh_new _ _ _ _ Out)(conj Fp Sp)).
-- pose proof(fresh_span _ _ _ _ Out)as Span;change(w2n heap_limit)with scratchStart in Span.
exact(conj (N.le_trans _ _ _ L(proj1 Span))(conj(proj2 Span)(conj A(conj B(conj C(conj(fresh_aligned _ _ _ _ Out)(conj Al Als))))))).
* intros i I;unfold gas_cell;apply High;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Fresh.
End Qz2345.

Module Qz2346.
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
Import Qz2a0 Qz2345 Qz2a5 Qz185f Qz436 Qz17 Qz2ff Qz60 Qz7e Qz50 Qza12 Qz1a3 Qz5 Qzae9 Qz1d Qz162 Qzde9 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma empty_globals (s t:S):
mapped s -> evaluate(empty_sender_call,s)=(None,t) ->
forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Run k Ne.
refine(full_globals_sound k _ (preserves_key_sound k 5) empty_sender_call _ s t None (proj1 M) Run).
assert(E:bool_decide(strlit "heap_ptr"<>k)=true)by(apply bool_decide_spec;congruence).
vm_compute in E|-*;rewrite E;reflexivity.
Qed.

Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Lemma empty_fresh (start sys z b last t:S) main hp rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->
reached main sys(Seq empty_test final_account)b ->
heap_ptr_at z hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n hp ->
state_frame b=state_frame z ->
evaluate(Seq empty_test final_account,b)=(Some(panSem.Return rv),last) ->
state_frame t=state_frame last ->
(forall q,scratchStart<=w2n q ->memory t q=memory z q) ->
exists top,fresh_output z t hp top.
Proof.
intros Map Base Sys Post Ptr Al Lim Front Init Tail Frame High.
destruct(returning_sequence empty_test final_account b last rv eq_refl Tail)as(u & Test & End).
assert(Eq:state_frame t=state_frame u)by exact(eq_trans Frame(direct_return_frame _ _ _ _ End)).

assert(Heap:exists top,table_heap_frame b u hp top /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals u)key=FLOOKUP(globals b)key)).
{ assert(Pb:heap_ptr_at b hp)by(change(heap_ptr_at(state_frame b)hp);rewrite Init;exact Ptr).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->].
2:{ exists hp;split;[constructor;try assumption;try reflexivity;try(split;[lia|exact Lim])|];intros;reflexivity. }
assert(At:reached main sys empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }

pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(returning_empty_account_heap_frame start b u hp Map Base Root Pb Al Lim Front Empty)as(next & H & _).
exists next;exact(conj H(empty_globals b u(path_mapped _ _ _ _ Map Root)Empty)). }
destruct Heap as(top & Hframe & Keys);destruct Hframe as[H Ht Align Span BG TG Dom Byte Older].
exists top;constructor;try assumption.
- change(heap_ptr_at(state_frame t)top);rewrite Eq;exact Ht.
- intros key Ne;change(FLOOKUP(globals(state_frame t))key=FLOOKUP(globals(state_frame z))key).
rewrite Eq,<-Init;exact(Keys key Ne).
- change(memaddrs(state_frame t)=memaddrs(state_frame z));rewrite Eq,<-Init;exact Dom.
- change(be(state_frame t)=be(state_frame z));rewrite Eq,<-Init;exact Byte.
- intros q _ Bound;change(memory(state_frame t)q=memory(state_frame z)q);rewrite Eq,<-Init;exact(Older q Bound).
Qed.
End Qz2346.

Module Qz2347.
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
Import Qzd6b Qz20b3 Qz20b6 Qz1f4f Qzdb Qz1715 Qz1714 Qz16f4 Qz1a85 Qz1f52 Qz1b3c Qz1b09 Qzd57 Qz260 Qz11fa Qzdea Qzd6c Qz5 Qz67b Qz9fd.
Import Qz20b9 Qz21c5 Qz21c1 Qz21c8 Qz21c2 Qz2322 Qz1a59 Qz223f Qz1cba Qz1cc4 Qz1f42 Qzd62 Qze5 Qz45b Qzd8a Qz436 Qz162 Qz1cb1 Qz13ce Qz13cb Qz1bed Qz1b14 Qz113c Qz5f Qz1ccc Qz11fc Qz11fb Qz6b0 Qz889 Qz1175 Qz1173 Qzd66 Qzc30 Qzf42 Qz2316 Qz4b Qzef9 Qz46 Qz843.
Import Qz2345.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Context (bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses (Out:fresh_output x z hp stop)(Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(St:startup_stack z ev rec)
(Floor:w2n sponge_frontier<=w2n bs).

Lemma output_log (Q:word 64->Prop):
(forall a,Q a ->memory z a=memory x a) ->log_footprint x z ev rec hp Q.
Proof.
intros Keep.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(conj St(conj(G (strlit "bs") ltac:(discriminate))(conj(G (strlit "ts") ltac:(discriminate))(conj Keep(conj _ _))))).
- intros i I;apply(fresh_slots x z hp stop ev rec Out Fr Gap);lia.
- exists stop;exact(conj(fresh_new _ _ _ _ Out)(conj(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out))).
Qed.

Lemma fresh_layout old fresh warm:
runtime_lookup_layout x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory z a=memory x a.
Proof.
intros L a Cell.
exact(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Floor
(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.

Lemma fresh_rows address lo L:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L.
Proof.
intros Before After Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)(proj1 Lay))as E;subst h.
refine(log_rows_post x z ev rec bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm L
Rows Lay After (fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out) _ (output_log _ _)).
- intros k I;apply(fresh_globals _ _ _ _ Out);destruct I as[<-|[<-|[<-|[]]]];discriminate.
- pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a [[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J];apply(fresh_low _ _ _ _ Out);
try solve[unfold contained_word in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold contained_word in Cell;unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Fresh.
End Qz2347.

Module Qz2348.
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
Import Qzd6b Qz20b3 Qz20b6 Qz1f4f Qzdb Qz1715 Qz1714 Qz16f4 Qz1a85 Qz1f52 Qz1b3c Qz1b09 Qzd57 Qz260 Qz11fa Qzdea Qzd6c Qz5 Qz67b Qz9fd.
Import Qz20b9 Qz21c5 Qz21c1 Qz21c8 Qz21c2 Qz2322 Qz1a59 Qz223f Qz1cba Qz1cc4 Qz1f42 Qzd62 Qze5 Qz45b Qzd8a Qz436 Qz162 Qz1cb1 Qz13ce Qz13cb Qz1bed Qz1b14 Qz113c Qz5f Qz1ccc Qz11fc Qz11fb Qz6b0 Qz889 Qz1175 Qz1173 Qzd66 Qzc30 Qzf42 Qz2316 Qz4b Qzef9 Qz46 Qz843.
Import Qz2345 Qz2347 Qz14f4 Qz21b1 Qz12f9.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Context (bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses (Out:fresh_output x z hp stop)(Fr:frame_record ev)(St:startup_stack z ev rec)
(Floor:w2n sponge_frontier<=w2n bs).

Lemma fresh_cache ws item kb:
w2n sponge_frontier<=w2n ws ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low ((h & H & _ & _ & Base & Ready) & Clear & Buf & q & old & fresh & warm & L & Sep).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)H)as E;subst h.
pose proof(heap_fold x hp q(fresh_old _ _ _ _ Out)(proj1 L))as E;subst q.
destruct Out as[P T Al Span G D B Mem High].
split.
- exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(cache_regions_frame x z hp stop ws item Ready (proj1 Span) (G (strlit "ws")ltac:(discriminate)) D B _).
intros b len a R C.
destruct(cache_regions_fit x hp ws item Base Ready b len R)as(_ & _ & End).
unfold contained_word in C.
apply Mem;[|lia].
destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Fit & Re).
pose proof(instance_segment_after_header x hp item Re b len Seg);lia.
- refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L T Al Span
(G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate)) D B _).
intros a A;exact(Mem a (N.le_trans _ _ _ Floor(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A))
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
Qed.

Lemma fresh_cache_all (s start:state 64 F) ws item kb:
witness_cache_after_workspaces start ws ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
forall w q key,cache_prefix s w q key bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix x w q key bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix z w q key bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Work C w q key K.
destruct(live_cache_unique s ws item w q(proj1 C)(proj1 K))as(-> & ->).
exact(fresh_cache ws item key(proj1 Work)).
Qed.
End Fresh.
End Qz2348.

Module Qz2349.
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
Import Qzd6b Qz20b3 Qz20b6 Qz1f4f Qzdb Qz1715 Qz1714 Qz16f4 Qz1a85 Qz1f52 Qz1b3c Qz1b09 Qzd57 Qz260 Qz11fa Qzdea Qzd6c Qz5 Qz67b Qz9fd.
Import Qz20b9 Qz21c5 Qz21c1 Qz21c8 Qz21c2 Qz2322 Qz1a59 Qz223f Qz1cba Qz1cc4 Qz1f42 Qzd62 Qze5 Qz45b Qzd8a Qz436 Qz162 Qz1cb1 Qz13ce Qz13cb Qz1bed Qz1b14 Qz113c Qz5f Qz1ccc Qz11fc Qz11fb Qz6b0 Qz889 Qz1175 Qz1173 Qzd66 Qzc30 Qzf42 Qz2316 Qz4b Qzef9 Qz46 Qz843.
Import Qz2345 Qz2347 Qz11d3 Qzf61.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Section Fresh.
Context (x z:state 64 HostMemory.HostMemory)(hp stop ev rec:word 64).
Context (bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses (Out:fresh_output x z hp stop)(Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(St:startup_stack z ev rec)
(Floor:w2n sponge_frontier<=w2n bs).

Local Abbreviation Tables:=(fun y:state 64 HostMemory.HostMemory=>paid_tables bs pl rows n bo arr tx log buf msg fence first y).

Lemma fresh_tables:
Tables x ->root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
Tables z /\root_driver_memory z bs pl rows n bo arr tx log builder msg fence first ev /\
preserves_reservations x z bs tx msg fence first /\target_cells x z ev msg.
Proof.
intros (Ix & Order & Stg & Cr) (a & b & Linked).
destruct(lookup_layout_exists x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(h & old & fresh & warm & L & _).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
pose proof(fresh_layout x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor old fresh warm L)as Keep.
pose proof(fresh_domain _ _ _ _ Out)as D;pose proof(fresh_byte _ _ _ _ Out)as B.
pose proof(fresh_globals _ _ _ _ Out)as G.
pose proof(fresh_span _ _ _ _ Out)as Span.
pose proof(fresh_new _ _ _ _ Out)as P.
assert(Foot:log_footprint x z ev rec hp (lookup_layout_cell bs tx msg ((old++fresh)++warm))).
{ eapply output_log; eassumption. }
destruct(log_read_post x z ev rec bs pl rows n bo arr tx log builder msg fence first a b hp old fresh warm
(conj L Ix) Linked D B Foot)as((_ & It) & Link).
pose proof L as(H & _ & _ & BT & TF & FM & Top & FH & _ & _ & _ & Tx & _).
split.
- split;[exact It|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
split.
+ apply(transaction_field_floor_frame x z tx Order);intros spec I;specialize(Fit spec I).
apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ assert(Post:forall spec,List.In spec tx_rows ->linked_transaction_field x tx spec ->linked_transaction_field z tx spec).
{ intros spec I (q & row & Q & Slot & Row).
pose proof(heap_fold x hp q H Q)as E;subst q.
destruct(row_binding_member x tx _ _ spec Tx I)as(_ & item & _ & _ & ((Dom & _) & _)).
destruct(cold_layout_index_field x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
false spec row L I (Fit spec I)(conj Dom Slot)Row(proj1 Span)D B
(fun c C=>Keep c(lookup_layout_without_warm bs tx msg old fresh warm c C)))as((_ & Slt) & R).
exists stop,row;auto. }
split;[refine(Post _ _ Stg)|refine(Post _ _ Cr)];cbn[tx_rows List.In];auto 10.
- split;[exists a,b;exact Link|].
split.
+ exact(layout_reservations x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P
(fresh_aligned _ _ _ _ Out) Span (G (strlit "bs") ltac:(discriminate)) (G (strlit "ts") ltac:(discriminate)) D B Keep).
+ split.
* apply Keep;right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* intros c High;apply(fresh_high _ _ _ _ Out);pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;lia.
Qed.
End Fresh.
End Qz2349.

Module Qz234a.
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
Import Qz21c2 Qz2348 Qz2345 Qz2347 Qz2349 Qz21c8 Qz225a Qz1a59 Qz1f41 Qz436 Qze5 Qzd57 Qzef9 Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context (ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x).

Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n sponge_frontier<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+journal_bytes<=w2n tx).
Context (start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Theorem fresh_paid x z hp stop:
fresh_output x z hp stop ->Live x ->preserves_reservations x z bs tx msg fence first /\Live z.
Proof.
intros Out (((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga).
destruct(fresh_stack x z hp stop ev rec Out Fr Gap s watch Level Cell Buf Ga)as(CellZ & Bz & Az & Wz).
assert(St:startup_stack z ev rec)by exact(proj1(proj1 CellZ)).
destruct(fresh_tables x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor Tables Links)
as(Tz & Lz & Res & Fields).
split;[exact Res|].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(regions_compose s x z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(target_trans s x z ev msg Target Fields))).
split.
+ intros L Seed.
exact(fresh_rows x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor
address lo L Before After (Rows L Seed)).
+ destruct Layout as(ws & item & L & Work & _ & _ & _ & C & _).
intros w q key K.
exact(fresh_cache_all x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor s start ws item kb
Work C w q key K(Cache w q key K)).
Qed.
End Prefix.
End Qz234a.

Module Qz234b.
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
Import Qz2f9 Qz21c5 Qz22b0 Qz2346 Qz234a Qz225a Qz232e Qz233f Qz1f41 Qzd62 Qz3 Qz1 Qz437 Qz436 Qze5 Qz22 Qzd57 Qz17 Qzdfe Qz195 Qz2ff Qz60f Qzeb5 Qz7e Qz51 Qzc2c Qz1a3 Qz1a51 Qzf0b Qz5 Qz1d6a Qzae9 Qz1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem resident_account input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
Held en ->
C en ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->Held z /\C z /\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held (owns & R & Own) Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
destruct(reached_optional_return_high input ctxt s0 k en z ret D Root Run)as(args & ls0 & result & y & A0 & L0 & Get0 & HighK).
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).

assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qz195.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_ & _ & ((Ix & _) & _) & _) & _).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:runtime_tables_owning e bs tx msg fence first owns)
by(exact(runtime_tables_heap_frame en e _ _ _ _ _ _ R eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(address_queries e bs tx msg fence first target (ex_intro _ owns(conj Rx Own)) Al Read)as(Tk & Bk).
destruct(resident_getter input ctxt s0 k sys e y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys ReadSite U P Time Sponge Before After Fr Fit Clear Layout Order K Tk Bk Lx Get0)as(Res & High & Mid).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(hp & old & fresh & warm & Ptr & Align & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(empty_fresh start sys y (set_var(strlit "a")result(set_locals(locals en)y)) last z main hp ret
M0 (Qz437.declaration_base _ _ _ D) Sys Post Ptr Align Lim ltac:(lia) eq_refl Tail Frame HighK)as(stop & Out).
destruct(fresh_paid o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
(proj1(proj2(proj2 Clear))) Fr Fit Sponge Before After start kb Layout y z hp stop Out Mid)as(Keep & End).
split;[exists owns;exact(conj(Keep owns(Res owns Rx))Own)|].
split;[exact End|].
pose proof Live as(((_ & Cell) & _) & _).
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & _ & Low & Cap).
intros q Bound;rewrite HighK by lia;exact(High q Bound).
Qed.
End Qz234b.

Module Qz234c.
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
Import Qz21c5 Qz225a Qz232e Qz234b Qz1f41 Qzd62 Qz3 Qz1 Qz436 Qze5 Qz22 Qzd57 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz51 Qzc2c Qz1a3 Qzf0b Qz5 Qz1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Definition deploy_checks:=match function_body guestFn_account_deployable with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_account input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
Held en ->
C en ->evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
exists x last,reached (function_body guestFn_account_deployable) en deploy_checks x /\has_word x(strlit "addr")target /\
Held x /\C x /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\state_frame z=state_frame last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held (owns & R & Own) Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(resident_account input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys (reached_trans _ _ _ _ _ _ Visit ReadSite) U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Le Get)
as((more & Rm & Om) & Lm & High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj High(conj Tail Frame)))))).
- unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(owning_state_frame mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
Qed.
End Qz234c.

Module Qz234d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2330 Qz2343 Qz3 Qz1 Qz1cad Qz1cae Qz17 Qz944 Qz90 Qz7e Qz50 Qz5 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Lemma deployable_shape:deploy_site=DecCall(strlit "deployable")One(strlit "account_deployable")warm_args gc_t2.
Proof. reflexivity. Qed.

Theorem run_deployable (s t:S) r ca:
mapped s ->has_word s(strlit "contract_address")ca ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(deploy_site,s)=(r,t) ->
exists ls z val last,
let en:=set_locals ls(dec_clock s)in
let post:=set_var(strlit "deployable")val(set_locals(locals s)z)in
reached deploy_site s(function_body guestFn_account_deployable)en /\
has_word en(strlit "addr")ca /\
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),z) /\
reached deploy_site s gc_t2 post /\has_word post(strlit "contract_address")ca /\
evaluate(gc_t2,post)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Key Flow Bind;rewrite deployable_shape in Bind|-*.
enough(exists b ls rt z val last,Qz7e.entry_call s(strlit "account_deployable")warm_args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=One /\shape_of val=rt /\
evaluate(gc_t2,set_var(strlit "deployable")val(set_locals(locals s)z))=(r,last) /\
state_frame t=state_frame last)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
{ pose proof Entry as(vs & Args & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
exists ls,z,val,last.
refine(conj _(conj _(conj Run(conj _(conj _(conj Tail End)))))).
- exact(reached_child _ _ _ _ _ _ (reached_root _ _)(bound_run _ _ _ _ _ s _ _ _ Entry)).
- cbn[warm_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-;reflexivity|discriminate Look].
- exact(reached_child _ _ _ _ _ _ (reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key. }
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(Qz1cae.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(Qz1cae.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:evm_quiet_fn(strlit "account_deployable")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(b,set_locals ls(dec_clock s))(proj1 M)(quiet_callee s _ warm_args b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.
End Qz234d.

Module Qz234e.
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
Import Qz21c5 Qz2344 Qz2342 Qz232b Qz234c Qz234d Qz2316 Qz225a Qz232e Qz2322 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qz436 Qze5 Qzd57 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qzf0b Qz5 Qz1d Qz64.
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

Definition checked_run (post last:S) ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\has_word x(strlit "addr")ca /\
Live ev rec (ev+n2w 112)%w x /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell x ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
state_frame z=state_frame exit /\reached after_sender post gc_t2 z /\
has_word z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_checks input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
deploy_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
checked_run post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(run_deployable w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(deploy_account input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & Keep & Rest & Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(gas_positions w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qz234e.

Module Qz234f.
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
Import Qz2334 Qzd62 Qzdb Qz3 Qz1 Qz994 Qz17 Qz50 Qz2041 Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz1cb2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.


Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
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

Theorem deploy_mark_owner (x y:S) addr val:
RM x ->mapped x ->table_resident_key_at x bs 72 20 addr ->has_word x(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,x)=(Some(panSem.Return val),y) ->
Own x /\P x ->Own y /\P y.
Proof.
intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _) M Q A Mark.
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

Theorem deploy_mark_layout {F}(s t:state 64 F) key ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall O:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first O ->
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->
runtime_tables_owning t bs tx msg fence first O /\forall base,frozen O base s t.
Proof.
intros M R Q A Run O T BsR TxR MsgR.
refine(deploy_mark_owner bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR
(fun y=>forall base,frozen O base s y) _ s t key ret R M Q A Run (conj T (fun _ _ _=>eq_refl))).
intros x y W I base;exact(frozen_owned O base s x y W(I base)).
Qed.
End Qz234f.

Module Qz2350.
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
Import Qzd6b Qz234f Qz1a80 Qz3 Qz1 Qz1a88 Qz1715 Qz1713 Qz17 Qz40a Qzc77 Qz2041 Qzd6c Qz5 Qz67b Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma deploy_mark_growth {F}(s t:state 64 F) low ret:
code s=guest_table ->allocated_through low(globals s) ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
allocated_through low(globals t).
Proof.
intros C Init Run;refine(returning_marked_heap_floor _ s t low ret C _ _ _ Init Run);vm_compute;reflexivity.
Qed.

Theorem deploy_mark_inner (s t:state 64 HostMemory.HostMemory) key ret bs pl rows n bo arr tx log builder msg fence first L:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
inner_extended t bs pl rows n bo arr tx log builder msg fence first L /\
frozen (layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L) bs s t.
Proof.
intros M RM Q A Run Ext.
pose proof(proj1 M)as Code.
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(deploy_mark_layout s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)as(Own & All).
pose proof(All bs)as Keep.
destruct(returning_block_mark_keeps_resident_key s t bs pl rows n bo arr tx log builder msg fence first key ret M RM Q A Run)as(Post & _).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & _ & Lim & _).
destruct(deploy_mark_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(stop & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
End Qz2350.

Module Qz2351.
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
Import Qz1cb6 Qz1eef Qz1cba Qz1cc4 Qz2350 Qz234f Qz3 Qz2f5 Qz1 Qz17 Qz14f4 Qz2041 Qzd6c Qz5 Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem deploy_mark_cache (s t:state 64 HostMemory.HostMemory) key ret bs pl rows n bo arr tx log builder msg fence first ws item kb:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M RM Q A Run Prefix.
pose proof(proj1 M)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(deploy_mark_layout s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)as(Post & All).
pose proof(All ws)as Keep.
destruct(returning_block_mark_keeps_resident_key s t bs pl rows n bo arr tx log builder msg fence first key ret M RM Q A Run)as((stop & _ & _ & _ & Ptr & A1 & Cap & _) & _).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A1(conj Cap(conj Low _)))).
destruct(deploy_mark_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_record_pre_state_read,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
End Qz2351.

Module Qz2352.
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
Import Qz1157 Qzd6b Qz234f Qz1185 Qz1aa3 Qzf0a Qz3 Qz1 Qz46 Qze5 Qz11a3 Qz1192 Qzf1e Qz17 Qz11d3 Qzf17 Qzeff Qz843 Qz2041 Qzd6c Qz5 Qz67b Qz9ec Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem deploy_mark_indexes (s t:state 64 HostMemory.HostMemory) key ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M R Q A Run (_ & Cache & Ac & _).
set(buf:=block_key_address bs).
pose proof(block_mark_keeps_account_index s t bs pl rows n bo arr tx log builder msg fence first ret R Ac M Run)as Ay.
pose proof(block_account_mark_keeps_code_cache s t bs pl rows n bo arr tx log builder msg fence first buf ret R Cache M Run)as Cy.
destruct(returning_block_mark_keeps_resident_key s t bs pl rows n bo arr tx log builder msg fence first
key ret M R Q A Run)as(Rt & hp & r & H & Slot & Row & Size & _).
split;[exact Rt|split;[exact Cy|split;[exact Ay|exists hp,r;auto]]].
Qed.

Theorem deploy_mark_post (en t:state 64 HostMemory.HostMemory) target rv child bs pl rows n bo arr tx log builder msg fence first rowA rowB:
mapped en ->
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->has_word en(strlit "addr")target ->table_resident_key_at en bs 72 20 target ->
frame_record child ->linked_driver_memory en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first /\
exists a b,linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros M (Ix & Handles) Key Bk Fr (_ & (floor & Rows) & Links) Run.
pose proof(proj1 Ix)as R.
pose proof(deploy_mark_indexes en t target rv bs pl rows n bo arr tx log builder msg fence first M R Bk Key Run Ix)as It.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(deploy_mark_layout en t target rv bs pl rows n bo arr tx log builder msg fence first M R Bk Key Run O R BsR TxR MsgR)as(_ & All).
pose proof(All bs)as Keep.
destruct(rebase_child_rows en bs pl rows n bo arr tx log builder msg fence first child floor rowA rowB R Rows (proj1 Links)(proj2 Links))as(h & H & _ & _ & Reb).
pose proof(block_read_mark_child_rows en t bs pl rows n bo arr tx log builder msg fence first h child rowA rowB target rv M R H Fr Reb (proj1 Links)(proj2 Links) Key Run)as New.
pose proof R as(hp & _ & _ & _ & Hp & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
assert(W:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory en)msg off).
{ intros off Fit;unfold load_table;apply f_equal;apply Keep;split.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- exists fence,(w2n first-w2n fence);split;[exact MsgR|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[split;[exact It|unfold Qz11a3.ordered_message_handles;rewrite !W by lia;exact Handles]|].
destruct Fr as(F & B & Align);change scratchEnd with 2965299200 in B.
assert(Fit:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exists rowA,rowB;split;[exact(proj1 It)|split;[exists h;exact New|]].
assert(High:forall off,off<=176 ->load_table(memory t)child off=load_table(memory en)child off).
{ intros off Bound;unfold load_table;apply f_equal.
apply(block_read_mark_high en t bs pl rows n bo arr tx log builder msg fence first rv R M Run).
rewrite frame_slot_offset by lia;change(w2n heap_limit)with scratchStart;lia. }
unfold child_message_links;rewrite !High by lia;rewrite !W by lia;exact Links.
Qed.
End Qz2352.

Module Qz2353.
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
Import Qz2350 Qz1a92 Qz1a87 Qz3 Qz2a5 Qz1 Qz1a88 Qz16f4 Qz1a85 Qzd57 Qz260 Qz17 Qz390 Qz2041 Qzd6c Qz5 Qz67b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma deploy_mark_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(function_body guestFn_record_pre_state_read,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (function_body guestFn_record_pre_state_read)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.
Theorem deploy_mark_rows (s t:state 64 HostMemory.HostMemory) key ret bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo L:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M RM Q A Run Before After Rows.
pose proof(proj1 M)as Code.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof RM as(hp & _ & _ & _ & H & _).
pose proof(block_mark_mutable s t bs tx msg fence first _ hp ret RM M Run H)as Mutable.
destruct(deploy_mark_inner s t key ret bs pl rows n bo arr tx log builder msg fence first L
M RM Q A Run Ext)as((stop & old' & fresh' & warm' & New) & Et & Keep).
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_ & _ & Lim & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof New as(Pt & _ & _ & _ & _ & _ & _ & _ & Bs' & Ts' & _).
destruct(deploy_mark_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & Ptr & Grow & _).
pose proof(heap_fold t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(deploy_mark_globals s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists log,journal_bytes;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
End Qz2353.

Module Qz2354.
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
Import Qzd6b Qz21c2 Qz21c5 Qz2351 Qz2350 Qz234f Qz2352 Qz2353 Qz2238 Qz21c8 Qz225a Qz1a59 Qz224c Qz1aa3 Qz1aaf Qzd62 Qzdb Qz3 Qz1 Qz46 Qze5 Qzd57 Qz17 Qz18bb Qz2041 Qzd6c Qz5 Qz1d6a Qzf76 Qz1197 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem deploy_mark_reservations (s t:state 64 HostMemory.HostMemory) key ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros M RM Q A Run X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(deploy_mark_layout s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)).
Qed.

Theorem deploy_mark (en z:state 64 HostMemory.HostMemory) ret o ev rec a bs pl rows n bo arr tx log buf address msg fence first lo target:
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
mapped en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
has_word en(strlit "addr")target ->table_resident_key_at en bs 72 20 target ->
C en ->evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return ret),z) ->
preserves_reservations en z bs tx msg fence first /\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros builder C M Before After Fr Fit Clear Addr Kb
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(deploy_mark_post en z target ret ev bs pl rows n bo arr tx log builder msg fence first aa ak
M Ix Addr Kb Fr Linked Run)as(Iz & aa' & ak' & Lz).
pose proof(deploy_mark_reservations en z target ret bs pl rows n bo arr tx log builder msg fence first M RM Kb Addr Run)as Own.
assert(R:preserves_regions en z bs tx msg fence first).
{ intros owns Rx;exists owns;split;[|auto].
exact(Own owns Rx). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;apply(block_read_mark_high en z bs pl rows n bo arr tx log builder msg fence first ret RM M Run).
change(w2n heap_limit)with scratchStart;lia. }
destruct(proj2(paid_block_mark bs pl rows n bo arr tx log builder msg fence first en z ret
RM (proj1(proj1 Iz)) M Run)Ord Links)as(W & Rest).
split;[exact Own|split;[exact High|]].
pose proof(proj1(block_read_mark_layout en z bs pl rows n bo arr tx log builder msg fence first ret RM M Run))as Keep.
assert(Keys:forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals z)k=FLOOKUP(globals en)k).
{ intros k I;apply Keep;unfold setter_layout_keys;cbn[List.map List.In];destruct I as[->|[->|[->| ->]]];tauto. }
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Keep by(unfold setter_layout_keys;cbn[List.map List.In];tauto);exact Sp. }
split.
- split.
+ split;[exact(regions_compose o en z _ _ _ _ _ Reg R)|].
refine(read_cell_high en z ev rec a _ Fr Fit (proj1(proj2(proj2 Clear))) Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+ split.
2:{ refine(conj(conj Iz Rest)(target_trans o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa',ak';exact Lz];split.
* intros L I;exact(deploy_mark_rows en z target ret bs pl rows n bo arr tx log builder msg fence first first (n2w 0) address lo L
M RM Kb Addr Run Before After (Rows L I)).
* intros ws item key I.
exact(deploy_mark_cache en z target ret bs pl rows n bo arr tx log builder msg fence first ws item key
M RM Kb Addr Run (Cache _ _ _ I)).
- split.
+ refine(buffer_fields_transfer en z ev (Keys _ (or_intror(or_intror(or_intror eq_refl)))) _ Bf).
intros i Off;unfold gas_cell;apply High;pose proof Fr as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof;unfold buffer_offset in Off.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Ga as(hp & fp & top & (H & Fp & St) & Base & Hi & L & Le & Up & _ & Af & As).
rewrite Sp in St;injection St as <-.
destruct(proj1(proj1 Iz))as(stop & _ & _ & _ & Hz & Al & Lim & _).
destruct(deploy_mark_growth en z (w2n hp) ret (proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)
as(next & Ptr & Grow & _).
unfold heap_ptr_at in Hz;rewrite Hz in Ptr;injection Ptr as <-.
exists stop,fp,sp;split.
* split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
* exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End Qz2354.

Module Qz2355.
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
Import Qz975 Qz6ca Qz3 Qz2f5 Qz97b Qz6c5 Qz437 Qz2f4 Qz436 Qz22 Qz39b Qz983 Qz97e Qz431 Qz45b Qz7 Qz3fa Qz3fc Qz17 Qz6cc Qz9e3 Qz60f Qz13b9 Qz19d Qz63b Qz31f Qz7e Qz484 Qz5f2 Qz1a3 Qz5 Qz97c Qz1d Qz18d0 Qz162 Qz1a2 Qzb19 Qz13ba Qz4b Qz6a2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).
Local Abbreviation root_tail:=(match root_read with DecCall _ _ _ _ q=>q|_=>panLang.Skip end).
Lemma root_decoder_scratch {F}(s u:state 64 F):
code s=guest_table ->reached root_read s decode_call u ->
FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof.
intros C At.
destruct(witness_sole_parent_sr decode_site decode_seq s u decode_call (proj1 decode_sources) eq_refl eq_refl eq_refl C At eq_refl)as(m & Visit & Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(reach_first _ _ _ _ Visit)as[(Bad & _)|(q & v & Edge & Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")]root_tail)s q v)in Edge.
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & _)end.
assert(Fn:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(ws_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
exact(caller_prefix_key _ _ _ (proj1 predecode_key_checks) _ _ _ _ (spine_caller_path _ _ (proj1 decoder_spine_checks) _ (proj2 decoder_spine_checks) (set_locals ls(dec_clock s)) m decode_seq C Tail eq_refl) C (proj2 predecode_key_checks)).
- pose proof(excluded_reach _ _ (proj1 decoder_spine_checks) root_tail _ _ _ (path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)) eq_refl Tail)as Bad;discriminate Bad.
Qed.

Theorem root_hash_frame {F}(start en s t:state 64 F)p args b ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start root_read en ->
reached root_read en p s ->calls_here p(strlit "keccak256")args ->Qz7e.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(path_code _ _ (proj1 M) _ _ All)as C.
pose proof(witness_hash_site_sr en s p args (path_code _ _ (proj1 M) _ _ Root) At Here)as Mark.
pose proof(marked_left_source _ _ _ _ _ _ (proj1 hash_sources) eq_refl (proj1 M) All Mark)as ->.
destruct Here as(_ & <-);destruct Enter as(vs & A & L & Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr") in Flow;subst tag;exfalso;exact(evm_safe_callee_sound 6 _ hash_avoids_evm_error _ _ _ _ L (set_locals ls(dec_clock s)) t ex C Run). }
destruct(account_hash_destination start s M Base All)as(out & Out & Fit).
destruct(source_account_hash_workspace start s account_hash M Base eq_refl All)as(St & Pad & As & Ap & Sroom & Proom).
assert(Top:w2n sponge_frontier<=scratchStart) by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64) by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)account_hash_args=Some vs)in A;cbn[account_hash_args extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia) As Ap ltac:(lia) ltac:(lia) ltac:(lia) Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.

Theorem root_high_cell input ctxt s0 k st last rv nib addr base sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start root_read st ->
scratchStart<=w2n addr ->heap_ptr_at st base ->w2n base<=w2n heap_limit ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(root_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
apply(witness_word_kept_sr st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold witness_writer_sr in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof At as Visit.
+ refine(root_hash_frame start st u t site xs b ls rt r M Base Root Visit Here Enter E Flow (word_points_to addr (memory st addr)) _ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+ pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=initialized_lane_room start u site xs _ ls rt M Base All Here Enter).
assert(Mark:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mark)as ->.
pose proof(reached_exit_clock _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(witness_decoder_arenas_sr start st u base lower M Base U Saved Root Hp Fit At ltac:(lia))as(hp & fp & sc & Ptr & Ord & _).
assert(Arenas:decoder_entry_room(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_ & S);rewrite(root_decoder_scratch st u C At),Sp in S;injection S as <-;exact Cap. }
assert(Fields:decoder_record_sites(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=guest_table) by exact(path_code _ _ (proj1 M) _ _ All).
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(initialized_decoder_field_width start u field_state decode_call xs _ ls rt i e val (proj1 M)
(installed_root_constants input ctxt s0 k D) All Here Enter Seen Read). }
unfold tracked_word in *;rewrite(decoder_entry_frame start u t decode_call xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(reached_keeps_key nibble_key ws_member_sr (proj1 witness_nibble_key_sr) _ _ _ _ C (proj2 witness_nibble_key_sr) At))as G.
apply(witness_nibble_frame_sr st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qz2355.

Module Qz2356.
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
Import Qzd6b Qz1cba Qz1cc4 Qz20b3 Qz20b6 Qz20b9 Qz21c8 Qz21c1 Qz2322 Qz1a59 Qzd62 Qzdb Qz16f4 Qz1a85 Qz46 Qze5 Qz1cb1 Qzd8a Qz113c Qzd57 Qz260 Qz1bed Qz11fb Qzf42 Qz1ccc Qz11fc Qz11fa Qz14f4 Qzef9 Qz843 Qzdea Qz5 Qz67b Qz6b0 Qz162 Qz1175 Qzd66 Qz1173 Qz889 Qz5f Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Definition window_keys:=List.map strlit ["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr";"bs";"ts";"ws";"journal_n";"journal";"journal_cap"].
Local Ltac window_key := unfold window_keys;cbn[List.map List.In];tauto.
Record window_output {F}(x z:state 64 F)(hp stop low rec:word 64):Prop:={
window_old : heap_ptr_at x hp;
window_new : heap_ptr_at z stop;
window_aligned : aligned 3 stop;
window_span : w2n hp<=w2n stop<=w2n heap_limit;
window_globals : forall k,List.In k window_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k;
window_domain : memaddrs z=memaddrs x;
window_byte : be z=be x;
window_low : forall a,w2n low<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a;
window_high : forall a,w2n rec<=w2n a ->memory z a=memory x a
}.

Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Hypotheses (Out:window_output x z hp stop low rec)(Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev).

Lemma window_slots i:i<=232 ->gas_cell z ev i=gas_cell x ev i.
Proof.
intros Bound;unfold gas_cell;apply(window_high _ _ _ _ _ _ Out).
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma window_stack (s:state 64 F):
forall a,w2n rec<=w2n a ->
cellP x ev rec a(memory s a) ->placed_frame_buffer x ev ->guest_arenas x ->
cellP z ev rec a(memory s a) /\placed_frame_buffer z ev /\guest_arenas z /\record_words x z rec.
Proof.
intros a LevelA (Stack & Bank & Cell) Buffer (h & fp & sp & (H & Fp & Sp) & L & _ & A & B & C & _ & Al & Als).
pose proof(heap_fold x hp h(window_old _ _ _ _ _ _ Out)H)as Eq;subst h.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
assert(Level:scratchStart<=w2n rec).
{ destruct Stack as((V & R & _) & _ & e & r & E & T & _ & Low & _).
unfold active_child in V,E;rewrite R in T;now injection T as <-. }
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)
by(intros;apply(window_high _ _ _ _ _ _ Out);lia).
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k I;apply G;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];window_key. }
split.
- split;[exact(executing_stack_high_keys x z ev rec Fr Gap Keys High Stack)|].
split;[intros b cap;rewrite !window_slots by lia;exact(Bank b cap)|].
rewrite <-Cell;exact(High a LevelA).
- split.
+ unfold placed_frame_buffer,load_table in Buffer|-*;pose proof window_slots as Slots;unfold gas_cell in Slots;rewrite !Slots by lia.
rewrite G by window_key;exact Buffer.
+ split.
* exists stop,fp,sp;split.
-- unfold arena_pointers;rewrite (G (strlit "frame_mem_ptr")ltac:(window_key)),(G (strlit "scratch_ptr")ltac:(window_key)).
exact(conj(window_new _ _ _ _ _ _ Out)(conj Fp Sp)).
-- pose proof(window_span _ _ _ _ _ _ Out)as Span;change(w2n heap_limit)with scratchStart in Span.
exact(conj (N.le_trans _ _ _ L(proj1 Span))(conj(proj2 Span)(conj A(conj B(conj C(conj(window_aligned _ _ _ _ _ _ Out)(conj Al Als))))))).
* intros i I;unfold gas_cell;apply High;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Fresh.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Context (bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses (Out:window_output x z hp stop low rec)(Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(St:startup_stack z ev rec)
(Floor:w2n low<=w2n bs).

Lemma window_log (Q:word 64->Prop):
(forall a,Q a ->memory z a=memory x a) ->log_footprint x z ev rec hp Q.
Proof.
intros Keep.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
refine(conj St(conj(G (strlit "bs") ltac:(window_key))(conj(G (strlit "ts") ltac:(window_key))(conj Keep(conj _ _))))).
- intros i I;apply(window_slots x z hp stop ev rec low Out Fr Gap);lia.
- exists stop;exact(conj(window_new _ _ _ _ _ _ Out)(conj(window_aligned _ _ _ _ _ _ Out)(window_span _ _ _ _ _ _ Out))).
Qed.

Lemma window_layout old fresh warm:
runtime_lookup_layout x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory z a=memory x a.
Proof.
intros L a Cell.
exact(window_low _ _ _ _ _ _ Out a (N.le_trans _ _ _ Floor
(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.

Lemma window_rows address lo L:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L.
Proof.
intros Before After Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof(heap_fold x hp h(window_old _ _ _ _ _ _ Out)(proj1 Lay))as E;subst h.
refine(log_rows_post x z ev rec bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm L
Rows Lay After (window_domain _ _ _ _ _ _ Out)(window_byte _ _ _ _ _ _ Out) _ (window_log _ _)).
- intros k I;apply(window_globals _ _ _ _ _ _ Out);destruct I as[<-|[<-|[<-|[]]]];unfold journal_key;window_key.
- pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a [[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J];apply(window_low _ _ _ _ _ _ Out);
try solve[unfold contained_word in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold contained_word in Cell;unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Fresh.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Context (bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses (Out:window_output x z hp stop low rec)(Fr:frame_record ev)(St:startup_stack z ev rec)
(Floor:w2n low<=w2n bs).

Lemma window_cache ws item kb:
w2n low<=w2n ws ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low ((h & H & _ & _ & Base & Ready) & Clear & Buf & q & old & fresh & warm & L & Sep).
pose proof(heap_fold x hp h(window_old _ _ _ _ _ _ Out)H)as E;subst h.
pose proof(heap_fold x hp q(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst q.
destruct Out as[P T Al Span G D B Mem High].
split.
- exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(cache_regions_frame x z hp stop ws item Ready (proj1 Span) (G (strlit "ws")ltac:(window_key)) D B _).
intros b len a R C.
destruct(cache_regions_fit x hp ws item Base Ready b len R)as(_ & _ & End).
unfold contained_word in C.
apply Mem;[|lia].
destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Fit & Re).
pose proof(instance_segment_after_header x hp item Re b len Seg);lia.
- refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L T Al Span
(G(strlit "bs")ltac:(window_key))(G(strlit "ts")ltac:(window_key)) D B _).
intros a A;exact(Mem a (N.le_trans _ _ _ Floor(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A))
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
Qed.

End Fresh.
Section Fresh.
Context (x z:state 64 HostMemory.HostMemory)(hp stop ev rec low:word 64).
Context (bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses (Out:window_output x z hp stop low rec)(Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(St:startup_stack z ev rec)
(Floor:w2n low<=w2n bs).

Local Abbreviation Tables:=(fun y:state 64 HostMemory.HostMemory=>paid_tables bs pl rows n bo arr tx log buf msg fence first y).

Lemma window_tables:
Tables x ->root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
Tables z /\root_driver_memory z bs pl rows n bo arr tx log builder msg fence first ev /\
preserves_reservations x z bs tx msg fence first /\target_cells x z ev msg.
Proof.
intros (Ix & Order & Stg & Cr) (a & b & Linked).
destruct(lookup_layout_exists x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(h & old & fresh & warm & L & _).
pose proof(heap_fold x hp h(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst h.
pose proof(window_layout x z hp stop rec low bs pl rows n bo arr tx log buf msg fence first Out Floor old fresh warm L)as Keep.
pose proof(window_domain _ _ _ _ _ _ Out)as D;pose proof(window_byte _ _ _ _ _ _ Out)as B.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
pose proof(window_span _ _ _ _ _ _ Out)as Span.
pose proof(window_new _ _ _ _ _ _ Out)as P.
assert(Foot:log_footprint x z ev rec hp (lookup_layout_cell bs tx msg ((old++fresh)++warm))).
{ eapply window_log; eassumption. }
destruct(log_read_post x z ev rec bs pl rows n bo arr tx log builder msg fence first a b hp old fresh warm
(conj L Ix) Linked D B Foot)as((_ & It) & Link).
pose proof L as(H & _ & _ & BT & TF & FM & Top & FH & _ & _ & _ & Tx & _).
split.
- split;[exact It|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
split.
+ apply(transaction_field_floor_frame x z tx Order);intros spec I;specialize(Fit spec I).
apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ assert(Post:forall spec,List.In spec tx_rows ->linked_transaction_field x tx spec ->linked_transaction_field z tx spec).
{ intros spec I (q & row & Q & Slot & Row).
pose proof(heap_fold x hp q H Q)as E;subst q.
destruct(row_binding_member x tx _ _ spec Tx I)as(_ & item & _ & _ & ((Dom & _) & _)).
destruct(cold_layout_index_field x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
false spec row L I (Fit spec I)(conj Dom Slot)Row(proj1 Span)D B
(fun c C=>Keep c(lookup_layout_without_warm bs tx msg old fresh warm c C)))as((_ & Slt) & R).
exists stop,row;auto. }
split;[refine(Post _ _ Stg)|refine(Post _ _ Cr)];cbn[tx_rows List.In];auto 10.
- split;[exists a,b;exact Link|].
split.
+ exact(layout_reservations x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P
(window_aligned _ _ _ _ _ _ Out) Span (G (strlit "bs") ltac:(window_key)) (G (strlit "ts") ltac:(window_key)) D B Keep).
+ split.
* apply Keep;right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* intros c High;apply(window_high _ _ _ _ _ _ Out);pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;lia.
Qed.
End Fresh.
End Qz2356.

Module Qz2357.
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
Import Qz72 Qz2355 Qz2356 Qz319 Qz3 Qz2a5 Qz437 Qz119d Qz436 Qz356 Qz22 Qz1ad Qz43d Qz17 Qz9e3 Qz2ff Qz60f Qz390 Qz19d Qz31f Qz7e Qzc77 Qz119b Qz5 Qz1d Qz18d0 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).
Example sr_scratch_check:arena_check ext_scratch_calls(function_body guestFn_ws_storage_root_of)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sr_returns_scratch {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->evaluate(function_body guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->scratch_value sp(globals t).
Proof.
intros M Sp Run.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) ext_scratch_helpers ext_scratch_seed (ext_scratch_seed_env sp))as Env.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ sr_scratch_check s t _ M Sp Run Logic.I).
Qed.


Definition root_keys:=List.map strlit ["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"bs";"ts";"ws";"journal_n";"journal";"journal_cap"].
Example root_keys_check:
List.forallb(fun k=>call_global_check k(enabled(checked_keys k))root_read)root_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem root_window input ctxt initial k en last lower (bs hp nib sp rec:word 64) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start root_read en ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock last ->
heap_ptr_at en hp ->aligned 3 hp ->w2n bs<=w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(root_read,en)=(Some(panSem.Return ret),last) ->
scratchStart<=w2n sp ->w2n sp<=w2n rec ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->
exists next,window_output en last hp next bs rec.
Proof.
intros D start At Earlier Saved Low Ptr Al (Room & Hi)Sponge Nib Below Run LowSp Le Sp.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(Qz437.declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 Map) _ _ At)as Code.
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Lo Fit;apply(witness_word_kept_sr en last a ret Code);[|exact Run].
exact(initialized_witness_word_sr input ctxt initial k en last hp nib a lower ret
D At Ptr Hi Fit Nib ltac:(lia) ltac:(lia) Earlier Saved Run Low). }
destruct(returning_marked_heap_floor root_read en last(w2n hp)ret Code
eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Init:heap_in_range en).
{ exists hp;split;[exact Ptr|unfold valid_heap_mark].
assert(Source:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
split;[lia|exact(conj Hi Al)]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 Map)Base
(source_release_marks start Map Base)(root_read,en)At eq_refl _ _ Run
Logic.I (N.le_0_l _)Init)as(other & PtrAfter & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in PtrAfter;injection PtrAfter as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exists next;constructor;try assumption.
- intros name I.
assert(Cases:List.In name root_keys \/name=strlit "scratch_ptr").
{ unfold window_keys in I;unfold root_keys;cbn[List.map List.In]in I|-*;intuition congruence. }
destruct Cases as[Key| ->].
+ pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(full_globals_sound _ _ (@checked_keys_sound _ name) root_read (All name Key) en last _ Code Run).
+ rewrite Sp;exact(sr_returns_scratch en last sp ret (path_mapped _ _ _ _ Map At)Sp Run).
- intros a Above;refine(root_high_cell input ctxt initial k en last ret nib a hp sp lower D At
ltac:(lia) Ptr Hi Sp ltac:(lia) Earlier Saved Low Nib _ Run).
change(w2n heap_limit)with scratchStart in Hi;lia.
Qed.
End Qz2357.

Module Qz2358.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz21c5 Qz21b1 Qz21c8 Qz225a Qz1a59 Qz2357 Qz1f41 Qz2356 Qz2157 Qzd62 Qz3 Qz436 Qze5 Qzd57 Qzea5 Qz60f Qzef9 Qz7e Qz9ff Qz1a3 Qz5 Qz1d6a Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Theorem root_paid input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_ws_storage_root_of)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
C en ->evaluate(function_body guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->
preserves_reservations en z bs tx msg fence first /\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout
(((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga) Run.
destruct Layout as(ws & item & items & Work & _ & Placed & _ & Original & _).
pose proof(cache_slot_below_block o ws bs item (proj1 Original)Placed)as(_ & Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(root_window input ctxt s0 k en z lower ws hp nib sp rec ret D (reached_trans _ _ _ _ _ _ Sys Visit)
U P ltac:(lia) H Al ltac:(lia) Front Now Below Run Low Cap Sp)as(stop & Out).
assert(Level:w2n rec<=w2n a)by exact(proj1(proj2(proj2 Clear))).
destruct(window_stack en z hp stop ev rec ws Out Fr Fit o a Level Cell Buf Ga)as(CellZ & Bz & Az & Wz).
assert(St:startup_stack z ev rec)by exact(proj1(proj1 CellZ)).
destruct(window_tables en z hp stop ev rec ws bs pl rows n bo arr tx log buf msg fence first Out Fr Fit St Floor Tables Links)
as(Tz & Lz & Res & Fields).
split;[exact Res|split;[exact(window_high _ _ _ _ _ _ Out)|]].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(regions_compose o en z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(target_trans o en z ev msg Target Fields))).
split.
+ intros L Seed.
exact(window_rows en z hp stop ev rec ws bs pl rows n bo arr tx log buf msg fence first Out Fr Fit St Floor
address lo L Before After (Rows L Seed)).
+ intros w q key K.
destruct(live_cache_unique o ws item w q(proj1 Original)(proj1 K))as(-> & ->).
exact(window_cache en z hp stop rec ws bs pl rows n bo arr tx log buf msg fence first Out Floor ws item key
(N.le_refl _) (Cache ws item key K)).
Qed.
End Qz2358.

Module Qz2359.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz234c Qz3 Qz1 Qz154 Qz90 Qz7e Qz50 Qzc2c Qz5 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.


Lemma deploy_guard root(start s t:S) g e tail v:
reached root start (Seq(If g(panLang.Return e)panLang.Skip)tail)s ->
evaluate(Seq(If g(panLang.Return e)panLang.Skip)tail,s)=(Some(panSem.Return v),t) ->
state_frame t=state_frame s \/ (reached root start tail s /\evaluate(tail,s)=(Some(panSem.Return v),t)).
Proof.
intros At Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:W;try discriminate Run.
destruct(negb _)eqn:Zero in Run.
- rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body]in Run;destruct(eval s _)as[x|]in Run;try discriminate Run;destruct(_ <=? 32)in Run;try discriminate Run;injection Run as _ <-;left;reflexivity.
- right;split;[|exact Run].
eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity].
Qed.

Theorem deploy_storage_path root(start s t:S) key v:
reached root start deploy_checks s ->code s=guest_table ->has_word s(strlit "addr")key ->
evaluate(deploy_checks,s)=(Some(panSem.Return v),t) ->
state_frame t=state_frame s \/
exists x y rv,reached root start (function_body guestFn_account_has_storage)x /\
state_frame x=state_frame s /\has_word x(strlit "addr")key /\
evaluate(function_body guestFn_account_has_storage,x)=(Some(panSem.Return rv),y) /\
state_frame t=state_frame y.
Proof.
intros At C K Run.
cbn[deploy_checks function_body body guestFn_account_deployable]in At,Run.
destruct(deploy_guard _ _ _ _ _ _ _ _ At Run)as[Early|(Site & Rest)];[left;exact Early|].
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Rest)
as(vs & b & ls & rt & val & mid & last & A & L & _ & Get & Post & Tail & Frame & _).
assert(D:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(comparison_preserves_frame (set_locals ls(dec_clock s)) mid _ C Get)as Eq.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(U:has_word u(strlit "addr")key)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(deploy_guard _ _ _ _ _ _ _ _ Post Tail)as[Early|(Next & Hs)];[left;exact(eq_trans Frame(eq_trans Early Eq))|].
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Hs)
as(args & pc & bindings & sh & rv & y & fin & Args & Look & To & Storage & _ & End & Final & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite U in Args;injection Args as <-.
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
assert(Fn:FLOOKUP guest_table(strlit "account_has_storage")=Some([(strlit "addr",One)],(function_body guestFn_account_has_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cu,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
right;eexists;exists y,rv;refine(conj To(conj Eq(conj eq_refl(conj Storage _)))).
rewrite Frame,Final.
lazymatch type of End with evaluate(?q,?st)=_=>exact(pure_frame q eq_refl st fin _ (eq_trans(evaluate_code_invariant _ _ _ _ Storage)Cu) End)end.
Qed.
End Qz2359.

Module Qz235a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2a0 Qz3 Qz1 Qz68d Qz90 Qz7e Qz50 Qzc2c Qz684 Qz5 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.



Definition storage_guard (g h e:exp 64):=If g (If h(panLang.Return e)panLang.Skip)panLang.Skip.
Lemma storage_guard_exit (s t:S) g h e r:
evaluate(storage_guard g h e,s)=(r,t) ->
match r with None=>t=s|Some(panSem.Return _)=>state_frame t=state_frame s|_=>True end.
Proof.
unfold storage_guard;intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try(injection E as <- <-;exact I).
destruct(negb _)in E;[|injection E as <- <-;reflexivity].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s h)as[[[u]| |]|];try(injection E as <- <-;exact I).
destruct(negb _)in E;[|injection E as <- <-;reflexivity].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)in E;[destruct(_ <=? 32)in E|];injection E as <- <-;first[reflexivity|exact I].
Qed.

Lemma storage_guard_path root(start s t:S) g h e tail v:
reached root start (Seq(storage_guard g h e)tail)s ->
evaluate(Seq(storage_guard g h e)tail,s)=(Some(panSem.Return v),t) ->
state_frame t=state_frame s \/ (reached root start tail s /\evaluate(tail,s)=(Some(panSem.Return v),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_guard g h e,s))as[[r|]u]eqn:G in Run.
- injection Run as -> ->;left;exact(storage_guard_exit _ _ _ _ _ _ G).
- pose proof(storage_guard_exit _ _ _ _ _ _ G)as Eq;change(u=s)in Eq;subst u.
right;split;[eapply reached_child;[exact At|apply seq_right_run;exact G]|exact Run].
Qed.

Definition storage_miss:=match function_body guestFn_account_has_storage with
|DecCall _ _ _ _ (Seq _ (Seq _ (Seq _ tail)))=>tail|_=>panLang.Skip end.

Theorem storage_miss_path root(start s t:S) key v:
reached root start (function_body guestFn_account_has_storage)s ->code s=guest_table ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_account_has_storage,s)=(Some(panSem.Return v),t) ->
state_frame t=state_frame s \/
exists x y,reached root start storage_miss x /\state_frame x=state_frame s /\has_word x(strlit "addr")key /\
evaluate(storage_miss,x)=(Some(panSem.Return v),y) /\state_frame t=state_frame y.
Proof.
intros At C K Run.
cbn[function_body body guestFn_account_has_storage]in At,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)
as(vs & b & ls & rt & val & mid & last & A & L & _ & Get & Post & Tail & Frame & _).
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(get_return_frame (set_locals ls(dec_clock s)) mid _ C Get)as Eq.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(U:has_word u(strlit "addr")key)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(storage_guard_path _ _ _ _ _ _ _ _ _ Post Tail)as[Early|(Next & Hs)];[left;exact(eq_trans Frame(eq_trans Early Eq))|].
lazymatch type of Hs with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl Hs)as(x & Lookup & Rest)end.
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
destruct(returning_local_call u x (Some(strlit "m")) (strlit "htab_get") _ Lookup)
as(pc & ll & sh & rv & y & (args & _ & Look & _) & Read & Exit & Loc).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu D Look)as ->.
assert(Fx:state_frame x=state_frame s)by exact(eq_trans Exit(eq_trans(get_return_frame (set_locals ll(dec_clock u))y _ Cu Read)Eq)).
lazymatch type of Rest with evaluate(?q,_)=_=>assert(Reach:reached root start q x)by(eapply reached_child;[exact Next|apply seq_right_run;exact Lookup])end.
destruct(storage_guard_path _ _ _ _ _ _ _ _ _ Reach Rest)as[Early|(Miss & Body)];[left;exact(eq_trans Frame(eq_trans Early Fx))|].
right;exists x,last;refine(conj Miss(conj Fx(conj _(conj Body Frame)))).
unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact U.
Qed.
End Qz235a.

Module Qz235b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2a0 Qz234c Qz2359 Qz235a Qz3 Qz1 Qz154 Qz90 Qz7e Qz50 Qzc2c Qz684 Qz5 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.




Definition storage_witness:=match storage_miss with Seq _ tail=>tail|_=>panLang.Skip end.

Lemma storage_root_path root(start s t:S) v:
reached root start storage_witness s ->code s=guest_table ->
evaluate(storage_witness,s)=(Some(panSem.Return v),t) ->
exists x y rv,reached root start (function_body guestFn_ws_storage_root_of)x /\
state_frame x=state_frame s /\evaluate(function_body guestFn_ws_storage_root_of,x)=(Some(panSem.Return rv),y) /\
state_frame t=state_frame y.
Proof.
intros At C Run.
cbn[storage_witness storage_miss function_body body guestFn_account_has_storage]in At,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)
as(vs & b & ls & rt & val & mid & last & A & L & Site & Get & _ & Tail & Frame & _).
assert(D:FLOOKUP guest_table(strlit "ws_account_has_storage")=Some([(strlit "addr",One)],(function_body guestFn_ws_account_has_storage,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
assert(Fm:state_frame t=state_frame mid).
{ rewrite Frame;lazymatch type of Tail with evaluate(?q,?st)=_=>exact(pure_frame q eq_refl st last _ (eq_trans(evaluate_code_invariant _ _ _ _ Get)C) Tail)end. }
cbn[function_body body guestFn_ws_account_has_storage]in Site,Get.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Get)
as(args & pc & bindings & sh & rv & y & fin & Args & Look & To & Storage & Post & End & Final & _).
assert(Fn:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists;exists y,rv;refine(conj To(conj eq_refl(conj Storage _))).
rewrite Fm,Final.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Post End)
as(aa & bb & ll & rr & res & z & stop & _ & Lookup & _ & Compare & _ & Rest & Exit & _).
assert(Cy:code y=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Storage)C).
assert(Eq:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Eq Lookup)as ->.
rewrite Exit;transitivity(state_frame z).
- lazymatch type of Rest with evaluate(?q,?st)=_=>exact(pure_frame q eq_refl st stop _ (eq_trans(evaluate_code_invariant _ _ _ _ Compare)Cy) Rest)end.
- lazymatch type of Compare with evaluate(_,?st)=_=>exact(comparison_preserves_frame st z _ Cy Compare)end.
Qed.

Local Abbreviation mark_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Theorem deploy_writers root(start s t:S) key v:
reached root start deploy_checks s ->code s=guest_table ->has_word s(strlit "addr")key ->
evaluate(deploy_checks,s)=(Some(panSem.Return v),t) ->
state_frame t=state_frame s \/
exists x y a b r q,
reached root start (function_body guestFn_record_pre_state_read)x /\
state_frame x=state_frame s /\has_word x(strlit "addr")key /\
evaluate(function_body guestFn_record_pre_state_read,x)=(Some(panSem.Return r),y) /\
reached root start (function_body guestFn_ws_storage_root_of)a /\
state_frame a=state_frame y /\
evaluate(function_body guestFn_ws_storage_root_of,a)=(Some(panSem.Return q),b) /\
state_frame t=state_frame b.
Proof.
intros At C K Run.
destruct(deploy_storage_path _ _ _ _ _ _ At C K Run)as[Same|(u & z & rv & To & Eu & Ku & Lookup & Ez)];[now left|].
assert(Cu:code u=guest_table)by exact(eq_trans(f_equal (@code 64 HostMemory.HostMemory) Eu)C).
destruct(storage_miss_path _ _ _ _ _ _ To Cu Ku Lookup)as[Same|(m & n & Site & Em & Km & Miss & En)].
{ left;exact(eq_trans Ez(eq_trans Same Eu)). }
change(reached root start (Seq mark_call storage_witness)m)in Site.
destruct(returning_sequence mark_call storage_witness m n rv eq_refl Miss)as(before & Mark & End).
assert(Visit:reached root start storage_witness before)by(eapply reached_child;[exact Site|apply seq_right_run;exact Mark]).
assert(Cm:code m=guest_table)by exact(eq_trans(f_equal (@code 64 HostMemory.HostMemory) Em)Cu).
destruct(storage_root_path _ _ _ _ _ Visit (eq_trans(evaluate_code_invariant _ _ _ _ Mark)Cm) End)
as(a & b & q & Hit & Start & Body & Exit).
destruct(returning_local_call m before None _ _ Mark)as(pc & l & sh & r & y & (vs & Args & LookupM & Tick) & Write & Out & Loc).
assert(Enter:Qz7e.entry_call m (strlit "record_pre_state_read") [Var Local(strlit "addr")] pc l sh)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite Km in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in LookupM;rewrite Cm,Fn in LookupM;destruct(_ && _)%bool in LookupM;[injection LookupM as <- <- <-|discriminate LookupM].
lazymatch type of Write with evaluate(_,?x)=_=>right;exists x,y,a,b,r,q end.
refine(conj _(conj (eq_trans Em Eu)(conj eq_refl(conj Write(conj Hit(conj (eq_trans Start Out)(conj Body (eq_trans Ez(eq_trans En Exit))))))))).
eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|eapply called_run;exact Enter].
Qed.
End Qz235b.

Module Qz235c.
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
Import Qz21c5 Qz234e Qz2344 Qz2342 Qz232b Qz22b0 Qz2354 Qz2316 Qz225a Qz232e Qz2322 Qz2358 Qz1f41 Qz235b Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qz436 Qze5 Qzd57 Qz17 Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d Qz64.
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

Definition collision_run (post last:S) ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\has_word z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec (ev+n2w 112)%w z /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell z ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_collision input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
checked_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
collision_run post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
set(C:=Live ev rec (ev+n2w 112)%w).
set(Hold:=fun u:S=>runtime_tables_owning u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u /\Hold u /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,state_frame b=state_frame a ->Ok a ->Ok b).
{ intros a b E (I & H & Keep).
refine(conj (paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal (@memory_globals HostMemory.HostMemory)E)(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)I)
(conj (owning_state_frame a b _ _ _ _ _ _ E H)_)).
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(fun _ _=>eq_refl))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Mx) Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries m bs tx msg fence first ca (ex_intro _ owns(conj Rm Own)) Al (proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark) Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(fun c Q=>eq_trans(Hy c Q)(High c Q)))).
destruct(Move y a Ea Oy)as(La & Ra & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))). }
destruct(Move exit z Ez Result)as(Lz & Rz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(gas_positions x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj (ex_intro _ owns(conj Rz Own))(conj Tail End)))))))).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qz235c.

Module Qz235d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz21c5 Qz21c6 Qz223e Qz2244 Qz2c8 Qz1ca3 Qzd95 Qz3 Qz1 Qz1bf Qz248 Qz473 Qz1ca9 Qz1ca5 Qz1ca8 Qz1ca6 Qz191 Qz17 Qz90 Qz10 Qz7e Qz50 Qz51 Qz1919 Qz5 Qzc Qz1c3a.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import Qz1cab Qz1cb0 Qz1cae Qz1cad Qz1c39 Qz2ff Qz1a2 Qzdf8 Qz2324.
Definition creation_args second := if second:bool then create2_args else create_args.
Definition creation_binding second :=
DecCall(strlit "started")One(strlit "generic_create")(creation_args second)Qz1c39.after_started.
Definition creation_body second :=
function_body(if second:bool then guestFn_op_create2 else guestFn_op_create).

Definition creation_outcome (u en mid t:S) r :=
(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\
evaluate(gc_body,en)=(r,mid) /\state_frame t=state_frame mid) \/
(exists v w,evaluate(gc_body,en)=(Some(panSem.Return v),mid) /\
evaluate(Qz1c39.after_started,set_var(strlit "started")v(set_locals(locals u)mid))=(r,w) /\
state_frame t=state_frame w).

Definition creation_trace (h t:S) second (r:option(result 64)):Prop:=
(exists ex,evaluate(creation_prefix second,h)=(Some(Exception(strlit "EvmErr")ex),t)) \/
exists pre u ls rt mid,
evaluate(creation_prefix second,h)=(None,pre) /\memory_globals pre=memory_globals u /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
reached(creation_body second)h gc_body(set_locals ls(dec_clock u)) /\
creation_outcome u(set_locals ls(dec_clock u))mid t r.

Lemma creation_run (h t:S) second r:
mapped h ->
(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(creation_body second,h)=(r,t) ->creation_trace h t second r.
Proof.
intros M Shape Run;unfold creation_trace.
set(target:=creation_binding second).
assert(Cut:prefix_target create_mark [] (creation_body second)=Some target)
by(destruct second;[exact create2_cut|exact create_cut]).
enough((exists ex,evaluate(creation_prefix second,h)=(Some(Exception(strlit "EvmErr")ex),t)) \/
exists u last,caller_path create_mark target u(creation_body second)h /\
reached(creation_body second)h target u /\evaluate(target,u)=(r,last))
as[Early|(u & last & Path & Site & Bind)];[now left| |].
- right;destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
unfold target,creation_binding in Bind,Site.
assert(Body:forall b ls rt,Qz7e.entry_call u(strlit "generic_create")(creation_args second)b ls rt ->b=gc_body).
{ intros b ls rt(vs & _ & Look & _);exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) create_lookup Look). }
destruct Shape as[(v & ->)|(ex & ->)].
+ destruct(Qz1cae.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & mid & val & w & E & G & _ & _ & Tail & SF).
pose proof(Body _ _ _ E)as ->.
exists pre,u,ls,rt,mid;refine(conj Exec(conj Data(conj Path(conj E(conj _ _))))).
* exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ E)).
* right;exists val,w;exact(conj G(conj Tail(eq_trans Exit SF))).
+ destruct(Qz1cae.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & mid & E & Cases).
pose proof(Body _ _ _ E)as ->.
exists pre,u,ls,rt,mid;refine(conj Exec(conj Data(conj Path(conj E(conj _ _))))).
* exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ E)).
* destruct Cases as[(G & SF)|(val & w & G & _ & _ & Tail & SF)].
-- left;exists ex;exact(conj eq_refl(conj G(eq_trans Exit SF))).
-- right;exists val,w;exact(conj G(conj Tail(eq_trans Exit SF))).
- destruct Shape as[(v & ->)|(ex & ->)].
+ destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
+ destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.
End Qz235d.

Module Qz235e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf61 Qzed7 Qz464 Qz1be Qz21c4 Qz21c5 Qz223b Qz1d6f Qz2322 Qz2317 Qz2258 Qz2257 Qz21c7 Qz223a Qz1ca3 Qz1bbd Qzdb Qz3 Qzfc9 Qz2da Qzd91 Qz46 Qze5 Qz2bf Qz248 Qz113c Qz1bed Qz1ca7 Qz1ca5 Qz45f Qz1c9a Qz1f24 Qz1c15 Qz17 Qz971 Qz944 Qzed6 Qz2ff Qz48b Qz31f Qz7e Qz461 Qz51 Qz843 Qz484 Qz5 Qz1a2 Qz5f.
Import Qz2323 Qz1cab Qz1cac Qz1cb0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Import Qz2324.

(* Check the allocation and the only use that writes the new buffer together. *)
Definition fills_output (k:mlstring) (size:word 64) f (args:list(exp 64)):bool:=
match args with
|[_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 32) &&bool_decide(f=strlit "u256_to_be32")
|[_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_contract_address")
|[_;_;_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_create2_contract_address")
|_=>false end.

Definition output_pair k size f args tail:prog 64:=
DecCall k One(strlit "alloc")[panLang.Const size](Seq(panLang.Call(Some(None,None))f args)tail).

Definition pair_boundary second f :=
(launch_bnd f &&negb(member_name setup_writers f)) ||create_rd f ||
(bool_decide(f=strlit "extend_memory") ||(negb second &&bool_decide(f=strlit "get_account"))).

Fixpoint pair_store second (fuel:nat) (q:prog 64):bool:=
launch_store q ||
match fuel,q with
|S n,DecCall k One g [panLang.Const size] (Seq(panLang.Call(Some(None,None))f args)tail)=>
bool_decide(g=strlit "alloc") &&fills_output k size f args &&
checked_extra_effects(pair_store second n)(effect_function(pair_boundary second)5)tail
|_,_=>false end.

Lemma pairs_checked second:
checked_extra_effects(pair_store second 2)(effect_function(pair_boundary second)5)(creation_prefix second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.

Lemma pair_store_inv second n q:
pair_store second n q=true ->launch_store q=false ->
exists fuel k size f args tail,n=S fuel /\q=output_pair k size f args tail /\
fills_output k size f args=true /\
checked_extra_effects(pair_store second fuel)(effect_function(pair_boundary second)5)tail=true.
Proof.
destruct n as[|n];cbn[pair_store];intros H Off;rewrite Off in H;[discriminate H|].
cbn[orb]in H.
repeat match type of H with context[match ?u with _=>_ end]=>destruct u;try discriminate H end.
apply andb_true_iff in H as[Both Check];apply andb_true_iff in Both as[Name Fill].
apply bool_decide_spec in Name;subst.
do 6 eexists;split;[reflexivity|split;[reflexivity|auto]].
Qed.
End Qz235e.

Module Qz235f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf61 Qzed7 Qz464 Qz1be Qz21c4 Qz21c5 Qz223b Qz1d6f Qz2322 Qz2317 Qz2258 Qz2257 Qz21c7 Qz223a Qz1ca3 Qz1bbd Qzdb Qz3 Qzfc9 Qz2da Qzd91 Qz46 Qze5 Qz2bf Qz248 Qz113c Qz1bed Qz1ca7 Qz1ca5 Qz45f Qz1c9a Qz1f24 Qz1c15 Qz17 Qz971 Qz944 Qzed6 Qz2ff Qz48b Qz31f Qz7e Qz461 Qz51 Qz843 Qz484 Qz5 Qz1a2 Qz5f.
Import Qz2323 Qz1cab Qz1cac Qz1cb0.
Import Qz2324 Qz235e Qz1a3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.



Import Qz1853 Qz1569.

Definition ca_mark:=mark_bind "ca" "alloc".
Definition creation_cut (early second:bool):=
if early then before_mark ca_mark(creation_prefix second) else creation_prefix second.

Lemma cut_pairs_checked early second:
checked_extra_effects(pair_store second 2)(effect_function(pair_boundary second)5)(creation_cut early second)=true.
Proof. destruct early;[destruct second;vm_compute;reflexivity|apply pairs_checked]. Qed.

Lemma cut_discard_origin {F} early second (h en:state 64 F) f args:
reached(creation_cut early second)h(panLang.Call(Some(None,None))f args)en ->
reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en.
Proof.
destruct early;[|auto];unfold creation_cut.
remember(panLang.Call(Some(None,None))f args)as q eqn:E.
intro R.
assert(Images:exists site,reached(creation_prefix second)h site en /\cut_image ca_mark site q).
{ clear E;induction R as[|a v b t At (site & Path & Rel) Step].
- exists(creation_prefix second);split;[constructor|right;reflexivity].
- destruct(cut_child _ _ _ _ _ _ Rel Step)as(next & Edge & More).
exists next;split;[eapply reached_child;eassumption|exact More]. }
subst q;destruct Images as(site & A & [Eq|Eq]);[now rewrite <-Eq|].
destruct site;cbn[before_mark]in Eq;
try match type of Eq with context[if ?test then _ else _]=>destruct test in Eq end;
try discriminate;rewrite Eq;exact A.
Qed.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).
Local Abbreviation Inv:=(fun x=>Live x /\record_words o x rec).



Definition pair_rule (root:prog 64)(h:state 64 F)(R:state 64 F->Prop):Prop:=
forall k size f args tail,fills_output k size f args=true ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->R x ->R z) ->
preserves_phrase root h R tail ->preserves_phrase root h R(output_pair k size f args tail).

Lemma checked_pair_watch (h:state 64 F) early second:
mapped h ->
(forall site f args,(f=strlit "extend_memory" \/second=false /\f=strlit "get_account") ->calls_here site f args ->
preserves_invocation(creation_cut early second)h Inv site f args) ->
pair_rule(creation_cut early second)h Inv ->
preserves_phrase(creation_cut early second)h Inv(creation_cut early second).
Proof.
intros M Writers Pair.
enough(Scan:forall n q,checked_extra_effects(pair_store second n)(effect_function(pair_boundary second)5)q=true ->
preserves_phrase(creation_cut early second)h Inv q)by exact(Scan _ _ (cut_pairs_checked early second)).
intros n;induction n as[|n IH].
all:intros q Check e r y At Ie Run Flow.
all:refine(checked_record_boundary o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ _
(fun f=>negb second &&bool_decide(f=strlit "get_account")) _ r Check _ (path_mapped _ _ _ _ M At) _ _ Ie Run Flow).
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
refine(Writers site f args _ Here x p ls rt v z(reached_trans _ _ _ _ _ _ At Visit));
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
exact(Pair k size f args tail Fill Same(IH tail Next)x v z(reached_trans _ _ _ _ _ _ At Visit)).
Qed.
End Prefix.
End Qz235f.

Module Qz2360.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2327 Qz235d Qz232a Qz2326 Qz1c2a Qz1 Qz1cad Qz201d Qz159 Qz18c1 Qz7 Qz1cab Qz191 Qz90 Qz7e Qz5 Qzfbf.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import alist.
Import extra.

Lemma contract_formal (u:S) second ls rt key:
code u=guest_table ->has_word u(strlit "ca")key ->
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
has_word(set_locals ls(dec_clock u))(strlit "contract_address")key.
Proof.
intros C K (vs & A & Look & _).
assert(Args:creation_args second=List.map(fun k=>Var Local(strlit k))["endowment";"ca";"s";"n"])by(destruct second;reflexivity).
rewrite Args in A;cbn[List.map extra.OPT_MMAP eval]in A;rewrite K in A.
destruct(FLOOKUP(locals u)(strlit "endowment"))as[v|]in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "s"))as[a|]in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "n"))as[b|]in A;[|discriminate A].
injection A as <-.
unfold lookup_code in Look;rewrite C,create_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold has_word;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma contract_at_sender (en x z:S) val key:
caller_path account_mark sender_site x gc_body en ->
has_word en(strlit "contract_address")key ->
has_word(set_var(strlit "sender")val(set_locals(locals x)z))(strlit "contract_address")key.
Proof.
intros Path K;rewrite sender_shape in Path.
destruct(Qz18c1.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
pose proof(if_raise_skip _ _ _ _ _ Guard)as ->.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & _ & P1).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & _ & P2).
destruct(Qz18c1.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
unfold sender_read in P3.
destruct(caller_path_dec _ _ _ _ _ _ _ _ P3 eq_refl)as(m & _ & P4).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P4 eq_refl)as(v & _ & Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
apply bind_other;[discriminate|].
change(has_word x(strlit "contract_address")key);rewrite X.
do 2 (apply bind_other;[discriminate|]).
rewrite creation_set_retdata_shape in Clear.
unfold has_word;rewrite(discard_call_locals _ _ _ _ Clear).
do 2 (apply bind_other;[discriminate|]);exact K.
Qed.
End Qz2360.

Module Qz2361.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz235d Qz1 Qz17f9 Qz1853 Qz1cab Qz191 Qz17 Qz90 Qz2ff Qz7e Qz5 Qz162 Qz1877 Qz4b.
Import Qz235f Qz2327 Qz2360 Qz1cad Qz1843 Qz2326 Qz50 Qz248.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Definition ca_node second:=match first_mark ca_mark(creation_body second)with Some p=>p|_=>panLang.Skip end.

Lemma ca_shape second:
first_mark(fun p=>create_mark p ||ca_mark p)(creation_body second)=Some(ca_node second) /\
ca_mark(creation_binding second)=false /\ca_mark(ca_node second)=true /\
ca_node second=DecCall(strlit "ca")One(strlit "alloc")[panLang.Const(n2w 24)](bind_cont(ca_node second)) /\
spine_keeps(strlit "ca")create_mark(bind_cont(ca_node second))=true.
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.

Theorem ca_origin (h u:S) second:
mapped h ->caller_path create_mark(creation_binding second)u(creation_body second)h ->
exists x z ca,
caller_path (fun p=>create_mark p ||ca_mark p)(ca_node second)x(creation_body second)h /\heap_ptr_at x ca /\
memory z=memory x /\heap_ptr_at z(heap_next ca(n2w 24)) /\
(w2n ca<=w2n heap_limit ->w2n ca+24<=w2n(heap_next ca(n2w 24))) /\
w2n(heap_next ca(n2w 24))<=w2n heap_limit /\
caller_path create_mark(creation_binding second)u(bind_cont(ca_node second))
(set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z)) /\has_word u(strlit "ca")ca /\
reached(creation_body second)h(bind_cont(ca_node second))
(set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z)).
Proof.
intros M P;destruct(ca_shape second)as(First & Different & Marked & Shape & Keep).
destruct(caller_path_split_gen create_mark ca_mark _ _ _ _ P)as[L|(nd & x & _ & To & Rest)].
{ pose proof(caller_path_first _ _ _ _ _ L)as F;rewrite First in F;injection F as Eq;rewrite Eq in Marked;congruence. }
pose proof(caller_path_first _ _ _ _ _ To)as F;rewrite First in F;injection F as <-.
pose proof(cut_path_reaches _ _ _ _ _ To)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx.
pose proof R as Site;rewrite Shape in Rest,Site.
inversion Rest as[Mk| | |k sh f args q s pc ls rt v z Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
destruct(alloc_call_frame x z _ _ _ _ _(proj1 Mx)Enter Ev)as(ca & nb & Hp & Av & -> & Mem & _ & _ & _ & _ & Hn & Room & Lim).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
exists x,z,ca;refine(conj To(conj Hp(conj Mem(conj Hn(conj Room(conj Lim(conj Path _))))))).
split.
2:{ exact(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ x _ _ _ _ _ Enter Ev S1 eq_refl)). }
unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Path Keep);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma ca_cut_shape second:
before_mark(fun p=>create_mark p ||ca_mark p)(creation_body second)=creation_cut true second.
Proof. destruct second;reflexivity. Qed.

Theorem contract_allocation (h u x z:S) second ls rt val:
mapped h ->caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
caller_path account_mark Qz2327.sender_site x gc_body(set_locals ls(dec_clock u)) ->
exists prior ca,
evaluate(creation_cut true second,h)=(None,prior) /\heap_ptr_at prior ca /\
(w2n ca<=w2n heap_limit ->w2n ca+24<=w2n(heap_next ca(n2w 24))) /\
w2n(heap_next ca(n2w 24))<=w2n heap_limit /\
has_word(set_var(strlit "sender")val(set_locals(locals x)z))(strlit "contract_address")ca.
Proof.
intros M Path Enter Sender.
destruct(ca_origin h u second M Path)as(a & b & ca & To & Hp & _ & _ & Room & Limit & _ & LocalKey & _).
destruct(before_mark_frame _ _ _ _ _ To)as(prior & E & Frame).
rewrite ca_cut_shape in E.
exists prior,ca;refine(conj E(conj _(conj Room(conj Limit _)))).
- unfold heap_ptr_at;rewrite(f_equal globals Frame:globals prior=globals a);exact Hp.
- exact(contract_at_sender _ _ _ _ _ Sender
(contract_formal u second ls rt ca (proj1(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path)))LocalKey Enter)).
Qed.
End Qz2361.

Module Qz2362.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz2a0 Qz2316 Qz223d Qz2317 Qzdff Qz47e Qzdb Qz3 Qz2a5 Qz253 Qz1403 Qz13ce Qzd91 Qz46 Qze5 Qz4d Qz4c Qz2bf Qz7f Qzdf8 Qz1c39 Qz1c32 Qz1c35 Qz45f Qz1f24 Qz17 Qzed6 Qzed4 Qz47f Qz2ff Qz2e4 Qz50 Qz51 Qz2d7 Qz1957 Qz5 Qz13e9 Qz1b14 Qz64.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2318 Qz235d Qz232c Qz232b Qz1cad Qz7e Qz1a3 Qz1f26.

Lemma insufficient_refund (s t:S) ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) -> local_refund ev rec s t \/creation_warming s t r.
Proof.
intros M Fr Gap St Flow Run.
destruct(split_comparison _ _ _ M Flow Run)as[(u & last & Eq & Rej & Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s),
(f_equal (@memaddrs 64 _) Eq:memaddrs u=memaddrs s);exact M).
pose proof(refund_equal ev rec s u Eq St)as A.
assert(Check:checked_effects(effect_function stack_effect 1)gc_rej1=true)by(vm_compute;reflexivity).
assert(Fl:launch_flow r)by(destruct Flow as[(v & ->)|(v & ->)];[exact I|reflexivity]).
pose proof(refund_phrase_step ev rec Fr Gap _ u last 1 _ Check Mu(proj1(proj1 A)) Rej Fl)as B.
exact(refund_join ev rec s u t A(refund_join ev rec u last t B
(refund_equal ev rec last t Exit(proj1(proj1 B))))).
Qed.

Lemma creation_refund_exit (u en mid t post last:S) ev rec r:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->launch_flow r ->
creation_outcome u en mid t r ->state_frame mid=state_frame last ->
local_refund ev rec post last ->local_refund ev rec post t.
Proof.
intros M Fr Gap Flow [(ex & _ & Run & Exit)|(val & w & Run & Tail & Exit)] E A.
- exact(refund_join ev rec post last t A(refund_equal ev rec last t (eq_trans Exit E)(proj1(proj1 A)))).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in *.
pose proof(refund_equal ev rec last v E(proj1(proj1 A)))as B.
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Run M).
pose proof(refund_phrase_step ev rec Fr Gap _ v w 1 _ started_tail_checked Mv (proj1(proj1 B)) Tail Flow)as C.
exact(refund_join ev rec post last t A(refund_join ev rec last v t B
(refund_join ev rec v w t C(refund_equal ev rec w t Exit(proj1(proj1 C)))))).
Qed.
End Qz2362.

Module Qz2363.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf61 Qzed7 Qz464 Qz1be Qz21c4 Qz21c5 Qz223b Qz1d6f Qz2322 Qz2317 Qz2258 Qz2257 Qz21c7 Qz223a Qz1ca3 Qz1bbd Qzdb Qz3 Qzfc9 Qz2da Qzd91 Qz46 Qze5 Qz2bf Qz248 Qz113c Qz1bed Qz1ca7 Qz1ca5 Qz45f Qz1c9a Qz1f24 Qz1c15 Qz17 Qz971 Qz944 Qzed6 Qz2ff Qz48b Qz31f Qz7e Qz461 Qz51 Qz843 Qz484 Qz5 Qz1a2 Qz5f.
Import Qz2323 Qz1cab Qz1cac Qz1cb0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Import Qz2324.


Import Qz235e Qz235f Qz4b Qz1a3 Qzdf8 Qz162 Qz1.

Section Output.
Context {F:Type}(root:prog 64)(h:state 64 F)(R:state 64 F->Prop).

Definition output_step:Prop:=
forall k size f args x hp en b ls rt val z,
fills_output k size f args=true ->
reached root h(panLang.Call(Some(None,None))f args)en ->
R x ->heap_ptr_at x hp ->w2n(heap_next hp size)<=w2n heap_limit ->
(w2n hp<=w2n heap_limit ->w2n hp+w2n size<=w2n(heap_next hp size)) ->
memory en=memory x ->globals en=globals x |+(strlit "heap_ptr",ValWord(heap_next hp size)) ->
memaddrs en=memaddrs x ->be en=be x ->has_word en k hp ->
Qz7e.entry_call en f args b ls rt ->
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->R z.

Lemma output_quiet k size f args:fills_output k size f args=true ->evm_quiet_fn f=true.
Proof.
unfold fills_output;intro A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end;
apply andb_true_iff in A as[_ A];apply bool_decide_spec in A;subst f;vm_compute;reflexivity.
Qed.

Lemma pair_from_output:mapped h ->output_step ->pair_rule root h R.
Proof.
intros M Step k size f args tail Fill Same Tail x r t At Live E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold output_pair in E,At;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock x=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:Qz7e.entry_call x(strlit "alloc")[panLang.Const size] b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
2:{ injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(evm_free_sound(b,set_locals ls(dec_clock x))(proj1 Mx)
(quiet_callee x _ _ b ls rt(proj1 Mx)Enter ltac:(vm_compute;reflexivity)) _ _ B ex eq_refl). }
destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Sh as(Sh & Ret);apply bool_decide_spec in Sh,Ret.
set(en:=set_var k v(set_locals(locals x)u))in *.
set(call:=panLang.Call(Some(None,None))f args)in *.
assert(Site:reached root h(Seq call tail)en)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
destruct(evaluate(Seq call tail,en))as[o last]eqn:Run in E;injection E as <- <-.
match goal with |-R ?out=>refine(Same last out eq_refl eq_refl eq_refl _) end.
injection A as <-.
assert(Fd:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fd in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u size v(proj1 Mx)eq_refl B)as(hp & Ptr & Room & Limit & -> & Mem & G) end.
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & Byte & _).
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M Site).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(call,en))as[out mid]eqn:Write in Run.
assert(AtC:reached root h call en)by(eapply reached_child;[exact Site|constructor]).
assert(Post:out=None /\R mid).
{ assert(Good:launch_flow out)by(destruct out;[injection Run as <- <-;exact Flow|exact Logic.I]).
unfold call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|injection Write as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|injection Write as <- <-;contradiction].
destruct(clock en=?0)eqn:Clk in Write;[injection Write as <- <-;contradiction|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Ent:Qz7e.entry_call en f args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try solve[injection Write as <- <-;contradiction].
- destruct(negb _)in Write;[injection Write as <- <-;contradiction|].
injection Write as <- <-;split;[reflexivity|].
match goal with |-R ?w=>refine(Same z w eq_refl eq_refl eq_refl _) end.
refine(Step k size f args x hp en p l sh val z Fill AtC Live Ptr Limit Room Mem G D Byte _ Ent Body).
unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- injection Write as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(evm_free_sound(p,set_locals l(dec_clock en))(proj1 Men)
(quiet_callee en _ args p l sh(proj1 Men)Ent(output_quiet _ _ _ _ Fill)) _ _ Body ex eq_refl). }
destruct Post as(-> & I).
exact(Tail mid _ last (reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Write)) I Run Flow).
Qed.
End Output.
End Qz2363.

Module Qz2364.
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
Import Qzd6b Qz20b3 Qz20b6 Qz1f4f Qzdb Qz1715 Qz1714 Qz16f4 Qz1a85 Qz1f52 Qz1b3c Qz1b09 Qzd57 Qz260 Qz11fa Qzdea Qzd6c Qz5 Qz67b Qz9fd.
Import Qz20b9 Qz21c5 Qz21c1 Qz21c8 Qz21c2 Qz2322 Qz1a59 Qz223f Qz1cba Qz1cc4 Qz1f42 Qzd62 Qze5 Qz45b Qzd8a Qz436 Qz162 Qz1cb1 Qz13ce Qz13cb Qz1bed Qz1b14 Qz113c Qz5f Qz1ccc Qz11fc Qz11fb Qz6b0 Qz889 Qz1175 Qz1173 Qzd66 Qzc30 Qzf42 Qz2316 Qz4b Qzef9 Qz46 Qz843.
Import alist.
Import extra.
Import Qz2345 Qz235e Qz2363 Qz3 Qz16f5 Qz1016 Qz1015 Qz1a4 Qza4 Qz7e Qz1 Qz17.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Definition writer_cells {F}(en z:state 64 F)(hp:word 64):Prop:=
globals z=globals en /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory en a) /\
(forall a,scratchStart<=w2n a ->memory z a=memory en a).

Lemma writer_fresh {F}(x en z:state 64 F)hp size body ret:
heap_ptr_at x hp ->w2n(heap_next hp size)<=w2n heap_limit ->
w2n hp+w2n size<=w2n(heap_next hp size) ->
memory en=memory x ->globals en=globals x |+(strlit "heap_ptr",ValWord(heap_next hp size)) ->
memaddrs en=memaddrs x ->be en=be x ->
evaluate(body,en)=(Some(panSem.Return ret),z) ->writer_cells en z hp ->
fresh_output x z hp(heap_next hp size).
Proof.
intros P Max Room Mem Gl D B Run (G & Low & High).
destruct(evaluate_invariants _ _ _ _ Run)as(Dz & _ & Bz & _).
constructor.
- exact P.
- unfold heap_ptr_at;rewrite G,Gl,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- lia.
- intros k Ne;rewrite G,Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(eq_trans Dz D).
- exact(eq_trans Bz B).
- intros a A End;rewrite (Low a A End),Mem;reflexivity.
- intros a A;rewrite (High a A),Mem;reflexivity.
Qed.

Lemma salt_cells {F}(en z:state 64 F)hp ret:
code en=guest_table ->has_word en(strlit "out")hp ->w2n hp+32<=scratchStart ->
evaluate(function_body guestFn_u256_to_be32,en)=(Some(panSem.Return ret),z) ->
writer_cells en z hp.
Proof.
intros C Key Room Run.
destruct(u256_writes en z hp ret C Key ltac:(change(dimword 64)with 18446744073709551616;
change scratchStart with 2952790016 in Room;lia) Run)as(G & W).
split;[exact G|split;intros;apply W;lia].
Qed.

Definition output_callee (f:mlstring) (size:word 64)(b:prog 64):Prop:=
(size=n2w 32 /\f=strlit "u256_to_be32" /\b=function_body guestFn_u256_to_be32) \/
(size=n2w 24 /\
((f=strlit "compute_contract_address" /\b=function_body guestFn_compute_contract_address) \/
(f=strlit "compute_create2_contract_address" /\b=function_body guestFn_compute_create2_contract_address))).

Lemma writer_destination {F}(en:state 64 F) k size f args hp b ls rt:
code en=guest_table ->fills_output k size f args=true ->has_word en k hp ->
Qz7e.entry_call en f args b ls rt ->
output_callee f size b /\has_word(set_locals ls(dec_clock en))(strlit "out")hp.
Proof.
intros C A Key (vs & Eval & Look & _).
assert(F1:FLOOKUP guest_table(strlit "compute_contract_address")=Some(
[(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],(function_body guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
assert(F2:FLOOKUP guest_table(strlit "compute_create2_contract_address")=Some(
[(strlit "addr",One);(strlit "salt",One);(strlit "code",One);(strlit "n",One);(strlit "out",One)],
(function_body guestFn_compute_create2_contract_address,One)))by(vm_compute;reflexivity).
unfold fills_output in A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end.
all:apply andb_true_iff in A as[A Name];apply andb_true_iff in A as[Dst Size];
apply bool_decide_spec in Dst,Size,Name;subst f size;rewrite <-Dst in Eval;
cbn[extra.OPT_MMAP]in Eval;unfold has_word in Key;
change(eval en (Var Local k))with(FLOOKUP(locals en)k)in Eval;rewrite Key in Eval;
repeat match type of Eval with context[eval ?st ?q]=>destruct(eval st q);try discriminate Eval end;
cbn in Eval;try discriminate Eval;injection Eval as <-;
unfold lookup_code in Look;rewrite C in Look;first[rewrite u256_lookup in Look|rewrite F1 in Look|rewrite F2 in Look];
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;
[unfold output_callee;auto 8|unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
End Qz2364.

Module Qz2365.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz224e Qz1ca3 Qz2078 Qz3 Qzf6c Qzf91 Qz2f4 Qze5 Qz248 Qz473 Qz17 Qz971 Qzf87 Qzf88 Qz2076 Qz2ff ReachKey Qz31f Qz7e Qz5 Qzf70 Qz2075.
Import Qz2bf Qz1 Qz4b Qz2252 Qz46.
Import extra.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.

Definition alive_call(q:prog 64):bool:=match q with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "is_account_alive")
|_=>false end.
Definition alive_bad:=Eval vm_compute in grow_bad alive_call [] 20.
Definition alive_clear f:=negb(member_name alive_bad f).
Definition unexpected_alive op q:=alive_call q && match q with
|panLang.DecCall _ _ _ [Var Local name] _=>negb(bool_decide(name=masked_operand_name op))
|_=>true end.

Example alive_closed:forallb(excluded_entry alive_call alive_clear)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Example funds_alive_scan op:(op=241 \/op=242) ->
donly alive_call alive_clear 8(funds_setup op)=true /\
rrk_check alive_call alive_clear (fun _=>true)(fun _=>true)(masked_operand_name op)(funds_rest op)=true /\
forallb(excluded_entry(unexpected_alive op)alive_clear)(functions guestAst)=true /\
excludes_site(unexpected_alive op)alive_clear(funds_setup op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Lemma funds_alive_operand {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->frame_record ev ->
message_setup_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
forall site x args p ls rt,reached(funds_setup op)e site x ->calls_here site(strlit "is_account_alive")args ->
Qz7e.entry_call x(strlit "is_account_alive")args p ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Enter.
destruct(funds_scan op Op)as(Cut & _ & Scan & _).
destruct(funds_alive_scan op Op)as(Only & Check & Closed & No).
assert(Mk:alive_call site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(chain_reach alive_call alive_clear(masked_operand_name op)alive_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr (or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & Kz).
pose proof(proj2(rrk_sound alive_call alive_clear (fun _=>true)(fun _=>true)(masked_operand_name op)(funds_rest op)z
(fun _=>True)(ev+n2w 240)%w (fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold operand_invocation;intros;exact I)alive_closed(funds_rest op)Check
z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)No At)as E.
unfold unexpected_alive in E;rewrite Mk in E.
assert(Args:args=[Var Local(masked_operand_name op)]).
{ destruct site;try discriminate E;destruct Here as(_ & <-).
repeat match type of E with context[match ?u with _=>_ end]=>destruct u;try discriminate E end.
cbn[andb]in E;apply Bool.negb_false_iff in E;apply bool_decide_spec in E;now subst. }
subst args;destruct Enter as(vs & Av & Look & _).
cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
End Qz2365.

Module Qz2366.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz464 Qz21c2 Qz21c5 Qz225a Qz232e Qz2322 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz436 Qz46 Qze5 Qz1cb3 Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz51 Qz1a3 Qz5 Qz1d6a Qz1d Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.
Theorem getter_record input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev 32=gas_cell en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(key_facts_of_lookup en bs tx target Read Mode)as(Kp & Kb).
destruct(account_region_frame input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first
D At U P Run T (proj1 Cell) RM Sponge target Kp Kb Addr)as(R & High).
split.
2:{ unfold gas_cell;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold gas_cell;apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem optional_record input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev 32=gas_cell en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(key_facts_of_lookup en bs tx target Read Mode)as(Kp & Kb).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(optional_high_ga input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia) ltac:(lia) U P Run T). }
split.
2:{ unfold gas_cell;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold gas_cell;apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem alive_record input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev 32=gas_cell en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(optional_record input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl (or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live) B)as(Mid & Len).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ transitivity(gas_cell y ev 32);[exact(f_equal (fun m=>m (ev+n2w 32)%w)(f_equal fst Data))|exact Len]. }
intros i I;unfold gas_cell.
transitivity(memory y (rec+n2w i)%w);[exact(f_equal (fun m=>m (rec+n2w i)%w)(f_equal fst Data))|exact(Mid i I)].
Qed.
End Qz2366.

Module Qz2367.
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
Import Qz993 Qz2a0 Qz2238 Qz9b7 Qzd62 Qz116e Qz1158 Qze93 Qzcfa Qz50.
Import Qz1cb5 Qz2185 Qz2237 Qz1f42 Qz1175 Qz3 Qz1 Qz436 Qz1a85 Qz22 Qzd57 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qz7e Qz1a3 Qzdea Qzd6c Qz1183 Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Import Qz2239.
Theorem optional_paid_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
paid_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(paid_optional bs pl rows n bo arr tx log builder msg fence first (function_body guestFn_get_account_optional) s Ms _
s t key ret (reached_root _ _) RM Kp Kb Ka Run).
intros x y rv AtW Rm Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(paid_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep).
Qed.
End Qz2367.

Module Qz2368.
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
Import Qz1eee Qz1cb6 Qz1eef Qz1cba Qz1cc4 Qz1f40 Qz212b Qz20fd Qz9b7 Qzdb Qz3 Qz2f5 Qz1 Qz436 Qz22 Qzea5 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz14f4 Qz19d Qz7e Qz12f9 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz162 Qz1cb2.
Import Qz186f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem optional_paid_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz22.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qz1a3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(q' & oo & ff & ww & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,Hq;rewrite Hq in Hh;injection Hh as <-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
destruct(Qz186f.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nb & B & Nb & Prior).
rewrite Bs in B;injection B as <-.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia) Hq Aq ltac:(lia) Sponge Nb Prior Read)
as(other & Hother & _ & _ & _ & _ & _ & _ & BK).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(cache_tri_optional_account_tables ws (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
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
End Qz2368.

Module Qz2369.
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
Import Qzd6b Qz1a59 Qz3 Qz1 Qz436 Qz22 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz7e Qz18bb Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz1d Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.



Theorem optional_reservations input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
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
exact Own.
Qed.
End Qz2369.

Module Qz236a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1cce Qz21c2 Qz1ef0 Qz21c5 Qz2186 Qz21b1 Qz2239 Qz21c8 Qz225a Qz224c Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz436 Qz46 Qze5 Qz1cb4 Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz1a3 Qz5 Qz1d6a Qz1d Qz1197 Qz162.
Import Qzd63 Qzd6b Qze58 Qzd66 Qzefa Qz116a Qz9fd Qz889 Qz6b5 Qz6b0 Qz183 Qzc30 Qze1d.
Import Qz2367 Qz2368 Qz2332 Qz2369 Qz212c Qz1cb3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem paid_optional_getter input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(key_facts_of_lookup en bs tx target Read Mode)as(Kp & Kb).
destruct(optional_read_post input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Visit U P Time Sponge Order Ix Addr Mode Fr Linked Sp ltac:(lia) Run)as(Iz & Lz).
assert(R:preserves_regions en z bs tx msg fence first).
{ intros owns Own;exists owns;split;[|auto].
exact(optional_reservations input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM owns Own). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(optional_high_ga input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia) ltac:(lia) U P Run T). }
destruct(proj2(optional_paid_effect input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W & Rest).
pose proof(paid_opt_frame_keys en z _ (proj1 M)Run)as Keys.
pose proof(paid_opt_returns_scratch en z sp ret M Sp Run)as Sz.
split.
- split.
+ split;[exact(regions_compose o en z _ _ _ _ _ Reg R)|].
refine(read_cell_high en z ev rec a _ Fr Fit (proj1(proj2(proj2 Clear))) Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+ split.
2:{ refine(conj(conj Iz Rest)(target_trans o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa,ak;exact Lz];split.
* intros L I;exact(optional_rows input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L
D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
* intros ws item key I.
destruct Layout as(w & row & L & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(optional_paid_cache input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+ refine(buffer_fields_transfer en z ev (Keys _ (or_intror(or_intror(or_intror eq_refl)))) _ Bf).
intros i Off;unfold gas_cell;apply High;pose proof Fr as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof;unfold buffer_offset in Off.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Ga as(hp & fp & top & (H & Fp & St) & Base & Hi & L & Le & Up & _ & Af & As).
rewrite Sp in St;injection St as <-.
destruct(proj1(proj1 Iz))as(stop & _ & _ & _ & Hz & Al & Lim & _).
destruct(paid_opt_heap_grows en z (w2n hp) ret (proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)
as(next & Ptr & Grow & _).
unfold heap_ptr_at in Hz;rewrite Hz in Ptr;injection Ptr as <-.
exists stop,fp,sp;split.
* split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
* exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End Qz236a.

Module Qz236b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1cce Qz21c2 Qz1ef0 Qz21c5 Qz2186 Qz21b1 Qz2239 Qz21c8 Qz225a Qz224c Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz436 Qz46 Qze5 Qz1cb4 Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz1a3 Qz5 Qz1d6a Qz1d Qz1197 Qz162.
Import Qzd63 Qzd6b Qze58 Qzd66 Qzefa Qz116a Qz9fd Qz889 Qz6b5 Qz6b0 Qz183 Qzc30 Qze1d.
Import Qz2367 Qz2368 Qz2332 Qz2369 Qz212c Qz1cb3.
Import Qz4b Qz236a Qz464 Qz51 Qz232e Qz31f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.
Theorem paid_alive input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(paid_optional_getter input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl (or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live) B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(Move y);assumption.
Qed.
End Qz236b.

Module Qz236c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2365 Qz21c5 Qz2366 Qz236b Qz225b Qz21c8 Qz225a Qz232e Qz21c1 Qz2322 Qz2325 Qz2257 Qz224f Qz1f41 Qzd62 Qz1ca3 Qz3 Qz1 Qz1569 Qz436 Qz46 Qze5 Qz248 Qzd8a Qz473 Qz22 Qz1ebf Qzd57 Qz1192 Qz1bed Qzf42 Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz1a2 Qz5f Qz4b.
Import Qzdb.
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


Theorem paid_account_site input ctxt s0 k sys h op ev rec a lower kb:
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
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->target_location s ev msg bs ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->Live ev rec a x ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z /\record_words x z rec /\gas_cell z ev 32=gas_cell x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
destruct Names as[->| ->].
- assert(Key:exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\separated_block_account_key bs addr).
{ refine(sender_argument op h x ev bs site args p ls rt Op Mh Fr Ev At (Sender eq_refl) Here Enter _).
exact(located_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX))))). }
destruct Key as(target & Addr & Mode).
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
assert(KeyArg:lookup_key en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+ exact(paid_getter input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(getter_record input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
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
split.
+ exact(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(alive_record input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Qz236c.

Module Qz236d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf94 Qz3 Qz2f4 Qz2bf Qz431 Qz4bf Qzf93 Qz1cd9 Qz7e Qz255 Qz1a3 Qz5 Qzf70 Qz2077 Qz2075.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Section Route.
Variables (target leaf:prog 64->bool) (allow:funname->bool).
Fixpoint route_to(p:prog 64):option(prog 64):=
if target p then Some p else if leaf p then None else
match p with
|Seq a b=>if excludes_site leaf allow a then route_to b else None
|Dec _ _ _ b=>route_to b
|DecCall _ _ f _ b=>if allow f then route_to b else None
|_=>None end.
Hypothesis closed:forallb(excluded_entry leaf allow)(functions guestAst)=true.
Lemma route_to_sound {F} p node:route_to p=Some node ->forall (s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->leaf goal=true ->
exists x,reached p s node x /\reached node x goal t.
Proof.
induction p;intros Scan st last goal C Reach Mark;cbn[route_to]in Scan;
destruct(target _)eqn:Test in Scan;try solve[injection Scan as <-;exists st;split;[constructor|exact Reach]].
all: repeat match type of Scan with context[if ?b then _ else _]=>destruct b eqn:? in Scan end;try discriminate Scan.
all: destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try congruence;
pose proof(child_code _ _ _ _ C Edge)as Cu;
pose proof(reached_child _ _ _ _ _ _ (reached_root _ _) Edge)as Here.
- inversion Edge;subst.
destruct(IHp Scan _ _ _ Cu Tail Mark)as(x & A & B);exists x;split;[exact(reached_trans _ _ _ _ _ _ Here A)|exact B].
- inversion Edge;subst.
+ match goal with H:excludes_site leaf allow _=true|-_=>pose proof(excluded_reach leaf allow closed _ _ _ _ Cu H Tail);congruence end.
+ destruct(IHp2 Scan _ _ _ Cu Tail Mark)as(x & A & B);exists x;split;[exact(reached_trans _ _ _ _ _ _ Here A)|exact B].
- inversion Edge;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _,H:allow _=true|-_=>pose proof(excluded_body leaf allow closed _ _ _ _ _ _ C E H)as No end.
pose proof(excluded_reach leaf allow closed _ _ _ _ Cu No Tail);congruence.
+ destruct(IHp Scan _ _ _ Cu Tail Mark)as(x & A & B);exists x;split;[exact(reached_trans _ _ _ _ _ _ Here A)|exact B].
Qed.
End Route.

Definition price_leaf(q:prog 64):bool:=
wmark(strlit "code_address")q || match q with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "ext_code_of")
|_=>false end.
Definition price_leaf_bad:=Eval vm_compute in grow_bad price_leaf [] 20.
Definition price_leaf_safe f:=negb(member_name price_leaf_bad f).
Example price_leaf_closed:forallb(excluded_entry price_leaf price_leaf_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition actual_price op:=price_and_warm(masked_operand_name op)(lookup_tail op).
Example price_route op:(op=244 \/op=250) ->
route_to price_site price_leaf price_leaf_safe(started_prefix(function_body(launch_fn op)))=Some(actual_price op).
Proof. intros[->| ->];reflexivity. Qed.
End Qz236d.

Module Qz236e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2078 Qz3 Qz1 Qz2f4 Qze5 Qz2bf Qz11d2 Qz431 Qz17 Qz971 Qz94d Qz11d3 Qzf87 Qz2076 Qz1cd9 Qz1a5 ReachKey Qz1cdb Qz7e Qz255 Qz1a3 Qz5 Qzf70 Qz2077 Qz2075.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Section PriceReach.
Variables (m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(excluded_entry m ax)(functions guestAst)=true.
(* Carry the setup invariant and the masked key along the actual reach path through nn priced operand bindings. *)
Lemma price_chain {F} ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
forall p cut(s u:state 64 F) q bound,
nsuffix nn p=Some cut ->donly m ax nn p=true ->mapped s ->
price_entry_state s ev rec root bs pl rows n0 bo arr tx log builder msg fence first ->
(bound=true ->has_word s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->
exists z,reached p s cut z /\reached cut z q u /\mapped z /\
price_entry_state z ev rec root bs pl rows n0 bo arr tx log builder msg fence first /\
(scanned_to key nn p bound=true ->has_word z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as <-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
cbn[scanned_to];exact Prev.
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(reach_first _ _ _ _ At)as[(<- & _)|(a & en & Edge & More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(operand_binding_price _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=guest_table)by exact C.
pose proof(excluded_reach m ax closed _ _ _ _ Ce Off More);congruence.
+ lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>
lazymatch goal with E:Qz7e.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>
assert(Bind:binding_reaches s(set_var k val(set_locals(locals s)z0))k f args)
by(destruct E as(vs & A & L & _);exists vs,b,ls,rt,val,z0;auto);
pose proof(mapped_preserved _ _ _ _ B M)as Mu;
pose proof(ready_binding s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place (proj1 Ps) Bind)as Pm;
pose proof(operand_binding_lookup_handles s _ k f args ev cost bs pl rows n0 bo arr tx log builder msg fence first Price M Fe (proj1(proj1(proj2(proj2(proj1 Ps))))) Bind (proj2 Ps))as Im;
pose proof(proj1 Ps)as(_ & _ & Stack & _);
pose proof(binding_tracks_to key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;
destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(tracks_to key bound k f)Cut Dn Mu (conj Pm Im) Km More Mark)as(z & Path & Last & Mz & Pz & Kz);
exists z;split;[exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];
cbn[scanned_to];rewrite Price;exact Kz
end end.
Qed.
End PriceReach.

Import ListNotations.
Definition bad_price:=Eval vm_compute in grow_bad price_site [] 20.
Definition outside_price f:=negb(member_name bad_price f).
Example closed_price:forallb(excluded_entry price_site outside_price)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example price_scan op:(op=244 \/op=250) ->
donly price_site outside_price 7(started_prefix(function_body(launch_fn op)))=true /\
rrk_check price_site price_descendants (wlf op) wal (masked_operand_name op)(setup_prefix op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Theorem setup_price_reached {F} op(e x:state 64 F)goal ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped e ->frame_record ev ->
let J:=fun u=>price_entry_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J e ->reached(started_prefix(function_body(launch_fn op)))e goal x ->price_site goal=true ->
J x /\has_word x(masked_operand_name op)(ev+n2w 240)%w.
Proof.
intros Op M Fr J Entry At Mk.
destruct(price_scan op Op)as(Scan & Check).
destruct(price_chain price_site outside_price (masked_operand_name op) closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr (or_introl eq_refl)
_ _ e x goal false(cut_setup op Op)Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz(cut_scanned op Op)).
split.
- exact(reached_price_entry op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr (or_introl eq_refl) Pz Kz Rs Mk).
- exact(proj2(rrk_sound price_site price_descendants (wlf op) wal (masked_operand_name op)(setup_prefix op)z
(fun _=>True)(ev+n2w 240)%w (fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold operand_invocation;intros;exact I)price_spine_checked(setup_prefix op)Check
z goal x(proj1 Mz)(reached_root _ _)I Kz Rs Mk)).
Qed.
End Qz236e.

Module Qz236f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz236d Qz224f Qzf94 Qzd62 Qz3 Qz1 Qzf91 Qzf90 Qzf8d Qz159 Qz2f4 Qze5 Qz11d2 Qz1192 Qz11bf Qz431 Qz4bf Qz11b4 Qz17 Qz11d3 Qzf88 Qzf8f Qzf93 Qz1d36 Qz11bd Qz31f Qz7e Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition below_binding(q:prog 64):bool:=
match q with
|DecCall _ _ f _ b=>price_leaf_safe f &&excludes_site price_leaf price_leaf_safe b
|panLang.Call (Some(_,None)) f _=>price_leaf_safe f
|_=>false end.

Lemma only_binding q (s x:S) site:
below_binding q=true ->mapped s ->reached q s site x ->price_leaf site=true ->
site=q /\x=s.
Proof.
intros Scan M At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(a & u & Edge & Tail)];[auto|].
pose proof(proj1 M)as C;pose proof(child_code _ _ _ _ C Edge)as Cu.
assert(No:excludes_site price_leaf price_leaf_safe a=true).
{ destruct Edge;try discriminate Scan.
- destruct kind as[[d [hand|]]|];try discriminate Scan.
exact(excluded_body _ _ price_leaf_closed _ _ _ _ _ _ C H Scan).
- apply andb_true_iff in Scan as[A B].
exact(excluded_body _ _ price_leaf_closed _ _ _ _ _ _ C H A).
- apply andb_true_iff in Scan;exact(proj2 Scan). }
pose proof(excluded_reach _ _ price_leaf_closed _ _ _ _ Cu No Tail);congruence.
Qed.

Lemma binding_checks op:(op=244 \/op=250) ->
below_binding cost_program=true /\below_binding(lookup_tail op)=true /\
below_binding delegated_warm=true /\excludes_site price_leaf price_leaf_safe delegation_charge=true.
Proof. intros[->| ->];vm_compute;auto. Qed.

Lemma charge_site (s x:S) site:
mapped s ->reached (Seq delegation_charge delegated_warm)s site x ->price_leaf site=true ->
site=delegated_warm /\evaluate(delegation_charge,s)=(None,x).
Proof.
intros M At Mark.
destruct(binding_checks 244(or_introl eq_refl))as(_ & _ & Check & No).
destruct(reach_first _ _ _ _ At)as[(<- & _)|(a & u & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ price_leaf_closed _ _ _ _ (proj1 M)No Tail);congruence.
- assert(Mu:mapped u)by(eapply mapped_preserved;[eassumption|exact M]);destruct(only_binding _ _ _ _ Check Mu Tail Mark)as(-> & ->);auto.
Qed.

Section Exclusion.
Context (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Local Abbreviation J:=(fun x:S=>price_entry_state x ev rec ev bs pl rows n bo arr tx log builder msg fence first).

Definition missing_key site (x:S):Prop:=
exists f args p ls rt, calls_here site f args /\Qz7e.entry_call x f args p ls rt /\
(f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev) /\
(f=strlit "ext_code_of" ->
let en:=set_locals ls(dec_clock x) in
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
~exists target,has_word en(strlit "addr")target /\lookup_key en bs tx target).

Lemma lookup_ready (x:S) k sh name tail key:
mapped x ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
has_word x name key ->lookup_key x bs tx key ->
~missing_key (DecCall k sh(strlit "ext_code_of")[Var Local name]tail)x.
Proof.
intros M Handles Word Key (f & args & p & ls & rt & (<- & <-) & (vs & Args & Look & _) & _ & Bad).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
apply(Bad eq_refl).
- match goal with |-lookup_handles ?st _ _ _ _ _ _ _ _ _ _ _ _=>exact(conj(lookup_indexes_data x st _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Handles)eq_refl eq_refl eq_refl)(proj2 Handles)) end.
- exists key;split;[reflexivity|eapply lookup_key_data;[exact Key|reflexivity|reflexivity|reflexivity]].
Qed.

Lemma gate_ready (g x:S) val site:
mapped g ->frame_record ev ->J g ->priced_address g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key) ->
reached delegation_gate g site x ->price_leaf site=true ->~missing_key site x.
Proof.
intros M Fr (Live & _) Priced Dl Project At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold delegation_gate in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>
cbn[eval]in Eq;rewrite Dl in Eq;
destruct Priced as[(other & ->)|(key & fee & R & Rel)];
[injection Eq as <-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as <-]
end.
- change(reached panLang.Skip g site x)in Tail.
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(? & ? & Impossible & _)];[discriminate Mark|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g site x)in Tail.
destruct(charge_site g x site M Tail Mark)as(-> & Run).
destruct(delegation_charge_key g x ev rec ev bs pl rows n bo arr tx log builder msg fence first key M Fr Fr (or_introl eq_refl) Live Rel Run)as(_ & K & Loc).
intros(f & args & p & ls & rt & (<- & <-) & Enter & Bad & _).
apply(Bad eq_refl);exists key;split;[|exact K].
exact(warm_actual_operand x (strlit "code_address") key p ls rt (mapped_preserved _ _ _ _ Run M) ltac:(unfold has_word;rewrite Loc;exact Word) Enter).
Qed.

Lemma after_price_ready tail (g x:S) val site:
(below_binding tail=true /\exists rest,tail=actual_code_binding rest) ->mapped g ->frame_record ev ->J g ->
priced_address g ev val ->priced_lookup_key g bs tx val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key) ->
reached (Seq delegation_gate tail) g site x ->price_leaf site=true ->~missing_key site x.
Proof.
intros Op M Fr Entry Placed Pr Dl Project At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- exact(gate_ready u x val site M Fr Entry Placed Dl (Project 1) Tail Mark).
- match goal with Run:evaluate(delegation_gate,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(mapped_preserved _ _ _ _ Gate M)as Mu.
destruct(only_binding _ _ _ _ (proj1 Op) Mu Tail Mark)as(-> & ->).
destruct Entry as(Live & Ix & Handles).
destruct(priced_gate_lookup_indexes g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr (or_introl eq_refl) Live Ix Pr Placed Dl (Project 1) Gate)
as(Iu & (flag & key & fee & Form & Ku) & Loc).
pose proof(priced_gate_handles g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr (or_introl eq_refl) Live Handles Placed Dl (Project 1) Gate)as Hu.
destruct(proj2 Op)as(rest & ->);unfold actual_code_binding.
refine(lookup_ready u _ _ _ _ key Mu (conj Iu Hu) _ Ku).
unfold has_word;rewrite Loc;exact(Project flag key fee Form).
Qed.

Lemma after_price_binding tail (mid x:S) val site:
(below_binding tail=true /\exists rest,tail=actual_code_binding rest) ->mapped mid ->frame_record ev ->J mid ->
priced_address mid ev val ->priced_lookup_key mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price tail) mid site x ->price_leaf site=true ->~missing_key site x.
Proof.
intros Op M Fr Entry Placed Pr Dl At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
refine(after_price_ready tail g x val site Op M Fr (price_entry_data mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Entry)
(priced_address_data mid g ev val eq_refl Placed)(priced_lookup_key_data mid g _ _ _ Pr eq_refl eq_refl eq_refl) _ _ Tail Mark).
- exact Dl.
- intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply bind_same.
Qed.
End Exclusion.
End Qz236f.

Module Qz2370.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf94 Qz3 Qz2f4 Qz2bf Qz431 Qz4bf Qzf93 Qz1cd9 Qz7e Qz255 Qz1a3 Qz5 Qzf70 Qz2077 Qz2075.
Import Qz2252 Qz236d Qz236e Qz236f Qzf6b Qzf87 Qz181b Qz248 Qz11bf Qz971.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.

Definition paid_tail op:=after_warm_tail(funds_rest op).
Definition paid_price op:=price_and_warm(masked_operand_name op)(paid_tail op).

Lemma paid_route op:(op=241 \/op=242) ->
route_to price_site price_leaf price_leaf_safe(funds_setup op)=Some(paid_price op) /\
below_binding(paid_tail op)=true /\
(exists rest,paid_tail op=actual_code_binding rest).
Proof. intros[->| ->];split;[reflexivity|split;[vm_compute;reflexivity|eexists;reflexivity]|reflexivity|split;[vm_compute;reflexivity|eexists;reflexivity]]. Qed.

Definition paid_before op:=before_mark price_site(funds_rest op).

Lemma paid_spine op:(op=241 \/op=242) ->
checked_binding_spine price_site outside_price(funds_rest op)=true /\
fallthrough_check(before_price_leaf op)before_price_allow(paid_before op)=true /\
keeps_operand_on_descent(masked_operand_name op)(before_price_leaf op)(paid_before op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity] end;auto. Qed.
End Qz2370.

Module Qz2371.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2078 Qz3 Qz1 Qz2f4 Qze5 Qz2bf Qz11d2 Qz431 Qz17 Qz971 Qz94d Qz11d3 Qzf87 Qz2076 Qz1cd9 Qz1a5 ReachKey Qz1cdb Qz7e Qz255 Qz1a3 Qz5 Qzf70 Qz2077 Qz2075.
Import Qz2370 Qz2252 Qz236e Qz2c8 Qz181b Qz1cd8 Qz464 Qzf94 Qzf6b Qz31f Qz50 Qz51 Qz797 Qz19d Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Theorem paid_before_entry {F} op(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let J:=fun x=>price_entry_state x ev rec root bs pl rows n bo arr tx log builder msg fence first in
J s ->has_word s(masked_operand_name op)(ev+n2w 240)%w ->evaluate(paid_before op,s)=(None,t) ->J t.
Proof.
intros Op M Fr Root Geo J Js Word Run.
assert(Same:forall x y:state 64 F,state_frame y=state_frame x ->J x ->J y).
{ intros x y E;apply(price_entry_data x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal (@memory_globals _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)). }
destruct(paid_spine op Op)as(_ & Checked & Keeps).
refine(operand_leaf_check_sound (paid_before op)s J (masked_operand_name op)(ev+n2w 240)%w Same (before_price_leaf op)before_price_allow _ _ _ Checked Keeps s t(reached_root _ _) Js Word Run).
- intros q Q x y At Px Key E;apply orb_true_iff in Q as[Read|Warm].
+ pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Read x y None (path_code _ _ (proj1 M) _ _ At) E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(price_entry_data x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+ assert(Orig:q=original_warm(masked_operand_name op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;exact(original_warm_price_entry x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first (path_mapped _ _ _ _ M At) Fr Root Px Key E).
- intros site f args Q Here x body ls rt rv y At Px Key Enter E.
unfold before_price_allow in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+ destruct Enter as(vs & _ & Look & _);pose proof(path_code _ _ (proj1 M) _ _ At)as C;rewrite C in Look.
pose proof(arithmetic_reader_sound 12 f Pure vs body ls rt Look (set_locals ls(dec_clock x)) y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(price_entry_data x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+ apply bool_decide_spec in Charge;eapply gas_price_entry;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+ apply bool_decide_spec in Cost;eapply gas_price_entry;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
Theorem reached_paid_entry {F} op(s x:state 64 F) goal ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
price_entry_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->has_word s(masked_operand_name op)(ev+n2w 240)%w ->
reached(funds_rest op)s goal x ->price_site goal=true ->price_entry_state x ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site outside_price closed_price _ (proj1(paid_spine op Op)) s x goal (proj1 M) At Mark)as Path.
destruct(before_mark_state _ _ _ _ _ Path)as(t & Run & Mem).
pose proof(paid_before_entry op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(price_entry_data t x ev rec root bs pl rows n bo arr tx log builder msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(Qz797.reached_byte_order _ _ _ _ At)|exact Jt].
Qed.

Lemma paid_price_scan op:(op=241 \/op=242) ->
donly price_site outside_price 8(funds_setup op)=true /\
rrk_check price_site outside_price (fun _=>true)(fun _=>true)(masked_operand_name op)(funds_rest op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Theorem paid_price_reached {F} op(e x:state 64 F)goal ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->frame_record ev ->
let J:=fun u=>price_entry_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J e ->reached(funds_setup op)e goal x ->price_site goal=true ->
J x /\has_word x(masked_operand_name op)(ev+n2w 240)%w.
Proof.
intros Op M Fr J Entry At Mk.
destruct(funds_scan op Op)as(Cut & _ & Sc & _).
destruct(paid_price_scan op Op)as(Scan & Check).
destruct(price_chain price_site outside_price (masked_operand_name op) closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr (or_introl eq_refl)
_ _ e x goal false Cut Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz Sc).
split.
- exact(reached_paid_entry op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr (or_introl eq_refl) Pz Kz Rs Mk).
- exact(proj2(rrk_sound price_site outside_price (fun _=>true)(fun _=>true) (masked_operand_name op)(funds_rest op)z
(fun _=>True)(ev+n2w 240)%w (fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold operand_invocation;intros;exact I)closed_price(funds_rest op)Check
z goal x(proj1 Mz)(reached_root _ _)I Kz Rs Mk)).
Qed.
End Qz2371.

Module Qz2372.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz2254 Qz2256 Qz224f Qz1f41 Qzd62 Qz3 Qz1 Qz1569 Qzf91 Qz2da Qz436 Qz1bf Qze5 Qzd8a Qz473 Qz22 Qzd57 Qz1192 Qz1bed Qz17 Qzdfe Qz11d3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz1a2.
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

Local Abbreviation C:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition setup_lookup_failure (start d:S) op:Prop:=
exists f0 h ev rec a site f args x p ls rt val z,
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\
function_body(opcode_decl op)=function_body f0 /\
reached Qz1d.entry_call start(function_body f0)h /\reached frame_dispatch_call d(function_body f0)h /\
state_frame h=state_frame s /\
active_child s ev /\frame_record ev /\w2n rec+104<=w2n ev /\
copy_clear ev rec a /\handler_outside ev rec a /\cellP s ev rec a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "ext_code_of") /\calls_here site f args /\
reached(started_prefix(function_body f0))h site x /\C ev rec a x /\
Qz7e.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\
(f=strlit "ext_code_of" ->
let en:=set_locals ls(dec_clock x) in
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
~exists target,has_word en(strlit "addr")target /\lookup_key en bs tx target) /\~C ev rec a z.

Lemma reduce_lookup input ctxt s0 k sys d op lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call d ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_key_order bs tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
setup_leaf_failure s bs pl rows n bo arr tx log buf address msg fence first lo start d op ->
setup_lookup_failure start d op.
Proof.
intros D start main Sys Dispatch U P Time Sponge KeyGap After Order Layout
(f0 & h & ev & rec & a & site & f & args & x & p & ls & rt & val & z &
Kind & Fn & Hit & LocalHit & E & Ev & Fr & Gap & Clear & Hand & Cell & Names & Here & At & Live & Enter & Run & Cold & Site & Lost).
exists f0,h,ev,rec,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
intros -> en Idx (target & Addr & Mode);apply Lost.
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Handler.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
exact(proj1(lookup_setup_context input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Sponge KeyGap After Fr Gap Clear Layout Order Addr Mode
(setup_read s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Gap Clear Before After x en eq_refl eq_refl eq_refl Live) Idx Run)).
Qed.
End Loss.
End Qz2372.

Module Qz2373.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz3 Qzf6c Qz1 Qzf8d Qz1d34 Qz436 Qze5 Qz11d2 Qz22 Qz1192 Qz11b8 Qz11b4 Qz17 Qzdfe Qz2ff Qz60f Qzf8f Qz7e Qz40a Qz1a3 Qz5 Qz1d33 Qz1d Qz1a2 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import ListNotations.
Theorem pricing_return_state input ctxt s0 k sys en z lower orig val ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys cost_program en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let J:=fun u=>price_entry_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
frame_record ev ->J en ->has_word en(strlit "addr")orig ->w2n heap_limit<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(cost_program,en)=(Some(panSem.Return val),z) ->
J z /\priced_address z ev val /\priced_lookup_key z bs tx val.
Proof.
intros D start main Sys RealPrice U Saved Time Floor Order J Fr (Live & Ix & Handles) Aen High Fit Call.
pose proof(reached_root main sys)as Active.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Mstart(reached_trans _ _ _ _ _ _ Sys RealPrice))as Ms.
set(P:=fun u:state 64 HostMemory.HostMemory=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first).
assert(PriceEntry:forall pc l sh v z,Qz7e.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z /\ordered_message_handles z bs msg /\allocated_through(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws & Arg & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms:code en=guest_table) Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=guest_table),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:has_word(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(reached_initialized_ext_setup input ctxt s0 k sys sys (set_locals l(dec_clock en)) y orig v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry]) U Saved Time Floor (lookup_indexes_data en (set_locals l(dec_clock en)) _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) Order Arg0 (or_introl(conj High Fit)) Fr Fr (N.le_refl _) (message_setup_same en (set_locals l(dec_clock en)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) Handles E)as(Py & Hy & By).
split;[exact Py|split;[exact Hy|]].
destruct Py as(_ & _ & _ & _ & a & b & (h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,Qz7e.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(delegation_price_handles en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(PriceEntry pc l sh v y Entry E))).
pose proof(delegation_from_code en z ev rec ev bs pl rows n bo arr tx log builder msg fence first val Ms Fr Fr Live Call Inner)as Pz.
pose proof(delegation_returns_placed_address en z ev rec ev bs pl rows n bo arr tx log builder msg fence first val Ms Fr Fr Live Call Inner)as Placed.
destruct(initialized_priced_lookup input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active RealPrice) U Saved Time Floor (lookup_indexes_data en en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) Order Aen High Fit Call)as(Iz & Pr).
exact(conj(conj Pz(conj Iz Hz))(conj Placed Pr)).
Qed.
End Qz2373.

Module Qz2374.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2372 Qz236e Qz236d Qz236f Qz2373 Qz224f Qzd62 Qz3 Qz1 Qz1569 Qzf8d Qz436 Qz1bf Qz46 Qze5 Qz11d2 Qzd8a Qz22 Qz431 Qz1ad0 Qz11b4 Qz17 Qzdfe Qz2ff Qz60f Qzf8f Qzf93 Qz1cd9 Qz31f Qz7e Qz51 Qz255 Qz1a3 Qz5 Qz1d Qzf70 Qz1a2 Qz2077 Qz5f Qz4b.
Import Qzf94 Qz248 Qz11bf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import ListNotations.

Lemma pricing_ready input ctxt s0 k sys h s x f0 mark name tail site lower ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(below_binding tail=true /\exists rest,tail=actual_code_binding rest) ->mapped h ->frame_record ev ->
let J:=fun u:state 64 HostMemory.HostMemory=>price_entry_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J s ->has_word s name(ev+n2w 240)%w ->
reached(before_mark mark(function_body f0))h(price_and_warm name tail)s ->
reached(price_and_warm name tail)s site x ->price_leaf site=true ->
~missing_key ev bs pl rows n bo arr tx log builder msg fence first site x.
Proof.
intros D start main Sys Handler U P Time Floor Order Op Mh Fr J Js Orig Price At Mark.
pose proof(path_mapped _ _ _ _ Mh Price)as M.
set(orig:=(ev+n2w 240)%w)in *.
assert(Range:w2n heap_limit<=w2n orig /\w2n orig+20<=dimword 64).
{ pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;
match goal with E:Qz7e.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Look)as ->;
set(en:=set_locals ls(dec_clock s))in *;
assert(Aen:has_word en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Look;rewrite(proj1 M),Fd in Look;destruct(_ && _)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look];reflexivity);
assert(Je:J en)by exact(price_entry_data s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Js).
- destruct(only_binding _ _ _ _ (proj1(binding_checks 244(or_introl eq_refl))) (M:mapped en) Tail Mark)as(-> & ->).
exact(lookup_ready ev bs pl rows n bo arr tx log builder msg fence first en (strlit "code")(Comb[One;One])(strlit "addr")cost_validate orig M(proj2 Je) Aen (or_introl Range)).
- assert(Real:reached main sys cost_program en).
{ destruct(reached_cut_call mark _ _ _ _ _ _ (strlit "calculate_delegation_cost") [Var Local name] Handler Price (conj eq_refl eq_refl))as(a & R & Here).
eapply reached_child;[exact R|];destruct a;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
match goal with R:evaluate(cost_program,en)=(Some(panSem.Return _),_)|-_=>rename R into Run end.
destruct(pricing_return_state input ctxt s0 k sys en _ lower orig _ ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Real U P Time Floor Order Fr Je Aen (proj1 Range)(proj2 Range)Run)as(Jz & Placed & Pr).
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end.
match type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>
refine(after_price_binding ev rec bs pl rows n bo arr tx log builder msg fence first tail mid x rv site Op (mapped_preserved _ _ _ _ Run M) Fr
(price_entry_data z mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Jz)
(priced_address_data z mid ev rv eq_refl Placed)(priced_lookup_key_data z mid _ _ _ Pr eq_refl eq_refl eq_refl) _ Tail Mark)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem lookup_failure_impossible input ctxt s0 k sys s d op lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call d ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
guest_arenas s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
~setup_lookup_failure s bs pl rows n bo arr tx log buf address msg fence first lo start d op.
Proof.
intros D start main builder Sys Dispatch U P Time Floor Order Arena
(Ix & (child & r & aa & ak & _ & _ & _ & (E' & _) & Linked) & _)
(f0 & h & ev & rec & a & site & f & args & x & p & ls & rt & val & z &
Kind & Fn & Hit & LocalHit & E & Ev & Fr & Gap & Clear & Hand & Cell & Names & Here & At & Live & Enter & Run & Cold & Site & Bad & Lost).
unfold active_child in E',Ev;rewrite Ev in E';injection E' as <-.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\launch_fn opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & <-).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Mark:price_leaf site=true).
{ destruct Names as[W| ->].
- rewrite(proj1(Site W));reflexivity.
- unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (price_route opcode Op)
h x site (proj1 Mh) At Mark)as(mid & Price & Tail).
assert(Entry:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) E)(f_equal memaddrs E)(f_equal be E)
(conj(setup_message bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena
(proj1 Cell)(ex_intro _ aa(ex_intro _ ak Linked)))Ix)). }
destruct(setup_price_reached opcode h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js & Orig).
apply(pricing_ready input ctxt s0 k sys h mid x (launch_fn opcode) started_mark (masked_operand_name opcode) (lookup_tail opcode) site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys
(reached_trans _ _ _ _ _ _ Dispatch LocalHit) U P Time Floor Order
(conj(proj1(proj2(binding_checks opcode Op)))(ex_intro _ _ (handler_code_binding opcode Op))) Mh Fr Js Orig Price Tail Mark).
exists f,args,p,ls,rt;exact(conj Here(conj Enter(conj Cold Bad))).
Qed.
End Qz2374.

Module Qz2375.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2371 Qz2370 Qz225a Qz236d Qz2374 Qz236f Qz2322 Qz224f Qzd62 Qz1ca3 Qzdb Qz3 Qz1569 Qz13d6 Qz13ce Qz436 Qz46 Qze5 Qz11d2 Qz248 Qz473 Qz22 Qzf42 Qz11da Qz17 Qzdfe Qz11d3 Qz2ff Qz60f Qz1cd9 Qz31f Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1d2e Qz1d Qzf70 Qz1a2 Qz5f.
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


Definition paid_priced_sites (h:S) f0 ev:Prop:=
forall site x,reached(before_mark funds_mark(function_body f0))h site x ->price_leaf site=true ->
~missing_key ev bs pl rows n bo arr tx log builder msg fence first site x.

Theorem paid_sites_at input ctxt s0 k sys h op ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let f0:=opcode_decl op in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->mapped h ->state_frame h=state_frame s ->guest_arenas s ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
frame_record ev ->executing_stack_state s ev rec ->paid_priced_sites h f0 ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op Mh E Arena Root Ix Fr Live0 site x At Mark.
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (proj1(paid_route op Op))
h x site (proj1 Mh) At Mark)as(mid & Price & Tail).
assert(Entry:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) E)(f_equal memaddrs E)(f_equal be E)
(conj(setup_message bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena
Live0 Root)Ix)). }
destruct(paid_price_reached op h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js & Orig).
apply(pricing_ready input ctxt s0 k sys h mid x f0 funds_mark (masked_operand_name op) (paid_tail op)
site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order
(proj2(paid_route op Op)) Mh Fr Js Orig Price Tail Mark).
Qed.
End Loss.

Lemma funds_record_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(before_mark funds_mark(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\gas_cell z ev 32=gas_cell x ev 32.
Proof.
intros D start main Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run (target & Addr & Mode).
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
split.
2:{ unfold gas_cell.
assert(Bound:w2n rec<=w2n(ev+n2w 32)%w).
{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys en z target v (ev+n2w 32)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Path U P Time Sponge Idx Order Addr Mode Sp (N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound) Run). }
intros i I;unfold gas_cell.
assert(Bound:w2n rec<=w2n(rec+n2w i)%w)by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys en z target v (rec+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Path U P Time Sponge Idx Order Addr Mode Sp (N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound) Run).
Qed.
End Qz2375.

Module Qz2376.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2252 Qz2316 Qz236c Qz21c8 Qz225a Qz232e Qz2323 Qz2375 Qz21c1 Qz2251 Qz236d Qz2255 Qz2322 Qz232f Qz21c6 Qz223f Qz2240 Qz224f Qz21c7 Qz1f41 Qzd62 Qz1ca3 Qzdb Qz3 Qz1569 Qzf91 Qzf8d Qz13ce Qz436 Qze5 Qz2bf Qz248 Qzd8a Qz473 Qz113c Qz22 Qzd57 Qz45f Qz1f24 Qzf1e Qzf42 Qz17 Qzdfe Qz944 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1d Qzf70 Qz1a2 Qz2075 Qz5f Qz64.
Import Qz461 Qz46 Qz45b.
Import Qz2324 Qz1cab.
Import Qz235f.
Import Qz1bed Qz2da Qz21c5.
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


Definition creation_buffers (h:S) early second ev rec watch:Prop:=
pair_rule (creation_cut early second) h (fun x=>Live ev rec watch x /\record_words s x rec).

Definition create_extra_steps (h:S) second ev rec watch:Prop:=
forall site f args,(second=false /\f=strlit "get_account") ->calls_here site f args ->
forall x p ls rt v z,reached(creation_prefix second)h site x ->
Live ev rec watch x ->Qz7e.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(v,z) ->finish_or_error v ->
Live ev rec watch z /\record_words x z rec.

Lemma creation_joint (start h pre:S) early second r ev rec watch:
code start=guest_table ->
reached Qz1d.entry_call start
(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
mapped h ->state_frame h=state_frame s ->
evaluate(creation_cut early second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->creation_buffers h early second ev rec watch ->create_extra_steps h second ev rec watch ->
Live ev rec watch pre /\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed Pair Extra.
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
set(Inv:=fun x=>Live ev rec a x /\record_words s x rec).
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
refine(checked_pair_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h early second Mh _ Pair h r pre (reached_root _ _) InitH Run Flow).
intros site f args Name Here x p ls rt v z Visit (I0 & Rx) Enter Body Good.
assert(Lift:exists q,reached(creation_prefix second)h q x /\calls_here q f args).
{ destruct early;[exact(reached_cut_call ca_mark _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0 & Visit & Here);clear site;rename site0 into site.
destruct Name as[Ex|Other].
2:{ destruct(Extra site f args Other Here x p ls rt v z Visit I0 Enter Body Good)as(Lz & W).
exact(conj Lz(record_trans s x z rec Rx W)). }
subst f.
{ destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(record_trans s x z rec Rx);exact(record_extend start x z site' ev rec args p ls rt v
M0 Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
M0 Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

Qed.
End Loss.
End Qz2376.

Module Qz2377.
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
Import Qzd6b Qz20b3 Qz20b6 Qz1f4f Qzdb Qz1715 Qz1714 Qz16f4 Qz1a85 Qz1f52 Qz1b3c Qz1b09 Qzd57 Qz260 Qz11fa Qzdea Qzd6c Qz5 Qz67b Qz9fd.
Import Qz20b9 Qz21c5 Qz21c1 Qz21c8 Qz21c2 Qz2322 Qz1a59 Qz223f Qz1cba Qz1cc4 Qz1f42 Qzd62 Qze5 Qz45b Qzd8a Qz436 Qz162 Qz1cb1 Qz13ce Qz13cb Qz1bed Qz1b14 Qz113c Qz5f Qz1ccc Qz11fc Qz11fb Qz6b0 Qz889 Qz1175 Qz1173 Qzd66 Qzc30 Qzf42 Qz2316 Qz4b Qzef9 Qz46 Qz843.
Import Qz2345 Qz2347 Qz2349 Qz2348 Qz1f41 Qz225a Qz232f Qz2376 Qz2324 Qz235e Qz2363 Qz17 Qz7e Qz1 Qz2ff Qz1a3.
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

Theorem fresh_context x z hp stop:
fresh_output x z hp stop ->Live x ->Live z.
Proof.
intros Out ((((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga) & W).
destruct(fresh_stack x z hp stop ev rec Out Fr Gap s watch Level Cell Buf Ga)as(CellZ & Bz & Az & Wz).
assert(St:startup_stack z ev rec)by exact(proj1(proj1 CellZ)).
destruct(fresh_tables x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor Tables Links)
as(Tz & Lz & Res & Fields).
split;[|exact(record_trans s x z rec W Wz)].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(regions_compose s x z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(target_trans s x z ev msg Target Fields))).
split.
+ intros L Seed.
exact(fresh_rows x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor
address lo L Before After (Rows L Seed)).
+ destruct Layout as(ws & item & L & Work & _ & _ & _ & C & _).
intros w q key K.
exact(fresh_cache_all x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor s start ws item kb
Work C w q key K(Cache w q key K)).
Qed.

Definition output_footprints (h:S) second:Prop:=
forall k size f args x hp en b ls rt val z,
fills_output k size f args=true ->
reached (creation_prefix second) h(panLang.Call(Some(None,None))f args)en ->
Live x ->heap_ptr_at x hp ->w2n(heap_next hp size)<=w2n heap_limit ->
w2n hp+w2n size<=w2n(heap_next hp size) ->
memory en=memory x ->globals en=globals x |+(strlit "heap_ptr",ValWord(heap_next hp size)) ->
memaddrs en=memaddrs x ->be en=be x ->has_word en k hp ->
Qz7e.entry_call en f args b ls rt ->
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->
fresh_output x z hp (heap_next hp size).

Theorem buffers_from_footprints h early second:
mapped h ->output_footprints h second ->
creation_buffers s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch.
Proof.
intros M Steps;apply(pair_from_output _ h Live M).
intros k size f args x hp en b ls rt val z Fill Visit I H Max Room Mem Gl D B Key Enter Run.
refine(fresh_context x z hp (heap_next hp size) _ I).
refine(Steps k size f args x hp en b ls rt val z Fill (Qz235f.cut_discard_origin early second _ _ _ _ Visit) I H Max (Room _) Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(heap_fold x hp q H Q)as ->;exact Bound.
Qed.
End Prefix.
End Qz2377.

Module Qz2378.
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
Import Qzd6b Qz20b3 Qz20b6 Qz1f4f Qzdb Qz1715 Qz1714 Qz16f4 Qz1a85 Qz1f52 Qz1b3c Qz1b09 Qzd57 Qz260 Qz11fa Qzdea Qzd6c Qz5 Qz67b Qz9fd.
Import Qz20b9 Qz21c5 Qz21c1 Qz21c8 Qz21c2 Qz2322 Qz1a59 Qz223f Qz1cba Qz1cc4 Qz1f42 Qzd62 Qze5 Qz45b Qzd8a Qz436 Qz162 Qz1cb1 Qz13ce Qz13cb Qz1bed Qz1b14 Qz113c Qz5f Qz1ccc Qz11fc Qz11fb Qz6b0 Qz889 Qz1175 Qz1173 Qzd66 Qzc30 Qzf42 Qz2316 Qz4b Qzef9 Qz46 Qz843.
Import alist.
Import extra.
Import Qz2345 Qz235e Qz2363 Qz16f5 Qz1016 Qz1015 Qz1a4 Qza4 Qz7e Qz1 Qz17.
Import Qz2364 Qz2377 Qz2324 Qz235f Qz2376 Qz3 Qz435 Qz400 Qz2f5 Qz2ff Qz1a3 Qz225a.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Lemma creation_scratch (h en:S) second site:
mapped h ->Scratch h ->reached(creation_prefix second)h site en ->Scratch en.
Proof.
intros M (St & Pad & Bounds) R.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
assert(Q:keeps_key(strlit "keccak_st")after_keccak_init(creation_prefix second)=true /\
keeps_key(strlit "keccak_pad")after_keccak_init(creation_prefix second)=true)
by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(reached_keeps_key _ _ Cs _ h site en(proj1 M)(proj1 Q)R))as A.
pose proof(proj2(reached_keeps_key _ _ Cp _ h site en(proj1 M)(proj2 Q)R))as B.
unfold keccak_scratch_layout;rewrite A,B;auto.
Qed.

Definition address_frame (fn:decl 64):Prop:=
forall (e z:S) hp stop ret,
mapped e ->Scratch e ->heap_ptr_at e stop ->aligned 3 stop ->
w2n sponge_frontier<=w2n hp ->w2n hp+24<=w2n stop ->w2n stop<=w2n heap_limit ->
has_word e(strlit "out")hp ->
evaluate(function_body fn,e)=(Some(panSem.Return ret),z) ->writer_cells e z hp.

Theorem address_frames_suffice (s h:S) bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second:
mapped h ->Scratch h ->w2n sponge_frontier<=w2n bs ->
address_frame guestFn_compute_contract_address ->address_frame guestFn_compute_create2_contract_address ->
output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second.
Proof.
intros M Layout Floor OneAddr TwoAddr k size f args x hp en b ls rt val z Fill Visit I P Cap Room Mem Gl D B Key Enter Run.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(creation_scratch h en second _ M Layout Visit)as ScratchE.
destruct(writer_destination en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(e:=set_locals ls(dec_clock en))in *.
refine(writer_fresh x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:heap_ptr_at e(heap_next hp size)).
{ change(heap_ptr_at en(heap_next hp size));unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Low:w2n sponge_frontier<=w2n hp).
{ destruct I as(((_ & _ & (Ix & _) & _) & _) & _).
destruct(lookup_layout_exists x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(q & old & fresh & warm & (H & _ & _ & T & F & A & Top & FH & _) & _).
pose proof(heap_fold x hp q P H)as Eq;subst q;clear - Floor T F A Top FH;lia. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(salt_cells e z hp val (proj1 Me) Dest _ Run).
change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
change(w2n heap_limit)with scratchStart in Cap;lia.
- exact(OneAddr e z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Low Room Cap Dest Run).
- exact(TwoAddr e z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Low Room Cap Dest Run).
Qed.
End Qz2378.

Module Qz2379.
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
Import Qz3 Qz2f5 ProtectedGlobal Qz5 Qz162.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Definition helpers:=List.map strlit
["trap_with";"heap_mark";"heap_release";"alloc";"memcpy";"memzero";
"keccak256";"keccak_absorb_block";"keccak_f1600";"rlp_be_len";"rlp_put_be";
"rlp_header_len";"rlp_list_header_len";"rlp_write_header";"rlp_encode_bytes";
"rlp_encode_word";"rlp_encode_list_header"].
Definition allow f:=existsb(fun k=>bool_decide(k=f))helpers.

Fixpoint heap_only(q:prog 64):bool:=
match q with
|Seq a b|If _ a b=>heap_only a &&heap_only b
|While _ b|Dec _ _ _ b=>heap_only b
|DecCall _ _ f _ b=>allow f &&heap_only b
|panLang.Call None f _|panLang.Call(Some(None,None))f _|panLang.Call(Some(Some(Local,_),None))f _=>allow f
|panLang.Call _ _ _=>false
|Assign Global dst _=>bool_decide(dst=strlit "heap_ptr")
|Assign Local _ _=>true
|_=>elementary_global_frame(strlit "heap_ptr")q
end.

Lemma heap_only_sound k:k<>strlit "heap_ptr" ->
forall q,heap_only q=true ->keeps_key k allow q=true.
Proof.
intros Ne q;induction q;cbn[heap_only keeps_key elementary_global_frame];intro A;try discriminate A;try reflexivity;
try solve[auto|apply andb_true_iff in A;apply andb_true_iff;intuition].
- destruct v;[reflexivity|];apply bool_decide_spec in A;subst;apply bool_decide_spec;congruence.
- destruct o as[[[[[|] key]|][b|]]|];try discriminate A;now rewrite A.
Qed.

Definition heap_entry (item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allow(fst item)) ||heap_only(fst(snd(snd item))).
Lemma address_heap_check:
forallb heap_entry(functions guestAst)=true /\
heap_only(function_body guestFn_compute_contract_address)=true /\
heap_only(function_body guestFn_compute_create2_contract_address)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem address_globals {F}(s t:state 64 F)fn hp r:
(fn=guestFn_compute_contract_address \/fn=guestFn_compute_create2_contract_address) ->
code s=guest_table ->heap_ptr_at s hp ->heap_ptr_at t hp ->
evaluate(function_body fn,s)=(r,t) ->globals t=globals s.
Proof.
intros Kind C P T Run;apply fmap_ext;intro k.
destruct(decide(k=strlit "heap_ptr"))as[->|Ne];[exact(eq_trans T(eq_sym P))|].
destruct address_heap_check as(Closed & A & B).
assert(Ok:forallb(Qz2f5.entry_ok k allow)(functions guestAst)=true).
{ apply forallb_forall;intros item I;pose proof(proj1(forallb_forall _ _)Closed item I)as H.
unfold heap_entry in H;unfold Qz2f5.entry_ok;apply orb_true_iff in H;apply orb_true_iff.
destruct H as[H|H];[now left|right;now apply heap_only_sound]. }
exact(run_keeps_key k allow Ok (function_body fn,s) C
(heap_only_sound k Ne (function_body fn) ltac:(destruct Kind as[->| ->];assumption))r t Run).
Qed.
End Qz2379.

Module Qz237a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.

Import Qz5ff Qz2a0 Qz3 Qz17ed Qz17ef Qz17f2 Qz1 Qz159 Qz3ae Qz46 Qz1ad Qz39b Qz7 Qz3fa Qz3fc Qz400 Qz3e Qz63 Qz195 Qz3b6 Qz3ac Qz5 Qz49 Qz3b0 Qza5 Qz162 Qz1a2 Qz3b5 Qz3b1 Qz8c Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(** The CREATE encoding arena lies between live heap cells and the scratch stack. *)
Definition outside_arena (frame:heap_assertion)(base:word 64):=
forall a,cells frame a ->w2n a+8<=w2n base \/ w2n heap_limit<=w2n a.

Theorem region_digest_allocation {F}(s t:state 64 F) h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame h ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_digest_binding,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit (St & Pad & As & Ap & Left & Right) Out Mark Room High Low Sep Own Run.
rewrite(proj1 contract_digest_shape) in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & [= <-] & Lookup & Allocate & Tail & ->).
unfold lookup_code in Lookup;rewrite C,alloc_lookup_fields in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w 32) result C eq_refl Allocate) as(p & H & Bound & Lim & -> & Mem & G) end.
change(heap_ptr_at s p) in H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
specialize(Bound Fit);change(w2n h+32<=w2n(heap_next h(n2w 32))) in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in Tail end.
apply(contract_digest_frame b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C)| | |apply bind_same|
apply bind_other;[discriminate|exact Out]|apply bind_other;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(heap_next h(n2w 32)));lia.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell [L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b) with(memory z);rewrite Mem;exact Own.
Qed.

Lemma region_header_store {F}(s t:state 64 F) buf width:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "hl")(n2w width) ->
1<=width<=9 ->w2n buf+18<=dimword 64 ->evaluate(contract_header_call,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n buf \/ w2n buf+18<=w2n a ->memory t a=memory s a.
Proof.
intros C Buf Hl Small Fit Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Body & _ & ->).
set(dst:=(buf+n2w 9-n2w width)%w).
assert(Dst:eval s contract_hash_input=Some(ValWord dst)).
{ change(eval s(loc "hl")=Some(ValWord(n2w width))) in Hl;unfold contract_hash_input;cbn [eval extra.OPT_MMAP];rewrite(increment_eval _ _ _ _ Buf),Hl;reflexivity. }
change(extra.OPT_MMAP(eval s)[contract_hash_input;loc "payload"]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;rewrite Dst in Args;destruct(eval s(loc "payload")) as[v|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(B9:w2n(buf+n2w 9)%w=w2n buf+9) by(apply frame_slot_offset;lia).
assert(W:w2n(n2w width:word 64)=width) by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n buf+9-width) by(unfold dst;rewrite word_sub_w2n;[rewrite B9,W;reflexivity|apply WORD_LS;rewrite B9,W;lia]).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(returning_list_header st z dst rv C ltac:(unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity) ltac:(lia) Body) as(k & K & _ & G & Mem) end.
split;[exact G|intros a L;apply Mem;lia].
Qed.

Theorem region_header_digest {F}(s t:state 64 F) buf payload h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "payload")payload ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf+64<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_header_binding,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_header_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Measure & Next & ->).
change(extra.OPT_MMAP(eval s)[loc "payload"]=Some vs) in Args;cbn [extra.OPT_MMAP] in Args.
change(eval s(loc "payload")=Some(ValWord payload)) in P;rewrite P in Args;injection Args as <-.
rewrite C in Look;pose proof(checked_readers_sound sizing_readers sizing_readers_checked (strlit "rlp_list_header_len") eq_refl _ _ _ _ Look (set_locals ls(dec_clock s)) z _ C Measure) as Data.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(L:has_word entry(strlit "payload_len")payload) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(list_length_range entry z payload result C L Measure) as(width & Small & ->).
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Cb:code b=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure) C).
destruct(returning_sequence contract_header_call _ _ _ _ eq_refl Next) as(u & Store & Tail).
destruct(region_header_store b u buf width Cb ltac:(apply bind_other;[discriminate|exact Buf]) ltac:(apply bind_same) Small BufRoom Store) as(G & Keep).
assert(Gu:globals u=globals s) by exact(eq_trans G (f_equal snd Data)).
pose proof(discard_call_locals _ _ _ _ Store) as Loc.
apply(region_digest_allocation u last h mark out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) Cb).
- unfold heap_ptr_at;rewrite Gu;exact Hp.
- exact Fit.
- unfold keccak_scratch_layout;rewrite Gu;exact Layout.
- unfold has_word;rewrite Loc;apply bind_other;[discriminate|exact Out].
- unfold has_word;rewrite Loc;apply bind_other;[discriminate|exact Mark].
- exact Room.
- exact High.
- intros a A;specialize(Low a A);lia.
- exact Sep.
- apply(holds_local frame (memory b) (memory u));[intros a A;apply Keep;specialize(Low a A);lia|].
change(holds frame(memory z));rewrite (f_equal fst Data:memory z=memory s);exact Own.
- exact Tail.
Qed.

Theorem region_nonce_digest {F}(s t:state 64 F) p buf h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "p")p ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n p<=w2n buf+30 ->w2n p+9<=dimword 64 ->w2n buf+64<=w2n h ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_nonce_suffix,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order Pr Horder High Low Sep Own Run.
destruct(returning_sequence contract_word_call _ _ _ _ eq_refl Run) as(v & Call & Rest).
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Rest) as(u & Advance & Pay).
assert(Emit:evaluate(emit_word(loc "nonce"),s)=(None,u)).
{ change(evaluate(Seq contract_word_call cursor_advance,s)=(None,u));rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,Call;exact Advance. }
destruct(word_emission_range s u p (loc "nonce") C P Pr Emit) as(n & Bound & NextP & G & Writes).
destruct(returned_decl _ _ _ _ _ _ _ Pay) as(val & last & Sub & Tail & ->).
destruct(op_returns_word _ _ _ _ Sub) as(payload & ->).
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emit) C).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end.
apply(region_header_digest b last buf payload h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | | | | |exact Room|exact BufRoom|exact Horder|exact High|exact Low|exact Sep| |exact Tail].
- change(heap_ptr_at u h);unfold heap_ptr_at;rewrite G;exact Hp.
- change(keccak_scratch_layout u st pad frontier);unfold keccak_scratch_layout;rewrite G;exact Layout.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "buf") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Buf.
- apply bind_same.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "out") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Out.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "mark") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Mark.
- change(holds frame(memory u));apply(holds_local frame (memory s) (memory u));[intros a L;apply Writes;specialize(Low a L);lia|exact Own].
Qed.

Theorem region_bytes_digest {F}(s t:state 64 F) buf h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "p")(buf+n2w 9)%w ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+65<=dimword 64 ->
w2n buf+64<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_address_bytes,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_bytes_shape in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Encode & Next & ->).
set(p:=(buf+n2w 9)%w) in *.
change(extra.OPT_MMAP(eval s)[loc "p";loc "addr";Const(n2w 20)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s(loc "addr")) as[arg|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Pos:w2n p=w2n buf+9) by(unfold p;apply frame_slot_offset;lia).
lazymatch type of Encode with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w 20)) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_bytes_output entry z p (n2w 20) result C D Nn ltac:(vm_compute;discriminate) ltac:(lia) Encode) as(k & Bound & -> & G & Writes).
change(1<=k<=21) in Bound.
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Next) as(u & Advance & Tail).
destruct(advance_by_width s z u p k P Advance) as(NextP & Gu & Mu).
assert(Glob:globals u=globals s) by exact(eq_trans Gu G).
lazymatch type of Advance with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Advance)(eq_trans(evaluate_code_invariant _ _ _ _ Encode) C)).
assert(Q:w2n(p+n2w k)%w=w2n p+k) by(apply frame_slot_offset;lia).
apply(region_nonce_digest u last (p+n2w k)%w buf h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | |exact NextP| | |exact Room|lia|lia|lia|exact Order|exact High|exact Low|exact Sep| |exact Tail].
- unfold heap_ptr_at;rewrite Glob;exact Hp.
- unfold keccak_scratch_layout;rewrite Glob;exact Layout.
- unfold has_word;rewrite(framed_sound (strlit "buf") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Buf].
- unfold has_word;rewrite(framed_sound (strlit "out") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Out].
- unfold has_word;rewrite(framed_sound (strlit "mark") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Mark].
- rewrite Mu;apply(holds_local frame (memory s) (memory z));[intros a L;apply Writes;specialize(Low a L);lia|exact Own].
Qed.

Theorem region_address_preserves_journals {F}(s t:state 64 F) hp out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame hp ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(function_body guestFn_compute_contract_address,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t) /\heap_ptr_at t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as(vs & pc & ls & rt & tmp & z & last & [= <-] & Look & Allocate & Next & ->).
unfold lookup_code in Look;rewrite (C:code m=guest_table),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(heap_alloc_return a z(n2w 64) tmp C eq_refl Allocate) as(base & At & Space & Lim & -> & Mem & Glob) end.
change(heap_ptr_at s base) in At;unfold heap_ptr_at in At,Hp;rewrite Hp in At;injection At as <-.
specialize(Space Fit);set(h:=heap_next hp(n2w 64)) in *;change(w2n hp+64<=w2n h) in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a) in * end.
destruct(returned_decl _ _ _ _ _ _ _ Next) as(v & end_ & V & Tail & ->).
assert(Buf:has_word b(strlit "buf")hp) by apply bind_same.
change(eval b(increment(strlit "buf")(n2w 9))=Some v) in V;rewrite(increment_eval _ _ _ _ Buf) in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?a)=_=>set(u:=a) in * end.
apply(region_bytes_digest u end_ hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C).
- unfold heap_ptr_at;change(globals u) with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St & Pad & Rest);unfold keccak_scratch_layout;change(globals u) with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply bind_other;[discriminate|exact Buf].
- apply bind_same.
- repeat (apply bind_other;[discriminate|]);exact Out.
- unfold u,b,m,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- change(w2n hp<=2952790016) in Fit;change(w2n hp+65<=18446744073709551616);lia.
- lia.
- exact High.
- exact Low.
- exact Sep.
- change(memory u) with(memory z);rewrite Mem;exact Own.
- exact Tail.
Qed.
End Qz237a.

Module Qz237b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.

Import Qz50f Qz2a0 Qz237a Qz3 Qz17ed Qz1 Qz159 Qz39b Qz50e Qz6a3 Qz7 Qz3fa Qz3fc Qz400 Qz63 Qz195 Qz5 Qz162 Qz194 Qz4b Qz748.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Definition create2_digest_binding:=match find_binding(strlit "h")(function_body guestFn_compute_create2_contract_address) with Some p=>p|_=>panLang.Skip end.
Definition create2_digest_tail:=match create2_digest_binding with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition create2_hash_call:=discard "keccak256"[loc "buf";Const(n2w 85);loc "h"].
Lemma create2_digest_shape:create2_digest_binding=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]create2_digest_tail /\
create2_digest_tail=Seq create2_hash_call(Seq contract_copy_call(heap_scope_exit(Const(n2w 0)))).
Proof. split;reflexivity. Qed.
Theorem create2_digest_frame {F}(s t:state 64 F) ret st pad h out mark frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "h")h ->has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
w2n h+32<=dimword 64 ->w2n out+20<=dimword 64 ->hash_permissions frame st pad h ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(create2_digest_tail,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C St Pad H Out Mark As Ap Rs Rp Rh Ro Perm Sep Own Run;rewrite(proj2 create2_digest_shape) in Run.
destruct(returning_sequence create2_hash_call _ _ _ _ eq_refl Run) as(u & Hash & After).
destruct(returning_sequence contract_copy_call _ _ _ _ eq_refl After) as(v & Copy & Done).
unfold heap_scope_exit in Done;destruct(returning_sequence (discard "heap_release"[loc "mark"]) _ _ _ _ eq_refl Done) as(z & Release & Exit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C) as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu) as Cv.
destruct(hash_call_length_operand s u _ _ _ C Hash) as(len & Len).
pose proof(word_keccak_call_frame s u (loc "buf") (Const(n2w 85)) (loc "h") st pad h len C St Pad H Len As Ap Rs Rp Rh Hash frame Perm Own) as Hashed.
pose proof(discard_call_locals _ _ _ _ Hash) as Lu;pose proof(discard_call_locals _ _ _ _ Copy) as Lv.
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite Lu;exact Out).
assert(Mv:has_word v(strlit "mark")mark) by(unfold has_word;rewrite Lv,Lu;exact Mark).
pose proof(copy_call_range u v (loc "out") (increment(strlit "h")(n2w 12)) (Const(n2w 20)) out 20 Cu Ou eq_refl ltac:(vm_compute;reflexivity) Ro Copy) as Writes.
destruct(release_mark_effect v z mark Cv Mv Release) as(_ & Mem & G).
apply returned_empty_locals in Exit;subst t;split.
- change(holds frame(memory z));rewrite Mem;exact(frame_byte_range u v _ _ Writes frame Sep Hashed).
- change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord mark));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem create2_allocation {F}(s t:state 64 F) h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame h ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(create2_digest_binding,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit (St & Pad & As & Ap & Left & Right) Out Mark Room High Low Sep Own Run.
rewrite(proj1 create2_digest_shape) in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & [= <-] & Lookup & Allocate & Tail & ->).
unfold lookup_code in Lookup;rewrite C,alloc_lookup_fields in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w 32) result C eq_refl Allocate) as(p & H & Bound & Lim & -> & Mem & G) end.
change(heap_ptr_at s p) in H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
specialize(Bound Fit);change(w2n h+32<=w2n(heap_next h(n2w 32))) in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in Tail end.
apply(create2_digest_frame b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C)| | |apply bind_same|
apply bind_other;[discriminate|exact Out]|apply bind_other;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(heap_next h(n2w 32)));lia.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell [L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b) with(memory z);rewrite Mem;exact Own.
Qed.
End Qz237b.

Module Qz237c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.

Import Qz2a0 Qz237a Qz237b Qz1 Qz46 Qz39b Qz6a3 Qz7 Qz3fa Qz3fc Qz1c13 Qz400 Qza4 Qz195 ProtectedGlobal Qz5 Qz162 Qz12b5 Qz4b Qz748.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Lemma copy_globals {F}(s t:state 64 F) args:
code s=guest_table ->evaluate(discard "memcpy" args,s)=(None,t) ->globals t=globals s.
Proof.
intros C E;apply fmap_ext;intro key.
assert(K:routine_keeps_global key 3(strlit "memcpy")=true)by(vm_compute;reflexivity).
exact(ProtectedGlobal.globals_check_sound key _(routine_keeps_global_sound key 3)(discard "memcpy" args)K s t None C E).
Qed.

Definition buf_byte:=StoreByte(loc "buf")(Const(n2w 255)):prog 64.
Definition buf_addr:=discard "memcpy"[increment(strlit "buf")(n2w 1);loc "addr";Const(n2w 20)].
Definition buf_salt:=discard "memcpy"[increment(strlit "buf")(n2w 21);loc "salt";Const(n2w 32)].
Definition buf_hash:=discard "keccak256"[loc "code";loc "n";increment(strlit "buf")(n2w 53)].
Definition buf_body:=Seq buf_byte(Seq buf_addr(Seq buf_salt(Seq buf_hash create2_digest_binding))).

Lemma buffer_digest {F}(s t:state 64 F) buf h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->
w2n out+20<=dimword 64 ->w2n buf+96<=w2n h ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(buf_body,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Cap Layout Buf Out Mark Room Size High Low Sep Own Run.
unfold buf_body in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(buf_byte,s))as[[o|] u]eqn:Byte;[injection Run as -> _;exact(False_rect _ (storebyte_no_return _ _ _ _ _ Byte))|].
rename Run into R1.
destruct(returning_sequence buf_addr _ _ _ _ eq_refl R1)as(v & Addr & R2).
destruct(returning_sequence buf_salt _ _ _ _ eq_refl R2)as(w & Salt & R3).
destruct(returning_sequence buf_hash _ _ _ _ eq_refl R3)as(x & Hash & Tail).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Byte) C)as Cu.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Addr) Cu)as Cv.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Salt) Cv)as Cw.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash) Cw)as Cx.
destruct(byte_write_range (loc "buf") (Const(n2w 255)) s u buf (w2n buf) 1 Buf ltac:(lia) Byte)as(Lu & Gu & Wu).
pose proof(eq_trans(discard_call_locals _ _ _ _ Addr) Lu)as Lv.
pose proof(eq_trans(discard_call_locals _ _ _ _ Salt) Lv)as Lw.
pose proof(eq_trans(discard_call_locals _ _ _ _ Hash) Lw)as Lx.
pose proof(eq_trans(copy_globals _ _ _ Cu Addr)Gu)as Gv.
pose proof(eq_trans(copy_globals _ _ _ Cv Salt)Gv)as Gw.
pose proof(eq_trans(keccak_call_globals _ _ _ _ Cw Hash)Gw)as Gx.
assert(Bu:has_word u(strlit "buf")buf)by(unfold has_word;rewrite Lu;exact Buf).
assert(Bv:has_word v(strlit "buf")buf)by(unfold has_word;rewrite Lv;exact Buf).
assert(Bw:has_word w(strlit "buf")buf)by(unfold has_word;rewrite Lw;exact Buf).
pose proof(w2n_lt h)as Hlim.
assert(P1:w2n(buf+n2w 1)%w=w2n buf+1)by(apply frame_slot_offset;lia).
assert(P2:w2n(buf+n2w 21)%w=w2n buf+21)by(apply frame_slot_offset;lia).
assert(P3:w2n(buf+n2w 53)%w=w2n buf+53)by(apply frame_slot_offset;lia).
pose proof(copy_call_range u v _ (loc "addr") (Const(n2w 20)) _ 20 Cu (increment_eval _ _ _ (n2w 1) Bu) eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Addr)as Wv.
pose proof(copy_call_range v w _ (loc "salt") (Const(n2w 32)) _ 32 Cv (increment_eval _ _ _ (n2w 21) Bv) eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Salt)as Ww.
apply(create2_allocation x t h mark out st pad frontier ret frame);[exact Cx| |exact Cap| | | |exact Room|exact High| |exact Sep| |exact Tail].
- unfold heap_ptr_at;rewrite Gx;exact Hp.
- unfold keccak_scratch_layout;rewrite Gx;exact Layout.
- unfold has_word;rewrite Lx;exact Out.
- unfold has_word;rewrite Lx;exact Mark.
- intros a A;specialize(Low a A);lia.
- destruct(hash_call_length_operand w x _ _ _ Cw Hash)as(n & Nn).
assert(K:keccak_scratch_layout w st pad frontier)by(unfold keccak_scratch_layout;rewrite Gw;exact Layout).
destruct K as(St & Pad & As & Ap & Left & Right);pose proof(w2n_lt frontier).
refine(word_keccak_call_frame w x _ _ _ st pad (buf+n2w 53)%w n Cw St Pad (increment_eval _ _ _ _ Bw) Nn As Ap ltac:(lia) ltac:(lia) ltac:(lia) Hash frame _ _).
+ unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a A [L R];specialize(High a A);specialize(Low a A);lia.
+ apply(holds_local frame (memory s) (memory w));[|exact Own].
intros a A;specialize(Low a A);rewrite Ww,Wv,Wu;[reflexivity|lia..].
Qed.
End Qz237c.

Module Qz237d.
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
Import Qz2378 Qz2379 Qz237a Qz436 Qz3fa Qz5 Qz149d Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Definition watched_address (hp a:word 64):Prop:=
w2n sponge_frontier<=w2n a /\ (w2n a+8<=w2n hp \/ w2n heap_limit<=w2n a).

Theorem create_address_frame:address_frame guestFn_compute_contract_address.
Proof.
intros e z hp stop ret (C & _) Layout H _ Floor Room Cap Out Run.
set(frame:=sender_snapshot(watched_address hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(region_address_preserves_journals e z stop hp sponge_state_address sponge_pad_address
sponge_frontier ret frame C H Cap Layout Out Fit
ltac:(intros a A;exact(proj1 A))
ltac:(intros a A;change(watched_address hp a)in A;unfold watched_address in A;lia)
ltac:(intros a A D;change(watched_address hp a)in A;unfold watched_address in A;unfold overlaps_bytes in D;lia)
ltac:(intros a A;reflexivity) Run)as(Keep & Ptr).
split;[exact(address_globals e z _ stop _ (or_introl eq_refl) C H Ptr Run)|].
change(forall a,watched_address hp a ->memory z a=memory e a)in Keep.
split;intros a;unfold watched_address in Keep;change(w2n heap_limit)with scratchStart in *;intros;apply Keep;lia.
Qed.
End Qz237d.

Module Qz237e.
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
Import Qz2378 Qz2379 Qz237a Qz237c Qz237d Qz3 Qz1 Qz159 Qz436 Qz1ad Qz39b Qz3fa Qz400 Qz63 Qz3ac Qz5 Qz149d Qz162 Qz1a2 Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Theorem create2_preserves_region {F}(s t:state 64 F) hp out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame hp ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(function_body guestFn_compute_create2_contract_address,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t) /\heap_ptr_at t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as(vs & pc & ls & rt & tmp & z & last & [= <-] & Look & Allocate & Next & ->).
unfold lookup_code in Look;rewrite (C:code m=guest_table),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(heap_alloc_return a z(n2w 96) tmp C eq_refl Allocate) as(base & At & Space & Lim & -> & Mem & Glob) end.
change(heap_ptr_at s base) in At;unfold heap_ptr_at in At,Hp;rewrite Hp in At;injection At as <-.
specialize(Space Fit);set(h:=heap_next hp(n2w 96)) in *;change(w2n hp+96<=w2n h) in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a) in * end.
apply(buffer_digest b last hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C).
- unfold heap_ptr_at;change(globals b) with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St & Pad & Rest);unfold keccak_scratch_layout;change(globals b) with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply bind_same.
- repeat (apply bind_other;[discriminate|]);exact Out.
- unfold b,m,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- exact Space.
- exact High.
- exact Low.
- exact Sep.
- change(memory b) with(memory z);rewrite Mem;exact Own.
- exact Next.
Qed.

Theorem create2_address_frame:address_frame guestFn_compute_create2_contract_address.
Proof.
intros e z hp stop ret (C & _) Layout H _ Floor Room Cap Out Run.
set(frame:=sender_snapshot(watched_address hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(create2_preserves_region e z stop hp sponge_state_address sponge_pad_address
sponge_frontier ret frame C H Cap Layout Out Fit
ltac:(intros a A;exact(proj1 A))
ltac:(intros a A;change(watched_address hp a)in A;unfold watched_address in A;lia)
ltac:(intros a A D;change(watched_address hp a)in A;unfold watched_address in A;unfold overlaps_bytes in D;lia)
ltac:(intros a A;reflexivity) Run)as(Keep & Ptr).
split;[exact(address_globals e z _ stop _ (or_intror eq_refl) C H Ptr Run)|].
change(forall a,watched_address hp a ->memory z a=memory e a)in Keep.
split;intros a;unfold watched_address in Keep;change(w2n heap_limit)with scratchStart in *;intros;apply Keep;lia.
Qed.
End Qz237e.

Module Qz237f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz464 Qz237e Qz237d Qz2361 Qz235e Qz2324 Qz235d Qz2364 Qz235f Qz1843 Qz2f5 Qz1 Qz18c1 Qz1853 Qz16f4 Qz436 Qz248 Qz400 Qz1cab Qz191 Qz17 Qz90 Qz2ff Qz7e Qz435 Qz5 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Definition ca_tail second:=bind_cont(ca_node second).
Definition ca_fn second:=if second:bool then strlit "compute_create2_contract_address" else strlit "compute_contract_address".
Definition ca_args second:=match ca_tail second with Seq(panLang.Call _ _ args)_=>args|_=>[] end.
Definition ca_rest second:=match ca_tail second with Seq _ rest=>rest|_=>panLang.Skip end.

Lemma ca_writer_shape second:
ca_tail second=Seq(panLang.Call(Some(None,None))(ca_fn second)(ca_args second))(ca_rest second) /\
fills_output(strlit "ca")(n2w 24)(ca_fn second)(ca_args second)=true /\
arithmetic_read_only(arithmetic_reader 5)(before_mark create_mark(ca_rest second))=true.
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.

Theorem address_tail_frame (en u:S) ca second:
let stop:=heap_next ca(n2w 24)in
mapped en ->Scratch en ->heap_ptr_at en stop ->w2n sponge_frontier<=w2n ca ->
w2n ca+24<=w2n stop ->w2n stop<=w2n heap_limit ->has_word en(strlit "ca")ca ->
caller_path create_mark(creation_binding second)u(ca_tail second)en ->
writer_cells en u ca.
Proof.
intros stop M ScratchEn Hp Floor Room Cap Key Path.
destruct(ca_writer_shape second)as(Shape & Fill & Check).
rewrite Shape in Path.
destruct(Qz18c1.path_seq _ _ _ _ _ _ Path eq_refl)as(mid & Write & Tail).
destruct(before_mark_frame _ _ _ _ _ Tail)as(last & End & SF).
pose proof(mapped_preserved _ _ _ _ Write M)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ Check mid last _ (proj1 Mm)End)as Same.
assert(Mem:memory u=memory mid)by(exact(eq_trans(eq_sym(f_equal (@memory _ _)SF))(f_equal fst Same))).
assert(Gl:globals u=globals mid)by(exact(eq_trans(eq_sym(f_equal globals SF))(f_equal snd Same))).
unfold writer_cells;rewrite Mem,Gl.
rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock en=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Ent:Qz7e.entry_call en(ca_fn second)(ca_args second)p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
destruct(writer_destination en _ _ _ _ ca p l sh (proj1 M) Fill Key Ent)as([(Bad & _)|(_ & [(_ & ->)|(_ & ->)])] & Dest).
- vm_compute in Bad;discriminate Bad.
- exact(create_address_frame (set_locals l(dec_clock en)) z ca stop val M ScratchEn Hp (aligned_heap_next ca _) Floor Room Cap Dest Body).
- exact(create2_address_frame (set_locals l(dec_clock en)) z ca stop val M ScratchEn Hp (aligned_heap_next ca _) Floor Room Cap Dest Body).
Qed.


Theorem allocation_writer_frame (h u prior pre:S) ca second:
mapped h ->Scratch h ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
evaluate(creation_cut true second,h)=(None,prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->
heap_ptr_at prior ca ->w2n sponge_frontier<=w2n ca ->w2n ca<=w2n heap_limit ->
heap_ptr_at pre(heap_next ca(n2w 24)) /\
(forall q,w2n sponge_frontier<=w2n q ->w2n q+8<=w2n ca ->memory pre q=memory prior q) /\
(forall q,scratchStart<=w2n q ->memory pre q=memory prior q).
Proof.
intros M ScratchH Path Cut Exec Hp Floor Bound.
destruct(ca_origin h u second M Path)as(x & z & key & To & Ptr & Mem & New & Room & Limit & Tail & _ & Visit).
destruct(before_mark_frame _ _ _ _ _ To)as(a & Ea & Fa).
rewrite ca_cut_shape,Cut in Ea;injection Ea as <-.
destruct(before_mark_frame _ _ _ _ _ Path)as(b & Eb & Fb).
change(evaluate(creation_prefix second,h)=(None,b))in Eb;rewrite Exec in Eb;injection Eb as <-.
assert(key=ca)by(exact(heap_fold prior ca key Hp ltac:(unfold heap_ptr_at;rewrite(f_equal globals Fa:globals prior=globals x);exact Ptr))).
subst key.
set(en:=set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z))in *.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Layout:Scratch en).
{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
assert(Q:keeps_key(strlit "keccak_st")after_keccak_init(creation_body second)=true /\
keeps_key(strlit "keccak_pad")after_keccak_init(creation_body second)=true)
by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(reached_keeps_key _ _ Cs _ h _ en(proj1 M)(proj1 Q)Visit))as A.
pose proof(proj2(reached_keeps_key _ _ Cp _ h _ en(proj1 M)(proj2 Q)Visit))as B.
unfold keccak_scratch_layout;rewrite A,B;exact ScratchH. }
assert(Key:has_word en(strlit "ca")ca)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(address_tail_frame en u ca second Me Layout New Floor (Room Bound) Limit Key Tail)as(G & Low & High).
split.
- unfold heap_ptr_at;rewrite(f_equal globals Fb:globals pre=globals u),G;exact New.
- rewrite(f_equal memory Fb:memory pre=memory u),(f_equal memory Fa:memory prior=memory x),<-Mem.
split;assumption.
Qed.
End Qz237f.
