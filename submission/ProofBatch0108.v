From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0036 ProofBatch0010 ProofBatch0035 ProofBatch0003 ProofBatch0002 ProofBatch0107 ProofBatch0053 ProofBatch0023 ProofBatch0021 ProofBatch0026 ProofBatch0007 ProofBatch0054 ProofBatch0055 ProofBatch0009 ProofBatch0099 ProofBatch0105 ProofBatch0091 ProofBatch0079 ProofBatch0100 ProofBatch0097 ProofBatch0061 ProofBatch0062 ProofBatch0080 ProofBatch0063 ProofBatch0056 ProofBatch0057 ProofBatch0089 ProofBatch0066 ProofBatch0081 ProofBatch0043 ProofBatch0082 ProofBatch0102 ProofBatch0034 ProofBatch0046 ProofBatch0044 ProofBatch0077 ProofBatch0033 ProofBatch0039 ProofBatch0032 ProofBatch0075 ProofBatch0094 ProofBatch0083 ProofBatch0004 ProofBatch0022 ProofBatch0001 ProofBatch0005 ProofBatch0025 ProofBatch0012 ProofBatch0088 ProofBatch0059 ProofBatch0024 ProofBatch0013 ProofBatch0018 ProofBatch0045 ProofBatch0014 ProofBatch0028 ProofBatch0011 ProofBatch0073 ProofBatch0074 ProofBatch0058 ProofBatch0095 ProofBatch0101 ProofBatch0096 ProofBatch0092 ProofBatch0098 ProofBatch0084 ProofBatch0085 ProofBatch0040 ProofBatch0067 ProofBatch0019 ProofBatch0052 ProofBatch0042 ProofBatch0078 ProofBatch0020 ProofBatch0050 ProofBatch0037 ProofBatch0071 ProofBatch0051 ProofBatch0038 ProofBatch0072 ProofBatch0064 ProofBatch0069 ProofBatch0093 ProofBatch0086 ProofBatch0087 ProofBatch0103 ProofBatch0049 ProofBatch0068 ProofBatch0106 ProofBatch0029.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz2880.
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

Import Qzdb Qzd9 Qz1 Qz488 Qz151 Qz47d Qz47f Qz7e Qz50 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The release is outside the choice. Retain the actual callee state even
   when a branch leaves through EvmErr. *)
Lemma creation_arm_at root (start s t:S) child empty o:
reached root start finish_dispatch s ->
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(dispatch_before_release,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
let x:=set_var(strlit "empty")(ValWord empty)s in
exists p v,has_word x(strlit "child")child /\
((gas_cell s child 160<>panSem.Word(n2w 0) /\p=failed_message_arm) \/
(gas_cell s child 160=panSem.Word(n2w 0) /\p=successful_create_result)) /\
reached root start p x /\evaluate(p,x)=(o,v) /\state_frame t=state_frame v.
Proof.
intros At Kind Child Empty Body GoodFlow x.
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) as D.
assert(G:eval s create_dispatch_guard=Some(ValWord(n2w 1))) by(unfold create_dispatch_guard;cbn [eval];rewrite Kind;reflexivity).
assert(Enter:reached root start create_dispatch s) by(exact(reached_child _ _ _ _ _ _ D (branch_run _ _ _ s _ G))).
let other:=eval cbv delta [dispatch_before_release finish_dispatch] iota beta zeta in (match dispatch_before_release with If _ _ b=>b|_=>panLang.Skip end) in change(evaluate(If create_dispatch_guard create_dispatch other,s)=(o,t)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite G in Body.
change(evaluate(create_dispatch,s)=(o,t)) in Body;rewrite(proj1 create_choice_shape) in Body,Enter.
pose proof(reached_child _ _ _ _ _ _ Enter (dec_run (strlit "empty") One (Var Global(strlit "evm_empty")) create_choice s (ValWord empty) Empty eq_refl)) as ChoiceAt.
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
rewrite(proj2 create_choice_shape)in ChoiceAt.
destruct(classic(err=n2w 0))as[->|NZ].
- assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice.
exists successful_create_result,v;refine(conj Cx(conj(or_intror(conj Cell eq_refl))(conj _ (conj Choice eq_refl)))).
exact(reached_child _ _ _ _ _ _ ChoiceAt(branch_run _ _ _ x _ T)).
- assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn [eval];rewrite E;cbn [ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity).
rewrite T in Choice.
exists failed_message_arm,v;refine(conj Cx(conj(or_introl(conj _ eq_refl))(conj _ (conj Choice eq_refl)))).
+ intro Z;assert(Z0:gas_cell s child 160=panSem.Word err)by exact Cell;congruence.
+ exact(reached_child _ _ _ _ _ _ ChoiceAt(branch_run _ _ _ x _ T)).
Qed.
End Qz2880.

Module Qz2881.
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
Import Qz2880 Qz2879 Qzd62 Qzdb Qz485 Qz2f5 Qz2a5 Qz1 Qz488 Qz352 Qz34d Qz151 Qz2be Qz46 Qze5 Qz2bf Qz2b8 Qzd8a Qz47d Qz17 Qz47f Qz7e Qz50 Qz5 Qze5f Qz131.
Import Qz287c.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Section Reads.
Context (bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Variable base0:state 64 HostMemory.HostMemory.
Local Abbreviation RR:=(tracked_reads (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first base0).
Local Example release_keys:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)table_global_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma creation_dispatch_reads (en s last:S) result parent prev child empty:
mapped s ->active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qz34d.finish_body en finish_dispatch s ->
frame_record parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->
(forall p x v o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
((gas_cell s child 160<>panSem.Word(n2w 0) /\p=failed_message_arm) \/
(gas_cell s child 160=panSem.Word(n2w 0) /\p=successful_create_result)) ->
reached Qz34d.finish_body en p x ->evaluate(p,x)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
RR v parent) ->
RR last parent.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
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
destruct(creation_arm_at Qz34d.finish_body en s t child empty r At K Child Empty Run Flow)as(p & v & C & CasesP & Site & Arm & Frame).

pose proof(Account p (set_var(strlit "empty")(ValWord empty)s) v r eq_refl C CasesP Site Arm Flow)as O.
pose proof(tracked_frame _ _ _ _ _ _ _ _ _ _ _ _ base0 v t parent Frame O)as R.
destruct Cases as[(-> & Release & rv & Return)|(_ & -> & _)];[|exact R].
pose proof Fr as(Pf & Roof & _).
change scratchEnd with 2965299200 in Roof.
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(mapped_preserved _ _ _ _ Run M)as Mt.

assert(Keep:forall q,w2n q<>w2n parent ->memory last q=memory t q).
{ intros q Off.
refine(run_memory_cell cleanup_release t q(proj1 Mt)_ (cleanup_release,t)(reached_root _ _)release_writes_checked _ last Release).
destruct release_checked as(Calls & Glob & Checked).
apply(frame_slots_separate _ _ _ _ _ _(proj1 Mt)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Checked).
intros i[<-|[]] Eq.

rewrite Eq,(proj1 WORD_ADD_0)in Off;lia. }
destruct(evaluate_invariants _ _ _ _ Release)as(D & _ & B & _).
refine(tracked_high _ _ _ _ _ _ _ _ _ _ _ _ base0 t last parent R _ D B _ _).
- intros k I;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_keys _ I) t last _ (proj1 Mt) Release).
- intros;apply Keep;lia.
- intros i I;unfold return_slot in I;apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Reads.
End Qz2881.

Module Qz2882.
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
Import Qz2469 Qz275d Qz245e Qz2014 Qz2468 Qz1a6b Qz287f Qz2881 Qz2879 Qz246c Qz24f2 Qz2304 Qzd62 Qzdb Qz46 Qzd8a Qz113c Qz11f8 Qz1ad0 Qz17 Qz1208 Qz47a Qzef9 Qz50 Qzf0b Qz5 Qz1197.
Import Qz287c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem failed_creation_reads (before s z head:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:
mapped s ->return_bank s parent prev ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
metered_transition head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
tracked_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s z parent.
Proof.
intros M Bank (Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & _ & Pk & _)
(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink) Flow
(en & mid & Path & Frame & K & Ch & Ms & Pre & Le & Ge & Failed) Fail.
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
destruct(Failed Fail)as(ChildPay & Gm & Protection & Records & Flag & Pres & Replay & u & last & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
pose proof(recovery_from_frame s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep & Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a H(recovery_away child a Fc(or_intror L)))).
assert(St:startup_stack mid child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(recovery_stack s mid child child Safe Fc (or_introl eq_refl) Pl). }
set(builder:=BuilderKeyBuffer buf)in *.
destruct(replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay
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
assert(Mid:mapped mid)by(exact(mapped_preserved _ _ _ _ Pre ltac:(change(mapped(state_frame en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160<>panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Flag. }

refine(tracked_frame _ _ _ _ _ _ _ _ _ _ _ _ s last z parent (eq_sym End) _).
refine(creation_dispatch_reads _ _ _ _ _ _ _ _ _ _ _ _ s s u last result parent prev child ew Um (proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_ & ->)|(Ze & _)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:placed_frame_buffer x parent).
{ apply(buffer_fields_transfer mid x parent);[rewrite(f_equal (@globals _ _)X:globals x=globals(switch_parent mid parent prev));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr (or_intror Above) Buf). }
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:gas_cell x parent 216=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal (@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal (@be _ _)X:be x=be mid);reflexivity. }

enough(Lost:tracked_reads bs pl rows n bo arr tx log builder msg fence first mid y parent).
{ split;[exact(proj1 Lost)|intros i I;rewrite (proj2 Lost i I);apply Slot;lia]. }
exact(failed_arm_reads bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok).
Qed.
End Qz2882.

Module Qz2883.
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
Import Qz1a55 Qz204f Qz24f6 Qz1f4e Qz13e7 Qzd62 Qzdb Qz1 Qz150 Qz1b09 Qzd8a Qz113c Qz11f8 Qz17 Qz1208 Qz47a Qz487 Qz47f Qz1af8 Qz50 Qz13e8 Qz843 Qz1b90 Qz5 Qz11f1 Qze5f Qz1197.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem finish_output_window {F}(head s u v:state 64 F) child rec parent previous kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
state_frame u=state_frame(switch_parent s parent previous) ->
has_word u(strlit "child")child ->
has_word u(strlit "out_start")(load_table(memory s)rec 72) ->has_word u(strlit "out_size")(load_table(memory s)rec 80) ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(None,v) ->
selected_output_range v scratchStart(w2n previous).
Proof.
intros builder G M Gs (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _) Act Cur (Pa & Pr & Ki & Ms) Ahead Pl Bo Frame Ch Off Size Which Arm.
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
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu (parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu)as Sites.

exact(saved_output_range head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf).
Qed.
End Qz2883.

Module Qz2884.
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

Import Qz2879 Qzd62 Qzdb Qz2a5 Qz2be Qz46 Qze5 Qz2bf Qz2b8 Qzd8a Qz17 Qz7e Qz5 Qz11f1 Qze5f Qz2b7.
Import Qz287c.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Section ReturnCopy.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Variable base0:state 64 F.
Local Abbreviation RR:=(tracked_reads (F:=F) bs pl rows n bo arr tx log builder msg fence first base0).
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)table_global_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)table_global_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma copy_release_reads (x s t:state 64 F) (ev rec:word 64) r:
mapped x ->frame_record ev ->active_child s ev ->
w2n rec+104<=w2n ev ->selected_output_range x scratchStart (w2n rec) ->
evaluate(cleanup_copy,x)=(None,s) ->evaluate(cleanup_release,s)=(r,t) ->RR x ev ->RR t ev.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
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
assert(Keys:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_registered _ Kk) s t _ (proj1 M) Run). }

refine(tracked_high _ _ _ _ _ _ _ _ _ _ _ _ base0 x t ev Gi _ (eq_trans Dom Dx) (eq_trans Be Bx) _ _).
- intros k I;rewrite Keys by exact I.
exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))copy_registered _ I) x s _ (proj1 Mx) Copy).
- intros;rewrite HK by lia;apply K;now left.

- intros i I;unfold return_slot in I;unfold gas_cell;rewrite HK by(rewrite Off by lia;lia);apply K;right;rewrite Off by lia;lia.
Qed.
End ReturnCopy.
End Qz2884.

Module Qz2885.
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
Import Qz2884 Qz2879 Qzd62 Qz485 Qz2f5 Qz1 Qz352 Qz34d Qz151 Qz2be Qz2bc Qze5 Qzd8a Qz47d Qz17 Qz487 Qz47f Qz7e Qz5 Qz47c Qz11f1 Qz131.
Import Qz287c.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Reads.
Context (bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Variable base0:state 64 HostMemory.HostMemory.
Local Abbreviation RR:=(tracked_reads (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first base0).
Lemma message_dispatch_reads (en s last:S) result parent prev kind:
mapped s ->active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached Qz34d.finish_body en finish_dispatch s ->
frame_record parent ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->
(forall p v,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(None,v) ->selected_output_range v scratchStart(w2n prev)) ->
(forall p v o,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
RR v parent) ->
RR last parent.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch Range Account.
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
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists p,(p=failed_message_arm \/p=returned_message_arm) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists failed_message_arm;now split;[left|].
- exists returned_message_arm;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
destruct(Transfer u (Some q) Pick Flow)as(p & Which & Arm).
exact(Account p u _ Which Arm Flow).
- destruct(Transfer u None Pick (or_introl eq_refl))as(p & Which & Arm).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run). }
destruct Cases as[(_ & Release & rv & ->)|(E & _)];[|discriminate E].
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }

exact(copy_release_reads _ _ _ _ _ _ _ _ _ _ _ _ base0 u t last parent prev _ (mapped_preserved _ _ _ _ Pick M)
Fr Ev Gap (Range p u Which Arm) Run Release (Account p u None Which Arm (or_introl eq_refl))).
Qed.
End Reads.
End Qz2885.

Module Qz2886.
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
Import Qz25bd Qz2883 Qz1a55 Qz204f Qz1a6b Qz287f Qz2885 Qz2879 Qz2304 Qzd62 Qz34d Qzd57 Qz17 Qz2053 Qz5.
Import Qz287c.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Theorem message_finish_reads (start head x en z:S) child rec parent prev kind message rest result cell dir floor packet stop:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
return_parent x en child rec parent prev kind message rest ->epilogue_protected x en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped en ->G en ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first en ->
kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
tracked_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first en z parent.
Proof.
intros G Bx (Chain & Link & NZ & Child & Low & Gap & Ahead & Fr & Room & Act & Cur & LinkEn) H Before After M Ge Entry Other Pl Bo Run Flow.
assert(Ok:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)
as(u & last & Site & Ev & Rc & Ch & K & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).

refine(tracked_frame _ _ _ _ _ _ _ _ _ _ _ _ en last z parent (eq_sym End) _).
refine(message_dispatch_reads _ _ _ _ _ _ _ _ _ _ _ _ en en u last result parent prev kind Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(finish_output_window head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
exact(accounting_reads bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm).
Qed.
End Return.
End Qz2886.

Module Qz2887.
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
Import Qz2329 Qz287d Qz2879 Qzd62 Qzdb Qz46 Qze5 Qzd8a Qz11f8 Qz45f Qz17 Qzef9 Qz5 Qz13e9 Qz2328.
Import Qz287c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_result_reads (base0 s t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
tracked_reads bs pl rows n bo arr tx log builder msg fence first base0 s ev ->
tracked_reads bs pl rows n bo arr tx log builder msg fence first base0 t ev.
Proof.
intros builder M Fr Ix Run Flow R.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
destruct(creation_tail_run s t r ev empty (proj1 M) Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i [8;16;232] ->gas_cell x ev i=gas_cell s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !frame_slot_offset in Eq by lia;lia. }

assert(Sx:startup_stack x ev rec).
{ split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)
Mx Fr Sx Push Flow')as((Ez & Cz & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite frame_slot_offset in A by lia;lia. }

refine(tracked_frame _ _ _ _ _ _ _ _ _ _ _ _ base0 z t ev End _).
refine(tracked_high _ _ _ _ _ _ _ _ _ _ _ _ base0 s z ev R _ (eq_trans D Dx) (eq_trans B Bx) W _).
- intros k I;rewrite <-G;apply Keys;apply List.in_or_app;right;apply List.in_or_app;now left.
- intros i I;unfold gas_cell;rewrite(discard_push_handles x z [Var Local(strlit "av")] ev rec r Mx Fr Sx Push Flow _ (ex_intro _ i(conj I eq_refl))).
unfold return_slot in I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz2887.

Module Qz2888.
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
Import Qz1219 Qz24fc Qz2469 Qz2878 Qz1979 Qz2767 Qz1a55 Qz245e Qz2014 Qz242d Qz2468 Qz1f4f Qz287f Qz2887 Qz2881 Qz2879 Qz245d Qz246c Qz24f2 Qz2304 Qz1f4d Qz1f4e Qz13e7 Qzd62 Qzf0a Qzdb Qz3 Qz485 Qz120d Qz34d Qz2bc Qz436 Qz46 Qzd8a Qz11f8 Qzd57 Qz17 Qz1208 Qz47a Qzdfe Qz60f Qz7e Qz50 Qz40a Qz13e8 Qz843 Qzf0b Qz5 Qze5f Qz1d Qz2328 Qz1830.
Import Qz287c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_finish_reads input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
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
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
tracked_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s z parent.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
destruct(normal_switch_credit input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)
as(mid & u & last & ChildPay & _ & LowCells & Domain & Grow & Gm & Lm & (St & Bm & Links & Reads) & Zero & Mid &
Records & Replay & High & Keys & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(recovery_away child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Zero. }

refine(tracked_frame _ _ _ _ _ _ _ _ _ _ _ _ s last z parent (eq_sym End) _).
refine(creation_dispatch_reads _ _ _ _ _ _ _ _ _ _ _ _ s s u last result parent prev child ew Um (proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne & _)|(_ & ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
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
assert(Gx:G x).
{ eapply beacon_heap_transfer;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(saved_exit_frame s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,allocated_through low(globals s) ->allocated_through low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(creation_packet s x bs tx msg fence first parent prev Fr (eq_trans Dom Domain) GrowX
(proj1(proj2(proj2(proj2 Ix0)))) Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns & Rt & Seg);destruct(Seg parent prev (or_introl eq_refl)b len Rel)as(O & Lb);exact(LowCells owns Rt b len O Lb a C)))
as(Cx & Px & Lx).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & _ & _ & FM & _).
destruct(reserved_log_facts x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia) Lx)as(Own & Fl).

assert(Pm:child_message_links mid parent msg).
{ pose proof(proj2(Replay(head_reads s bs pl rows n bo arr tx log builder msg fence first (conj(proj1 Joint)(proj1(proj2 Joint))))))as Keep.
unfold child_message_links,load_table in Parent |- *;unfold gas_cell in Keep,Slot;rewrite !Slot,!Keep by (auto;lia);exact Parent. }
pose proof(beacon_success_sites x child parent prev bs pl rows n bo arr tx log builder msg fence first [(parent,prev)]
Cx (or_introl eq_refl) Px Mx Fr Above Name Ix Own Fl)as Sites.
rewrite create_success_structure in Arm.
destruct(cleanup_step_then incorporate_success_call create_success_tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mx) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head x c child parent prev bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Above Name Ix Pl Bo Gx Sites Succ)as(_ & Ic & Fields).
enough(Lost:tracked_reads bs pl rows n bo arr tx log builder msg fence first mid y parent).
{ split;[exact(proj1 Lost)|intros i I;rewrite (proj2 Lost i I);apply Slot;lia]. }
refine(creation_result_reads mid c y parent prev o bs pl rows n bo arr tx log buf msg fence first (mapped_preserved _ _ _ _ Succ Mx) Fr Ic Tail Ok _).
refine(success_reads bs pl rows n bo arr tx log buf msg fence first mid x c child parent prev Jm Fr Pm Mx Above Name Ix _ Cx Px Own Fl Succ Ic).
now rewrite MemX,Dom,Byte.
Qed.
End Qz2888.

Module Qz2889.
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
Import Qz21e4 Qz25bd Qz2469 Qz2751 Qz1979 Qz275d Qz1a55 Qz245e Qz242d Qz1a59 Qz1a6b Qz2882 Qz2886 Qz2888 Qz2879 Qz246c Qz2304 Qz1f55 Qzd62 Qzdb Qz3 Qz34d Qz436 Qz46 Qzd8a Qzd57 Qz17 Qzdfe Qz60f Qz7e Qz5 Qz1d Qz1830 Qz4b.
Import Qz287c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_selection_reads input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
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
banked_buffer_head start before ->epilogue_protected before s ->call_records before s tx msg ->preserves_reservations before s bs tx msg fence first ->
readable_target bs tx msg fence first before child ->gas_cell before child 112=panSem.Word message ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
tracked_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s z parent.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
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
refine(normal_finish_reads input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg) _ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.

Theorem selected_finish_reads input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:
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
banked_buffer_head start before ->epilogue_protected before s ->call_records before s tx msg ->preserves_reservations before s bs tx msg fence first ->
(kind=n2w 2 ->readable_target bs tx msg fence first before child /\gas_cell before child 112=panSem.Word message) ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev kind message rest ->
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
evaluate(finish_body,s)=(Some result,z) ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start before ->
tracked_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s z parent.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ refine(message_finish_reads bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start head before s z
child rec parent prev kind message rest result cell dir floor packet stop Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow).
destruct Parked as(J & e & r & p & pr & tag & m & Stack & Link & Fields).
pose proof Return as(_ & _ & _ & _ & _ & _ & _ & _ & _ & A & R & EnLink).
pose proof Stack as(Ev & Cur & _);unfold active_child in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite R in Cur;injection Cur as <-.
pose proof Link as(_ & _ & P16 & _);rewrite (proj1(proj2(proj2 EnLink))) in P16;injection P16 as <-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
destruct(classic(normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target & Msg).
exact(normal_selection_reads input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
Target Msg Parked Return Normal Room Pl Bo Flow).
- pose proof Return as(Chain & _ & _ & _ & Lo & _).
destruct(epilogue_chain start before s child rec _ Bank Chain Lo Protection)as(Cs & Geo).
refine(failed_creation_reads before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M Room Parked Return Flow _ Fail).
exact(metered_switch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qz2889.

Module Qz288a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b68 Qz1c53 Qz1f55 Qz13d2 Qz13cd Qz2e3 Qzd8a Qz90 Qz843 Qz5 Qz2cd Qz2db.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

(* The child can raise before releasing its arena. In either case the
   cursor only needs to cover the parent's saved allocation. *)
Lemma return_buffer_bank (start s y:S) child rec parent prev rest:
banked_buffer_head start s ->banked_launch_head start y ->
current_chain s child rec ((parent,prev)::rest) ->
active_child y parent ->FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) ->
observed_equal s y parent prev ->
(exists fp,FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n(load_table(memory s)rec 56)<=w2n fp) ->
(forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory s(parent+n2w i)%w) ->
banked_buffer_head start y.
Proof.
intros (c & r & tail & root & stack & ((Ec & Rc & _) & _) & N & Sp & _ & _ & _ & old & _ & PBuf)
(p & b & others & root1 & stack1 & S1 & N1 & Sp1 & L1 & PB1)
(E & R & Chain) A Cur Obs (fp & Fp & Upper) Keep.
unfold active_child in Ec,E,A;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
pose proof(proj1 S1)as(Ep & Rp & _);unfold active_child in Ep;rewrite A in Ep;injection Ep as <-;rewrite Cur in Rp;injection Rp as <-.
pose proof(chain_determined _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind msg xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0 & Ht);injection Ht as <- <- <-.
destruct(nested_link_cells _ _ _ _ _ NP)as(Links & _).
pose proof(transport_spill_links s y parent prev _ _ SpP Links Obs)as Sy.
pose proof(chain_determined _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
exists parent,prev,rest,root1,stack1.
refine(conj S1(conj N1(conj Sp1(conj L1(conj PB1 _))))).
destruct(parked_buffers_pop _ _ _ _ _ _ _ PBuf)as(Lo & Len & Fit & _ & Tail).
split.
- exists fp;split;[exact Fp|].
assert(H:forall i,i=24 \/i=32 \/i=40 ->load_table(memory y)parent i=load_table(memory s)parent i).
{ intros i I;unfold load_table;now rewrite Keep. }
rewrite !H by tauto;lia.
- exists fp;split;[exact Fp|].
eapply parked_buffers_mono;[|exact Upper].
eapply parked_buffers_frame;[|exact Tail].
intros a I;apply Obs;exact(parked_buffer_cells_observed _ _ _ _ _ _ NP I).
Qed.
End Qz288a.

Module Qz288b.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151.
Import Qz44a Qz44f Qz324 Qz323 Qz2b8 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d.
Import Qzf39 Qz352 Qz2f5.
Lemma decl_error_reached {F} root (start:state 64 F) key sh e q (s t:state 64 F) tag exn:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception tag exn),t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(Exception tag exn),u) /\globals t=globals u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as[x|] eqn:X in E;[|discriminate E].
destruct(bool_decide _) eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
destruct(evaluate(q,_)) as[r u] eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Lemma set_error_global {F} name key tail (s t:state 64 F) w tag exn:has_word s key w ->
evaluate(Seq(Assign Global name(Var Local key))tail,s)=(Some(Exception tag exn),t) ->
evaluate(tail,set_global name(ValWord w)s)=(Some(Exception tag exn),t).
Proof.
intros K E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in E.
cbn [evaluate_body eval] in E;rewrite K in E;destruct(is_valid_value _ _ _ _) in E;[exact E|discriminate E].
Qed.
Example creation_prefix_keeps_cont:keeps_key(strlit "cur_cont")leaves_active creation_finish_prefix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ordinary_creation_skip {F}(s t:state 64 F) kind:has_word s(strlit "kind")kind ->kind<>n2w 2 ->
evaluate(creation_finish_prefix,s)=(None,t) ->t=s.
Proof.
intros K NZ E;unfold creation_finish_prefix in E;cbn [drop_declarations function_body guestFn_finish_child body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
assert(Off:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))) by(cbn [eval];rewrite K;cbn [ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity).
rewrite Off in E;change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite evaluate_eqn in E;injection E as <-;reflexivity.
Qed.
Theorem finish_error_continuation {F} (s t:state 64 F) child rec parent previous kind msg tag exn :
code s=guest_table ->FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous kind msg -> (kind=n2w 2 ->forall en:state 64 F,reached finish_body s creation_finish_prefix en ->memory en=memory s ->has_word en(strlit "rec")rec ->has_word en(strlit "kind")kind ->
table_writes_separate creation_finish_prefix en (rec+n2w 8)%w) ->
evaluate(function_body guestFn_finish_child,s)=(Some(Exception tag exn),t) ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) \/ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child (Parent & Prev & Kind & Msg) ParentSlot E.
pose proof(reached_root finish_body s) as Path.
destruct (decl_error_reached _ _ _ _ _ _ _ _ _ _ Path E) as (r & z & R & Step & Body & M0);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_error_reached _ _ _ _ _ _ _ _ _ _ Path Body) as (c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_error_reached _ _ _ _ _ _ _ _ _ _ site E) as (val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct (decl_error_reached _ _ _ _ _ _ _ _ _ _ Path Body') as (refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
do 5 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_error_reached _ _ _ _ _ _ _ _ _ _ Path Body') as (val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") kind /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) = _ =>change q with creation_finish_prefix in Body' end.
rewrite evaluate_eqn in Body';cbn [evaluate_body] in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(creation_finish_prefix,entry)) as [r mid] eqn:Pre in Body';destruct r as [v|].
{ injection Body' as -> End;left.
assert(G:globals t=globals mid) by congruence;rewrite G,(run_keeps_key _ _ (proj2 active_writer_table)(creation_finish_prefix,entry) Code creation_prefix_keeps_cont _ _ Pre);exact Rec. }
right.
assert(Rm:has_word mid(strlit "rec") rec) by(unfold has_word;rewrite(frame_slot_sound (strlit "rec") creation_finish_prefix eq_refl _ _ _ Pre I);exact Re).
assert(Pm:has_word mid(strlit "parent") parent) by(unfold has_word;rewrite(frame_slot_sound (strlit "parent") creation_finish_prefix eq_refl _ _ _ Pre I);exact P).
assert(Mid:gas_cell mid rec 8=panSem.Word previous).
{ destruct(decide(kind=n2w 2)) as [Create|Ord];[|rewrite(ordinary_creation_skip entry mid kind K Ord Pre);exact Prev].
unfold gas_cell;rewrite(run_memory_cell creation_finish_prefix entry (rec+n2w 8)%w Code (ParentSlot Create entry (reached_child _ _ _ _ _ _ Path (seq_left_run _ _ _)) eq_refl Re K) (creation_finish_prefix,entry) (reached_root _ _) eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre) as Cm;change(code mid=code s) in Cm.
apply(set_error_global _ _ _ mid _ _ _ _ Pm) in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid) in *.
rewrite evaluate_eqn in Body';cbn [evaluate_body] in Body';rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Body';cbn [evaluate_body] in Body'.

lazymatch type of Body' with context [eval ?a ?e]=>destruct (eval a e) as [v|] eqn:Read in Body' end;[|discriminate Body'].
pose proof (record_value pstate rec 8 previous v Rm Mid Read) as ->.
destruct (is_valid_value _ _ _ _) in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>
destruct(finish_dispatch_globals st last _ (eq_trans Cm Code) Body') as (Gev & Gcur);
assert(G:globals t=globals last) by congruence;rewrite G,Gcur end.
cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz288b.

Module Qz288c.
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
Import Qz1e9e Qz195c Qz151 Qz2be Qz1 Qzd9 Qzd8a Qz46 Qze5 Qz2e4 Qzdb Qz100d Qz2019 Qz7e Qz17 Qz3 Qz5 Qz31f Qz1a3 Qz2ff Qz843 Qzd91 Qz152 Qz47f Qz487 Qz2f5 ProtectedGlobal Qz352.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import SourceSemantics.
Import Qz2a3 Qz22 Qz150 Qz869 Qz1c54 Qz1b68 Qzf43 Qz93b Qz34d Qz34b Qz1d Qz1c6 Qzf Qz1217 Qz39b Qz113c Qz201a Qzdb Qz1c5.

Import Qz206a Qz1ea1 Qz1c51 Qz2bc Qz162.
Import Qz201d Qz1e9f Qzed7 Qzedb Qz44f Qz4b Qz50.
Import lemmas.

(* The child-finish layouts at the initialized caller.  The positive saved output packet (suspended_output) gives
   parent+216=0 at fin, so the copy needs no bound on the parent's old return buffer. *)



(* writable_stack at every stack_push site of finish_child, at the initialized caller. *)



Import Qz865 Qz437 Qzf4e Qzee9 Qz4ac Qz440 Qz444 Qz2f4 Qz2f6 Qz43e Qz31a Qz2f5 Qz942 Qz19d.
(* The actual creation run keeps every parent field (creation_outside_word: the fields lie above scratch_ptr and the
   child record) and the parent's stack placement (ScratchCapOrder.cap_run with cap=parent keeps fp<=sp<=parent;
   frame_mem_ptr is untouched). *)
Lemma creation_frame_ptr {F}(sn mid:state 64 F) r:code sn=guest_table ->evaluate(creation_finish_prefix,sn)=(r,mid) ->
FLOOKUP(globals mid)(strlit "frame_mem_ptr")=FLOOKUP(globals sn)(strlit "frame_mem_ptr").
Proof. intros C E;refine(run_keeps_key _ cr_allow _(creation_finish_prefix,sn) C _ r mid E);vm_compute;reflexivity. Qed.
Lemma creation_scratch_order {F}(sn mid:state 64 F) cap:code sn=guest_table ->scratch_order cap(globals sn) ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->scratch_order cap(globals mid).
Proof.
intros C O E;refine(cap_run creation_finish_prefix sn mid cap None C _ _ _ O E Logic.I);[vm_compute;reflexivity|vm_compute;reflexivity|].
intros k I;revert k I;apply(forallb_forall(fun k=>keeps_key k(fun _=>true)creation_finish_prefix));vm_compute;reflexivity.
Qed.



(* initialized_finish_push with the creation placement discharged: only the heap bound after the creation run stays. *)



Import Qz1ea2 Qz1aca Qz1709 Qzefc.
(* Copy layout with the message-dispatch frames discharged: the rollback from rollback_ready at fin (unchanged
   snapshots, or bounded rows), the success from empty collections; only nonempty collections stay. *)



(* Push layout with the creation placement and the message-dispatch frames discharged. *)



Import Qz117c Qz319 Qz43b Qz434 Qz43c Qz43a Qz431 Qz1ad.
(* The heap bound after the actual creation run: the continuation of creation_finish_prefix (its first statement is
   ev:=parent) is a heap observer site in the sense of source_heap_region. *)
Definition creation_rest_observer(p:prog 64):=match p with
|Seq(Assign Global k(Var Local x))_=>bool_decide(k=strlit "ev") && bool_decide(x=strlit "parent")
|_=>false end.
Example creation_rest_heap_checks:
forallb(excluded_entry creation_rest_observer Qz43b.writer_family)(functions guestAst)=true /\
forallb(excluded_entry creation_rest_observer init_only)(functions guestAst)=true /\
excludes_site creation_rest_observer init_only first_initializer=true /\
creation_rest_observer Qz1d.entry_call=false /\creation_rest_observer(Seq first_initializer after_mem_init)=false /\
creation_rest_observer creation_rest=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_creation_heap input ctxt s0 k fin sn mid:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start Qz34d.finish_body fin ->
lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart.
Proof.
intros D start Hit Lsn Run;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|
exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
destruct creation_rest_heap_checks as(Writers & Init & First & Entry & Main & Obs).
pose proof(reached_trans _ _ _ _ _ _ Hit(lreach_reached _ _ _ _(creation_rest_reach fin sn mid Lsn Run)))as At.
destruct(source_heap_region start mid creation_rest_observer creation_rest M(declaration_base _ _ _ D) Writers Init Entry Main First Obs At)
as(hp & H & _ & Bound & _).
exists hp;exact(conj H Bound).
Qed.




(* All finish_child push sites with the creation-arm frames specialized: the rollback from rollback_ready after the actual
   creation run, the success from empty collections where the empty local is bound. *)



Import Qz196f Qz195b Qz1c2b Qz1ea0 Qz1733 Qz1959 Qz2bf Qz17b9 Qz45b.
Lemma classify_stack f:classify_finish f=finish_stack ->f=strlit "stack_push".
Proof.
unfold classify_finish;destruct(finish_release f);[discriminate|];destruct(member_name finish_frame_helpers f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|].
destruct(bool_decide(f=strlit "memcpy"));[discriminate|];destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
Lemma classify_copy f:classify_finish f=finish_copy ->f=strlit "memcpy".
Proof.
unfold classify_finish;destruct(finish_release f);[discriminate|];destruct(member_name finish_frame_helpers f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|].
destruct(bool_decide(f=strlit "memcpy"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|].
destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
Lemma classify_exception f:classify_finish f=finish_exception ->f=strlit "frame_exception".
Proof.
unfold classify_finish;destruct(finish_release f);[discriminate|];destruct(member_name finish_frame_helpers f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|];destruct(bool_decide(f=strlit "memcpy"));[discriminate|].
destruct(bool_decide(f=strlit "frame_exception"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|discriminate].
Qed.

(* remaining_finish_sites at the initialized finish_child entry: the copy and push layouts from the theorems above, the
   frame-helper layouts and return stores from finish_frame_lexical, frame_exception unreached; only the finish_other
   preservation stays a premise. *)
End Qz288c.

Module Qz288d.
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
Import Qz1a6b Qz2304 Qz1f55 Qz13e7 Qz454 Qz3 Qz485 Qz2f5 Qz2a5 Qz2df Qz2d9 Qz34d Qz288b Qz204c Qz2be Qz46 Qz2b2 Qze5 Qzd8a Qz288c Qz17 Qzfa4 ProtectedGlobal Qzef9 Qz7e Qz50 Qz843 Qz5 Qz2cd Qzed0 Qz8c Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation key := (strlit "frame_mem_ptr").
Definition cursor_raised (p:prog 64):=forall(s t:S) ex,code s=guest_table ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.

Lemma cursor_dec k sh e p:cursor_raised p ->cursor_raised(Dec k sh e p).
Proof.
intros IH s t ex C Run.
destruct(decl_error_reached _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)as(x & u & _ & _ & Body & G).
rewrite G;exact(IH (set_var k x s) u ex C Body).
Qed.

Lemma cursor_seq p q:@ProtectedGlobal.global_frame key HostMemory.HostMemory p ->
cursor_raised q ->cursor_raised(Seq p q).
Proof.
intros K IH s t ex C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[r|]u]eqn:E in Run.
- injection Run as -> ->;exact(K _ _ _ C E).
- rewrite(IH u t ex (eq_trans(evaluate_code_invariant _ _ _ _ E)C) Run);exact(K _ _ _ C E).
Qed.

Lemma finish_cursor_raised:cursor_raised Qz34d.finish_body.
Proof.
change(cursor_raised(function_body guestFn_finish_child));rewrite finish_body_shape.
do 11 apply cursor_dec.
apply cursor_seq;[exact(fun s t r C E=>creation_frame_ptr s t r C E)|].
apply cursor_seq;[apply elementary_globals;vm_compute;reflexivity|].
apply cursor_seq;[apply elementary_globals;vm_compute;reflexivity|].
apply cursor_seq.
- refine(full_globals_sound _ _ (preserves_key_sound key 14) _ _);vm_compute;reflexivity.
- change(cursor_raised cleanup_release);intros s t ex C Run.
exfalso;exact(cleanup_helpers_avoid_evm cleanup_release ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) s t ex C Run).
Qed.

Lemma catch_cursor: @ProtectedGlobal.global_frame key HostMemory.HostMemory child_catch.
Proof. refine(full_globals_sound _ _ (preserves_key_sound key 8) _ _);vm_compute;reflexivity. Qed.

Lemma catch_buffer {F}(s t:state 64 F) ev rec:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack t ev rec ->
evaluate(child_catch,s)=(None,t) ->
active_child s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
forall i,i=24 \/i=32 \/i=40 ->memory t (ev+n2w i)%w=memory s (ev+n2w i)%w.
Proof.
intros Ms Fr Gap Stack Run.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).

destruct(exception_frame_keys en u ev rec err rv [strlit "ev"] ltac:(vm_compute;reflexivity) Ms E A C Fr Gap eq_refl Body)as(_ & Keep).
refine(conj A(conj C _)).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros j H;apply Keep;split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia].
intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Off in Eq by lia;lia.
Qed.

Lemma return_cursor (start x en z y:S) child rec p r kind m tail:
banked_buffer_head start x ->return_parent x en child rec p r kind m tail ->
epilogue_protected x en ->mapped en ->
((exists rv,evaluate(Qz34d.finish_body,en)=(Some(panSem.Return rv),z) /\state_frame y=state_frame z) \/
exists ex h u,evaluate(Qz34d.finish_body,en)=(Some(Exception(strlit "EvmErr")ex),z) /\
state_frame h=state_frame z /\evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->
exists fp,FLOOKUP(globals y)key=Some(ValWord fp) /\w2n(load_table(memory x)rec 56)<=w2n fp.
Proof.
intros (c & rc & rest & rt & st & ((Ec & Rc & _) & _) & _ & Sp & _ & _ & _ & old & Fp & PBuf)
((E & R & Chain) & _ & _ & Fr & Lo & Gap & _ & _ & _ & _ & Cur & _) (High & Keys & _) M
[(rv & Call & End)|(ex & h & u & Call & H & Catch & U)].
- exists(load_table(memory x)rec 56);split;[|lia].
rewrite(f_equal globals End:globals y=globals z),(proj1(finish_frame_ptr en z rec rv (proj1 M) Cur Call)).
unfold load_table;rewrite High;[reflexivity|].
change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia.
- unfold active_child in Ec,E;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
pose proof(chain_determined _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
destruct(parked_buffers_pop _ _ _ _ _ _ _ PBuf)as(_ & _ & _ & Bound & _).
exists old;split;[|exact Bound].
assert(C:code h=guest_table)by(rewrite(f_equal code H:code h=code z);exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))).
rewrite(f_equal globals U:globals y=globals u),(catch_cursor h u None C Catch),(f_equal globals H:globals h=globals z),
(finish_cursor_raised en z ex (proj1 M) Call),Keys by(cbn;tauto);exact Fp.
Qed.
End Qz288d.

Module Qz288e.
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

Import Qz1b68 Qz274c Qz2216 Qz1979 Qz1a55 Qz1a6b Qz288a Qz288d Qz245d Qz2304 Qz1f55 Qzdb Qz454 Qz13d6 Qz34d Qz44c Qz25f Qz46 Qz250 Qz1c5 Qz1c6 Qzd57 Qzf Qz17 Qz13a3 Qz1911 Qzef9 Qz7e Qz50 Qz843 Qz5 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem cleanup_bank (x y:S) j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->banked_launch_head start y ->w2n msg+176<=scratchStart ->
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
forall i,i=24 \/i=40 ->gas_cell z p i=gas_cell en p i) ->banked_buffer_head start y.
Proof.
intros M Gx Lx Fit Before After Low Addr Bank Next Small Credit Run On Clean Site.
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

assert(Cursor:exists fp,FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n(Qz843.load_table(memory x)rec 56)<=w2n fp).
{ refine(return_cursor start x en z y child rec p r kind m tail Bank Parent Protection Me _).
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- left;exists rv;exact(conj Call(eq_trans End Back)).
- right;exists exn,h,u;exact(conj Call(conj H(conj Catch(eq_trans End U)))). }
assert(Return:forall result,evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->banked_buffer_head start y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & Len & _).
assert(St:driver_stack_placed y).
{ pose proof Next as(c & d & rest & rt & st & V & Nest & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exists c,d;exact(conj Fr(conj(executing_stack_floor y c d V)(conj Gap(proj1 V)))). }

pose proof(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as Cells.
destruct(saved_exit_suffix en z y p r bs tx msg fence first Small (mapped_preserved _ _ _ _ Call Me) St Suffix Exit)
as(((Act & Cur & Stack) & Obs & _) & _).
pose proof Parent as(Chain & _ & _ & _ & Lo & ChildGap & Above & Fr & Gap & _).
refine(return_buffer_bank start x y child rec p r tail Bank Next Chain Act Cur _ Cursor _).
- intros a H;rewrite Obs by exact H;apply(proj1 Protection);change(w2n heap_limit)with scratchStart.
destruct H as([(off & Sm & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt p);lia)|];lia.
- intros i I;change(gas_cell y p i=gas_cell x p i).
transitivity(gas_cell z p i).
+ destruct Suffix as[Ez|(h & u & H & Catch & U)].
* exact(f_equal(fun st:S=>gas_cell st p i)Ez).
* assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact(mapped_preserved _ _ _ _ Call Me)).
assert(StU:Qzef9.startup_stack u p r).
{ change(Qzef9.startup_stack(state_frame u)p r);rewrite <-U;exact(conj Act(conj Cur Stack)). }
exact(eq_trans (f_equal(fun st:S=>gas_cell st p i)U)
(eq_trans (proj2(proj2(catch_buffer h u p r Mh Fr Gap StU Catch))i I) (f_equal(fun st:S=>gas_cell st p i)H))).
+ transitivity(gas_cell en p i).
* destruct I as[->|[->| ->]];[apply Cells;auto|exact Len|apply Cells;auto].
* apply(proj1 Protection);change(w2n heap_limit)with scratchStart.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call (or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call (or_intror(ex_intro _ exn eq_refl)) _).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qz288e.

Module Qz288f.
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
Import Qz21e4 Qz25bd Qz2313 Qz2532 Qz276b Qz276c Qz1979 Qz1a55 Qz2068 Qz2430 Qz1a6b Qz287b Qz2889 Qz1f55 Qzd62 Qz3 Qz436 Qz250 Qz1c5 Qz1c6 Qzd57 Qzf Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Import Qz1b68 Qz288e Qz287c Qz2304 Qz454 Qz34d Qz44c Qz25f Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem finish_reads input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys frame_iteration (dec_clock pre) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G pre ->Live pre ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start pre ->
readable_launcher bs tx msg fence first pre ->
banked_launch_head start post ->w2n msg+176<=scratchStart ->
evaluate(frame_iteration,dec_clock pre)=(None,post) ->enters_loop frame_guard post=true ->
cleanup_step(dec_clock pre)post j ->banked_buffer_head start post /\read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Next Small Iter On Clean.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(finish_credit_ready input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).

enough(Callbacks: (forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock pre)frame_finish_select mid ->state_frame mid=state_frame pre ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qz34d.finish_body en ->mapped en ->G en ->epilogue_protected pre en ->
return_parent pre en child rec p r kind m tail ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
tracked_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first en z p)).
{ assert(Y:banked_buffer_head start post).
{ refine(cleanup_bank start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Before After Low Addr Bank Next Small Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
exact(proj2(Callbacks mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow)). }
split;[exact Y|].
refine(cleanup_reads start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Before After Low Addr Bank Y Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
exact(proj1(Callbacks mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow)). }
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
destruct(finish_credit_entry bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre (dec_clock pre) eq_refl Gp) Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready)) r p E)) Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address (w2n packet+96) mid ep (path_mapped _ _ _ _ Mp Site)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(call_records_trans pre mid en tx msg (call_records_frame pre mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
refine(selected_finish_reads input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys (reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary).
intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child (proj1 Chain))|].
apply NNPP;intro Bad;apply(creation_matches pre (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qz288f.

Module Qz2890.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzdb Qz2da Qz1f52 Qz46 Qze5 Qz1b09 Qz90 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Definition packet_header_band (ev rec p:word 64):=
w2n rec+104<=w2n p /\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/ w2n p=w2n ev+136.

Theorem packet_header_band_back {F}(x y:state 64 F) ev rec:
frame_record ev ->full_packet y ev rec ->
(forall p,packet_header_band ev rec p ->memory y p=memory x p) ->
(forall b len,packet_allocations y ev b len ->packet_allocations x ev b len) /\
forall v d cap,gas_cell y ev 88=panSem.Word v ->gas_cell y v 0=panSem.Word d ->
gas_cell y v 16=panSem.Word(n2w cap) ->
gas_cell x ev 88=panSem.Word v /\gas_cell x v 0=panSem.Word d /\gas_cell x v 16=panSem.Word(n2w cap).
Proof.
intros (_ & Roof & _) (tab & keys & nodes & ord & cap & size & stride & Init & _ &
(Lo & ON & NK & KT & TE) & (l & data & n0 & count & Read & _ & High & Gap & _) & Rec & Head & _) Kp.
specialize(Head l Read).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Pub:gas_cell y ev 136=gas_cell x ev 136)by(apply Kp;unfold packet_header_band;rewrite Off by lia;lia).

assert(Log:forall v d c,gas_cell y ev 88=panSem.Word v ->gas_cell y v 0=panSem.Word d ->
gas_cell y v 16=panSem.Word(n2w c) ->
gas_cell x ev 88=panSem.Word v /\gas_cell x v 0=panSem.Word d /\gas_cell x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as <-.
assert(Slot:gas_cell y ev 88=gas_cell x ev 88)by(apply Kp;unfold packet_header_band;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->gas_cell y l i=gas_cell x l i).
{ intros i I;apply Kp;unfold packet_header_band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite <-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len [(d & k & n & o & c & S0 & K & N & O & C & Rest)|(v & c & S0 & D & Size & More)].
- rewrite Init in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->gas_cell y tab i=gas_cell x tab i).
{ intros i Small;apply Kp;unfold packet_header_band;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite <-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A & B & C);right;exists v,c;auto 8.
Qed.
End Qz2890.

Module Qz2891.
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

Import Qz2890 Qz13e7 Qz454 Qz2f5 Qz2df Qz2d9 Qz46 Qz2b2 Qze5 Qzd8a Qz17 Qzef9 Qz5 Qzed0 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition return_observed (ev rec p:word 64):=
packet_header_band ev rec p \/w2n p=w2n ev+8 \/w2n p=w2n ev+232.

Lemma catch_observed {F}(s t:state 64 F) ev rec:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack t ev rec ->
evaluate(child_catch,s)=(None,t) ->
active_child s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
forall a,return_observed ev rec a ->memory t a=memory s a.
Proof.
intros Ms Fr Gap Stack Run.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).

destruct(exception_frame_keys en u ev rec err rv [strlit "ev"] ltac:(vm_compute;reflexivity) Ms E A C Fr Gap eq_refl Body)as(_ & Keep).
refine(conj A(conj C _)).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros p H;unfold return_observed,packet_header_band in H;apply Keep;split;[|intro Eq;apply(f_equal w2n)in Eq;lia].
intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.
End Qz2891.

Module Qz2892.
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
Import Qz1a59 Qz1f4e Qz22fe Qzdb Qz1 Qz2bc Qz46 Qze5 Qz1b09 Qz11f8 Qz11fc Qz11fa Qz17 Qz1af8 Qz1b90 Qz5 Qz67b Qz1ad7 Qz1ad8.
Import Qz20ad Qz2381 Qz1f53 Qz258b Qz1b0a Qz162 Qzdea Qz1a51.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition collection_origin (u t:S) parent (hp:word 64):Prop:=
(forall b len,relocated_segment t parent b len ->relocated_segment u parent b len \/w2n hp<=w2n b) /\
exists l,gas_cell u parent 88=panSem.Word l /\gas_cell t parent 88=panSem.Word l /\
forall top,heap_ptr_at t top ->vector_origin u t l (w2n hp) top.

Theorem return_headers (u t:S) cursor child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(incorporate_success_call,u)=(None,t) ->
log_capacity_ok u ->heap_ptr_at u cursor ->collection_origin u t parent cursor ->
destruct_headers u t bs tx msg fence first parent cursor.
Proof.
intros C In Pk M Fr Above Ch I Logs Floor Run Big H (Del & l & Slot & End & Origin).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & _ & MF & FH & _).
destruct(success_heap_growth u t hp M Ptr Al Limit Run)as(top & P & A & Span).
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory u a).
{ intros a Cell.
exact(protected_success_word u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor hp old fresh warm L Run a (or_introl(or_introl(or_introl(or_introl Cell))))). }
assert(cursor=hp)by(unfold heap_ptr_at in H;rewrite Ptr in H;now injection H);subst cursor.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Post:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ refine(runtime_lookup_layout_frame u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
(proj1 L) P A Span _ _ D B Keep);refine(success_layout_key u t None _ _ (proj1 M) Run);cbn;auto. }
split;[exact Del|].
intros q data cap Q Data Size Small;rewrite End in Q;injection Q as <-.
destruct(Origin top P data cap Data Size Small)as[(D0 & C0)|(Low & Fit & Wide & Large)].
- left;auto.
- right;split;[exact Low|split;[exact Wide|]].
destruct Large as[Large|Tiny].
+ exact(proj2(reserve_after_layout u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm data (8*cap)
(proj1 L) Post Low ltac:(lia) Fit)).
+ exfalso;destruct Pk as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (q & d & _ & _ & Q & (W & _) & _) & _).
rewrite Slot in Q;injection Q as <-.
exact(Big parent (proj1(proj1 I)) l d Slot W Tiny).
Qed.
End Qz2892.

Module Qz2893.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz1c53 Qz2830 Qz2061 Qz2430 Qz13d2 Qz13cd Qz1f52 Qz46 Qz1b09 Qz2e3 Qzd8a Qz13a3 Qz90 Qz1b10 Qzef9 Qz1b90 Qz5 Qz2cd Qz2db Qz162 Qz1b08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Qz2832 Qz245d Qz2891 Qz2890 Qz1a6b Qz1f55 Qz17 Qzdb Qze5 Qz4b Qz13ce Qz1911 Qz1c99 Qz1c3f Qz1b19 Qz2892 Qz20ad Qz50 Qz13d6 Qz454.

Definition return_origin (s z:S) ev (hp:word 64):Prop:=
forall b len,packet_allocations z ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b.

Lemma collection_progress (s z:S) ev hp last:
heap_ptr_at z last ->collection_origin s z ev hp ->return_origin s z ev hp.
Proof.
intros Hp (Del & v & Pre & Post & Vec) b len [I|(l & cap & Slot & Data & Size & Small & Low & Eq)].
- destruct(Del b len I);[left;now left|now right].
- rewrite Post in Slot;injection Slot as <-.
destruct(Vec last Hp b cap Data Size Small)as[(D & C)|(Above & _)];[|now right].
left;right;exists v,cap;auto 8.
Qed.

Lemma ordered_return (start s en z t:S) child top ev rec tail bs tx msg fence first hp:
reserved_full_head start s bs tx msg fence first ->
reserved_full_head start t bs tx msg fence first ->
current_chain s child top ((ev,rec)::tail) ->epilogue_protected s en ->
readable_launcher bs tx msg fence first s ->ordered_head s ->heap_ptr_at s hp ->
w2n msg+176<=scratchStart ->mapped z ->
(state_frame t=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame t=state_frame u) ->
saved_exit en z ev rec bs tx msg fence first ->
return_origin s z ev hp ->ordered_head t.
Proof.
intros (((c & r & frames & root & stack & Live & Nest & Ch & _) & X) & CR)
(((e & q & rest & rt & st & Post & Nt & Sp & _) & Xt) & _) Current (High & _) Read Old Hp Low M End Exit Origin.
pose proof(proj1 Post)as(E & R & _).
destruct(nested_frame_geometry _ _ _ Nt)as((Fr & Gap & _) & _).
assert(St:driver_stack_placed t).
{ exists e,q;exact(conj Fr(conj(executing_stack_floor t e q Post)(conj Gap(proj1 Post)))). }
destruct(Xt e q rest(conj E(conj R Sp)))as((lt & T) & _).
destruct(saved_exit_suffix en z t ev rec bs tx msg fence first Low M St End Exit)as((New & Obs & _) & _).
pose proof New as(A & B & _);unfold active_child in A,E.
rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
pose proof Current as(E & R & Chain).
pose proof(proj1 Live)as(V & C & _);unfold active_child in V,E.
rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
pose proof(chain_determined s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
destruct(X c r _ Current)as((l & X0) & _).
refine(ordered_pop s t c r ev rec tail root stack bs tx msg fence first hp Current Nest
(proj1(proj2 X0)) Old Read (CR c r _ Current) Hp New _ _).
- pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
change(w2n heap_limit)with scratchStart in High.
pose proof(executing_stack_floor t ev rec Post).
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
intros a (Hit & Diff);rewrite(Obs a(conj Hit Diff));apply High.
destruct Hit as[(i & I & ->)|Above];[rewrite frame_slot_offset by lia|];lia.
- intros b len Alloc;apply Origin.
refine(proj1(packet_header_band_back z t ev rec Fr (proj1(proj1(proj2 T))) _) b len Alloc).
intros a Watch.
destruct End as[F|(h & u & H & Run & U)].
+ now rewrite(f_equal (@memory 64 _) F:memory t=memory z).
+ assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(L:startup_stack u ev rec)by(change(startup_stack(state_frame u)ev rec);now rewrite <-U).
rewrite(f_equal (@memory 64 _) U:memory t=memory u),<-(f_equal (@memory 64 _) H:memory h=memory z).
exact(proj2(proj2(catch_observed h u ev rec Mh Fr Gap L Run)) a (or_introl Watch)).
Qed.
End Qz2893.

Module Qz2894.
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
Import Qz1b12 Qz25bd Qz2891 Qzdb Qz454 Qz1b09 Qzd8a Qz17 Qz13a3 Qzef9 Qz50 Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition return_view (s:S) ev rec:Prop:=
exists (z:S) l,full_packet z ev rec /\gas_cell z ev 88=panSem.Word l /\bank_placement z ev rec l /\
forall a,return_observed ev rec a ->memory z a=memory s a.

Lemma view_back (s t:S) ev rec:
(forall a,return_observed ev rec a ->memory t a=memory s a) ->
return_view t ev rec ->return_view s ev rec.
Proof.
intros Keep (z & l & F & Slot & Bank & Words).
exists z,l;refine(conj F(conj Slot(conj Bank _)));intros a W;rewrite Words,Keep by exact W;reflexivity.
Qed.

Lemma boundary_view (start y z:S) bs pl rows n bo arr tx log buf address msg fence first lo:
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start y ->
(state_frame y=state_frame z \/
exists (h u:S),mapped h /\state_frame h=state_frame z /\evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->
forall ev rec,active_child z ev ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->return_view z ev rec.
Proof.
intros (((((e & r & tail & root & stack & Live & Nest & Spill & _) & Inv) & _) & _) & _) Exit ev rec A C.
pose proof(proj1 Live)as St;pose proof St as(Ev & Cur & _).
destruct(Inv e r tail(conj Ev(conj Cur Spill)))as((l & _ & (Full & _) & Bank & Slot) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Obs:active_child z e /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) /\
forall a,return_observed e r a ->memory y a=memory z a).
{ destruct Exit as[F|(h & u & M & H & Run & Y)].
- unfold active_child;rewrite <-(f_equal globals F:globals y=globals z),<-(f_equal memory F:memory y=memory z);auto.
- assert(Su:startup_stack u e r)by(change(startup_stack(state_frame u)e r);rewrite <-Y;exact St).
destruct(catch_observed h u e r M Fr Gap Su Run)as(Ah & Ch & Words).
unfold active_child;rewrite <-(f_equal globals H:globals h=globals z),(f_equal memory Y:memory y=memory u),<-(f_equal memory H:memory h=memory z).
exact(conj Ah(conj Ch Words)). }
destruct Obs as(Ae & Cr & Words);unfold active_child in Ae,A;rewrite A in Ae;injection Ae as <-;rewrite C in Cr;injection Cr as <-.
exists y,l;auto.
Qed.
End Qz2894.

Module Qz2895.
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

Import Qz1cba Qz1925 Qz21b1 Qz21b3 Qz2089 Qz1d6e Qzd62 Qzdb Qz2016 Qz1f52 Qzd8a Qzd57 Qz1aab Qz5 Qz67b Qz162 Qzde9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition headers_back (x y:state 64 F) ev:Prop:=
(forall b len,packet_allocations y ev b len ->packet_allocations x ev b len) /\
forall v d cap,gas_cell y ev 88=panSem.Word v ->gas_cell y v 0=panSem.Word d ->
gas_cell y v 16=panSem.Word(n2w cap) ->
gas_cell x ev 88=panSem.Word v /\gas_cell x v 0=panSem.Word d /\gas_cell x v 16=panSem.Word(n2w cap).

Lemma return_packet_frame (en u:state 64 F) ev hp stop:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
active_child en ev ->active_child u ev ->
table_heap_frame en u hp stop ->
(forall k,List.In k (strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) ->
(exists ws item,live_cache en ws item) ->headers_back en u ev ->
Good en ->Good u.
Proof.
intros Before After A Ev Step Keep (ws & item & Old) (Alloc & Header) ((Logs & Active) & Clear & Capacity).
pose proof Step as[Ptr Hb Align Span BG TG D B0 Words].
assert(J:forall k,List.In k rollback_counter_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k)
by(intros k I;apply Keep;now right).
assert(Id:forall e,active_child u e ->e=ev).
{ intros e Ae;change(active_child u ev)in Ev;unfold active_child in Ae,Ev;rewrite Ev in Ae;now injection Ae. }
split;[split|split].
- intros e Ae;rewrite(Id e Ae);intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1 & H2 & H3).
destruct(Logs ev A v d c H1 H2 H3 Small Heap)as(Floor & owns & R & Has).
split;[exact Floor|exists owns;split;[|exact Has]].

exact(owning_heap_frame en u bs tx msg fence first owns hp stop R Step).
- intros e Ae;rewrite(Id e Ae).
destruct(packet_live_rows en en ev bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first lo (Active ev A))as(L & Rows & Sep).
refine(packet_from_rows u ev bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L _ _).

+ exact(rows_heap_step en u hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Step J Before After).
+ intros r I b len c k Hit;exact(Sep r I b len c k (Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(w & q & b & len & c & k & Cache & Hit & Rest).
assert(New:live_cache u ws item).
{ destruct Old as(h & H & Al & Max & Low & R).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
exists stop;refine(conj Hb(conj Align(conj(proj2 Span)(conj Low _)))).
refine(cache_regions_frame en u _ stop ws item R (proj1 Span) _ D B0 _).
- apply Keep;now left.
- intros b0 n0 p Seg Fit;apply Words.
pose proof(cache_regions_fit en _ ws item Low R b0 n0 Seg)as(_ & _ & End).
unfold contained_word in Fit;lia. }
destruct(live_cache_unique u ws item w q New Cache)as(-> & ->).
apply(Clear ev A);exists ws,item,b,len,c,k;exact(conj Old(conj (Alloc b len Hit) Rest)).
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1 & H2 & H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End Qz2895.

Module Qz2896.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2890 Qz2895 Qzdb Qz46 Qze5 Qz1b09 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Definition return_band (ev rec l p:word 64):=
w2n rec+104<=w2n p /\ w2n p+8<=w2n l+24 /\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/ w2n p=w2n ev+136.

Lemma return_band_back {F}(x y z:state 64 F) ev rec l:
frame_record ev ->full_packet z ev rec ->
gas_cell z ev 88=panSem.Word l ->
(forall p,packet_header_band ev rec p ->memory z p=memory y p) ->
(forall p,return_band ev rec l p ->memory y p=memory x p) ->
headers_back x y ev.
Proof.
intros (_ & Roof & _) (tab & keys & nodes & ord & cap & size & stride & Init & _ &
(Lo & ON & NK & KT & TE) & (v0 & data & n0 & count & Read & _ & High & Gap & _) & Rec & Head & _) Slot0 Post Kp.
rewrite Slot0 in Read;injection Read as <-.
specialize(Head l Slot0).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Read:gas_cell y ev 88=panSem.Word l).
{ unfold gas_cell;rewrite <-Post by(unfold packet_header_band;rewrite Off by lia;lia);exact Slot0. }
assert(InitY:gas_cell y ev 136=panSem.Word tab).
{ unfold gas_cell;rewrite <-Post by(unfold packet_header_band;rewrite Off by lia;lia);exact Init. }
assert(Pub:gas_cell y ev 136=gas_cell x ev 136)by(apply Kp;unfold return_band;rewrite Off by lia;lia).

assert(Log:forall v d c,gas_cell y ev 88=panSem.Word v ->gas_cell y v 0=panSem.Word d ->
gas_cell y v 16=panSem.Word(n2w c) ->
gas_cell x ev 88=panSem.Word v /\gas_cell x v 0=panSem.Word d /\gas_cell x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as <-.
assert(Slot:gas_cell y ev 88=gas_cell x ev 88)by(apply Kp;unfold return_band;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->gas_cell y l i=gas_cell x l i).
{ intros i I;apply Kp;unfold return_band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite <-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len [(d & k & n & o & c & S0 & K & N & O & C & Rest)|(v & c & S0 & D & Size & More)].
- rewrite InitY in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->gas_cell y tab i=gas_cell x tab i).
{ intros i Small;apply Kp;unfold return_band;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite <-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A & B & C);right;exists v,c;auto 8.
Qed.
End Qz2896.

Module Qz2897.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz20ad Qz95c Qzdb Qz3 Qz2f5 Qz1 Qz352 Qz2bc Qze5 Qzd8a Qz39b Qz465 Qz17 Qz1ade Qz1adc Qz2ff Qz19d Qz1add Qz7e Qz461 Qz50 Qz51 Qz484 Qz172 Qz953 Qz5 Qz6b0 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem return_vector_origin {F}(start s t:state 64 F)parent hp l (P:footprint):
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
reached incorporate_success_call start log_while s ->owned_merge_log s parent P ->
gas_cell s parent 88=panSem.Word l ->
evaluate(log_while,s)=(None,t) ->
forall stop,heap_ptr_at t stop ->vector_origin s t l (w2n hp) stop.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Slot Run.
set(I:=fun u:state 64 F=>owned_merge_log u parent P /\gas_cell u parent 88=panSem.Word l /\
forall h,heap_ptr_at u h ->vector_origin s u l (w2n hp) h).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->I x ->I y).
{ intros x y Data (Owned & L & Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem.
split;[exact(owned_log_memory x y parent P Mem Owned)|split;[unfold gas_cell;now rewrite Mem|]].
intros h H;unfold heap_ptr_at in H;rewrite(f_equal snd Data:globals y=globals x)in H.
apply(vector_origin_frame s x y l _ h h (Keep h H)(N.le_refl _));intros;unfold gas_cell;now rewrite Mem. }
enough(Post:I t)by exact(proj2(proj2 Post)).
refine(preserves_ordinary_while incorporate_success_call start I log_loop_guard log_loop_body Same eq_refl _ s None t At (conj Initial (conj Slot (fun h _=>vector_origin_start s l _ h))) Run Logic.I).
unfold log_loop_body,log_parts_after_repayment;cbn[fst snd];apply preserves_seq.
- apply preserves_plain_call;[exact Same|reflexivity|].
intros x body ls rt r z Site (Owned & SlotX & Origin) Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs & Args & Look & Tick).
assert(Check:keeps_key(strlit "ev")leaves_active incorporate_success_call=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check Site)) Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _ [_;?arg]=_ =>cbn[extra.OPT_MMAP]in Args;change(eval x (Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;
destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as <-|discriminate Args]end.
assert(Fn:FLOOKUP guest_table(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x (strlit "log_append")(strlit "e")(strlit "log")(function_body guestFn_log_append) _ body ls rt ltac:(discriminate) Fn (proj1 Mx) Enter)as(-> & e & entry & Arg & Lg).
assert(AtBody:reached incorporate_success_call start (function_body guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(reached_success_cursor start _ _ hp M Hp Limit AtBody (proj1 collection_observers))as(cursor & H & Ord & Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in * end.
assert(Earg:has_word en(strlit "e")parent)by(unfold en,has_word;change(FLOOKUP((FEMPTY |+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(append_owned_log en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia) Pub Owned Earg Lg Body)as(Post & Cells).
split;[exact Post|split].
* unfold gas_cell;rewrite(Cells _ Pub);exact SlotX.
* intros stop Pt.
refine(vector_origin_append s en z parent l (w2n hp) cursor stop (fun _=>False) entry rv
Mx Fr Earg Lg SlotX Ord _ (Origin cursor H) Pt Body).
destruct Owned as(l0 & data & n & cap & L & V & Low & Gap & Pos & Fit & Span & _).
rewrite SlotX in L;injection L as <-.
exists data,n,cap;refine(conj H(conj Hi(conj V(conj Pos(conj Fit(conj Low(conj Gap(conj Span _)))))))).
intros a Bad;contradiction.
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v & _ & Def & _);rewrite(proj1 Mx)in Def.
exact(evm_safe_callee_sound 18 (strlit "log_append")(proj2(proj2(proj2 repayment_syntax))) v _ _ _ Def (set_locals ls(dec_clock x)) z exn (proj1 Mx) Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@read_only_observation F _ memory_globals (fun _=>false) _ _ _ x z r (path_code _ _ (proj1 M) _ _ Site) Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End Qz2897.

Module Qz2898.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2561 Qzdb Qz3 Qz1 Qz1aec Qz1ab6 Qz1ac6 Qz46 Qze5 Qz17 Qz2ff Qz50 Qz1b0a Qz5 Qz1ab4 Qz1ad8 Qz162 Qz65e Qz660 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.

Theorem union_array_origin {F}(s t:state 64 F) ev tab keys nodes ord cap size stride hp rv:
mapped s ->frame_record ev ->has_word s(strlit "dst")tab ->
deletion_ready s tab keys nodes ord cap size stride ->scratch_table_order tab keys nodes ord ev stride cap ->
gas_cell s ev 136=panSem.Word tab ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->
(forall base len,relocated_segment t ev base len ->relocated_segment s ev base len \/w2n hp<=w2n base) /\
(forall a,w2n tab+88<=w2n a ->memory t a=memory s a).
Proof.
intros M Fr Dst R (O1 & O2 & O3 & O4 & O5) Pub H Al Max Run.
set(P:=fun x:state 64 F=>
(forall base len,relocated_segment x ev base len ->relocated_segment s ev base len \/w2n hp<=w2n base) /\
(forall a,w2n tab+88<=w2n a ->memory x a=memory s a) /\
exists h,heap_ptr_at x h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit).
enough(Post:P(state_frame t))by exact(conj(proj1 Post)(proj1(proj2 Post))).
refine(union_iteration_return s P (proj1 M) _ t rv Run _).
2:{ split;[intros;now left|split;[intros;reflexivity|exists hp;exact(conj H(conj Al(conj(N.le_refl _)Max))) ]]. }
intros entry finish v At Set_ (Origin & Old & cursor & Ptr & A & Gain).
destruct(union_setter_arguments s entry tab(proj1 M) Dst At)as(caller & key & val & _ & T & K & V & _).
pose proof(deletion_ready_at_setter s entry tab keys nodes ord cap size stride M Dst R At)as Re.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Keep:forall a,w2n tab+88<=w2n a ->memory finish a=memory entry a).
{ intros a Above;apply(deletion_step_keep entry finish tab keys nodes ord key a cap size stride(Word val)v Re Me T K V Set_);
[change(w2n heap_limit)with scratchStart;lia|unfold table_apart,seg_apart;repeat split;right;lia]. }
assert(High:w2n tab+88<=w2n(ev+n2w 136)%w)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Slot:gas_cell entry ev 136=Word tab)by(unfold gas_cell;rewrite <-Pub;exact(Old _ High)).
assert(Slot':gas_cell finish ev 136=Word tab)by(unfold gas_cell;rewrite Keep by exact High;exact Slot).
split.
- intros b len Seg.
destruct(deletion_array_origin entry finish tab keys nodes ord key ev cursor cap size stride (Word val) v
Re Me T K V Set_ Ptr Slot Slot' b len Seg)as[Prev|New];[exact(Origin b len Prev)|right;lia].
- split.
+ intros a Above;exact(eq_trans(Keep a Above)(Old a Above)).
+ destruct(checked_success_heap_growth (function_body guestFn_htab_set) entry finish cursor _ ltac:(vm_compute;reflexivity)
Me Ptr A (proj2 Gain) Set_ Logic.I)as(top & Pt & Aligned & Span).
exists top;refine(conj Pt(conj Aligned _));lia.
Qed.
End Qz2898.

Module Qz2899.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz20ad Qz95c Qzdb Qz3 Qz2f5 Qz1 Qz352 Qz2bc Qze5 Qzd8a Qz39b Qz465 Qz17 Qz1ade Qz1adc Qz2ff Qz19d Qz1add Qz7e Qz461 Qz50 Qz51 Qz484 Qz172 Qz953 Qz5 Qz6b0 Qz162 Qz4b.
Import Qz2892 Qz2897 Qz2898 Qz1ad8 Qz1b09 Qz1afc Qz1afd Qz1af6 Qz1b90 Qz1b0a Qz1ac6 Qz46 Qz1ab4.
Import SourceSemantics.
Import Qz284b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.

Theorem loop_union_origin (start s mid en t:state 64 HostMemory.HostMemory) parent previous hp dst rv:
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
reached incorporate_success_call start log_while s ->
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->full_packet s parent previous ->
evaluate(log_while,s)=(None,mid) ->
(forall a,a<>(parent+n2w 96)%w ->memory en a=memory mid a) ->
globals en=globals mid ->memaddrs en=memaddrs mid ->
mapped en ->has_word en(strlit "dst")dst ->gas_cell en parent 136=panSem.Word dst ->
evaluate(function_body guestFn_htab_union_into,en)=(Some(panSem.Return rv),t) ->
deletion_extent t parent /\collection_origin s t parent hp.
Proof.
intros M Fr Ev H Max At Ms Hs Al (tab & k & n & o & cap & size & stride & Sl & Ready & Order & Own & Gap & Above & _)
Loop Store G D Me Dst Target Union.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Own as(l & data & count & c & Slot & Vec & Low & End & Pos & Fit & Room & Sep).
specialize(Above l Slot).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(deletion_log_band s parent hp tab k n o cap size stride Hs Ready Order)as Band.
assert(Safe:forall a,deletion_log_cells s tab parent a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a [->|[->|A]];try(rewrite Off by lia;right;lia);specialize(Band a A);lia. }
destruct(returned_scratch_traversal start s mid parent hp (deletion_log_cells s tab parent) M Fr Ev H Max Safe
(or_introl eq_refl) At Own Loop)as(_ & Keep).
assert(High:forall a,deletion_log_cells s tab parent a ->memory en a=memory s a).
{ intros a Cell;rewrite Store;[exact(Keep a Cell)|].
intro E;subst a;destruct Cell as[Eq|[Eq|A]].
- apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- specialize(Band _ A);rewrite Off in Band by lia;change(w2n hp<=scratchStart)in Max;lia. }
assert(SlotE:gas_cell en parent 136=panSem.Word tab)by(rewrite <-Sl;apply High;right;now left).
rewrite SlotE in Target;injection Target as <-.
destruct(checked_success_heap_growth log_while s mid hp None ltac:(vm_compute;reflexivity) Ms Hs Al Max Loop Logic.I)
as(cursor & Ptr & Align & Span).
assert(He:heap_ptr_at en cursor)by(unfold heap_ptr_at;rewrite G;exact Ptr).
assert(Re:deletion_ready en tab k n o cap size stride).
{ refine(bounded_deletion_frame s en tab k n o cap size stride Ready _ _ _).
- rewrite D;exact(proj1(evaluate_invariants _ _ _ _ Loop)).
- intros low(h & Ph & B);unfold heap_ptr_at in Hs;rewrite Hs in Ph;injection Ph as <-.
exists cursor;split;[exact He|lia].
- intros;apply High;right;now right. }
destruct(union_array_origin en t parent tab k n o cap size stride cursor rv Me Fr Dst Re Order SlotE He Align (proj2 Span) Union)
as(Origin & Upper).
split.
{ refine(ready_extent t parent tab k n o cap size stride _ (proj1(deletion_union en t tab k n o cap size stride rv Me Dst Re Union))).
unfold gas_cell;rewrite Upper by(rewrite Off by lia;lia);exact SlotE. }
split.
- intros base len Seg;destruct(Origin base len Seg)as[Prev|New];[left|right;lia].
refine(relocated_back_five s en parent tab base len Sl _ _ Prev).
+ apply High;right;now left.
+ intros i I;apply High;right;right;left;rewrite frame_slot_offset by(pose proof(w2n_lt parent);cbn in I;lia);cbn in I;lia.
- exists l;split;[exact Slot|split].
+ unfold gas_cell;rewrite Upper by(rewrite Off by lia;lia);rewrite <-Slot;apply High;now left.
+ intros top Pt.
destruct(checked_success_heap_growth (function_body guestFn_htab_union_into) en t cursor _ ltac:(vm_compute;reflexivity)
Me He Align (proj2 Span) Union Logic.I)as(h & Ph & _ & Grow).
unfold heap_ptr_at in Ph,Pt;rewrite Pt in Ph;injection Ph as <-.
refine(vector_origin_frame s mid t l _ cursor top _ (proj1 Grow) _).
* refine(return_vector_origin start s mid parent hp l (fun a=>a=(parent+n2w 88)%w) M Fr Ev H Max _ eq_refl At _ Slot Loop cursor Ptr).
-- intros a ->;right;rewrite Off by lia;lia.
-- exists l,data,count,c;refine(conj Slot(conj Vec(conj Low(conj End(conj Pos(conj Fit(conj Room _))))))).
intros a Eq;apply Sep;now left.
* intros i I;unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by(pose proof(w2n_lt parent);lia);lia).
apply Store;intro Eq;apply(f_equal w2n)in Eq;rewrite Off,frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz2899.

Module Qz289a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz18a Qz2a0 Qz20ad Qz2892 Qz2899 Qz95c Qzdb Qzd9 Qz3 Qz2f5 Qz1afa Qz352 Qz2bc Qze5 Qz1b09 Qz7f Qzd8a Qz465 Qz17 Qz2ff Qz10 Qz1c30 Qz19d Qz7e Qz843 Qz1c2c Qz1b0a Qz172 Qz5 Qzc Qz6b0 Qzda Qz162 Qz8c Qz4b.
Import Qz284b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition union_site:=match log_loop_tail with Seq _ (Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F) f args:
evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.

Lemma repayment_origin (start s t:S) parent previous hp rv:
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
reached incorporate_success_call start after_repayment s ->heap_ptr_at s hp ->aligned 3 hp ->full_packet s parent previous ->
evaluate(after_repayment,s)=(Some(panSem.Return rv),t) ->deletion_extent t parent /\collection_origin s t parent hp.
Proof.
intros M Fr Ev Hp Hi At H Al Full Run.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(decl_full _ _ _ _ _ _ _ _ _ At Run)as(x1 & u1 & A1 & B1 & Me1 & G1 & D1 & E1).
destruct(decl_full _ _ _ _ _ _ _ _ _ A1 B1)as(x2 & u2 & A2 & B2 & Me2 & G2 & D2 & E2).
destruct(decl_full _ _ _ _ _ _ _ _ _ A2 B2)as(x3 & u3 & A3 & B3 & Me3 & G3 & D3 & E3).
destruct(decl_full _ _ _ _ _ _ _ _ _ A3 B3)as(x4 & u4 & A4 & B4 & Me4 & G4 & D4 & E4).
lazymatch type of B4 with evaluate(_,?st)=_ =>set(entry:=st)in * end.
change(evaluate(Seq log_while log_loop_tail,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached incorporate_success_call start(Seq log_while log_loop_tail)entry)in A4.
assert(Men:mapped entry)by exact Mu.
assert(MemE:memory entry=memory s)by reflexivity.
assert(GE:globals entry=globals s)by reflexivity.
destruct(seq_return_after log_while log_loop_tail _ _ _ ltac:(intros a b v E;exact(byte_flow_sound log_while eq_refl a b _ E)) B4)as(mid & Loop & Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.

pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(return_after_store _ _ _ _ _ _ Tail)as(b & Store & Next).
assert(Check:keeps_key(strlit "ev")leaves_active incorporate_success_call=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check ATail)) Ev)as Emid.
pose proof(sum_store_frame _ _ _ _ _ _ (gas_address_eval mid _ parent 96 Emid) Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(returning_sequence union_site (panLang.Return(Const(n2w 0))) _ _ _ eq_refl Next)as(z & Call & End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply return_zero_state in End;subst u4.
destruct(source_work_total statement_steps union_site b)as(j & W).
destruct(discard_returned_grade _ _ _ _ _ Call W)as(vs & fn & ls & sh & val & fin & k & Args & Look & Body & _ & -> & _).
assert(Enter:Qz7e.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[] end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP guest_table(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(function_body guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b (strlit "htab_union_into")(strlit "dst")(strlit "src") _ _ _ _ _ ltac:(discriminate) Fn (path_code _ _ (proj1 M) _ _ AU) Enter)as(-> & dst & src & D & S).
set(en:=set_locals ls(dec_clock b))in *.
assert(AUbody:reached incorporate_success_call start (function_body guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).

assert(Ge:globals en=globals mid)by exact(proj1(store_keeps _ _ _ _ Store)).
assert(De:memaddrs en=memaddrs mid)by exact(proj1(evaluate_invariants _ _ _ _ Store)).
destruct(deletion_destination start en parent dst (proj1 M) Ev AUbody D)as(caller & _ & Mem & _ & Eq).
assert(Target:gas_cell en parent 136=panSem.Word dst).
{ unfold gas_cell;rewrite Eq,Mem;apply Qz843.loaded_word. }
assert(Fe:full_packet entry parent previous).
{ refine(full_packet_frame s entry parent previous Full eq_refl _ _);intros;assumption || reflexivity. }
pose proof(loop_union_origin start entry mid en fin parent previous hp dst val M Fr Ev Hp Hi ALoop Men H Al Fe Loop Cell Ge De
(path_mapped _ _ _ _ M AUbody) D Target Body)as Post.
assert(Mt:memory t=memory fin)by(rewrite Me1,Me2,Me3,Me4;reflexivity).
assert(Gt:globals t=globals fin)by(rewrite G1,G2,G3,G4;reflexivity).
unfold deletion_extent,collection_origin,relocated_segment,vector_origin,gas_cell,heap_ptr_at in Post|-*.
rewrite Mt,Gt;exact Post.
Qed.
End Qz289a.

Module Qz289b.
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
Import Qz18a Qz20ad Qz2892 Qz289a Qz1425 Qzdb Qz3 Qz1 Qz2bc Qz46 Qze5 Qz1b09 Qz1c2d Qz17 Qz1b00 Qz2ff Qz10 Qz2e4 Qz7e Qz40a Qz1c2c Qz1b90 Qz1b0a Qz1a3 Qz5 Qz47c Qzc Qz1c2e Qz479 Qzda Qz162 Qz1c8 Qz4b.
Import Qz284b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem return_collection_extent (s t:S) parent prec hp0 child:
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->has_word s(strlit "child")child ->
heap_ptr_at s hp0 ->w2n hp0<=w2n heap_limit ->aligned 3 hp0 ->full_packet s parent prec ->
evaluate(incorporate_success_call,s)=(None,t) ->deletion_extent t parent /\collection_origin s t parent hp0.
Proof.
intros Ms Fr Gap Ev Ch H0 Lim0 Al0 Pk Run.
pose proof(success_call_entered incorporate_success_call s s t child None(proj1 Ms)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(source_work_total statement_steps incorporate_success_call s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & Lk & Call & Work & -> & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Ms),Fn in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(en:=success_entry s child)in *;change(evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof(path_mapped _ _ _ _ Ms Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:separate_child parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Evc:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by exact Ev.
assert(Chc:has_word en(strlit "child")child)by(unfold has_word,en,success_entry;cbn[set_locals locals set_var];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(success_merge_cut_g en z parent child rv(proj1 Me)Evc Chc Sep)as(u & last & Cut & Mz & Gz & Dz & Bz & Cu & _ & At & _).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(scalar_frame_access en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(reached_trans _ _ _ _ _ _ Visit At)as Au.
destruct(success_prefix_good s u parent child after_repayment(proj1 Ms)Ev Ch Sep Au ltac:(vm_compute;reflexivity))as(Keep & G & _ & _).
pose proof(reached_domain _ _ _ _ Au)as Dom;pose proof(reached_byte_order _ _ _ _ Au)as Be.

pose proof Fr as(Pf & _ & _);change(scratchStart<=w2n parent)in Pf.
assert(Offp:forall j,j<=232 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Num:forall a,(w2n a<w2n parent \/w2n parent+280<=w2n a) ->outside_refund parent a).
{ intros a A i I E;subst a;rewrite Offp in A by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H136:outside_refund parent(parent+n2w 136)%w /\outside_refund parent(parent+n2w 88)%w).
{ split;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Mono:forall low,allocated_through low(globals s) ->allocated_through low(globals u))by(intros low Lw;unfold allocated_through in *;rewrite G;exact Lw).

assert(KO:forall a,owned_packet_cell s parent a ->memory u a=memory s a).
{ intros a A;apply Keep.
destruct(parent_cells_low s parent prec hp0 a(full_pair _ _ _ Pk)Fr H0 A)as[->|[->|Lo]];[exact(proj2 H136)|exact(proj1 H136)|apply Num;left;exact Lo]. }
pose proof(full_packet_frame s u parent prec Pk Dom Mono KO)as Pku.
assert(Hu:heap_ptr_at u hp0)by(unfold heap_ptr_at;rewrite G;exact H0).
destruct(repayment_origin s u last parent prec hp0 rv Ms Fr Ev H0 Lim0 Au Hu Al0 Pku Cut)as(Extent & Del & l & Slot & End & V).
assert(Post:collection_origin s last parent hp0).
{ destruct Pk as(tab & keys & nodes & ord & cap & size & stride & Sl & _ & (_ & _ & _ & _ & Top) & _).
split.
- intros b len Seg;destruct(Del b len Seg)as[Old|New];[left|now right].
refine(relocated_back_five s u parent tab b len Sl (Keep _ (proj1 H136)) _ Old).
intros j J;apply Keep,Num;left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia).
cbn in J;intuition lia.
- unfold gas_cell in Slot;rewrite Keep in Slot by exact(proj2 H136).
exists l;split;[exact Slot|split;[exact End|]].
assert(K:forall i,List.In i [0;8;16] ->gas_cell u l i=gas_cell s l i).
{ intros i I;apply KO;right;exists l;split;[exact Slot|exists i;auto]. }
intros top H d c D C Small;specialize(V top H d c D C Small).
rewrite (K 0 ltac:(cbn;auto)),(K 16 ltac:(cbn;auto)) in V;exact V. }
split;[unfold deletion_extent,relocated_segment,gas_cell,heap_ptr_at in Extent|-*;cbn [set_locals memory globals];rewrite Mz,Gz;exact Extent|].
unfold deletion_extent,collection_origin,relocated_segment,vector_origin,gas_cell,heap_ptr_at in Post|-*.
cbn [set_locals memory globals];rewrite Mz,Gz;exact Post.
Qed.

Theorem return_collection (s t:S) parent prec hp0 child:
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->has_word s(strlit "child")child ->
heap_ptr_at s hp0 ->w2n hp0<=w2n heap_limit ->aligned 3 hp0 ->full_packet s parent prec ->
evaluate(incorporate_success_call,s)=(None,t) ->collection_origin s t parent hp0.
Proof.
intros M Fr Gap Ev Ch H Max Al Full Run.
exact(proj2(return_collection_extent s t parent prec hp0 child M Fr Gap Ev Ch H Max Al Full Run)).
Qed.
End Qz289b.

Module Qz289c.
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
Import Qz1a59 Qz1f4e Qz22fe Qzdb Qz1 Qz2bc Qz46 Qze5 Qz1b09 Qz11f8 Qz11fc Qz11fa Qz17 Qz1af8 Qz1b90 Qz5 Qz67b Qz1ad7 Qz1ad8.
Import Qz20ad Qz2381 Qz1f53 Qz258b Qz1b0a Qz162 Qzdea Qz1a51.
Import Qz289b Qz284b Qz2892 Qz1f52 Qzf0b Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition return_reservation (s t:S) bs tx msg fence first parent:Prop:=
forall b len,packet_allocations t parent b len ->24<=len ->
packet_allocations s parent b len \/
(w2n msg+176<=w2n b /\ exists owns,runtime_tables_owning t bs tx msg fence first owns /\owns b len).

Lemma reservation_suffix (s u t:S) bs tx msg fence first parent:
return_reservation s u bs tx msg fence first parent ->
preserves_reservations u t bs tx msg fence first ->
(forall b len,packet_allocations t parent b len ->packet_allocations u parent b len) ->
return_reservation s t bs tx msg fence first parent.
Proof.
intros R P B b len A Size.
destruct(R b len(B b len A)Size)as[Old|(Low & owns & Rt & O)];[now left|].
right;split;[exact Low|exists owns;exact(conj(P owns Rt)O)].
Qed.

Theorem merge_reservation (u t:S) child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(incorporate_success_call,u)=(None,t) ->
return_reservation u t bs tx msg fence first parent.
Proof.
intros C In Pk M Fr Above Ch I Logs Floor Run.
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & _ & MF & FH & _).
destruct(success_heap_growth u t hp M Ptr Al Limit Run)as(top & P & A & Span).
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory u a).
{ intros a Cell.
exact(protected_success_word u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor hp old fresh warm L Run a (or_introl(or_introl(or_introl(or_introl Cell))))). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Post:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ refine(runtime_lookup_layout_frame u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
(proj1 L) P A Span _ _ D B Keep);refine(success_layout_key u t None _ _ (proj1 M) Run);cbn;auto. }
destruct(return_collection_extent u t parent previous hp child M Fr Above (proj1(proj1 I)) Ch Ptr Limit Al Pk Run)
as(Extent & Del & l & Slot & End & Origin).
intros b len Alloc Size.
destruct Alloc as[Rel|(v & cap & V & Data & Cap & Small & Heap & ->)].
- destruct(Del b len Rel)as[Old|New];[left;now left|right].
exact(reserve_after_layout u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm b len
(proj1 L) Post New Size (proj2(Extent top P b len Rel))).
- rewrite End in V;injection V as <-.
destruct(Origin top P b cap Data Cap Small)as[(D0 & C0)|(New & Fit & _)].
+ left;right;exists l,cap;auto 8.
+ right;exact(reserve_after_layout u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm b (8*cap)
(proj1 L) Post New Size Fit).
Qed.
End Qz289c.

Module Qz289d.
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
Import Qz1a59 Qz1f4e Qz22fe Qzdb Qz1 Qz2bc Qz46 Qze5 Qz1b09 Qz11f8 Qz11fc Qz11fa Qz17 Qz1af8 Qz1b90 Qz5 Qz67b Qz1ad7 Qz1ad8.
Import Qz20ad Qz2381 Qz1f53 Qz258b Qz1b0a Qz162 Qzdea Qz1a51.
Import Qz289b Qz284b Qz2892 Qz1f52 Qzf0b Qz4b.
Import Qz289c Qz2893.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition backed_origin (s t:S) parent (hp:word 64) bs tx msg fence first:Prop:=
forall b len,packet_allocations t parent b len ->packet_allocations s parent b len \/
(w2n hp<=w2n b /\ (24<=len ->w2n msg+176<=w2n b /\
exists owns,runtime_tables_owning t bs tx msg fence first owns /\owns b len)).

Lemma back_origin (s t:S) parent hp bs tx msg fence first:
return_origin s t parent hp ->return_reservation s t bs tx msg fence first parent ->
backed_origin s t parent hp bs tx msg fence first.
Proof.
intros O R b len A.
destruct(classic(packet_allocations s parent b len))as[Old|New];[now left|right].
split;[destruct(O b len A);tauto|intro Size;destruct(R b len A Size);tauto].
Qed.

Lemma back_suffix (s u t:S) parent hp bs tx msg fence first:
backed_origin s u parent hp bs tx msg fence first ->
preserves_reservations u t bs tx msg fence first ->
forall b len,packet_allocations u parent b len ->
packet_allocations s parent b len \/
(w2n hp<=w2n b /\ (24<=len ->w2n msg+176<=w2n b /\
exists owns,runtime_tables_owning t bs tx msg fence first owns /\owns b len)).
Proof.
intros O P b len A;destruct(O b len A)as[Old|(Low & R)];[now left|right].
split;[exact Low|intro Size].
destruct(R Size)as(H & owns & Rt & Own);split;[exact H|exists owns;exact(conj(P owns Rt)Own)].
Qed.

Lemma forget_backing (s t:S) parent hp bs tx msg fence first:
backed_origin s t parent hp bs tx msg fence first ->return_origin s t parent hp.
Proof. intros O b len A;destruct(O b len A)as[Old|(Low & _)];auto. Qed.
End Qz289d.

Module Qz289e.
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




Import Qz245d Qzdb Qz485 Qz2f5 Qz2a5 Qz1 Qz352 Qz151 Qz2be Qz2bc Qz46 Qze5 Qz2bf Qz2b8 Qzd8a Qz47d Qz17 Qz487 Qz47f Qz7e Qz1957 Qz1a51 Qz5 Qz47c Qz11f1 Qz2b7 Qz131.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1a59.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs tx msg fence first:word 64).
Let keys:=strlit "ev"::strlit "cur_cont"::registered_handler_keys.

Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_reservation(s t:S) (parent prev:word 64) (Gap:w2n prev+104<=w2n parent):
frame_record parent ->mapped s ->(w2n parent)+32<dimword 64 ->selected_output_range s scratchStart (w2n prev) ->
evaluate(cleanup_copy,s)=(None,t) ->preserves_reservations s t bs tx msg fence first.
Proof.
intros Fr M End Range Run owns Rt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(selected_copy_frame s t scratchStart (w2n prev)(proj1 M) ltac:(lia) Range Run)as K.
assert(Keys:forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))copy_registered _ Kk) s t _ (proj1 M) Run). }
refine(runtime_tables_heap_frame s t _ _ _ _ _ _ Rt Dom Be _ _).
- intros k I;apply Keys;right;right;exact I.
- intros;apply K;now left.
Qed.
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.
Lemma release_reservation(s t:S) parent r:
mapped s ->frame_record parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
evaluate(cleanup_release,s)=(r,t) ->preserves_reservations s t bs tx msg fence first.
Proof.
intros M Fe Ev Run owns Rt.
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
assert(Keys:forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_registered _ Kk) s t _ (proj1 M) Run). }

refine(runtime_tables_heap_frame s t _ _ _ _ _ _ Rt Dom Be _ _).
- intros k I;apply Keys;right;right;exact I.
- intros;apply HK;lia.
Qed.

End Dispatch.
End Qz289e.

Module Qz289f.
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
Import Qz2880 Qz2896 Qz2893 Qz2890 Qz2891 Qz2895 Qz2894 Qzdb Qz485 Qz2f5 Qz1 Qz488 Qz352 Qz34d Qz151 Qz2be Qze5 Qz2bf Qz2b8 Qzd8a Qz47d Qz17 Qz47f Qz7e Qz50 Qz5 Qz131.
Import Qz289d Qz1a59 Qz289e.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma creation_dispatch_origin (en s last origin:S) result parent prev child empty hp bs tx msg fence first:
mapped s ->active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qz34d.finish_body en finish_dispatch s ->
frame_record parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->return_view last parent prev ->
(forall p x v o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
((gas_cell s child 160<>panSem.Word(n2w 0) /\p=failed_message_arm) \/
(gas_cell s child 160=panSem.Word(n2w 0) /\p=successful_create_result)) ->
reached Qz34d.finish_body en p x ->evaluate(p,x)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
return_view v parent prev ->backed_origin origin v parent hp bs tx msg fence first) ->
backed_origin origin last parent hp bs tx msg fence first.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch View Account.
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
destruct(creation_arm_at Qz34d.finish_body en s t child empty r At K Child Empty Run Flow)as(p & v & C & CasesP & Site & Arm & Frame).
assert(Keep:forall q,return_observed parent prev q ->memory last q=memory v q).
{ intros q Obs;rewrite <-(f_equal (@memory 64 _) Frame:memory t=memory v).
destruct Cases as[(-> & Release & rv & Return)|(_ & -> & _)];[|reflexivity].
pose proof Fr as(_ & Roof & _).
change scratchEnd with 2965299200 in Roof.
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
refine(run_memory_cell cleanup_release t q(proj1 Mt)_ (cleanup_release,t)(reached_root _ _)release_writes_checked _ last Release).
destruct release_checked as(Calls & Glob & Checked).
apply(frame_slots_separate _ _ _ _ _ _(proj1 Mt)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Checked).
intros i[<-|[]] Eq.
unfold return_observed,packet_header_band in Obs;rewrite Eq,(proj1 WORD_ADD_0)in Obs;lia.
}
pose proof(Account p (set_var(strlit "empty")(ValWord empty)s) v r eq_refl C CasesP Site Arm Flow (view_back v last parent prev Keep View))as O.
destruct View as(z & l & Pz & Slot & Place & Post).
assert(B:headers_back v last parent).
{ refine(return_band_back v last z parent prev l Fr Pz Slot (fun a W=>Post a(or_introl W)) _).
intros a W;apply Keep;left;unfold return_band in W;unfold packet_header_band;lia. }
intros b len Alloc.
refine(back_suffix origin v last parent hp bs tx msg fence first O _ b len (proj1 B b len Alloc)).
refine(preserve_reservations_trans v t last _ _ _ _ _ (preserve_reservations_frame v t _ _ _ _ _ Frame) _).
destruct Cases as[(-> & Release & rv & Return)|(_ & -> & _)];[|intros owns Rt;exact Rt].
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
exact(release_reservation _ _ _ _ _ t last parent _ (mapped_preserved _ _ _ _ Run M) Fr Ev Release).
Qed.
End Qz289f.

Module Qz28a0.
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
Import Qz1925 Qzdb Qz485 Qz2a5 Qz95e Qze5 Qz11f4 Qz11f8 Qz17 Qz1210 Qzed4 Qz1211 Qz1c50 Qz5 Qzde9 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Lemma retdata_heap_step {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
exists hp top,table_heap_frame s t hp top /\
forall k,List.In k (strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Fr Ix Zero Run.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists hp,top;split.
2:{ intros k I;refine(full_globals_sound k _ (preserves_key_sound k 8) message_set_retdata _ s t _ (proj1 M) Run).
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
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
End Qz28a0.

Module Qz28a1.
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
Import Qzdb Qzed7 Qz1b12 Qz2896 Qz246c Qz4f8 Qz3 Qz46 Qze5 Qzd8a Qz45b Qz7 Qz17 Qz4eb Qzedb Qzef9 Qz7e Qz96b Qzed3 Qz5 Qz2cd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma push_return_band (s t:S) ev rec l r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
w2n rec+104<=w2n ev ->return_bank s ev rec ->bank_placement t ev rec l ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall p,return_band ev rec l p ->memory t p=memory s p.
Proof.
intros M Fr Ev (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Rest)
Bound (Fit & Side) Bank Width Run Flow p Small.
unfold return_band in Small.
specialize(Side base cap B Cap);unfold parent_push_fits,cell_nat in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- assert(Same:forall i,i=8 \/i=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia) Width Run).
- destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
unfold outside_interval;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
specialize(Bank base cap);rewrite !Same in Bank by auto;specialize(Bank B Cap).
apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia) Width Run).
+ unfold outside_interval;lia.
+ intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq).
now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma discard_push_return_band (s t:S)args ev rec l r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
w2n rec+104<=w2n ev ->return_bank s ev rec ->bank_placement t ev rec l ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall p,return_band ev rec l p ->memory t p=memory s p.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Bound Bank Place Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:Qz7e.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(push_return_band en z ev rec l _ M Fr Ev Stack Bound Bank Place Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(push_return_band en z ev rec l _ M Fr Ev Stack Bound Bank Place Width Body eq_refl).
Qed.
End Qz28a1.

Module Qz28a2.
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
Import Qz1b12 Qz1cba Qz21b3 Qz2896 Qz2890 Qz28a0 Qz2895 Qz28a1 Qz246c Qz24f2 Qz21af Qzd62 Qzdb Qz485 Qz2a5 Qz120c Qz120d Qz2be Qz46 Qze5 Qz1b09 Qz11f8 Qzd57 Qz7 Qz45f Qz17 Qz961 Qz487 Qz47f Qz1c50 Qz5 Qz13e9 Qz162 Qz1216.
Import Qz2891 Qz2894.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem result_packet (s t:S) p ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:
let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
return_view t ev rec ->
(exists ws item,live_cache s ws item) ->Good s ->Good t.
Proof.
intros builder Good Before After Q M Fr Low Gap Bank Ix Zero Run Flow (z & l & Pz & Slot & Place & Post) Old G.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
destruct(retdata_heap_step s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp & top & Step & Saved).
pose proof(retdata_scratch_keep s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as Scratch.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Bu:return_bank u ev rec).
{ apply(return_bank_frame s u ev rec);[|exact Bank].
intros i I;unfold gas_cell;apply Scratch.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as((Et & Ct & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).

assert(PlaceT:bank_placement t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->gas_cell z ev i=gas_cell t ev i).
{ intros i I;unfold gas_cell;apply Post;unfold return_observed;right.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite <-!K by auto;apply Place. }
assert(High:forall a,return_band ev rec l a ->memory t a=memory s a).
{ intros a Small;transitivity(memory u a).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
exact(discard_push_return_band u t _ ev rec l r Mu Fr (proj1 Iu) Gap Bu PlaceT Push Flow a Small).
- unfold return_band in Small;apply Scratch;[lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;refine(full_globals_sound k _ (preserves_key_sound k 8)(message_result_push p) _ u t _ (proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(return_packet_frame bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp top Before After
(proj1(proj1 Ix)) Et _ _ Old (return_band_back s t z ev rec l Fr Pz Slot (fun a W=>Post a(or_introl W)) High) G).
- destruct Step as[Ptr Hb Al Span BG TG Du Bu0 W].
constructor;[exact Ptr|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact Hb|exact Al|exact Span|
rewrite K by(cbn;tauto);exact BG|rewrite K by(cbn;tauto);exact TG|congruence|congruence|].
intros a A;rewrite Keep;[now apply W|change(w2n hp<=w2n top<=scratchStart)in Span;lia].
- intros k I;rewrite K;[now apply Saved|destruct I as[<-|I];[now left|right;apply in_or_app;now right]].
Qed.
End Qz28a2.

Module Qz28a3.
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
Import Qz21b2 Qz2301 Qz21b0 Qz1f41 Qz22fc Qz22ff Qz1f4e Qzd62 Qzefc Qzf0a Qz1 Qz120d Qz2bc Qze5 Qz1b09 Qzd8a Qz11f8 Qzd57 Qz1ad0 Qz17 Qz47f Qz1af8 Qz1b90 Qz5 Qze1d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Section Result.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis BL:w2n bs+80<=w2n log.
Hypothesis LT:w2n log+journal_bytes<=w2n tx.

Lemma failed_layout_before_result (s u a c:state 64 F) child parent:
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
mapped u ->has_word u(strlit "child")child ->frame_record parent ->active_child c parent ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->Layout u ->
evaluate(rollback_child_call,u)=(None,a) ->evaluate(failed_accounting,a)=(None,c) ->
Layout a /\Layout c.
Proof.
intros Joint Ch M Name Fr Ac View Cu Roll Account.
injection View as Mem Dom Be.
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
assert(Act:active_child a parent).
{ unfold active_child;rewrite <-(failed_accounting_key a c None _ (proj1 Ma) Account);exact Ac. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(access_layout_call start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a child bound x y M Name Fc Ru (child_message_links_frame s u child msg Mem Links) Roll Cu)as Ca.
pose proof(storage_failed_accounting start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
a c parent Ma Act Fr Account Ca)as Cc.
exact(conj Ca Cc).
Qed.

Lemma success_layout_before_result (u c:state 64 F) child parent previous:
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo ->
Layout u ->evaluate(incorporate_success_call,u)=(None,c) ->
Layout c \/parked_cache_overlap u parent msg.
Proof.
intros M Fr Above Ch Ix Chain Pk Logs Floor (Ready & Safe) Lu Succ.
destruct(classic(parked_cache_overlap u parent msg))as[Bad|Clear];[now right|left].
pose proof(proj1(proj1 Ix))as A.
refine(storage_success start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb
M Fr Above Ch Ix Chain Pk Logs Floor LT _ Succ).
refine(packet_storage_meet start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb Lu (Safe parent A) _).
intros ws item Placed Loc Prefix b len q k Alloc Seg;apply NNPP;intro Bad;apply Clear.
assert(High:w2n msg+176<=w2n b).
{ destruct Chain as(owns & _ & Del).
destruct Alloc as[D|V];[exact(proj2(Del parent previous (or_introl eq_refl) b len D))|].
destruct V as(l & cap & Slot & Data & Size & Small & Heap & _).
exact(proj1(Ready parent A l b cap Slot Data Size Small Heap)). }
exists ws,item,b,len,q,k;refine(conj (proj1 Prefix)(conj Alloc(conj Seg(conj High(conj _ Bad))))).
destruct(Loc q k Seg)as[(_ & End)|OK];[|exact OK].
pose proof Prefix as(_ & _ & _ & hp & os & fs & wm & (_ & _ & _ & BT & TF & FM & _) & _).
exfalso;apply Bad;right;lia.
Qed.
End Result.
End Qz28a3.

Module Qz28a4.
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
Import Qz22fb Qz1eef Qz1cba Qz1ef2 Qz1cc4 Qz1d6e Qz1f41 Qzd62 Qzefc Qzf0a Qz47e Qz3 Qz2a5 Qz1 Qzf16 Qz1a85 Qze5 Qzd57 Qz17 Qz47f Qz1c2f Qz10 Qz5 Qzc Qz162.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Section Storage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma rollback_cache_rows (s t:state 64 F) child bound account storage ws item L:
let Rows:=fun x=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Rows s ->live_cache t ws item /\Rows t.
Proof.
intros Rows M Ch Fr Access Links Call C R0.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

assert(Entry:cache_prefix en ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ exact(cache_frame_eq s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C). }
pose proof(child_access_rows_frame s en bound child account storage eq_refl Access)as Ra.
assert(R1:Rows en)by exact(rows_frame_step s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl R0).
split.
2:{ refine(rows_frame_step last (set_locals(locals s)last) bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl _).
exact(access_rollback_rows en last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
child bound account storage ret M After R1 Name Fr Ra Links Body). }
apply(live_cache_same last (set_locals(locals s)last) ws item);try reflexivity.
pose (O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof(cache_owns en ws item kb bs pl rows n bo arr tx log builder msg fence first Entry)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(source_work_total statement_steps (function_body guestFn_rollback_child_access)en)as(k & Debit).
destruct(owned_access_rollback en last bs tx msg fence first O child bound account storage ret k M Name Fr Ra Links Tables BsR TxR MsgR Body Debit)
as(_ & Own & Keep & _).
assert(Keys:forall key,FLOOKUP(globals last)key=FLOOKUP(globals en)key).
{ intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ en last _ (proj1 M) Body);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(proj1 Entry)as(hp & H & A & Cap & Low & R).
exists hp;split;[unfold heap_ptr_at;rewrite Keys;exact H|].
refine(conj A(conj Cap(conj Low(cache_regions_frame en last hp hp ws item R (N.le_refl _) (Keys _) D B _)))).
intros b len a Seg;exact(Keep b len a(or_intror Seg)).

Qed.
End Storage.
End Qz28a4.

Module Qz28a5.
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
Import Qz21b1 Qz21b3 Qz2896 Qz2890 Qz2089 Qz2895 Qz28a4 Qz24f4 Qz1f41 Qzd62 Qzefc Qzf0a Qz1 Qz120d Qz2016 Qz46 Qze5 Qz1b09 Qzd8a Qz11f8 Qzd57 Qz17 Qzed4 Qz47f Qz5 Qz162.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Section Result.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis BL:w2n bs+80<=w2n log.
Hypothesis LT:w2n log+journal_bytes<=w2n tx.

Let Good:=fun s:state 64 F=>log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo.

Lemma refund_packet (u a c:state 64 F) parent previous:
frame_record parent ->scratchStart<=w2n previous ->full_packet u parent previous ->
(forall p,scratchStart<=w2n p ->memory a p=memory u p) ->
mapped a ->active_child a parent ->evaluate(failed_accounting,a)=(None,c) ->
Layout a ->Good a ->Good c.
Proof.
intros Fr Low Full High M A Account (ws & item & L & _ & _ & _ & _ & (Cache & _) & _) Ga.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (l & _ & _ & _ & Slot & _) & _).
assert(K:forall p,packet_header_band parent previous p ->memory c p=memory a p).
{ intros p W;apply(failed_accounting_frame a c parent None (proj1 M) A Account).
intros i I E;unfold packet_header_band in W;apply(f_equal w2n)in E;cbn in I;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Head:headers_back a c parent).
{ refine(return_band_back a c u parent previous l Fr Full Slot _ _).
- intros p W;rewrite K by exact W;rewrite High by(unfold packet_header_band in W;lia);reflexivity.
- intros p W;apply K;unfold return_band in W;unfold packet_header_band;lia. }
pose proof Cache as(hp & H & Al & Max & _).
pose proof(failed_accounting_key a c None)as Key.
assert(Keys:forall k,FLOOKUP(globals c)k=FLOOKUP(globals a)k)by(intro k;exact(Key k (proj1 M) Account)).
destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
refine(return_packet_frame bs pl rows n bo arr tx log buf address msg fence first lo a c parent hp hp BL LT A _ _ (fun k _=>Keys k)
(ex_intro _ ws(ex_intro _ item Cache)) Head Ga).
- unfold active_child;rewrite Keys;exact A.
- constructor;[exact H|unfold heap_ptr_at;rewrite Keys;exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys|apply Keys|exact D|exact B|].
intros p Bound;apply(failed_accounting_frame a c parent None (proj1 M) A Account).
intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|change(w2n hp<=scratchStart)in Max;lia].
Qed.

Lemma rollback_packet (u a:state 64 F) child parent previous bound x y:
frame_record parent ->scratchStart<=w2n previous ->full_packet u parent previous ->
(forall p,scratchStart<=w2n p ->memory a p=memory u p) ->
mapped u ->has_word u(strlit "child")child ->frame_record child ->
child_access_rows u bound child x y ->child_message_links u child msg ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
active_child a parent ->evaluate(rollback_child_call,u)=(None,a) ->
Layout u ->Good u ->Good a.
Proof.
intros Fr Low Full High M Name Fc Ru Links Iu Aa Roll
(ws & item & L & _ & _ & _ & _ & C & _) ((Logs & Active) & Clear & Capacity).
pose proof(proj1(proj1 Iu))as A.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (l & _ & _ & _ & Slot & _) & _).
assert(Head:headers_back u a parent).
{ refine(return_band_back u a u parent previous l Fr Full Slot _ _).
- intros p W;symmetry;apply High;unfold packet_header_band in W;lia.
- intros p W;apply High;unfold return_band in W;lia. }
destruct Head as(Alloc & Header).
destruct(rollback_call_reserved u a bs pl rows n bo arr tx log builder msg fence first child bound x y
M Name Fc Ru Links Roll (proj1(proj1(proj2 Iu))))as(Pres & _).
destruct(packet_live_rows u u parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Active parent A))as(R & Rows & Sep).
destruct(rollback_cache_rows bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a child bound x y ws item R M Name Fc Ru Links Roll C Rows)as(Cache & RowsA).
assert(Id:forall e,active_child a e ->e=parent).
{ intros e Ae;unfold active_child in Ae,Aa;rewrite Aa in Ae;now injection Ae. }
split;[split|split];intros e Ae;rewrite(Id e Ae).
- intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1 & H2 & H3).
destruct(Logs parent A v d c H1 H2 H3 Small Heap)as(Floor & owns & Rt & O).
exact(conj Floor(ex_intro _ owns(conj(Pres owns Rt)O))).
- refine(packet_from_rows a parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo R RowsA _).
intros r I b len c k Hit;exact(Sep r I b len c k (Alloc b len Hit)).
- intros(w & q & b & len & c & k & Other & Hit & Rest).
destruct(live_cache_unique a ws item w q Cache Other)as(-> & ->).
apply(Clear parent A);exists ws,item,b,len,c,k;exact(conj (proj1 C)(conj(Alloc b len Hit)Rest)).
- intros v d S0 Data Size;destruct(Header v d 1 S0 Data Size)as(H1 & H2 & H3).
exact(Capacity parent A v d H1 H2 H3).
Qed.
End Result.
End Qz28a5.

Module Qz28a6.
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
Import Qz21b3 Qz28a5 Qz1f41 Qzd62 Qzefc Qzf0a Qzdb Qz1 Qz120d Qze5 Qz1b09 Qzd8a Qz113c Qz11f8 Qzd57 Qz1ad0 Qz17 Qz47f Qz10 Qz5 Qzc Qz1ad4 Qze1d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Section Result.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis BL:w2n bs+80<=w2n log.
Hypothesis LT:w2n log+journal_bytes<=w2n tx.

Let Good:=fun s:state 64 F=>log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo.

Lemma failed_packet_before_result (s u a c:state 64 F) child parent previous:
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
mapped u ->has_word u(strlit "child")child ->frame_record parent ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->gas_cell u parent 216=Word(n2w 0) ->full_packet u parent previous ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->Layout u ->Layout a ->
evaluate(rollback_child_call,u)=(None,a) ->evaluate(failed_accounting,a)=(None,c) ->
Good u ->Good c.
Proof.
intros Joint Ch M Name Fr Low Gap Parent Iu Buf Zero Full View Cu Ca Roll Account Gu.
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Iu Buf (or_introl Zero) View Roll W)as(_ & _ & Ia & _ & High & _).
injection View as Mem Dom Be.
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p)by(intros;rewrite Mem;now apply High).
refine(refund_packet start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a c parent previous Fr Low Full Keep (mapped_preserved _ _ _ _ Roll M) (proj1(proj1 Ia)) Account Ca _).
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
exact(rollback_packet start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a child parent previous bound x y Fr Low Full Keep M Name Fc Ru (child_message_links_frame s u child msg Mem Links)
Iu (proj1(proj1 Ia)) Roll Cu Gu).
Qed.
End Result.
End Qz28a6.

Module Qz28a7.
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
Import Qz1cba Qz21b1 Qz2089 Qz21b0 Qz22ff Qz1f4e Qz22fe Qzd62 Qzdb Qz2a5 Qz1 Qz2bc Qz2016 Qz1f52 Qze5 Qz1b09 Qz11f8 Qzd57 Qz260 Qz11fa Qz17 Qz1af8 Qz1b90 Qzdea Qz5 Qz67b Qz9fd Qz1ad8 Qz162.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition success_allocations {F}(s t:state 64 F) parent:Prop:=
forall hp,heap_ptr_at s hp ->forall b len,packet_allocations t parent b len ->
packet_allocations s parent b len \/w2n hp<=w2n b.

Theorem success_packet_rows {F}(start s t:state 64 F) child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain s bs tx msg fence first [(parent,previous)] ->full_packet s parent previous ->
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first ->log_above s parent fence ->
w2n log+journal_bytes<=w2n tx ->
packet_storage_layout start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(incorporate_success_call,s)=(None,t) ->
success_allocations s t parent ->
packet_live t t parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\
~parked_cache_overlap t parent msg.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After
(ws & item & L & Work & PW & Placed & Loc & Prefix & Gap & Rows & ItemAway & RowAway) E Growth.
pose proof Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
pose proof(protected_success_word s t child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Chain (or_introl eq_refl) Pk M Fr Above Ch Ix Logs Floor hp old fresh warm (conj Lay(proj2 Ix)) E)as Keep.
destruct(success_heap_growth s t hp M H A Max E)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(Keys:forall k,List.In k [strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(full_globals_sound k _ (preserves_key_sound k 12) _ _ s t _ (proj1 M) E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a)
by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,apart_from(packet_allocations s parent)r ->
forall b len a,instance_segments r b len ->contained_word b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold contained_word in Cell;split;[lia|].
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold segment_apart in Clear;lia. }
split.
- refine(packet_from_rows t parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
2:{ intros r Inner b len q k Hit Seg.
destruct(Growth hp H b len Hit)as[Old|New];[exact(RowAway r Inner b len q k Old Seg)|].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base & Width & Wide & Rep) & _).
right;pose proof(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide q k Seg)));lia. }
refine(success_rows_post s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L
Rows Lay After Dom Byte _ (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) _ Pt Al Span).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ intros a [[B|[T|[Msg|(r & b & len & I & S & W)]]]|J].
* apply Early;unfold contained_word in B;lia.
* apply Early;unfold contained_word in T;lia.
* apply LK;right;right;now left.
* apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base & Width & Wide & Rep) & _).
exact(Protected r (RowAway r Inner)b len a S W(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len S)))).
* apply Early;unfold contained_word in J;lia.
- intros(w & q & base0 & len0 & c & k & Other & Alloc & Seg0 & _ & _ & Bad).
pose proof Cache as(h & H0 & _ & _ & Low & C0).
assert(h=hp)by(unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0;auto);subst h.
assert(NewCache:live_cache t ws item).
{
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(cache_regions_frame s t hp top ws item C0 (proj1 Span) (Keys _ (or_introl eq_refl)) Dom Byte _).
intros b len a [(-> & ->)|Seg] Cell.
* pose proof Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
pose proof C0 as(_ & (_ & Slot) & _ & Earlier & _).
unfold gas_cell in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold contained_word in Cell;lia.
* exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(cache_regions_fit s hp ws item Low C0 b len(or_intror Seg))))).
}
destruct(live_cache_unique t ws item w q NewCache Other)as(-> & ->).
apply Bad;destruct(Growth hp H base0 len0 Alloc)as[Old|New];[exact(ItemAway base0 len0 c k Old Seg0)|].
right;pose proof(proj2(proj2(cache_regions_fit s hp ws item Low C0 c k(or_intror Seg0))));lia.
Qed.
End Qz28a7.

Module Qz28a8.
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
Import Qz258b Qz21b3 Qz2301 Qz28a7 Qz24f7 Qz1f41 Qz22ff Qz1f4e Qzd62 Qz1 Qz2bc Qze5 Qz1b09 Qzd8a Qz11f8 Qzd57 Qz17 Qz1af8 Qz1b90 Qz5 Qz162.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem success_headers_loss (start u c:S) child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(incorporate_success_call,u)=(None,c) ->active_child c parent ->Good u ->~Good c ->
exists hp,heap_ptr_at u hp /\~destruct_headers u c bs tx msg fence first parent hp.
Proof.
intros builder Good BL LT M Fr Above Ch Ix Chain Pk Logs Floor Lu Succ Et Old Lost.
pose proof(proj1(proj1 Ix))as A.
pose proof Old as((Ready & Safe) & Away & Capacity).
pose proof(Away parent A)as Clear.
assert(Layout:packet_storage_layout start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb).
{
refine(packet_storage_meet start u parent bs pl rows n bo arr tx log buf address msg fence first lo kb Lu (Safe parent A) _).
intros ws item Placed Loc Prefix b len q k Alloc Seg;apply NNPP;intro Bad;apply Clear.
assert(High:w2n msg+176<=w2n b).
{ destruct Chain as(owns & _ & Del).
destruct Alloc as[D|V];[exact(proj2(Del parent previous (or_introl eq_refl) b len D))|].
destruct V as(l & cap & Slot & Data & Size & Small & Heap & _).
exact(proj1(Ready parent A l b cap Slot Data Size Small Heap)). }
exists ws,item,b,len,q,k;refine(conj (proj1 Prefix)(conj Alloc(conj Seg(conj High(conj _ Bad))))).
destruct(Loc q k Seg)as[(_ & End)|OK];[|exact OK].
pose proof Prefix as(_ & _ & _ & hp & os & fs & wm & (_ & _ & _ & BT & TF & FM & _) & _).
exfalso;apply Bad;right;lia.
}
pose proof Lu as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & hp & _ & _ & _ & (H & _ & _ & _ & _ & _ & MF & FH & _) & _) & _).
exists hp;split;[exact H|].
intros(Del & Vector);apply Lost.
assert(Growth:success_allocations u c parent).
{ intros h Ptr b len Alloc.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct Alloc as[D|(l & cap & S0 & Data & Size & Small & Heap & Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Vector l b cap S0 Data Size Small)as[(P & B & C)|(New & _)];[left;right;exists l,cap;auto 8|now right]. }
destruct(success_packet_rows start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb
M Fr Above Ch Ix Chain Pk Logs Floor LT Layout Succ Growth)as(Live & Clean).
pose proof(proj1(success_reservations u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Chain (or_introl eq_refl) Pk M Fr Above Ch Ix Logs Floor Succ))as Pres.
assert(Id:forall e,active_child c e ->e=parent).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
split;[split|split];intros e Ae;rewrite(Id e Ae);[|exact Live|exact Clean|].
- intros l data cap Slot Data Size Small Heap.
destruct(Vector l data cap Slot Data Size Small)as[(A0 & B & C)|(New & _ & Own)].
+ destruct(Ready parent A l data cap A0 B C Small Heap)as(Fit & owns & T & O).
split;[exact Fit|exists owns;exact(conj(Pres owns T)O)].
+ split;[lia|exact Own].
- intros l data Slot Data Tiny.
destruct(Vector l data 1 Slot Data Tiny ltac:(change(dimword 64)with 18446744073709551616;lia))
as[(A0 & B & C)|(_ & Impossible & _)];[exact(Capacity parent A l data A0 B C)|lia].
Qed.
End Qz28a8.

Module Qz28a9.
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
Import Qz1b12 Qz1cba Qz21b3 Qz2896 Qz2890 Qz28a0 Qz2895 Qz28a1 Qz246c Qz24f2 Qz21af Qzd62 Qzdb Qz485 Qz2a5 Qz120c Qz120d Qz2be Qz46 Qze5 Qz1b09 Qz11f8 Qzd57 Qz7 Qz45f Qz17 Qz961 Qz487 Qz47f Qz1c50 Qz5 Qz13e9 Qz162 Qz1216.
Import Qz2891 Qz2894.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz21b1 Qz21b3 Qz2896 Qz2890 Qz2089 Qz2895 Qz28a4 Qz24f4 Qz1f41 Qzd62 Qzefc Qzf0a Qz1 Qz120d Qz2016 Qz46 Qze5 Qz1b09 Qzd8a Qz11f8 Qzd57 Qz17 Qzed4 Qz47f Qz5 Qz162.
Import Qz2893 Qz1f52 Qz289b Qz2892 Qz2bc Qz1ad8 Qz4b.
Import alignment.

Lemma refund_origin (u a c:S) parent previous:
frame_record parent ->scratchStart<=w2n previous ->full_packet u parent previous ->
(forall p,scratchStart<=w2n p ->memory a p=memory u p) ->
mapped a ->active_child a parent ->evaluate(failed_accounting,a)=(None,c) ->
headers_back u c parent.
Proof.
intros Fr Low Full High M A Account.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Full as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (l & _ & _ & _ & Slot & _) & _).
assert(K:forall p,packet_header_band parent previous p ->memory c p=memory a p).
{ intros p W;apply(failed_accounting_frame a c parent None (proj1 M) A Account).
intros i I E;unfold packet_header_band in W;apply(f_equal w2n)in E;cbn in I;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(return_band_back u c u parent previous l Fr Full Slot _ _).
- intros p W;rewrite K by exact W;rewrite High by(unfold packet_header_band in W;lia);reflexivity.
- intros p W;assert(B:packet_header_band parent previous p)by(unfold return_band in W;unfold packet_header_band;lia).
rewrite K by exact B;apply High;unfold packet_header_band in B;lia.
Qed.

Theorem result_headers (s t:S) p ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
return_view t ev rec ->headers_back s t ev.
Proof.
intros builder Q M Fr Low Gap Bank Ix Zero Run Flow (z & l & Pz & Slot & Place & Post).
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
assert(PlaceT:bank_placement t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->gas_cell z ev i=gas_cell t ev i).
{ intros i I;unfold gas_cell;apply Post;unfold return_observed;right.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite <-!K by auto;apply Place. }
assert(High:forall a,return_band ev rec l a ->memory t a=memory s a).
{ intros a Small;transitivity(memory u a).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
exact(discard_push_return_band u t _ ev rec l r Mu Fr (proj1 Iu) Gap Bu PlaceT Push Flow a Small).
- unfold return_band in Small;apply Scratch;[lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(return_band_back s t z ev rec l Fr Pz Slot (fun a W=>Post a(or_introl W)) High).
Qed.

Lemma success_origin (s t:S) parent prec hp0 child:
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->has_word s(strlit "child")child ->
heap_ptr_at s hp0 ->w2n hp0<=w2n heap_limit ->aligned 3 hp0 ->full_packet s parent prec ->
evaluate(incorporate_success_call,s)=(None,t) ->return_origin s t parent hp0.
Proof.
intros M Fr Gap E Ch H Lim Al Full Run.
destruct(success_heap_growth s t hp0 M H Al Lim Run)as(top & P & _).
exact(collection_progress s t parent hp0 top P (return_collection s t parent prec hp0 child M Fr Gap E Ch H Lim Al Full Run)).
Qed.
End Qz28a9.

Module Qz28aa.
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
Import Qz25bd Qz1a55 Qz204f Qz1a6b Qz28a2 Qz25cb Qz2894 Qz246c Qz1f4e Qz13e7 Qz2be Qz2bc Qz150 Qz2e3 Qz1208 Qz47a Qz487 Qz1af8 Qz50 Qz13e8 Qze5f Qz1197.
Import Qz28a3 Qz21af Qz21b2 Qz21b0.
Import Qz28a6 Qz1f53.
Import Qz28a8 Qz2892 Qz289b Qz162.
Import Qz25be Qz1cba.
Import Qz21b3 Qz28a5 Qz1f41 Qzd62 Qzefc Qzf0a Qzdb Qz1 Qz120d Qze5 Qz1b09 Qzd8a Qz113c Qz11f8 Qzd57 Qz1ad0 Qz17 Qz47f Qz5 Qz1ad4 Qze1d.
Import Qz2893 Qz28a9 Qz1f52 Qz1b0a Qz1b90 Qz10 Qzc Qz2895.
Import Qz289d Qz1a59 Qz24f3 Qz289c.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma allocations_same (u s:S) parent b len:
memory s=memory u ->packet_allocations u parent b len ->packet_allocations s parent b len.
Proof. unfold packet_allocations,relocated_segment,gas_cell;intros E;now rewrite E. Qed.

Theorem accounting_origin (start head x s u v:S) child rec parent previous kind message rest p o cell dir floor packet stop hp:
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
heap_ptr_at s hp ->backed_origin s v parent hp bs tx msg fence first.
Proof.
intros builder G Bx Chain Prot Before After M Gs (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _) Act Cur (Pa & Pr & Ki & Ms) Ahead Pl Bo Frame Ch Which Arm Flow ViewEnd Hp.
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
- destruct(failed_arm_result_entry s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
intros b len Alloc.
pose proof(proj1(result_headers c v failed_message_result parent previous o bs pl rows n bo arr tx log buf msg fence first
(or_introl eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd) b len Alloc)as AtC.
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu (or_introl Zero) View Roll W)as(_ & _ & Ia & _ & High & _).
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p)by(intros;rewrite Mem;now apply High).
left;apply(allocations_same u s parent b len (eq_sym Mem)).
exact(proj1(refund_origin u a c parent previous Fr Low Pu Keep (mapped_preserved _ _ _ _ Roll Mu)
(proj1(proj1 Ia)) Account) b len AtC).
- destruct(returned_arm_result_entry head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).
intros b len Alloc.
pose proof(proj1(result_headers c v cleanup_result parent previous o bs pl rows n bo arr tx log buf msg fence first
(or_intror eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd) b len Alloc)as AtC.
destruct(proj1(proj1(proj2 Iu)))as(h & _ & _ & _ & Ptr & Al & Max & _).
assert(Hu:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite Keys by(right;now left);exact Hp).
unfold heap_ptr_at in Ptr,Hu;rewrite Hu in Ptr;injection Ptr as <-.
assert(R:backed_origin u c parent hp bs tx msg fence first).
{ apply back_origin.
- exact(success_origin u c parent previous hp child Mu Fr Above (proj1(proj1 Iu)) Ch Hu Max Al Pu Succ).
- exact(merge_reservation u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Succ). }
destruct(result_saved bs pl rows n bo arr tx log builder msg fence first c v cleanup_result parent previous o
(or_intror eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow)as(_ & _ & _ & Pass & _).
destruct(back_suffix u c v parent hp bs tx msg fence first R Pass b len AtC)
as[Old|New];[left|now right].
exact(allocations_same u s parent b len (eq_sym Mem) Old).
Qed.
End Return.
End Qz28aa.

Module Qz28ab.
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
Import Qz1cba Qz25bd Qz24fc Qz2463 Qz1f53 Qz21b1 Qz1a55 Qz21b0 Qz245e Qz2014 Qz2468 Qz1f4f Qz1a6b Qz25cb Qz245d Qz246c Qz24f2 Qz2304 Qz24ff Qz244b Qz1f4e Qz25bf Qz13e7 Qzd62 Qzdb Qz46 Qz1b09 Qzd8a Qz11f8 Qz17 Qz1208 Qz47a Qz1af8 Qz50 Qz40a Qz13e8 Qz1b90 Qzf0b Qz5 Qze5f Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
(* Recovery may rewrite the child record. The saved parent's log and
   deletion headers are above the previous continuation, hence untouched. *)
Lemma creation_suspended (x en mid u:S) child rec parent previous message rest msg:
return_parent x en child rec parent previous (n2w 2) message rest ->
suspended_clear x msg ->epilogue_protected x en ->
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory en a) ->
state_frame u=state_frame(switch_parent mid parent previous) ->
(exists ws item,live_cache x ws item /\live_cache mid ws item) ->
active_child u parent ->full_packet u parent previous ->
~parked_cache_overlap u parent msg /\log_capacity_ok u.
Proof.
intros (Chain & _ & _ & Child & Base & R & Gap & (Floor & Roof & _) & Top & _)
Clear (Keep & _) Deposit Frame (ws & item & Old & New) Active
(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _).
enough(Safe:(parked_cache_overlap u parent msg \/ ~log_capacity_ok u) ->False).
{ split;[intro O;apply Safe;now left|apply NNPP;intro N;apply Safe;now right]. }
intros Bad;refine(Clear rec parent _ _).
{ exists child,rec,((parent,previous)::rest);split;[exact Chain|now left]. }
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->gas_cell u p i=gas_cell x p i).
{ intros p i H Bound;unfold gas_cell;rewrite(f_equal (@memory _ _) Frame:memory u=memory mid).
assert(BoundA:w2n previous<=w2n(p+n2w i)%w)
by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Deposit by(first[apply recovery_away;[exact Child|right;lia]|lia]).
apply Keep;change(w2n heap_limit)with scratchStart;lia. }
assert(Slot:gas_cell x parent 88=panSem.Word l)by(rewrite <-High by lia;exact L).
destruct Bad as[(w & q & b & len & c & j & Live & Alloc & Rest)|Tiny].
- left;pose proof(switched_cache_identity mid mid u parent previous ws item w q eq_refl Frame New Live)as Eq;subst q.
exists ws,item,b,len,c,j;split;[exact Old|split;[|exact Rest]].
destruct Alloc as[T|(l' & z & P & Data & Cap & Small & Heap & ->)].
+ left;refine(relocated_back_five x u parent tab b len (eq_trans (eq_sym (High parent 136 ltac:(lia) ltac:(lia))) Tab) _ _ T).
* apply(High parent 136);lia.
* intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
+ rewrite L in P;injection P as <-.
right;exists l,z;rewrite <-High by lia;rewrite <-High by lia;rewrite <-High by lia;auto 8.
- right;exists l;split;[exact Slot|].
rewrite <-High by lia;apply NNPP;intro Wide;apply Tiny.
intros e Ev g d P Data;unfold active_child in Active,Ev;rewrite Active in Ev;injection Ev as <-.
rewrite L in P;injection P as <-;exact Wide.
Qed.

Definition creation_success_ready (head x:S) bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent prev:Prop:=
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
G x /\indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first /\
return_bank x parent prev /\reserved_chain x bs tx msg fence first [(parent,prev)] /\
full_packet x parent prev /\parent_log_owned x parent bs pl rows n bo arr tx log builder msg fence first /\
log_above x parent fence /\reserved_log x bs tx msg fence first parent /\
~parked_cache_overlap x parent msg /\log_capacity_ok x.

Lemma creation_success_parent (start before s mid x:S) head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start before ->
epilogue_protected before s ->suspended_clear before msg ->
(exists ws item,live_cache before ws item /\live_cache s ws item) ->
(exists ws item,live_cache s ws item /\live_cache mid ws item) ->
mapped s ->mapped mid ->G mid ->setter_child mid child rec bs tx msg ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory s a) ->
setter_words s mid bs tx msg fence first ->
(forall low,allocated_through low(globals s) ->allocated_through low(globals mid)) ->
state_frame x=state_frame(switch_parent mid parent prev) ->
saved_exit s x parent prev bs tx msg fence first ->
creation_success_ready head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent prev.
Proof.
intros G builder Bx Prot Safe (ws & item & Old & New) (w & q & Now & Post) M Mid Gm (St & Bm & Links & Reads)
Parked Return High LowCells Grow X Ix0.
destruct(live_cache_unique s ws item w q New Now)as(-> & ->).
pose proof Return as Target.
pose proof(switched_return_bank start before s s child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
Bx (proj1 Return) Prot eq_refl (proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Return)))))))))as Bank.
assert(Domain:memaddrs mid=memaddrs s)by now rewrite(proj2 M),(proj2 Mid).
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(recovery_away child a Fc(or_intror L)))).

pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St Bm Links)as Jm.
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
assert(Gx:G x).
{ eapply beacon_heap_transfer;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
assert(GrowX:forall low,allocated_through low(globals s) ->allocated_through low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(creation_packet s x bs tx msg fence first parent prev Fr (eq_trans Dom Domain) GrowX
(proj1(proj2(proj2(proj2 Ix0)))) Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns & Rt & Seg);destruct(Seg parent prev (or_introl eq_refl)b len Rel)as(O & Lb);exact(LowCells owns Rt b len O Lb a C)))
as(Cx & Px & Lx).
pose proof Tables as(h & os & fs & warm & _ & _ & Lim & _ & _ & FM & MF & FH & _).
change(w2n h<=scratchStart)in Lim.
destruct(reserved_log_facts x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia) Lx)as(Own & Fl).
refine(conj Gx(conj Ix(conj Rx(conj Cx(conj Px(conj Own(conj Fl(conj Lx _)))))))).
exact(creation_suspended before s mid x child rec parent prev message rest msg Target Safe Prot High X
(ex_intro _ ws(ex_intro _ item(conj Old Post))) (proj1 Ix0) Px).
Qed.
End Qz28ab.

Module Qz28ac.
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
Import Qz1b12 Qz2329 Qz28ab Qz2896 Qz2893 Qz2891 Qz28a9 Qz2895 Qz28a1 Qz2894 Qz246c Qz24f2 Qz1f4d Qz1f4e Qzd62 Qzdb Qz485 Qz1 Qz120d Qz488 Qz2bc Qz46 Qze5 Qzd8a Qz11f8 Qz17 Qzef9 Qz5 Qz1ad9 Qz2328 Qz162 Qz1b90 Qz1af8 Qz21b3 Qz1911 Qz1a55 Qz1b09.
Import Qz289d Qz1a59 Qz289c Qz24fa Qz2307 Qz2308 Qz21e4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_result_headers (s t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
return_view t ev rec ->headers_back s t ev.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow (v & l & Pz & Slot & Place & Post).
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
exact(return_band_back s t v ev rec l Fr Pz Slot (fun a Q=>Post a(or_introl Q)) High).
Qed.

Theorem creation_success_origin (head u v:S) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop hp:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
return_bank u parent previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(successful_create_result,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
return_view v parent previous ->heap_ptr_at u hp ->backed_origin u v parent hp bs tx msg fence first.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok ViewEnd Hhp.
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
destruct(proj1(proj1(proj2 Iu)))as(h & _ & _ & _ & Ptr & Al & Max & _).
unfold heap_ptr_at in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as <-.
intros b len Alloc.
destruct(creation_result c v parent previous o bs tx msg fence first Mc
Fr (proj1 Ic) Low Gap Bc (tables_room bs pl rows n bo arr tx log builder msg fence first c (proj1(proj1(proj2 Ic)))) Tail Ok)
as(((_ & _ & _ & Pass & _) & _) & _).
refine(back_suffix u c v parent hp bs tx msg fence first _ Pass b len _).
- apply back_origin.
+ exact(success_origin u c parent previous hp child Mu Fr Above (proj1(proj1 Iu)) Ch Hhp Max Al Pu Succ).
+ exact(merge_reservation u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu Succ).
- exact(proj1(creation_result_headers c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok ViewEnd) b len Alloc).
Qed.
End Qz28ac.

Module Qz28ad.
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
Import Qz1219 Qz2762 Qz24fc Qz2469 Qz1979 Qz2763 Qz252f Qz2767 Qz1a55 Qz245e Qz2014 Qz242d Qz2468 Qz1f4f Qz245d Qz246c Qz24f2 Qz2304 Qz13e7 Qzd62 Qzdb Qz3 Qz34d Qz436 Qz46 Qzd8a Qz11f8 Qzd57 Qz17 Qz1208 Qz47a Qzdfe Qz60f Qz7e Qz50 Qz40a Qz13e8 Qzf0b Qz5 Qze5f Qz1d Qz2cd Qz2d4 Qz1830.
Import Qz2893 Qz2894 Qz289f Qz28aa Qz2890 Qz2247 Qz162 Qze5 Qz488 Qz151 Qz4b.
Import Qz28ac.
Import Qz289d Qz1a59.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_finish_origin input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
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
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
return_view z parent prev ->forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->backed_origin s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
destruct(normal_switch_credit input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)
as(mid & u & last & ChildPay & _ & LowCells & Domain & Grow & Gm & Lm & (St & Bm & Links & Reads) & Zero & Mid &
Records & Replay & High & Keys & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(recovery_away child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Zero. }
intros LastView hp Hp Cap0.
assert(Vlast:return_view last parent prev).
{ refine(view_back last z parent prev _ LastView).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
intros base0 length0 Alloc0.
refine(back_suffix s last z parent hp bs tx msg fence first _ (preserve_reservations_frame last z _ _ _ _ _ (eq_sym End)) base0 length0 (allocations_same z last parent base0 length0 (f_equal memory End) Alloc0)).
refine(creation_dispatch_origin s u last s result parent prev child ew hp bs tx msg fence first Um (proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch Vlast _).
intros p0 x y o Eq Name Which Seen Arm Ok V.
destruct Which as[(Ne & _)|(_ & ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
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
assert(Gx:G x).
{ eapply beacon_heap_transfer;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(saved_exit_frame s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,allocated_through low(globals s) ->allocated_through low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(creation_packet s x bs tx msg fence first parent prev Fr (eq_trans Dom Domain) GrowX
(proj1(proj2(proj2(proj2 Ix0)))) Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns & Rt & Seg);destruct(Seg parent prev (or_introl eq_refl)b len Rel)as(O & Lb);exact(LowCells owns Rt b len O Lb a C)))
as(Cx & Px & Lx).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & _ & _ & FM & _).
destruct(reserved_log_facts x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia) Lx)as(Own & Fl).
destruct(GrowX (w2n hp)(ex_intro _ hp(conj Hp(conj (N.le_refl _) Cap0))))as(h0 & Ptr & Bound & _).
intros b len Alloc.
destruct(creation_success_origin head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h0
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok V Ptr b len Alloc)as[Old|(New & Safe)];[left|right;split;[lia|exact Safe]].
refine(proj1(packet_header_band_back s x parent prev Fr Px _) b len Old).
intros a W;rewrite MemX;apply Hi;unfold packet_header_band in W;lia.
Qed.
End Qz28ad.

Module Qz28ae.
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
Import Qz2752 Qz2753 Qz245d Qz24f4 Qz246c Qz24f2 Qzd62 Qzf0a Qz47e Qzdb Qz3 Qz485 Qz1ac8 Qz1 Qz120d Qz46 Qze5 Qzd8a Qz113c Qz11f8 Qz1ad0 Qz17 Qz47f Qz10 Qz5 Qzc Qz2cd Qz2d4 Qz479 Qz1ad4 Qz1216.
Import Qz28a9 Qz2894 Qz2890 Qz2896 Qz1b09 Qz2895.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Theorem failed_creation_arm_headers (s u t pre:state 64 HostMemory.HostMemory) child parent previous r bs pl rows n bo arr tx log buf msg fence first:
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
full_packet pre parent previous ->
(forall a,packet_header_band parent previous a ->memory u a=memory pre a) ->
return_view t parent previous ->headers_back pre t parent.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow Above Full Prev EndView.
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

pose proof(result_headers c t failed_message_result parent previous r bs pl rows n bo arr tx log buf msg fence first
(or_introl eq_refl) Mc Fr Low Gap Bc Ic FC End Flow EndView)as(Alloc & Cells).
assert(H:forall p,packet_header_band parent previous p ->memory c p=memory pre p).
{ intros p Band;rewrite Word,Prev by(unfold packet_header_band in Band|-*;try lia;try exact Band;
intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
pose proof Full as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (l & _ & _ & _ & Slot & _) & _).
destruct(return_band_back pre c pre parent previous l Fr Full Slot
(fun p Band=>eq_sym(H p Band)) ltac:(intros p Band;apply H;unfold return_band in Band;unfold packet_header_band;lia))as(A0 & C0).
split;[intros base0 len I;exact(A0 base0 len (Alloc base0 len I))|].
intros v d cap T1 T2 T3;destruct(Cells v d cap T1 T2 T3)as(E1 & E2 & E3);exact(C0 v d cap E1 E2 E3).
Qed.
End Qz28ae.

Module Qz28af.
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
Import Qz24f5 Qz2469 Qz2754 Qz2756 Qz275d Qz245e Qz2014 Qz2468 Qz1a6b Qz245d Qz246c Qz24f2 Qz2304 Qzd62 Qzdb Qz46 Qzd8a Qz113c Qz11f8 Qz1ad0 Qz17 Qz1208 Qz47a Qzef9 Qz50 Qzf0b Qz5 Qz2cd Qz2d4 Qz1197.
Import Qz2893 Qz2894 Qz289f Qz28aa Qz2890 Qz2247 Qz162 Qze5 Qz488 Qz151 Qz4b.
Import Qz28ae.
Import Qz289d Qz1a59.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem failed_creation_origin (before s z head:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:
mapped s ->return_bank s parent prev ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
metered_transition head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_view z parent prev ->forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->backed_origin s z parent hp bs tx msg fence first.
Proof.
intros M Bank (Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & _ & Pk & _)
(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink) Flow
(en & mid & Path & Frame & K & Ch & Ms & Pre & Le & Ge & Failed) Fail.
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
destruct(Failed Fail)as(ChildPay & Gm & Protection & Records & Flag & Pres & Replay & u & last & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
pose proof(recovery_from_frame s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep & Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a H(recovery_away child a Fc(or_intror L)))).
assert(St:startup_stack mid child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(recovery_stack s mid child child Safe Fc (or_introl eq_refl) Pl). }
set(builder:=BuilderKeyBuffer buf)in *.
destruct(replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay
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
assert(Mid:mapped mid)by(exact(mapped_preserved _ _ _ _ Pre ltac:(change(mapped(state_frame en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160<>panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Flag. }
intros LastView hp Hp Cap0.
assert(Vlast:return_view last parent prev).
{ refine(view_back last z parent prev _ LastView).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
intros base0 length0 Alloc0.
refine(back_suffix s last z parent hp bs tx msg fence first _ (preserve_reservations_frame last z _ _ _ _ _ (eq_sym End)) base0 length0 (allocations_same z last parent base0 length0 (f_equal memory End) Alloc0)).
refine(creation_dispatch_origin s u last s result parent prev child ew hp bs tx msg fence first Um (proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch Vlast _).
intros p0 x y o Eq Name Which Seen Arm Ok V.
destruct Which as[(_ & ->)|(Ze & _)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:placed_frame_buffer x parent).
{ apply(buffer_fields_transfer mid x parent);[rewrite(f_equal (@globals _ _)X:globals x=globals(switch_parent mid parent prev));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr (or_intror Above) Buf). }
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:gas_cell x parent 216=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal (@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal (@be _ _)X:be x=be mid);reflexivity. }
assert(H:forall a,packet_header_band parent prev a ->memory x a=memory s a).
{ intros a Band;rewrite MemX;apply Hi;unfold packet_header_band in Band;lia. }
intros b len Alloc;left.
exact(proj1(failed_creation_arm_headers mid x y s child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Above Pk H V) b len Alloc).
Qed.
End Qz28af.

Module Qz28b0.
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

Import Qz2890 Qz2891 Qz2be Qz46 Qze5 Qz2bf Qz2b8 Qzd8a Qz17 Qz7e Qz5 Qz11f1 Qz2b7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma copy_release_observed {F}(x s t:state 64 F) (ev rec:word 64) r:
mapped x ->frame_record ev ->active_child s ev ->
w2n rec+104<=w2n ev ->selected_output_range x scratchStart (w2n rec) ->
evaluate(cleanup_copy,x)=(None,s) ->evaluate(cleanup_release,s)=(r,t) ->
forall p,return_observed ev rec p ->memory t p=memory x p.
Proof.
intros Mx Fe Ev Gap Range Copy Run.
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

intros p H;unfold return_observed,packet_header_band in H;rewrite HK by lia;apply K;right;lia.
Qed.
End Qz28b0.

Module Qz28b1.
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
Import Qz2896 Qz2893 Qz2890 Qz28b0 Qz2895 Qz2894 Qz485 Qz2f5 Qz1 Qz352 Qz34d Qz151 Qz2be Qz2bc Qze5 Qzd8a Qz47d Qz17 Qz487 Qz47f Qz7e Qz5 Qz47c Qz11f1 Qz131.
Import Qz289d Qz1a59 Qz289e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma message_dispatch_origin (en s last origin:S) result parent prev kind hp bs tx msg fence first:
mapped s ->active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached Qz34d.finish_body en finish_dispatch s ->
frame_record parent ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->return_view last parent prev ->
(forall p v,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(None,v) ->selected_output_range v scratchStart(w2n prev)) ->
(forall p v o,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
return_view v parent prev ->backed_origin origin v parent hp bs tx msg fence first) ->
backed_origin origin last parent hp bs tx msg fence first.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch View Range Account.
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
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists p,(p=failed_message_arm \/p=returned_message_arm) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists failed_message_arm;now split;[left|].
- exists returned_message_arm;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
destruct(Transfer u (Some q) Pick Flow)as(p & Which & Arm).
exact(Account p u _ Which Arm Flow View).
- destruct(Transfer u None Pick (or_introl eq_refl))as(p & Which & Arm).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run). }
destruct Cases as[(_ & Release & rv & ->)|(E & _)];[|discriminate E].
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
pose proof(copy_release_observed u t last parent prev _ (mapped_preserved _ _ _ _ Pick M) Fr Ev Gap (Range p u Which Arm) Run Release)as Keep.
pose proof(Account p u None Which Arm (or_introl eq_refl) (view_back u last parent prev Keep View))as O.
destruct View as(z & l & Pz & Slot & Place & Post).
assert(B:headers_back u last parent).
{ refine(return_band_back u last z parent prev l Fr Pz Slot (fun a W=>Post a(or_introl W)) _).
intros a W;apply Keep;left;unfold return_band in W;unfold packet_header_band;lia. }
intros b len Alloc.
refine(back_suffix origin u last parent hp bs tx msg fence first O _ b len (proj1 B b len Alloc)).
refine(preserve_reservations_trans u t last _ _ _ _ _ _ (release_reservation _ _ _ _ _ t last parent _ (mapped_preserved _ _ _ _ Prefix M) Fr Ev Release)).
refine(copy_reservation _ _ _ _ _ u t parent prev Gap Fr (mapped_preserved _ _ _ _ Pick M) _ (Range p u Which Arm) Run).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qz28b1.

Module Qz28b2.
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
Import Qz25bd Qz2883 Qz28b1 Qz28aa Qz2893 Qz1a55 Qz204f Qz1a6b Qz2894 Qz2304 Qz34d Qzd57 Qz17 Qz2053 Qz5 Qz162.
Import Qz289d Qz1a59.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Theorem message_finish_origin (start head x en z:S) child rec parent prev kind message rest result cell dir floor packet stop hp:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
return_parent x en child rec parent prev kind message rest ->epilogue_protected x en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped en ->G en ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first en ->
kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
return_view z parent prev ->heap_ptr_at en hp ->backed_origin en z parent hp bs tx msg fence first.
Proof.
intros G Bx (Chain & Link & NZ & Child & Low & Gap & Ahead & Fr & Room & Act & Cur & LinkEn) H Before After M Ge Entry Other Pl Bo Run Flow View Hp.
assert(Ok:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)
as(u & last & Site & Ev & Rc & Ch & K & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Vlast:return_view last parent prev).
{ refine(view_back last z parent prev _ View).
intros;rewrite(f_equal memory End:memory last=memory z);reflexivity. }
assert(Orig:backed_origin en last parent hp bs tx msg fence first).
{ refine(message_dispatch_origin en u last en result parent prev kind hp bs tx msg fence first Mu Ev Rc K Other Site Fr Room Flow Dispatch Vlast _ _).
- intros p v Which Arm.
exact(finish_output_window head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm ViewArm.
exact(accounting_origin bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
hp Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm ViewArm Hp). }
intros b len Alloc;refine(back_suffix en last z parent hp bs tx msg fence first Orig (preserve_reservations_frame last z _ _ _ _ _ (eq_sym End)) b len _);exact(allocations_same z last parent b len (f_equal memory End) Alloc).
Qed.
End Return.
End Qz28b2.

Module Qz28b3.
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
Import Qz2751 Qz275e Qz2761 Qz275d Qz2769.
Import Qz21e4 Qz2469 Qz1979 Qz2768 Qz1a55 Qz245e Qz242d Qz1a6b Qz245d Qz246c Qz2304 Qz1f55 Qzdb Qz3 Qz34d Qz436 Qz46 Qzd8a Qzd57 Qz17 Qzdfe Qz60f Qz7e Qz5 Qz1d Qz2d4 Qz1830 Qz4b.
Import Qz28ad Qz28af Qz28b2 Qz25bd Qz204f Qz2893 Qz2894 Qz162.
Import Qz289d Qz1a59.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_selection_origin input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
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
banked_buffer_head start before ->epilogue_protected before s ->call_records before s tx msg ->preserves_reservations before s bs tx msg fence first ->
readable_target bs tx msg fence first before child ->gas_cell before child 112=panSem.Word message ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
return_view z parent prev ->forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->backed_origin s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow LastView hp Hp Cap.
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
refine(normal_finish_origin input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg) _ Parked Return Normal Room Pl Bo Flow LastView hp Hp Cap).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.

Theorem selected_finish_origin input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:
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
banked_buffer_head start before ->epilogue_protected before s ->call_records before s tx msg ->preserves_reservations before s bs tx msg fence first ->
(kind=n2w 2 ->readable_target bs tx msg fence first before child /\gas_cell before child 112=panSem.Word message) ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev kind message rest ->
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
evaluate(finish_body,s)=(Some result,z) ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start before ->
return_view z parent prev ->forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->backed_origin s z parent hp bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary View hp Hp Cap.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ refine(message_finish_origin bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start head before s z
child rec parent prev kind message rest result cell dir floor packet stop hp Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow View Hp).
destruct Parked as(J & e & r & p & pr & tag & m & Stack & Link & Fields).
pose proof Return as(_ & _ & _ & _ & _ & _ & _ & _ & _ & A & R & EnLink).
pose proof Stack as(Ev & Cur & _);unfold active_child in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite R in Cur;injection Cur as <-.
pose proof Link as(_ & _ & P16 & _);rewrite (proj1(proj2(proj2 EnLink))) in P16;injection P16 as <-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
destruct(classic(normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target & Msg).
exact(normal_selection_origin input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
Target Msg Parked Return Normal Room Pl Bo Flow View hp Hp Cap).
- pose proof Return as(Chain & _ & _ & _ & Lo & _).
destruct(epilogue_chain start before s child rec _ Bank Chain Lo Protection)as(Cs & Geo).
refine(failed_creation_origin before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M Room Parked Return Flow _ Fail View hp Hp Cap).
exact(metered_switch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qz28b3.

Module Qz28b4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2247 Qz2893 Qz1a6b Qz2304 Qz90 Qz1c99 Qz5 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Lemma epilogue_origin (start x en z:S) child rec parent prev kind message rest bs tx msg fence first hp:
reserved_full_head start x bs tx msg fence first ->
return_parent x en child rec parent prev kind message rest ->epilogue_protected x en ->
heap_ptr_at x hp ->w2n hp<=w2n heap_limit ->
(forall h,heap_ptr_at en h ->return_origin en z parent h) ->
return_origin x z parent hp.
Proof.
intros ((_ & X) & _) (Chain & _ & _ & _ & _ & _ & _ & Fr & _) (High & _ & _ & Floor) H Bound Origin.
destruct(X child rec _ Chain)as((l & _ & (_ & Tail & _) & _) & _).
destruct(Floor (w2n hp) (ex_intro _ hp(conj H(conj (N.le_refl _) Bound))))as(h & Ptr & Le & _).
intros b len Alloc;destruct(Origin h Ptr b len Alloc)as[Old|New];[left|right;lia].
refine(packet_headers_preserved x en parent prev Fr (Tail parent prev (or_introl eq_refl)) _ b len Old).
intros p _ W;exact(High p W).
Qed.
End Qz28b4.

Module Qz28b5.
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

Import Qz2098 Qz2741 Qz2216 Qz1979 Qz2097 Qz1a55 Qz1a6b Qz245d Qz2304 Qz1f55 Qzdb Qz454 Qz13d6 Qz34d Qz25f Qz250 Qz1c5 Qz1c6 Qzd57 Qzf Qz17 Qz13a3 Qz1911 Qz7e Qz50 Qz5 Qz2d4.
Import Qz44c.
Import Qz25bd Qz2894 Qz2893 Qz274c Qz2830 Qz2430 Qz1c99 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem ordered_cleanup (x y:S) hp j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->reserved_full_head start x bs tx msg fence first ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start y ->
readable_launcher bs tx msg fence first x ->ordered_head x ->heap_ptr_at x hp ->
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
return_view z p r ->return_origin x z p hp) ->ordered_head y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Old Heap Credit Run On Clean Site.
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
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->ordered_head y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
assert(View:return_view z p r).
{ refine(boundary_view start y z bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
Next _ p r (proj1 Exit) (proj1(proj2 Exit))).
destruct Suffix as[EndZ|(h & u & H & Catch & U)];[now left|right].
exists h,u;refine(conj _(conj H(conj Catch U))).
change(mapped(state_frame h));rewrite H;exact(mapped_preserved _ _ _ _ Call Me). }
exact(ordered_return start x en z y child rec p r tail bs tx msg fence first hp
Full (proj1(proj1 Next)) (proj1 Parent) Protection Read Old Heap Small (mapped_preserved _ _ _ _ Call Me) Suffix
Exit
(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow View)). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call (or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call (or_intror(ex_intro _ exn eq_refl)) _).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qz28b5.

Module Qz28b6.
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
Import Qz21e4 Qz25bd Qz274c Qz2313 Qz2532 Qz276a Qz276b Qz1979 Qz1a55 Qz2430 Qz1a6b Qz3 Qz436 Qz1c5 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Import Qz276c Qz28b3 Qz28b4 Qz28b5 Qz2830 Qz2216 Qz250 Qz1c6 Qzf Qz4b Qz162.
Import Qz289d Qz1a59.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem finish_order input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys frame_iteration (dec_clock pre) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G pre ->Live pre ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start pre ->
readable_launcher bs tx msg fence first pre ->
w2n msg+176<=scratchStart ->ordered_head pre ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start post ->
evaluate(frame_iteration,dec_clock pre)=(None,post) ->enters_loop frame_guard post=true ->
cleanup_step(dec_clock pre)post j ->ordered_head post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Old Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(finish_credit_ready input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).
destruct(proj1(proj1(proj1 Joint)))as(hp & o & f & w & Ptr & _ & Cap & _).
refine(ordered_cleanup start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post hp j
Mp Gp Lp Fit Small Before After Low Addr Bank (proj1 Sep) Next Ready Old Ptr Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
refine(epilogue_origin start pre en z child rec parent prev kind message rest bs tx msg fence first hp (proj1 Sep) Return Protection Ptr Cap _).
intros h H.
destruct(finish_credit_entry bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre (dec_clock pre) eq_refl Gp) Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready)) r p E)) Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address (w2n packet+96) mid ep (path_mapped _ _ _ _ Mp Site)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(call_records_trans pre mid en tx msg (call_records_frame pre mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
apply (forget_backing en z parent h bs tx msg fence first).
refine(selected_finish_origin input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys (reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H _).
2:{ destruct(proj1(proj1(proj1(proj1 Entry))))as(h0 & _ & _ & _ & H0 & _ & Limit & _);unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-;exact Limit. }
intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child (proj1 Chain))|].
apply NNPP;intro Bad;apply(creation_matches pre (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qz28b6.

Module Qz28b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qzc98 Qz2a0 Qz798 Qz1a47 Qz1991 Qzc85 Qzcdb Qz29f Qz29d Qz1c7 Qzdb Qz3 Qz2f5 Qz1 Qz9a6 Qzbf3 Qzbfa Qz516 Qz437 Qz160b Qz436 Qz46 Qz22 Qz1048 Qz31c Qz99a Qz1833 Qzbf9 Qzbd6 Qz182c Qzc69 Qz160d Qz99b Qz431 Qz7b2 Qz7b5 Qzbdb Qz891 Qzbe0 Qz400 Qz4be Qz4bf Qza Qzbd8 Qzbd7 Qz17 Qz2ff Qz60f Qz384 Qz1990 Qz1b Qz19d Qzd40 Qz7b7 Qz7e Qz40a Qzd2e Qz890 Qz5 Qzc26 Qzbfb Qzd30 Qzc27 Qzc1c Qzc1d Qzc28 Qzd2f Qz1d Qz162 Qz7c8 Qzc86 Qz8c Qzc95 Qz5f Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Definition input_floor_before {F}(start:state 64 F)(si:word 64):=
exists d hp,reached Qz1d.entry_call start input_call d /\heap_ptr_at d hp /\w2n hp<=w2n si.
Local Lemma setup_key_workspace input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached after_decode c p u ->tail_marker p=true ->
exists si pl fin key b,input_floor_before start si /\reached attempt_body b p u /\mapped b /\allocated_through(w2n fin)(globals b) /\
has_word b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_withdrawal_slice(memory b)pl /\decoded_tx_descriptors b pl fin /\guest_arenas b /\keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,gas_cell b si 48=Word(n2w n) /\n<1073741824 /\gas_cell b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Dec (path_mapped _ _ _ _ M At)) as Mc.
destruct(installed_decoder_descriptors input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=heap_next si(n2w 96))in *.
destruct(installed_decoder_hash_inputs input ctxt s0 k d c D At Dec) as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold heap_ptr_at in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold heap_ptr_at in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:allocated_through(w2n fin)(globals c)) by(exists fin;split;[exact Hfin|lia]).
destruct(setup_runs_payload_hash c u p si (w2n fin) Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh) as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(reached_keeps_key _ _ Post after_decode c payload_hash_call h (proj1 Mc) eq_refl Rh)) as Sh.
pose proof(main_hash_protects_decoded_words h t si root (heap_next root(n2w 32)) scratch Mh Heap Hi Sih Rth (eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(heap_next root(n2w 32)));lia) ltac:(rewrite Mem;apply(request_hash_heap_weaken _ _ fin);[lia|exact Layout]) Hash) as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(installed_decoder_reservation input ctxt s0 k d c D At Dec) as(base' & Hb' & hp' & G' & Span & _).
unfold heap_ptr_at in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(heap_ptr_at c hp') in G';unfold heap_ptr_at in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin) in Span.
assert(A:allocated_through (N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase) by exact(Qz437.declaration_base _ _ _ D).
destruct(decoded_hash_workspace start d c h t base M Base At Dec Rh Hash Hp) as(AtArena & Sponge & FrontSi & BaseCap).
destruct(installed_decoder_beneficiary input ctxt s0 k d c D At Dec) as(bb & PtrB & _ & _ & _ & Gap).
unfold heap_ptr_at in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite frame_slot_offset in Gap by(change(w2n heap_limit) with 2952790016 in BaseCap;change(dimword 64) with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n heap_limit) by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(heap_next_room si(n2w 96) ltac:(lia) ltac:(rewrite word_sub_w2n;[change(96<=w2n heap_limit-w2n si);lia|apply WORD_LS;lia])) as Space;
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Space;lia. }
assert(HsiT:has_word t(strlit "si")si)by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Sih).
pose proof(mapped_preserved _ _ _ _ Hash Mh)as Mt.
destruct(setup_forwards_verify_call _ t u p si(proj1 Mt) HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split.
{ exists d,base;split;[exact At|split;[exact Hp|lia]]. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(installed_withdrawal_inputs input ctxt s0 k d c base D At Dec Hp)as Slice;apply(withdrawal_slice_transfer (memory c)(memory b)pl Slice).
intros off [->| ->];rewrite MemB;apply Saved;rewrite frame_slot_offset by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(transport_decoded_descriptors c b pl fin fin Desc (N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold guest_arenas,arena_pointers in *;rewrite Gb;exact AtArena|split;[unfold keccak_scratch_layout in *;rewrite Gb;exact Sponge|split]].
+ destruct(installed_mpt_scratch start d input_call M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(run_keeps_key _ _ (proj1 mpt_scratch_checks)(input_call,d)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Dec)as DcOut.
pose proof(proj2(reached_keeps_key _ _(proj1 mpt_scratch_checks) after_decode c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(run_keeps_key _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+ destruct(installed_witness_count input ctxt s0 k d c base (strlit "st0")40 (or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(installed_witness_count input ctxt s0 k d c base (strlit "cd")56 (or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold gas_cell in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite frame_slot_offset;pose proof(w2n_lt fin);lia);auto.

Qed.

Local Lemma initialized_setup_key_workspace input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start initialized_attempt_tail u ->
exists si pl (fin bs:word 64),input_floor_before start si /\has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\memory u si=Word pl /\
w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n fin /\allocated_through(w2n fin)(globals u) /\allocated_withdrawal_slice(memory u)pl /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached Qz1d.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_key_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Digit & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Slice & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_workspace v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_block_above_floor z u _ Mz Fz Rz)as(bs & Bstate & Bfloor).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Base:sourceBase<=w2n si) by(assert(B0:sourceBase<=w2n sponge_frontier) by(vm_compute;discriminate || reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(withdrawal_slice_transfer (memory b)(memory u)pl Slice);intros off [->| ->];apply Keep;rewrite frame_slot_offset by lia;lia.
Qed.

Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import SourceSemantics.
Local Lemma prior_input_slot {F} (start:state 64 F) ds mark base goal t si:
unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=guest_table ->
reached Qz1d.entry_call start goal t ->has_word t(strlit "si")si ->
exists b,reached Qz1d.entry_call start base b /\has_word b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(recover_route _ _ _ _ _ _ U C Hit)as(b & R & Steps).
exists b;split;[exact R|];unfold has_word in Si|-*;rewrite <- (lexical_slot _ _ _ _ _ _ _ U Frame (path_code _ _ C _ _ R) Steps);exact Si.
Qed.
Theorem validation_input_floor input ctxt s0 k s si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start validation_site s ->has_word s(strlit "si")si ->input_floor_before start si.
Proof.
intros D start R S;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _ (proj1(proj2 count_validation_path)) eq_refl C R S)as(v & V & Sv).
destruct(prior_input_slot _ _ _ _ _ _ _ (proj1 allocated_hash_route) eq_refl C V Sv)as(a & A & Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h & H & Sh).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C H)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(header_binding_scan_data st h p arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)as(_ & _ & _ & _ & _ & Loc).
destruct(initialized_setup_key_workspace input ctxt s0 k st D Reach)as(ptr & pl & last & bs & Digit & Ptr & Rest).
unfold has_word in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as <-;exact Digit.
Qed.
Local Lemma execute_si_key_order input ctxt s0 k t si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start execute_suffix t ->has_word t(strlit "si")si ->input_floor_before start si.
Proof.
intros D start Root S;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(recover_route _ _ _ _ _ _ U C Root)as(s & Site & Path).
assert(MsCode:code s=guest_table)by exact(path_code _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }

unfold has_word in S;rewrite SiT in S.
destruct(recover_route _ _ _ _ _ _ (proj1 count_validation_path) C Site)as(v & At & q & endp & [= <-] & Edge & _ & <-).
assert(Normal:evaluate(validation_call,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(ordinary_call_exit _ _ _ _ _ Normal Logic.I)as(_ & _ & _ & _ & _ & mid & _ & _ & _ & _ & ->).
exact(validation_input_floor input ctxt s0 k v si D At S).
Qed.
Theorem output_payload_input_floor input ctxt s0 k lower out pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->lower<=clock out ->has_word out(strlit "pl")pl ->w2n sponge_frontier<=w2n pl /\input_floor_before start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) (proj1 M) Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached block_body en output_init v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(initialized_block_entry_spans input ctxt s0 k en lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia) Entry)as(si & p & bs & _ & _ & Si & Sponge & Gap & Obj & _).
destruct(ProofBatch0075.Qz1833.timed_execute_caller start en M Entry)as(c & Call & Time & G & Mem & Slots & Same).
destruct(recover_route _ _ _ _ start c (proj1 execute_from_setup)(proj1 M) Call)as(z & Z & q & endp & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:has_word c(strlit "si")si)by(unfold has_word in Si|-*;rewrite <-Same;exact Si).
pose proof(execute_si_key_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer en(strlit "si")0 w V)as(ptr & B & W);unfold has_word in B;rewrite Si in B;injection B as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
unfold has_word in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as <-.
split;[lia|].
destruct Digit as(d & hp & AtD & Hp & Le);exists d,hp;split;[exact AtD|split;[exact Hp|lia]].
Qed.
Local Opaque evaluate guest_table guestAst.

Theorem beacon_payload_input_floor input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->w2n sponge_frontier<=w2n pl /\input_floor_before start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct beacon_payload_route as(Route & Slot).
destruct(recover_route _ _ _ _ start b Route(proj1 M)At)as(out & Visit & Path).
pose proof(preserved_lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(output_payload_input_floor input ctxt s0 k lower out pl D U P Visit).
- pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia.
- unfold has_word in *;rewrite <-Keep;exact Pl.
Qed.
End Qz28b7.

Module Qz28b8.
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
Import Qz238c Qz2388 Qz239a Qzdb Qz3 Qz2f5 Qz2a5 Qz13ce Qz1717 Qzd91 Qz150 Qz46 Qz2b2 Qze5 Qz2e3 Qzd8a Qz1b1a Qz4aa Qz260 Qz17 Qz13a3 Qz2b4 Qzef7 Qz2ff Qz50 Qz51 Qz4b7 Qzeba Qz5 Qz96d Qzf53 Qz5f Qz25f0.
Import Qz13e7 Qz13e5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") || bool_decide(key=strlit "ts") then no_fresh_tx else after_builder_name.
Local Example stable_keys:forallb(fun key=>forallb(Qz2f5.entry_ok key (allowed key))(functions guestAst) &&
keeps_key key (allowed key) begin_generic)stable=true.
Proof. vm_compute;reflexivity. Qed.
Lemma launch_builder_keys (s t:S) r:
mapped s ->evaluate(begin_generic,s)=(r,t) ->
forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Run key I.
pose proof(proj1(forallb_forall _ _)stable_keys key I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(run_keeps_key _ _ Closed(begin_generic,s)(proj1 M)Checked _ _ Run).
Qed.
End Qz28b8.

Module Qz28b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1cb6 Qz1ef1 Qz20fd Qz1ef3 Qz1f41 Qz21ae Qzd62 Qz3 Qz2f5 Qz1 Qz1caf Qz2df Qz1bf Qz473 Qzd57 Qz45b Qz1ca8 Qz17 Qz90 Qz10 Qz1911 Qzef9 Qz7e Qz50 Qz51 Qz13e8 Qz1919 Qz5 Qzc Qz4b.
Import Qz1a55 Qz1a6b Qz13e7.
Import Qz2068 Qz1d45 Qz1d5e.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma launch_dispatch_reads (s u:S) op bs pl rows n bo arr tx log builder msg fence first:
let Q:=read_head bs pl rows n bo arr tx log builder msg fence first in
mapped s ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
(forall h t r,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
finish_or_error r ->(forall v,r=Some(panSem.Return v) ->state_frame u=state_frame t) ->Q t) ->
Q u.
Proof.
intros Q M K Fetch Call Step.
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
exact(read_frame bs pl rows n bo arr tx log builder msg fence first t (set_locals(locals s)z) Fin (Step h t _ At En Hr I (fun _ _=>Fin))).
- assert(Body:exists h t,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_exception _ s _ z op exn C Cen Hop DL Run)|exact(call_handler_exception4 _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
pose proof(read_frame bs pl rows n bo arr tx log builder msg fence first t z Fin
(Step h t _ At En Hr eq_refl ltac:(intros;discriminate)))as(Ix & Warm).
pose proof(mapped_preserved _ (dispatch_entry s(n2w op)) _ _ Run M)as Mz.
split;[|exact(warm_dispatch_catch s z u exn bs pl rows n bo arr tx log builder msg fence first Mz Warm Handler)].
destruct Warm as(ev & rec & a & b & Fr & Lo & Gap & St & _).
refine(proj1(indexed_dispatch_catch s z u exn bs pl rows n bo arr tx log builder msg fence first Mz (conj Ix _) Handler)).
exists ev,rec;auto.
Qed.
End Qz28b9.

Module Qz28ba.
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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import Qz72 Qz1a47 Qz5dc Qz433 Qz2f5 Qz2f4 Qz1d25 Qz160d Qz431 Qz17 Qz31f Qz7e Qz40a Qz160c Qz890 Qz5 Qz1d Qz434 Qz1244 Qz5f.
Open Scope N_scope.
Local Example header_kept:keeps_key header_key(sallow header_key)after_key_startup=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Theorem evm_header_before_input {F}(s t u:state 64 F)p:
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
reached after_key_startup t p u ->decoder_call_mark p=true ->
exists hdr,FLOOKUP(globals u)header_key=Some(ValWord hdr) /\allocated_through(w2n hdr+96)(globals u).
Proof.
intros M A Run At Mark;destruct(evm_header_global s t M A Run)as(key & hp & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;split.
- rewrite(proj2(reached_keeps_key _ _ (stat_closed_g header_key 96 (or_intror(or_intror(or_introl eq_refl)))) _ _ _ _ Ct header_kept At));exact K.
- refine(runtime_heap_floor after_key_startup t(w2n key+96)Ct _ decoder_call_mark (proj2 input_key_marks) Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1(proj2(proj2 mpt_scratch_checks))) _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.

Lemma input_header_spine {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site decoder_call_mark key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->decoder_call_mark p=true ->reached(key_spine xs)e p u ->
exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\allocated_through(w2n key+96)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(input_key_action_before evm_start after_key_startup e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
exact(evm_header_before_input e t u p M A Run R Mark).
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(input_key_action_before a(key_spine rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
exact(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R).
Qed.
Theorem input_allocation_header {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->decoder_call_mark p=true ->reached Qz1d.entry_call start p u ->
exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\allocated_through(w2n key+96)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(input_key_action_before first_initializer _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
exact(input_header_spine key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest).
Qed.
End Qz28ba.

Module Qz28bb.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1a47 Qz4 Qz5dc Qz3 Qz2f5 Qz1cf6 Qz2f4 Qz436 Qz31a Qz316 Qz43b Qz1cf8 Qz17 Qz5dd Qz78e Qz5d6 Qz1b Qz19d Qz31f Qz7e Qz40a Qz435 Qz5 Qz434 Qz1244 Qz9bf Qz162.
Open Scope N_scope.
Import panLang.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.

Import alignment.
Local Definition before_ripe:=fst(split_sequence 6 after_sponge_startup).
Local Definition from_ripe:=snd(split_sequence 6 after_sponge_startup).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=
match p with Seq (panLang.Call _ f _) _=>bool_decide(f=strlit "ripemd160_init")|_=>false end.

Local Example late_checks:
forallb(excluded_entry decoder_call_mark fork_startup)(functions guestAst)=true /\
init_spine decoder_call_mark fork_startup 6 after_sponge_startup=true /\
init_spine decoder_call_mark fork_startup 2 from_ripe=true /\
forallb(excluded_entry ripe_mark writer_family)(functions guestAst)=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)late_sizes=true /\
excludes_site mem_init_mark after_memory_init after_blake=true /\
check_marks [] after_blake=true /\writes_other_heap after_blake=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 main_body)) &&
(snd gc<=?w2n sponge_frontier))late_sizes=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.

Theorem late_at_input {F}(s u:state 64 F) p:
mapped s ->base_addr s=n2w sourceBase ->
(forall key span,In(key,span)late_sizes ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->
decoder_call_mark p=true ->reached main_body s p u ->
exists hp,heap_ptr_at u hp /\late_rooms u (w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed & First & Next & Ripe & Keeps & NoInit & Marks & Pure & Old).
change(reached(function_body guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(input_key_action_before first_initializer _ s u p (proj1 M) eq_refl Mark Path)as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
destruct(input_key_action_before sha_start _ a u p (proj1 Ma) eq_refl Mark T1)as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
destruct(input_key_action_before sponge_start _ b u p (proj1 Mb) eq_refl Mark T2)as(c & Sponge & T3).
pose proof(post_sponge_cursor s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(mapped_preserved _ _ _ _ Sponge Mb))as Cc.
destruct(skipped_init_spine _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d & Before & T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(split_sequence_tail 6 after_sponge_startup c d Before)as ToD.
pose proof(path_code _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem & Early & Mk & Wr).
assert(Heap:allocated_through(w2n sponge_frontier)(globals d)).
{ refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
destruct Heap as(hd & Ptr & Low & High).
assert(Members:forall key span,In(key,span)late_sizes ->In(key,span)statT).
{ unfold late_sizes,statT;cbn[In];tauto. }
assert(Initial:late_rooms d (w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K & Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 main_body),s)=(None,d))by
exact(join_none _ _ _ _ _ Mem (join_none _ _ _ _ _ Sha (join_none _ _ _ _ _ Sponge Before))).
rewrite(run_keeps_key _ _ (stat_closed_g _ _ (Members _ _ I)) (fst(split_sequence 9 main_body),s) (proj1 M) K _ _ Run)in G;cbn[snd]in G;rewrite (Zero _ _ I)in G.
injection G as <-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(skipped_init_spine _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e & Both & Tail).
change(evaluate(Seq ripe_start(Seq blake_start panLang.Skip),d)=(None,e))in Both.
destruct(seq_done _ _ _ _ Both)as(mid & R & Rest).
destruct(seq_done _ _ _ _ Rest)as(last & B & Stop).
rewrite evaluate_eqn in Stop;injection Stop as <-.
destruct(late_init_install d mid last hd CodeD Ptr High Initial R B)as(he & Pe & (_ & Max) & Rooms).
pose proof(path_code from_ripe d CodeD _ _ (split_sequence_tail 2 from_ripe d last Both))as Ce.
assert(End:allocated_through(w2n he)(globals u)).
{ refine(runtime_heap_floor after_blake last (w2n he) Ce _ decoder_call_mark
(proj2 input_key_marks) Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(excluded_reach _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp & Q & Le & _);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ (Members _ _ I)) after_blake last p u Ce
(proj1(forallb_forall _ _)Keeps(key,span)I) Tail))in G.
exact(N.le_trans _ _ _ (Rooms key span v I G) Le).
Qed.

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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qz1cb6 Qz25f7 Qza Qz3 Qz2f5 Qz169c Qz1cf6 Qz437 Qz22 Qz1d25 Qz99a Qz431 Qz5eb Qz1698 Qz7 Qz400 Qz1cf8 Qz43a Qz17 Qz2ff Qz19d Qz12f8 Qz7e Qz9b3 Qz5f2 Qz46c Qz5 Qz1d Qz1244 Qz9b4 Qz162 Qz1a2 Qz8c Qz12f7.
Open Scope N_scope.
Local Opaque evaluate.
Theorem initialized_input_late input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) input_call u ->
exists hp,heap_ptr_at u hp /\late_rooms u (w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in *.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(declaration_base _ _ _ D).

destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)late_sizes ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold late_sizes in I;unfold statT;cbn[List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(declared_literal_sound key (n2w 0)guestAst _ _ false
(fun Bad=>False_rect _(Bool.diff_false_true Bad)) D (proj1(proj1(andb_true_iff _ _ )Check))). }
destruct(late_at_input entry u input_call M Base Zero eq_refl Tail)as(q & Hq & Room).

exists q;auto.
Qed.
End Qz28bb.

Module Qz28bc.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d.
Import words.
Import panProps.
Import Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Import asm.
Import Qz34f Qz469 Qz7f Qz196 Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz4d9.
Import Qz46c.
Import Qz17 Qz5f Qz72.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Import asm.
Import Qz34f Qz469 Qz7f Qz196 Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz46c.
Import Qz3e.
Import Qz4bf Qz2f4 Qz4da Qz4d1 Qz4be Qz431.

Import Qz17d5 Qz1a47 Qza.
Definition sys_bad:=[strlit "main"].
Definition sys_allowed f:=negb(existsb(fun g=>bool_decide(f=g))sys_bad).
Example sys_closed:forallb(excluded_entry decoder_call_mark sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Strategy opaque [sys_allowed].
Fixpoint rel_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],panLang.Call(Some(_,Some(_,(_,q)))) f _=>decoder_call_mark p &&sys_allowed f &&excludes_site decoder_call_mark sys_allowed q
|seq_first::r,Seq a b=>negb(decoder_call_mark p) &&excludes_site decoder_call_mark sys_allowed b &&rel_check r a
|seq_second::r,Seq a b=>negb(decoder_call_mark p) &&excludes_site decoder_call_mark sys_allowed a &&rel_check r b
|declaration_tail::r,Dec _ _ _ b=>negb(decoder_call_mark p) &&rel_check r b
|binding_tail::r,DecCall _ _ f _ b=>negb(decoder_call_mark p) &&sys_allowed f &&rel_check r b
|_,_=>false end.
Theorem rel_sound {F} ds:forall p(s w:state 64 F) q,rel_check ds p=true ->code s=guest_table ->reached p s q w ->decoder_call_mark q=true ->
follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[rel_check]in Chk;try discriminate Chk.
repeat match type of Chk with context[match ?v with _=>_ end]=>is_var v;destruct v;try discriminate Chk end.
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end.
destruct(reach_first _ _ _ _ R)as[(-> & ->)|(a & t & Step & More)];[split;reflexivity|exfalso].
pose proof(child_code _ _ _ _ C Step)as Ct.
inversion Step;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence.
+ match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(reach_first _ _ _ _ R)as[(<- & <-)|(a & t & Step & More)].
{ exfalso;destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];
repeat match type of Chk with(_ && _)%bool=true=>apply andb_true_iff in Chk as[Chk _] end;
apply negb_true_iff in Chk;congruence. }
pose proof(child_code _ _ _ _ C Step)as Ct.
destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end;
inversion Step;subst;
try(exfalso;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;
pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence end);
try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);
eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Definition sys_route_edges:=List.app (spine_route (fun p=>match p with Seq a _=>decoder_call_mark a|_=>false end)(function_body guestFn_main)) [seq_first].
Example sys_route_checked:rel_check sys_route_edges(function_body guestFn_main)=true /\ route_distinct sys_route_edges(function_body guestFn_main)=true /\decoder_call_mark input_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* There is only one entry to the input decoder during main. *)
Theorem input_call_unique {F}(sys w1 w2:state 64 F):code sys=guest_table ->
reached(function_body guestFn_main)sys input_call w1 ->
reached(function_body guestFn_main)sys input_call w2 ->w1=w2.
Proof.
intros C R1 R2;destruct sys_route_checked as(Chk & Dst & Mk).
exact(follows_det _ _ _ _ _ _ C Dst(rel_sound _ _ _ _ _ Chk C R1 Mk)(rel_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.

Lemma input_in_main {F}(s t:state 64 F):code s=guest_table ->
reached Qz1d.entry_call s input_call t ->
reached (function_body guestFn_main)(set_locals FEMPTY(dec_clock s)) input_call t.
Proof.
intros M Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite M,entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
exact Tail.
Qed.
End Qz28bc.

Module Qz28bd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qz1cb6 Qz25f7 Qz25f8 Qz3 Qz2f5 Qz169c Qz1cf6 Qz437 Qz22 Qz1d25 Qz99a Qz431 Qz5eb Qz1698 Qz7 Qz400 Qz1cf8 Qz43a Qz17 Qz2ff Qz19d Qz12f8 Qz7e Qz9b3 Qz5f2 Qz46c Qz5 Qz1d Qz1244 Qz9b4 Qz162 Qz1a2 Qz8c Qz12f7.
Import Qz5ea Qz28ba Qz28bb Qz28b7 Qz28bc Qzbfa Qzc18 Qza Qz99b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example input_globals:
root_keeps input_call=true /\root_keeps after_decode=true /\
keeps_key workspace_key(sallow workspace_key)input_call=true /\keeps_key workspace_key(sallow workspace_key)after_decode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem payload_workspace_order input ctxt s0 k st pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start initialized_attempt_tail st ->
input_floor_before start pl ->
exists digits hdr,FLOOKUP(globals st)(strlit "u256_ws")=Some(ValWord digits) /\w2n digits+640<=w2n pl /\
FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n pl /\late_rooms st (w2n pl).
Proof.
intros D start Site (d0 & hp & Entry & Ptr & Bound).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base guestAst _ s0 D)as Base.
pose proof(input_in_main _ _ (proj1 M) Entry)as Main.
destruct(reach_first _ _ _ _ Site)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Path:reached Qz1d.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(main_setup_crosses_decoder HostMemory _ start _ st _ M Path Tail eq_refl)as(d & c & At & Run & Suffix).
pose proof(input_in_main _ _ (proj1 M) At)as Main2.
pose proof(input_call_unique _ _ _ (proj1 M:code(set_locals FEMPTY(dec_clock start))=guest_table) Main Main2)as ->.
destruct(input_digit_workspace start d input_call M Base (declared_workspace_zero _ _ D) eq_refl At)as(dg & _ & GD & base & H & DigitBound & _).
destruct(input_allocation_header start d input_call M Base eq_refl At)as(hdr & GH & base2 & H2 & Bound2 & _).
destruct(initialized_input_late input ctxt s0 k d D At)as(base3 & H3 & Rooms).
unfold heap_ptr_at in Ptr,H3;rewrite Ptr in H,H2,H3;injection H as <-;injection H2 as <-;injection H3 as <-.
destruct input_globals as(G1 & G2 & D1 & D2).
pose proof(path_code _ _ (proj1 M) _ _ At)as CodeD.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) CodeD)as Cc.
assert(Keep:forall key span,List.In(key,span)statT ->FLOOKUP(globals st)key=FLOOKUP(globals d)key).
{ intros key span Member.
unfold root_keeps in G1,G2;rewrite forallb_forall in G1,G2.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ Member) _ _ _ _ Cc (G2 _ Member) Suffix)).
exact(run_keeps_key _ _ (stat_closed_g _ _ Member)(input_call,d) CodeD (G1 _ Member) _ _ Run). }
exists dg,hdr;refine(conj _(conj (N.le_trans _ _ _ DigitBound Bound)(conj _(conj (N.le_trans _ _ _ Bound2 Bound) _)))).
- rewrite(proj2(reached_keeps_key _ _ ws_closed _ _ _ _ Cc D2 Suffix)).
rewrite(run_keeps_key _ _ ws_closed(input_call,d) CodeD D1 _ _ Run);exact GD.
- rewrite(Keep header_key 96 ltac:(right;right;left;reflexivity));exact GH.
- intros key span value I G.
rewrite(Keep key span ltac:(unfold statT;cbn[List.In]in I|-*;tauto))in G.
exact(N.le_trans _ _ _ (Rooms key span value I G) Bound).
Qed.
End Qz28bd.

Module Qz28be.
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
Theorem payload_interval_word input ctxt s0 k f s head child bs hp a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body f) s ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached (function_body f) s (function_body guestFn_frame_start) head ->
active_child head child -> frame_record child ->
w2n sponge_frontier<=w2n bs ->input_floor_before start bs ->
heap_ptr_at head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->precompile_word_at head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Name Ptr High Above Bound.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0084.Qz1cfb.quiet_after_init as(Closed & Init & Static & Delegate & K).
assert(Bad:before_cut tail_marker ProofBatch0084.Qz1cfb.gas_pop ProofBatch0084.Qz1cfb.before_gas (function_body f)=false)
by(destruct Kind as[->| ->];assumption).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & Q & InitAt & Path).
pose proof(reached_selected tail_marker _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(payload_workspace_order input ctxt s0 k st bs D InitAt Name)as(ws & hdr & Dig & Fit & Header & Limit & Rooms).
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
End Qz28be.

Module Qz28bf.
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
Import Qz1cb6 Qz239c Qz28be Qz28b7 Qzdb Qz3 Qz2f5 Qz436 Qz46 Qz473 Qz22 Qz2f0 Qz17 Qz2ff Qz1cec Qz19d Qz7e Qz843 Qz1a3 Qz5 Qz1d Qz96d Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma payload_startup input ctxt s0 k op h en t ev rec tail root stack ws hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) (function_body(opcode_decl op)) h ->
(op=244 \/op=250) ->
reached (function_body(opcode_decl op)) h begin_generic en ->
child_entry en t ev rec tail root stack ->
input_floor_before (set_clock k s0) ws ->w2n sponge_frontier<=w2n ws ->
heap_ptr_at en hp ->w2n hp<=scratchStart ->
forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros D Site Op Path (entry & last & child & cr & cm & out & At & Run & Back & Active & Cur &
Fr & Lo & Gap & _ & _ & Ptr & Q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Low)
World Front Heap Hi a Above Below.
rewrite(f_equal fst Back:memory t=memory last),<-(Low a ltac:(lia)).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(installed_frame_words input ctxt s0 k _ _ _ (strlit "evm_empty") D Root (or_introl eq_refl))as Empty.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).

assert(Hp:heap_ptr_at entry hp)by(unfold heap_ptr_at;rewrite Keys;[exact Heap|left;reflexivity]).
pose proof(payload_interval_word input ctxt s0 k (opcode_decl op) h entry child ws hp a
D Site Kind Reach Active Fr Front World Hp Hi Above Below)as Keep.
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
End Qz28bf.

Module Qz28c0.
Import Qz1965.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz440 Qz9b7 Qz3 Qz4ac Qz319 Qz2f4 Qz441 Qz316 Qz43b Qz431 Qz444 Qz43a Qz17 Qz942 Qz63 Qz43c Qz2ee Qz19d Qz7e Qz5 Qzee9 Qz117c Qz1d Qz434 Qz4b.

Open Scope N_scope.

Import Qz31f.
Import Qz1221 Qz62f Qz60f Qz5f Qz1ce5 Qzef9 Qzedb Qzd8a Qz2f0 Qz2b2 Qze5 Qz46 Qz50 Qzd8b Qz2f5 Qz351 Qz1911 Qz2a3 Qz437 Qz1a3 Qzdb.
Import Qz1b24 Qz1b1c Qz1ce6 Qz1c9e Qz16ba Qzecc Qzd91 Qz843 Qz1a2.
Local Opaque evaluate guest_table guestAst.
Import Qz1c4a.
Theorem initialized_quiet_start_handles input ctxt s0 k head last child rec ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) (function_body guestFn_frame_start) head ->
mapped head -> startup_stack head child rec -> frame_record child -> w2n rec+104<=w2n child ->
quiet_transfer head (load_table(memory head)child 112) ->
evaluate(function_body guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->
forall off,off=168 \/off=176 ->gas_cell last child off=gas_cell head child off.
Proof.
intros D Root M (Ev & Cur & Em & Placed) Fr Gap Quiet Run off Off.
destruct(handle_outside_handler child rec off Fr Gap Off)as(Away & High).
set(a:=(child+n2w off)%w)in *.
refine(proj2(startup_protected_cell head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:active_child en child)by(change(active_child(state_frame en)child);now rewrite Frame).
set(msg:=Qz843.load_table(memory head)child 112)in *.
assert(Ptr:gas_cell en child 112=panSem.Word msg).
{ change(gas_cell(state_frame en)child 112=panSem.Word msg);rewrite Frame;exact(Qzd91.load_cell_word head child 112). }
assert(Q:quiet_transfer en msg)by(change(quiet_transfer(state_frame en)msg);now rewrite Frame).
refine(initialized_quiet_prologue_observed input ctxt s0 k en child msg a r t D
(reached_trans _ _ _ _ _ _ Root Site) Active Fr _ _ Ptr Q Body Flow).
* exact(N.le_trans _ _ _ (proj1 Fr) High).
* right;exists off;auto.
Qed.
End Qz28c0.

Module Qz28c1.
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
Import Qzd6b Qz2068 Qzefc Qzf0a Qzdb Qz2b0 Qzd91 Qz46 Qzf63 Qz28c0 Qz1ce7 Qzf1e Qz1ccc Qz17 Qz11d3 Qz2ff Qz2e4 Qzf54 Qzef9 Qz7e Qzeff Qz843 Qz1a3 Qz1915 Qzdea Qzf1a Qz5 Qz9fd Qz1d Qz96d Qz162 Qze55 Qze1d Qz5f Qz4b.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import lemmas.
Local Opaque evaluate guest_table guestAst.

Theorem quiet_child_reads input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder msg fence first a b hp top:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
mapped s ->quiet_generic_arguments s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall q,w2n bs<=w2n q ->w2n q+8<=w2n hp ->memory t q=memory s q) ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site Ev Arenas Ar Geo G Run M Q Ix Hp Pt Al Span Bs Ts Keep.
destruct(generic_start_framed_memory input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder msg fence first a b D Site Ev Arenas Ar Geo G Run)
as(head & last & out & child & cr & Reach & Fr & Sep & Low & Gap & (St & _ & (hx & A & B & _) & _) & Body & End & _ & AtStart).
pose proof(path_mapped _ _ _ _ M Reach)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
pose proof(initialized_quiet_start_stack input ctxt s0 k head last child cr out D Root Mh St Fr Gap (AtStart Q) Body)as New.
pose proof(initialized_quiet_start_handles input ctxt s0 k head last child cr out D Root Mh St Fr Gap (AtStart Q) Body)as Slots.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact(lookup_handles_interval s t bs pl rows n bo arr tx log builder msg fence first hp top Ix Hp Pt Al Span Bs Ts Dom Byte Keep)|].
exists child,cr,a,b;refine(conj Fr(conj Low(conj Gap(conj (startup_stack_data last t child cr End New) _)))).
destruct G as(Tables & (floor & Rows) & Links).
pose proof Rows as(A0 & B0 & _).
assert(Handles:forall i,i=168 \/i=176 ->gas_cell t child i=gas_cell s ev i).
{ intros i I;unfold gas_cell at 1;rewrite(f_equal fst End:memory t=memory last).
fold(gas_cell last child i);rewrite Slots by exact I;rewrite !load_cell_word.
destruct I as[->| ->];[now rewrite <-A,<-A0|now rewrite <-B,<-B0]. }
split;[exact(proj1(proj1(lookup_handles_interval s t bs pl rows n bo arr tx log builder msg fence first hp top Ix Hp Pt Al Span Bs Ts Dom Byte Keep)))|].
assert(Le:w2n hp<=w2n child).
{ destruct Fr as(Lo & _);change(w2n heap_limit)with scratchStart in Span;lia. }
clear A B.
rename Tables into G, Rows into R, Links into L.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first ev floor a b G R (proj1 L)(proj2 L))as(h & H & Al0 & Lim & R').
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(runtime_warm_regions s bs pl rows n bo arr tx log builder msg fence first ev floor a b G R (proj1 L)(proj2 L))as(A & B).
pose proof G as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & Fence & Top & First & _).
assert(h=hp)by(change(heap_ptr_at s h)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(message_prefix_region bs pl rows n bo arr tx log builder fence first)as Prefix.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(P:forall r,truncate_row s hp r ->apart_from owns r ->truncate_row t hp r).
{ intros r Row Apart;apply(truncate_row_segments s t hp r Row Dom Byte);intros base len addr Seg (Start & End0).
pose proof(proj1 Row)as Ready.
pose proof Row as((Base & Width & Wide & Rep) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound).
pose proof(table_segment_above_prefix s hp r bs base len Ready Seg (Apart _ _ base len Prefix Seg)).
apply Keep;lia. }
assert(C:forall i,i=168 \/i=176 ->load_table(memory t)child i=load_table(memory s)ev i)by(intros i I;unfold load_table;f_equal;exact(Handles i I)).
assert(Msg:forall i,i=152 \/i=160 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;f_equal;apply Keep;rewrite Off by lia;lia. }
destruct R' as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
split.
- exists hp;unfold child_access_rows;rewrite !C by auto.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj
(older_instance_apart_child s hp a child (proj1 Ra) Le)
(older_instance_apart_child s hp b child (proj1 Rb) Le))))))))).
- unfold child_message_links in *;rewrite !C,!Msg by auto;exact L.
Qed.
End Qz28c1.

Module Qz28c2.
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

Lemma quiet_storage start h pre f0 r ev rec kb:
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
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\(Layout x ->Layout z)) ->
Tables s ->Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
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
enough(Z:Live ev rec a z /\record_words s z rec /\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\Layout y) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E D B (Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(refund_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory u y _) Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(fresh_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(Pass (storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)).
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
End Qz28c2.

Module Qz28c3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz225a Qz21c1 Qz238d Qz28c2 Qz285b Qz2322 Qz1f41 Qzd62 Qz3 Qz13ce Qz436 Qze5 Qz113c Qz22 Qzd57 Qz45f Qzf42 Qz17 Qzdfe Qz60f Qz7e Qz50 Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz5f.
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

Lemma quiet_storage_prefix input ctxt s0 k sys lower h pre f0 r ev rec kb:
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
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(quiet_priced_sites s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init (proj1 Seed))as Pricing.
refine(quiet_storage s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre f0 r ev rec kb Kind (reached_trans _ _ _ _ _ _ Sys Hit) H Exec Flow
Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing _ Seed).
intros site args x p ls rt v z.
exact(record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap).
Qed.
End Loss.
End Qz28c3.

Module Qz28c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz20fd Qz21c6 Qz1f41 Qzd62 Qzd57 Qz5 Qz13e9.
Import Qz1a55 Qz25f2 Qz13e8 Qz13e7 Qz17.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table guestAst.

Import panLang.

Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Lemma refund_catalog (head s t:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->refund_path s t ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
G t.
Proof.
intros G M Gs Path StKey.
assert(Frame:memaddrs t=memaddrs s /\be t=be s /\
forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ clear M Gs StKey.
induction Path as[x y (Gl & D & B & _)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- split;[exact D|split;[exact B|intros;now rewrite Gl]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact D|split;[exact B|]].
intros key I;apply(proj1(proj2(stack_phrase_catalog_footprint stmt x y ev rec fuel r Check M Fr St Run Flow))).
apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact D|split;[exact B|]].
intros key I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- destruct IH as(D & T & K);destruct J as(E & V & L).
split;[exact(eq_trans E D)|split;[exact(eq_trans V T)|]].
intros key I;exact(eq_trans(L key I)(K key I)). }
destruct Frame as(D & B & Keys).
exact(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t
M D B Keys StKey (refund_below_scratch s t Path) Gs).
Qed.
End Transport.
End Qz28c4.

Module Qz28c5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz20fd Qz21c6 Qz1f41 Qzd62 Qz5 Qz13e9.
Import Qz1a55 Qz25f2 Qz13e8 Qz13e7 Qz17.
Import Qz270b Qz1a6b Qz11fa Qzd6c Qz4b Qz162 Qz2014 Qz225a Qz2722 Qz2068 Qze5 Qz21c1 Qz19a2 Qzf0a Qzdb Qzd57 Qzef9 Qz1ad0.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table guestAst.

Import panLang.

Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Lemma refund_read_frame (s t:S):
refund_path s t ->memaddrs t=memaddrs s /\be t=be s /\
forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Path.
induction Path as[x y (Gl & D & B & _)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- split;[exact D|split;[exact B|intros;now rewrite Gl]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact D|split;[exact B|]].
intros key I;apply(proj1(proj2(stack_phrase_catalog_footprint stmt x y ev rec fuel r Check M Fr St Run Flow))).
apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact D|split;[exact B|]].
intros key I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- destruct IH as(D & T & K);destruct J as(E & V & L).
split;[exact(eq_trans E D)|split;[exact(eq_trans V T)|]].
intros key I;exact(eq_trans(L key I)(K key I)).
Qed.



End Transport.

Import HostMemory.

Lemma paid_context_joint (origin pre:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
paid_context origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first pre.
Proof.
intros Fr Low Gap (((_ & (St & _) & _) & (_ & aa & ak & Linked) & (Ix & _) & _) & Buf & _).
split;[exact Ix|split].
- exists ev,rec,aa,ak;exact(conj Fr(conj Low(conj Gap(conj St Linked)))).
- exists ev,rec;exact(conj Fr(conj Gap(conj St Buf))).
Qed.
End Qz28c5.

Module Qz28c6.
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
Import Qz28c5 Qz223e Qz21c5 Qz1c32 Qz225a Qz21c1 Qzf1e Qz2068 Qz25f2 Qz13e8 Qzd62 Qze5f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma rejection_access (s t:S) ev rec i (bs tx msg fence first:word 64):
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
(i=168 \/i=176) ->rejection_tail s t ev ->
gas_cell t ev i=gas_cell s ev i /\executing_stack_state t ev rec /\Qz21c6.refund_path s t.
Proof.
intros Fr Gap Live I Tail.
pose proof Fr as(_ & Roof & _).
set(a:=(ev+n2w i)%w).
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)
by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
assert(Clr:copy_clear ev rec a).
{ split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[apply Ne;lia|lia]|split;[lia|split;apply Ne;lia]]. }
assert(Cell:cellP s ev rec a(memory s a)).
{ split;[exact Live|split;[|reflexivity]].
pose proof Live as((_ & _ & _ & base & sp & cap & fp & top & B & _ & C & _ & _ & _ & Fit & _) & _).
intros b c Hb Hc;rewrite B in Hb;injection Hb as <-;rewrite C in Hc;injection Hc as <-;right;lia. }
destruct(Tail s bs tx msg fence first rec a Fr Gap Clr
ltac:(intros j J;apply Ne;unfold refund_frame_fields in J;cbn in J;lia)
(conj (fun owns R=>ex_intro _ owns(conj R(fun _ _ H=>H))) Cell))as((_ & St & _ & Same) & Path).
exact(conj Same(conj St Path)).
Qed.

Lemma rejection_reads (origin pre t:S) bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
paid_context origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a pre ->
rejection_tail pre t ev ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first t.
Proof.
intros Fr Low Gap (((_ & St & _) & (_ & aa & ak & Linked) & Tables & _) & Buf & _) Tail.
pose proof(rejection_access pre t ev rec 168 bs tx msg fence first Fr Gap St (or_introl eq_refl) Tail)as(A & New & Path).
pose proof(proj1(rejection_access pre t ev rec 176 bs tx msg fence first Fr Gap St (or_intror eq_refl) Tail))as B.
destruct(refund_read_frame pre t Path)as(D & Byte & K).
pose proof(refund_below_scratch pre t Path)as Keep.
assert(Keys:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;apply K;apply in_or_app;now left. }
split.
- exact(proj1(paid_tables_heap bs pl rows n bo arr tx log buf msg fence first pre t Tables Keys D Byte Keep)).
- exists ev,rec,aa,ak;refine(conj Fr(conj Low(conj Gap(conj (proj1 New) _)))).
exact(linked_driver_heap_words pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Keys D Byte Keep ltac:(intros i [->| ->];assumption)).
Qed.
End Qz28c6.

Module Qz28c7.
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
Import Qz2068 Qz28c6.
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

Lemma quiet_exit_reads input ctxt s0 k sys lower h t f0 r ev rec kb:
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
let Qr:=read_head bs pl rows n bo arr tx log builder msg fence first in
(forall pre en mid,evaluate(started_prefix(function_body f0),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f0)h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->state_frame t=state_frame mid ->Qr mid) ->
Qr t.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Qr Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(quiet_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec (ev+n2w 112)%w pre ->rejection_tail pre t ev ->Qr t).
{ intros pre L Tail;exact(rejection_reads s pre t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Gap L Tail). }
assert(Args:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))Qz1c39.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
-
destruct(checked_call_post op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(read_frame bs pl rows n bo arr tx log builder msg fence first mid t (One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E No)as Depth.
exact(Reject pre LiveP (rejection_tail_sound h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit)).
- change(tag=strlit "EvmErr")in Flow;subst tag.

destruct(checked_throw op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L);exact(Reject t LiveP (rejection_tail_same t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP (throw_generic_tail h pre en mid t f0 ev exn Mh Run Data R A (ex_intro _ empty Empty) Ga E F)).
Qed.
End Loss.
End Qz28c7.

Module Qz28c8.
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
Import Parameters.
Import Qz239c Qz238c Qz1a44 Qz28b8 Qz28b9 Qz2245 Qz25ef Qz2100 Qz2372 Qz2388 Qz28b7 Qz28bf Qz2256 Qz2374 Qz28c1 Qz28c7 Qz2068 Qz2430 Qz2248 Qz224f Qz23d4 Qz1f41 Qz2398 Qzd62 Qzdb Qz3 Qz13ce Qz436 Qz1bf Qzdf8 Qz2e3 Qzd8a Qz473 Qz1ba9 Qzd57 Qz1ad0 Qzf1e Qz11da Qz17 Qz2a3 Qz90 Qz2ff Qz1c3f Qz60f Qz7e Qz9ff Qz50 Qz1a3 Qz5 Qz1d Qz9ec Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_dispatch_reads op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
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
w2n pl+64<=w2n bs ->input_floor_before start pl ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (_ & Marks & _)
Layout SP (stop & Hstop & Al & Lim) PL Input.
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
refine(launch_dispatch_reads s t op bs pl rows n bo arr tx log builder msg fence first
Ms ltac:(tauto) Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(quiet_exit_reads s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y (opcode_decl op) r ev rec kb D Root
(reached_trans _ _ _ _ _ _ Site Hit) U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X) Layout (ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)) _).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre (value & Result) ReturnFrame.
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
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be en=be pre)by(rewrite B0;exact(reached_byte_order _ _ _ _ Reach)).
refine(quiet_child_reads input ctxt s0 k en mid ev rec [] bs pl rows n bo arr tx log builder msg fence first a b top stop
D Here (proj1(proj1 St)) Aen _ (conj Fr(conj Sep _))
(linked_driver_same_data pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Data) Dom Byte New) Launch Men Args
(lookup_handles_data pre en _ _ _ _ _ _ _ _ _ _ _ _ IxPre (eq_sym Data) Dom Byte) He Hz Al (conj Growth Lim)
(Keys _ ltac:(now left)) (Keys _ ltac:(right;now left)) _).
- destruct Aen as(hp0 & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Fit & _).
pose proof(proj1(proj2 St))as(base & cap & top0 & _ & _ & T & Bound & _).
rewrite Sp in T;injection T as <-.
exists fp,sp;exact(conj Fp(conj Sp(conj Fit Bound))).
- intros word0 I0;inversion I0.
- intros word0 A0 B2;rewrite <-(f_equal fst Data:memory pre=memory en);apply Keep;lia.
Qed.
End Qz28c8.

Module Qz28c9.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e66 Qz1f46 Qz22b1 Qz1f47 Qz1a59 Qz25d4 Qz260a Qz2272 Qz1502 Qzd59 Qzdb Qz3 Qz2f5 Qz437 Qz12c7 Qze5 Qzdf8 Qz46b Qzd8a Qz22 Qz99a Qz1ebf Qzd57 Qzd06 Qzced Qz99b Qz45b Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz2e4 Qz9e5 Qz945 Qz2ee Qz1ec8 Qz19d Qz31f Qz1db0 Qz7e Qz12f9 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7.
Import Qzd62 Qz257d Qz2566 Qz1f41.
Import Qz436 Qz271e Qz271f Qz1a55 Qz21b3 Qz2565 Qz1830.
Import Qz1a6b.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

(* Track the concrete root message, even though the transfer arguments
   are loaded from the nested message on the scratch stack. *)
Theorem transfer_switch_catalog head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address anchor fence first lo kb in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys prologue en ->
storage_layout start origin bs pl rows n bo arr tx log buf address anchor fence first lo kb ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/created_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx anchor fence first recipient) ->
active_child origin parent ->log_packet_head origin bs pl rows n bo arr tx log buf address anchor fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir anchor fence first floor packet stop en ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
beacon_state head bs pl rows n bo arr tx log buf cell dir anchor fence first floor packet stop t /\ replay_extension (set_locals ls(dec_clock s)) t bs tx anchor.
Proof.
intros builder Step D start U P Sys ProSite Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR Parent Packet L0 PL Out BA Low SP Nib OriginHead FP FB Ge.
pose proof(reached_trans _ _ _ _ _ _ Sys ProSite)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f46.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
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
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & jstop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.Qz1f47.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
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
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,separated_block_account_key block key \/created_key en block tx anchor fence first key ->
separated_block_account_key block key \/created_key m block tx anchor fence first key).
{ intros key [K|K];[now left|right;exact(created_key_keep en m _ _ _ _ _ _ Preserve K)]. }

refine(transfer_catalog head cell dir floor packet stop parent input ctxt s0 k sys origin m t v lower buf address lo kb block pl rows n bo arr tx j anchor fence first sender recipient
D Sys (reached_trans _ _ _ _ _ _ ProSite Move) Layout AfterKey _ Initial U P Run Time Sponge Sender Recipient
(Lift _ SR) (Lift _ RR) Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0)
Parent Packet PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead FP FB _ _).
- apply(layout_move origin block pl rows n bo arr tx j buf address anchor fence first lo kb Before BeforeTx en m);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))).
- refine(beacon_heap_transfer head block pl rows n bo arr tx j buf cell dir anchor fence first floor packet stop en m
Me Dom (reached_byte_order _ _ _ _ Visit) _ _ _ Ge).
+ intros;now rewrite G.
+ now rewrite G.
+ intros a _;exact(f_equal(fun d=>fst d a)Same).
- intros u last rv key Seen Su Ready Gu A Read Commit.
destruct(destruct_common_rows origin block pl rows n bo arr tx j buf address anchor fence first lo start parent kb Layout Packet Parent)
as(ws & item & items & Placed & Gap & Seed & Prefix).
destruct(Su ws item items Placed Gap Seed Prefix)as((prior & (rn & State) & Fl) & _).
refine(transfer_commit_replay input ctxt s0 k head u last block pl rows n bo arr tx j buf cell dir floor packet stop anchor fence first address key rv
D M (reached_trans _ _ _ _ _ _ At Seen) Gu _ PL Before BeforeTx Out BA Low Order Read A Commit).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl].
Qed.
End Qz28c9.

Module Qz28ca.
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
Import Qz239f Qz2437 Qz21bc Qz23e2 Qz2444 Qz1a59 Qz25d4 Qz260b Qzdb Qz3 Qze5 Qzd8a Qz22 Qz45b Qz17 Qz2ff Qz60f Qz2ee Qz31f Qz7e Qz12f9 Qz50 Qz51 Qz1957 Qz1a3 Qz5 Qz1181 Qz1d Qz96d.
Import Qz2612 Qz1f41 Qz2565 Qzd62.
Import Qz28c9 Qz436 Qz1a55 Qz21b3 Qz1830 Qzd57.
Import Qz1a6b.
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

Lemma paid_move_catalog head cell dir floor packet stop parent sys input ctxt s0 k lower (en entry p:S) child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys begin_generic en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step p ->
memory_globals en=memory_globals pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached begin_generic en(function_body guestFn_frame_start)entry ->
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->readable_paid_keys pre en bs tx msg fence first ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
active_child entry child ->frame_record child ->gas_cell entry child 112=panSem.Word cm ->
reached(function_body guestFn_frame_start)entry prologue p ->state_frame p=state_frame entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
active_child origin parent ->log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop p ->
forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\ replay_extension (set_locals ls(dec_clock s)) t bs tx msg.
Proof.
intros D start U P Sys Main Layout Old Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time Parent Packet L0 PL Out BA Floor SP Nib OriginHead FP FB Ge.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(readable_paid_entry_tables pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root) Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.

destruct Seed as(Tp & R & K & Links).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
exact(transfer_switch_catalog head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main (reached_trans _ _ _ _ _ _ At Pro)) Layout Old Whole Time ltac:(unfold active_child;rewrite G;exact Ev) Fr (eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A)
(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) C) Parent Packet L0 PL Out BA Floor SP Nib OriginHead FP FB Ge site s args body ls rt
Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End Qz28ca.

Module Qz28cb.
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
Import Qz239f Qz270b Qz23e6 Qz23e2 Qz1a68 Qzd62 Qz1ccc Qz11fa Qz51 Qz5 Qz1181 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Definition paid_read_heap (x:S):Prop:=Ready x /\beacon_reads x bs tx msg.

Lemma paid_read_interval (x y:S) hp stop:
paid_read_heap x ->heap_ptr_at x hp ->heap_ptr_at y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs") ->
FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts") ->
memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->paid_read_heap y.
Proof.
intros (Init & Reads) H P Al Span BG TG D B Keep.
split;[exact(paid_heap_interval pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init H P Al Span BG TG D B Keep)|].
destruct(proj1(proj1 Init))as(h & old & fresh & warm & L).
pose proof(proj1 L)as Eq;unfold heap_ptr_at in H,Eq;rewrite H in Eq;injection Eq as <-.
refine(proj1(layout_replay x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L P (proj1 Span) D B _ Reads)).
intros a I;apply Keep;[exact(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)].
Qed.
Lemma paid_read_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->paid_read_heap x ->paid_read_heap y.
Proof.
intros E D B R.
destruct(proj1(proj1(proj1 R)))as(h & old & fresh & warm & P & Al & Lim & _).
assert(G:globals y=globals x)by exact(f_equal snd E).
refine(paid_read_interval x y h h R P _ Al (conj(N.le_refl _)Lim) _ _ D B _).
- unfold heap_ptr_at;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros;now rewrite(f_equal fst E:memory y=memory x).
Qed.
End Prologue.
End Qz28cb.

Module Qz28cc.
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
Import Qz239f Qz21e5 Qz21e7 Qz23e7 Qz28cb Qzd62 Qz319 Qz3 Qz2f5 Qz2a5 Qz1247 Qz437 Qz12c7 Qz13ae Qz46 Qze5 Qzd8a Qz22 Qz31a Qz43d Qz17 Qz2ff Qz4b3 Qz9e5 Qzb06 Qz1b65 Qz2ee Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz1d Qzd8b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_read_heap pre bs pl rows n bo arr tx log builder msg fence first).

Lemma paid_dispatch_reads input ctxt s0 k (p:S) child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue p ->active_child p child ->frame_record child ->
sourceBase<=w2n bs ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Ready site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz1247.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(stop & End & Span).
assert(Range:heap_in_range en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Pure:writes_other_heap precompile_dispatch=true)by(vm_compute;reflexivity).
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
(precompile_dispatch,en)Hit Pure _ _ Run (finish_resumes r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(paid_read_interval pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init Ptr End Align Span _ _ Dom Byte _).
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(precompile_dispatch,en) C ltac:(vm_compute;reflexivity) _ _ Run).
- exact(run_keeps_key _ _ (proj1 message_transaction_pointer)(precompile_dispatch,en) C ltac:(vm_compute;reflexivity) _ _ Run).
- intros a Above Below.
exact(paid_dispatch_word input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim Above Below Run Flow).
Qed.
Lemma paid_emit_reads input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
Ready x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ready y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(paid_read_interval pre bs pl rows n bo arr tx log builder msg fence first x y hp top Init Ptr Stop Align Span _ _ Dom Byte _).
- exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
- exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
- intros a _ Low.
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
End Prologue.
End Qz28cc.

Module Qz28cd.
Import Qz23e5.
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
Import Qz239f Qz23e2 Qz28cb Qz28cc Qz1a6b Qzd62 Qzdff Qz3 Qz2f5 Qz1247 Qz12c7 Qz13ae Qze5 Qz13af Qzd8a Qz22 Qz45b Qz17 Qz2ff Qz945 Qz1b33 Qz467 Qz2ee Qz1b8e Qz19d Qz31f Qz7e Qz1c44 Qz1a3 Qz5 Qz1181 Qz1d Qzd8b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (head:S)(buf cell dir:word 64)(low:N)(packet stop:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_read_heap pre bs pl rows n bo arr tx log builder msg fence first).

Lemma paid_prologue_reads input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
sourceBase<=w2n bs ->Ready p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first t /\ replay_extension (set_locals ls(dec_clock s)) t bs tx msg) ->
Ready z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Low Init Run Flow Time Move.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof prologue_effect_shared as Check.
refine(checked_effects_sound prologue p Ready (paid_read_data pre bs pl rows n bo arr tx log builder msg fence first) prologue_mutates _ Mp _ Check p r z (reached_root _ _) Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(mutates_names f Name)as[->|[->| ->]].
- intros x b ls rt v y At Prev Enter Body Good.
destruct(Move site x args b ls rt At Here Enter v y Body Good)as(H & Re).
exact(conj H(proj1(Re(proj2(paid_read_data pre bs pl rows n bo arr tx log builder msg fence first x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev))))).
- exact(paid_dispatch_reads pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Root Ev Fr Low site args Here).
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
assert(B:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz1247.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

pose proof(paid_read_data pre bs pl rows n bo arr tx log builder msg fence first x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev)as TablesX.
exact(paid_emit_reads pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F TablesX Body).
Qed.
End Prologue.
End Qz28cd.

Module Qz28ce.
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
Import Qz239f Qz23e2 Qz28cb Qz1a6b Qzd62 Qz3 Qz2f5 Qz2df Qz2da Qz2d9 Qz352 Qz46 Qz2b2 Qze5 Qzd8a Qz2f0 Qz45b Qz17 Qz2ee Qz7e Qz50 Qz5 Qz1181 Qz1b1b Qz1b24 Qz2ed Qzed0 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_read_heap pre bs pl rows n bo arr tx log builder msg fence first).

Lemma paid_read_frame (x y:S):state_frame y=state_frame x -> Ready x ->Ready y.
Proof.
intros E (H & R);split.
- exact(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x y E H).
- exact(proj1(replay_frame x y bs tx msg E R)).
Qed.

Lemma paid_read_scratch (x y:S) ev rec:
Ready x ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k startup_table_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,handler_outside ev rec a ->memory y a=memory x a) ->Ready y.
Proof.
intros R Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1(proj1 R)))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
refine(paid_read_interval pre bs pl rows n bo arr tx log builder msg fence first x y hp hp R Ptr _ Al _ _ _ Dom Byte _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Lim).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _ Bound;apply Keep;destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
change(w2n heap_limit)with scratchStart in Lim;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma paid_read_start (s t:S) ev rec ret:
mapped s ->empty_word s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->Ready z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ready t.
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
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Ready before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(paid_read_frame z before S0 (Keep en z _ Site Entry B Logic.I)).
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
apply(paid_read_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
exact(paid_read_scratch st u ev rec (paid_read_frame z st Hst
(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R & Prev).
apply(paid_read_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
refine(paid_read_scratch before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qz28ce.

Module Qz28cf.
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
Import Qz239f Qz2565 Qz2566 Qz270b Qz21b3 Qz28ca Qz260f Qz28cd Qz23e2 Qz28cb Qz28ce Qz1a55 Qz28b7 Qz1a68 Qz2445 Qz2444 Qz243e Qz1a6b Qz1f41 Qz260d Qz13e7 Qz13e5 Qzd62 Qz3 Qz2f5 Qz13ae Qz436 Qz46 Qzdf8 Qzd8a Qz22 Qzd57 Qz2f0 Qz11fa Qz17 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz96d Qz162 Qz1830.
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

Lemma paid_child_reads head cell dir floor packet stop parent sys input ctxt s0 k lower (en t:S) rec:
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
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->input_floor_before start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->beacon_reads pre bs tx msg ->paid_read_heap pre bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & Globals) Dt Bt G Mpre Gpre Parent Packet L0 PL Out BA FL Nib OriginHead Input FP FB Reads.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).

refine(paid_read_data pre bs pl rows n bo arr tx log builder msg fence first final t End
(eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi))) _).
refine(paid_read_start pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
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
assert(ReadP:beacon_reads p bs tx msg).
{ refine(proj1(replay_frame entry p bs tx msg E _)).
destruct(proj1 T)as(hp & old & fresh & warm & L).
assert(H:heap_ptr_at entry hp).
{ unfold heap_ptr_at;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact(proj1 L). }
refine(proj1(layout_replay pre entry bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm L H
(N.le_refl _) (eq_trans Di Dom) (eq_trans Bi Byte) _ Reads)).
intros a I.
pose proof(lookup_layout_below pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)as Bound.
pose proof(proj1(proj2(proj2 L)))as Lim;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
refine(paid_prologue_reads pre bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ Low (conj Seed ReadP) Body Flow TimeP _).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
exact(proj2(Frame site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End Qz28cf.

Module Qz28d0.
Import Qz436.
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
Import Qzd6b Qz1cba Qz2579 Qz20fd Qz1f41 Qz2157 Qzd62 Qz16f4 Qzd57 Qz260 Qz1ccc Qz11fa Qz14f4 Qzdea Qz5 Qz67b Qz162 Qz4b.
Import Qz1a86 Qz1a55 Qzdb Qz46 Qz13e7 Qz19a2 Qz1175 Qz19b1 Qz17.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

(* The payload precedes the witness workspace. Only its last two
   words require a separate frame outside the block-state interval. *)
Lemma world_catalog {F}(head start x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped x ->heap_ptr_at x hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
(forall a,(w2n bs<=w2n a \/w2n sponge_frontier<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory x a) ->
gas_cell t pl 48=gas_cell x pl 48 ->gas_cell t pl 56=gas_cell x pl 56 ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem P48 P56
(ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows) (Pair & (Warm & Fields) & Early).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & _).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[left;exact(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(beacon_key_transfer x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia) After _ LK).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros [];apply Keys;cbn;tauto.
+ intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(transaction_field_floor_frame x t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply LK;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit).
destruct Hit as[Hit|(_ & Bound & LowWord & _)];[|apply Mem;lia].
destruct Hit as[<-|[<-|[<-|[<-|[]]]]];[exact P48|exact P56| |];apply Mem;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz28d0.

Module Qz28d1.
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
Import Qzd6b Qz1cba Qz2579 Qz20fd Qz1f41 Qz2157 Qzd62 Qz16f4 Qzd57 Qz260 Qz1ccc Qz11fa Qz14f4 Qzdea Qz5 Qz67b Qz162 Qz4b.
Import Qz1a86 Qz1a55 Qzdb Qz46 Qz13e7 Qz19a2 Qz1175 Qz19b1 Qz17.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

Import Qz28d0 Qz2255 Qz1d6f.

Section Catalog.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.

(* The setup rules abstract away code and locals during stack operations.
   Close the invariant under their observable effect. *)
Definition operand_catalog (x:state 64 F):Prop:=forall y,operand_heap x y ->G y.

Lemma operand_catalog_seed x:mapped x ->G x ->operand_catalog x.
Proof.
intros M Gx y (Gl & D & B & Low).
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M D B _ _ Low Gx).
- intros;now rewrite Gl.
- now rewrite Gl.
Qed.

Lemma operand_catalog_step x y:operand_heap x y ->operand_catalog x ->operand_catalog y.
Proof.
intros (Gl & D & B & Low) Old z (Gz & Dz & Bz & Lz).
apply Old;refine(conj(eq_trans Gz Gl)(conj(eq_trans Dz D)(conj(eq_trans Bz B) _))).
intros q L;exact(eq_trans(Lz q L)(Low q L)).
Qed.

Lemma operand_catalog_here x:operand_catalog x ->G x.
Proof. intro H;apply H;repeat split;intros;reflexivity. Qed.

Lemma fresh_catalog start x y address lo kb:
mapped x ->mapped y ->fresh_step x y ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
operand_catalog x ->operand_catalog y.
Proof.
intros M My (hp & top & [P T Al Span _ _ D B Old] & Keys & _) PL Before After Low O BA FB Layout Q.
apply(operand_catalog_seed y My).
refine(world_catalog head start x y hp top bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb
M P T Al Span D B _ Before After Low O BA FB (fun a _=>Old a) _ _ Layout (operand_catalog_here x Q)).
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- destruct Layout as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & p & _ & _ & _ & (H & _ & _ & _ & TF & FM & MT & FH & _) & _) & _).
pose proof(heap_fold x hp p P H)as ->;pose proof(w2n_lt hp).
unfold gas_cell;apply Old;rewrite frame_slot_offset by lia;lia.
- destruct Layout as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & p & _ & _ & _ & (H & _ & _ & _ & TF & FM & MT & FH & _) & _) & _).
pose proof(heap_fold x hp p P H)as ->;pose proof(w2n_lt hp).
unfold gas_cell;apply Old;rewrite frame_slot_offset by lia;lia.
Qed.
End Catalog.
End Qz28d1.

Module Qz28d2.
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
Import Qzf8c Qz464 Qz2a0 Qz1 Qzf8d Qz159 Qz17 Qz63 Qz2ff Qz7e Qz50 Qz51 Qz5 Qz162 Qzde9 Qz249 Qz5f Qz4b.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table guestAst.

Import Qz2255.
(* Once the nested code lookup has returned the only possible mutation
   is allocation of a fresh copy of the delegated address. *)
Lemma mapped_price_suffix {F}(s t:state 64 F) ret (P:state 64 F->Prop):
mapped s ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x,P x ->guest_arenas x) ->(forall x y,mapped x ->mapped y ->fresh_step x y ->P x ->P y) ->
(forall b ls rt val z,Qz7e.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t.
Proof.
intros M Run Keep Arena Fresh Code.
assert(Same:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y).
{ intros x y E;exact(Keep x y(f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)). }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) p Check x y r (proj1 Mx) E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(Keep x y G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate,s)=(Some(panSem.Return ret),t))in Run.
pose proof(returned_bind_has_clock _ _ _ _ _ _ _ _ Run)as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]cost_decision,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(arithmetic_reader_sound 12 _ (proj1 delegation_readers) ws pc l ty L (set_locals l(dec_clock mid)) y _ (proj1 Mm) Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D & _ & B & _).
assert(Py:P y)by(exact(Keep mid y Ec D B (Same z mid eq_refl Pz))).
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(mapped_preserved _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq cost_guard cost_buffer,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(cost_guard,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read cost_guard gate after _ Mg Pg (proj1(proj2 delegation_readers)) Guard).
- pose proof(Read cost_guard gate after _ Mg Pg (proj1(proj2 delegation_readers)) Guard)as Pa.
assert(Ma:mapped after)by exact(mapped_preserved _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(copy_twenty_step after fin (strlit "da")cost_src cost_query ret Ma (Arena _ Pa) Decision)
as(u & out & Step & R & Q & Eq).
apply(Same out fin Eq);exact(Read cost_query u out _ (path_mapped _ _ _ _ Ma R) (Fresh _ _ Ma (path_mapped _ _ _ _ Ma R) Step Pa) (proj2(proj2 delegation_readers)) Q).
Qed.
End Qz28d2.

Module Qz28d3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf42 Qzf1e Qz21c2 Qz1cb6 Qz1ef1 Qz21a9 Qz21c5 Qz223f Qz1d6e Qz1918 Qzd62 Qzdb Qzf95 Qz46 Qze5 Qz113c Qz1bb9 Qzd57 Qz45b Qz17 Qz1c0b Qz1aab Qz31f Qz7e Qz5 Qze5f Qz1d Qz162 Qz1a2 Qz5f Qz4b.
Import Qz1a55 Qz13e7 Qz13e5 Qz2f5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.




Lemma setup_expand_catalog (head start x t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site args p ls rt r:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state x ev rec ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->G x ->G t.
Proof.
intros G Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl Gx.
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
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x t M Dom Be _ _ Low Gx).
- intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try (apply K;cbn;tauto).
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name true) after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
Qed.
End Qz28d3.

Module Qz28d4.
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
Import Qz18a Qz2a0 Qz1d6c Qz1a55 Qz1a6b Qz1f17 Qz1d72 Qzd62 Qzdb Qz3 Qz1 Qzf0f Qzd91 Qz46 Qze5 Qzd8a Qz17 Qz13a3 Qz2e4 Qz50 Qz843 Qz684 Qz1a70 Qz5 Qz9fd Qz152 Qzda Qz162 Qze1d Qz4b.
Import Qz1a2 Qz9f7 Qzf80 Qzf42 Qz224f Qzeff Qz7e Qz45b Qz31f.
Import lemmas.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Lemma warm_relative_catalog {F}(head s t:state 64 F) ev r hp addr ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))addr hp(table_bytes r) ->
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 Ready Before Low O After Init.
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
(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row) Hp Ready eq_refl eq_refl eq_refl SetCall).
Qed.


Lemma setup_warm_catalog (head x z:state 64 HostMemory.HostMemory) ev args p ls rt v bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop:
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
mapped x ->frame_record ev ->active_child x ev ->
root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
Qz7e.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
setup_key (set_locals ls(dec_clock x)) ev ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Before Low O After M Fr Act Root Enter.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(s:=set_locals ls(dec_clock x)).
intros Run (addr & Key & start & Start & Rel) Old.
destruct(root_driver_memory_frame x s bs pl rows n bo arr tx log builder msg fence first ev eq_refl Root)as(a & b & Tables & (fl & Rows) & A & B).
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first ev fl a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:table_address a=load_table(memory s)ev 168)by congruence.
assert(Field:gas_cell s msg 152=panSem.Word(table_address a))by(rewrite Addr,A;apply load_cell_word).
assert(Slot:gas_cell s ev 168=Word(table_address a))by(rewrite Addr;apply load_cell_word).
rewrite <-Addr in Rel;pose proof H as H0;unfold heap_ptr_at in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & End & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold load_table in Rel;unfold gas_cell in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.

exact(warm_relative_catalog head s z ev a hp addr v bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Fr M Act Slot Ra H0 Limit Key Run Field Rel Before Low O After
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x s eq_refl Old)).
Qed.
End Qz28d4.

Module Qz28d5.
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
Import Qz1cb5 Qz1157 Qz1d6c Qz1efd Qz1d77 Qz250f Qz1a55 Qz1a6b Qzd62 Qz3 Qz1 Qz1d74 Qz1d75 Qz436 Qz46 Qz22 Qzd57 Qz1192 Qz1155 Qz17 Qz946 Qzdfe Qz13a3 Qz2ff Qz60f Qzef9 Qz7e Qz9ff Qz115a Qzf17 Qz50 Qz1a3 Qzd6c Qz5 Qz1d Qz9ec Qz1a2 Qz1830 Qz5f Qz4b.
Import Qz2235 Qz1170 Qz116d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem ext_code_catalog_key input ctxt s0 k sys ex ef v lower head buf cell dir floor packet stop bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
G ef.
Proof.
intros D start builder G Sys Visit U P Time Sponge Gap After SP Nib OriginHead PL O BA Low Prefix RM C Idx Order Addr Mode Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys Visit)as At.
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
assert(VisitEn:reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)en).
{ exact(Qz1a3.reached_trans _ _ _ _ _ _ Visit ltac:(rewrite Sh;exact In)). }
pose proof(beacon_get_account input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v1
D M0 Sys VisitEn U P (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ex en eq_refl Prefix)
PL Before ltac:(lia) O BA Low SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia))as CacheZ.
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last1 ef Ft1).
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
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:linked_code_cache en2 tx(block_key_address bs))by exact(linked_cache_state_frame u1 en2 _ _ eq_refl C1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(beacon_code_getter head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en2 z2 v2 (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z en2 eq_refl CacheZ)
C2 PL (proj1 Order) Gap ltac:(lia) O BA Low Me2 Sk Body2)as Cache2.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 last2 Final(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z2 u2 eq_refl Cache2)).
Qed.
End Qz28d5.

Module Qz28d6.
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
Import Qz2322 Qz232f Qz25ed Qz1f41 Qz21ae Qzd62 Qz3 Qz1569 Qz13ce Qz436 Qz22 Qzd57 Qz11da Qz17 Qzdfe Qz11d3 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz1a2.
Import Qz2375 Qz225a Qze5 Qz1ca3 Qz248.
Import Qz2862 Qz28d1 Qz28d5 Qz1a55 Qz1a6b Qz1830.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma funds_record_catalog head cell dir floor packet stop address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(before_mark funds_mark(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->
let L:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb /\
operand_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y in
record_words x z rec /\(L x ->L z).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After SP Nib OriginHead PL O BA Low Fr Gap St Handles Here At Enter Run Key L.
destruct(funds_record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Handler U P Time Sponge Order Before KeyGap After Fr Gap St Handles Here At Enter Run Key)as(Rec & Pass).
split;[exact Rec|intros (Lay & Cat);split;[exact(Pass Lay)|]].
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
apply(operand_catalog_seed head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z (mapped_preserved _ _ _ _ Run M)).
exact(ext_code_catalog_key input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After SP Nib OriginHead PL O BA Low
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl
(operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Cat))
RM C Idx Order Addr Mode Run).
Qed.
End Qz28d6.

Module Qz28d7.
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
Import Qz2365 Qz21c5 Qz2366 Qz236b Qz225b Qz225a Qz232e Qz21c1 Qz2432 Qz243f Qz242d Qz2322 Qz234b Qz2257 Qz224f Qz1f41 Qzd62 Qz1ca3 Qzdb Qz3 Qz1 Qz1569 Qz436 Qz46 Qze5 Qz248 Qzd8a Qz473 Qz22 Qzd57 Qz1192 Qz1bed Qzf42 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz1a2 Qz5f Qz4b.
Import Qz2440 Qz25d9 Qz22b1 Qz25fe Qz20fd Qz21b1 Qz25d4 Qz1cc4 Qz9ff Qz1ebf Qz2157 Qz1cb5 Qz1f1f Qz12f9.
Import Qz250f Qz2517 Qz270a Qz1a6b Qz1a55 Qz21b3 Qz2565 Qz21ae Qz1830.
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


Theorem paid_account_catalog head cell dir floor packet stop input ctxt s0 k sys h op ev rec a lower kb:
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
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->Live ev rec a x ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
Packet PL O BA Low SP Nib OriginHead site f args x p ls rt val z Names Here At LiveX Enter Run Sender LayoutX Gx.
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
exact(beacon_get_account input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val
D M0 Sys Path U P (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)
PL Before ltac:(lia) O BA Low SP Nib OriginHead Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
refine(proj1(resident_get_account_live input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val
D M0 Sys Path U P (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)
_ PL Before After O BA Low SP Nib OriginHead Kp Kb Addr Run (N.le_trans _ _ _ Time T))).
destruct(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl LayoutX)
as(ws & it & items & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Base).
exists prior;split;[exists rn,items;exact State|exact Base].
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

pose proof Le as((_ & ((Rz & Cz) & _) & (Ix & _) & _) & _).
refine(alive_catalog input ctxt s0 k sys head cell dir floor packet stop en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After Layout (proj1 Ix) Addr KeyArg _ Run
(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet (proj1(proj1(proj1 Cell))))
PL O BA Low SP Nib OriginHead (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)).
intros w q list0 P0 G0 F0 C0;exact(conj(Rz list0 F0)(Cz w q kb C0)).
Qed.
End Loss.
End Qz28d7.

Module Qz28d8.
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
Import Qz21c5 Qz285a Qz2252 Qz2862 Qz2316 Qz2863 Qz21c8 Qz225a Qz232e Qz2323 Qz2375 Qz21c1 Qz2251 Qz236d Qz2255 Qz2440 Qz242d Qz2322 Qz232f Qz25f2 Qz21c6 Qz223f Qz2240 Qz224f Qz21c7 Qz285e Qz1f41 Qz21ae Qzd62 Qz1ca3 Qzdb Qz3 Qz1569 Qzf91 Qzf8d Qz13ce Qz436 Qze5 Qz2bf Qz248 Qzd8a Qz473 Qz113c Qz22 Qzd57 Qz1bed Qz45f Qz1f24 Qzf1e Qzf42 Qz17 Qzdfe Qz944 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qzf70 Qz1a2 Qz2075 Qz5f Qz64.
Import Qz28d1 Qz28d2 Qz28d3 Qz28d4 Qz1a6b Qz1a55 Qz28d6 Qz1830.
Import Qz28d7 Qz21b3.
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

Lemma paid_catalog head cell dir floor packet stop input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n pl+64<=w2n bs ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb /\operand_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target G0 SP Nib OriginHead PL FL O BA FB Gs Packet.
pose proof(operand_catalog_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(operand_catalog_seed head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(paid_sites_at s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init (proj1 Seed) Fr Stack)as Price.

pose proof(fun site args x p ls rt v z=>funds_record_catalog head cell dir floor packet stop address lo kb buf input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After SP Nib OriginHead PL O BA FL Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\operand_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x).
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
{ intros x z D0 ((Lx & Qx) & T);exact(conj(conj(refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(ShiftQ x z (proj1 D0) Qx))(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(paid_record_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(expand_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2 Lx) CellX (proj1 Lx0))|].
exact(SeedQ z (mapped_preserved _ _ _ _ Body Mx)
(setup_expand_catalog head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site' args p ls rt v (proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good (HereQ x (proj2 Lx0)))). }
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
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
split;[exact(paid_account_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender (proj1 Lx0))|].
exact(SeedQ z (mapped_preserved _ _ _ _ Body Mx)
(paid_account_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop
input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
Packet PL O BA FL SP Nib OriginHead site f args x p ls rt val z Account Here Visit I0 Enter Body Sender (proj1 Lx0)(HereQ x (proj2 Lx0)))). }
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
3:{ split;[exact(warm_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key (proj1 Lx0))|].
exact(SeedQ z (mapped_preserved _ _ _ _ Body Mx)
(setup_warm_catalog head x z ev args p ls rt val bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop Before FL ltac:(lia) ltac:(lia) Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Enter Body Key (HereQ x (proj2 Lx0)))). }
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
enough(Z:Live ev rec a z /\record_words s z rec /\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(mapped_price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\LayoutAt y) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E Dom B (Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ split;[|refine(ShiftQ u y _ (proj2 Su))].
2:{ refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
refine(refund_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory u y _) (proj1 Su)).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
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
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qz28d8.

Module Qz28d9.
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
Import Qz23c8 Qz23ca Qz2245 Qz21b3 Qz28d1 Qz1f44 Qz28d8 Qz225a Qz21c1 Qz1a55 Qz2068 Qz242d Qz2322 Qz28c6 Qz223e Qz1f41 Qz2244 Qzd62 Qz1ca3 Qz3 Qz13d6 Qz13ce Qz436 Qze5 Qz248 Qzd8a Qz473 Qz113c Qzd57 Qz45b Qz45f Qzf42 Qz191 Qz17 Qzdfe Qz60f Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz1830 Qz5f.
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

Lemma paid_exit_reads head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:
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
paid_addresses u en ->Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->read_head bs pl rows n bo arr tx log builder msg fence first mid) ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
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
assert(Reject:forall pre,Live ev rec (ev+n2w 112)%w pre ->rejection_tail pre t ev ->
read_head bs pl rows n bo arr tx log builder msg fence first t).
{ intros pre L Tail;exact(rejection_reads s pre t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Gap L Tail). }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(funds_run h t f0 r ev (fun _=>True) Kind Shape Exec (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L & Q).
exact(Reject t LiveP (rejection_tail_same t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L & Q).
pose proof(operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(rejection_tail pre t ev))as[Tail|No].
{ exact(Reject pre LiveP Tail). }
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
exact(read_frame bs pl rows n bo arr tx log builder msg fence first mid t Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
End Qz28d9.

Module Qz28da.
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
Import Qz238c Qz2388 Qz239b Qz27a4 Qz243b Qz243d Qz239a Qzdb Qz3 Qz2a5 Qz1 Qz13ce Qzd91 Qz150 Qz46 Qz2b2 Qze5 Qz13af Qzdf8 Qz2e3 Qzd8a Qz22 Qz4aa Qz2f0 Qz17 Qz13a3 Qzdc8 Qzd97 Qz2b4 Qz504 Qzef7 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz51 Qz843 Qz4b7 Qzeba Qz1a3 Qz5 Qz1d Qz1c4b Qz1c4a Qz96d Qz162 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Lemma open_handles input ctxt s0 k s t msg kind ret hp fp sp hA hK:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start(function_body guestFn_frame_open)s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->w2n(load_table(memory s)msg 120)+63<dimword 64 ->
gas_cell s msg 152=panSem.Word hA ->gas_cell s msg 160=panSem.Word hK ->
w2n hA+32<=scratchStart ->w2n hK+32<=scratchStart ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
gas_cell t child 168=panSem.Word hA /\gas_cell t child 176=panSem.Word hK.
Proof.
intros D start R Kd Ms P O Low Fit F120 GA GK BA BK Run.
assert(LA:load_table(memory s)msg 152=hA)by(unfold load_table;unfold gas_cell in GA;rewrite GA;reflexivity).
assert(LK:load_table(memory s)msg 160=hK)by(unfold load_table;unfold gas_cell in GK;rewrite GK;reflexivity).
destruct(older_opened_snapshots input ctxt s0 k s t msg kind ret hp fp sp D R Kd Ms P O Low Fit F120
ltac:(intros i[-> | ->];[rewrite LA;exact BA|rewrite LK;exact BK])Run)as(child & -> & Ev & (CA & CK) & _ & _).
exists child;split;[reflexivity|split;[exact Ev|split]].
- rewrite load_cell_word,CA,LA;reflexivity.
- rewrite load_cell_word,CK,LK;reflexivity.
Qed.

Lemma paid_handle_publication input ctxt s0 k lower (s t:S) ev rec tail root stack aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start begin_generic s ->
lower<=clock(snd(evaluate(begin_generic,s))) ->
gas_cell s ev 168=panSem.Word aa ->gas_cell s ev 176=panSem.Word ak ->
w2n aa+32<=scratchStart ->w2n ak+32<=scratchStart ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->message_site_mode false s t ev rec ->
readable_launch_rows s ->
exists child cr,active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
gas_cell t child 168=panSem.Word aa /\gas_cell t child 176=panSem.Word ak.
Proof.
intros D start U Pairs Root Time HA HK BA BK.
intros Chain Nest Ms Ga Fr0 Gap0 ((Ev & Old & Emp0 & _) & _) Between
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len) Rows.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S0;injection S0 as <-.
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
{ intros a H;rewrite (Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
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
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
destruct(open_handles input ctxt s0 k en opened msg (n2w 1) (ValWord child) hp fp msg aa ak
D (reached_trans _ _ _ _ _ _ Root LocalOpen) K M P Ord (N.le_refl _) Room CodeRoom
ltac:(unfold gas_cell;rewrite(f_equal fst Data:memory en=memory site);exact(eq_trans Addr HA))
ltac:(unfold gas_cell;rewrite(f_equal fst Data:memory en=memory site);exact(eq_trans Stor HK))
BA BK Open)as(c & [= <-] & _ & AA & AK).
pose proof(reached_trans _ _ _ _ _ _ Root LocalStart)as Reach.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Reach (or_introl eq_refl))as Empty.
assert(Mapped:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ LocalStart))as Tf.
rewrite Body in Tf.
destruct(paid_start_debit input ctxt s0 k lower entry final child cr out msg D Mapped Reach Empty Ev' Cur' Fr Gap Bottom Ptr Q U Pairs Tf Body)
as(Ef & Cf & _ & KeepF).
exists child,cr;unfold active_child in *;rewrite(f_equal snd Final:globals t=globals final).
refine(conj Ef(conj Cf(conj Fr(conj Bottom(conj Gap _))))).
assert(L:forall i,i=168 \/i=176 ->gas_cell t child i=gas_cell opened child i).
{ intros i I;destruct(handle_outside_handler child cr i Fr Gap I)as(Away & Hi).
unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final).
rewrite KeepF by first[lia|now right|left;right;exists i;auto|exact Away].
apply Above;lia. }
rewrite !L by auto;auto.
Qed.
End Qz28da.

Module Qz28db.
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
Import Qz28cb Qz2068 Qz2722 Qz170d Qzf0a Qzdb Qze5 Qzd8a Qzf1e Qz19a2 Qzef9 Qz843 Qzdea Qzd6c Qz5 Qz9fd.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma linked_warm_bound {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
w2n(load_table(memory s)ev 168)+32<=scratchStart /\w2n(load_table(memory s)ev 176)+32<=scratchStart.
Proof.
intros ((hp & old & fresh & warm & H & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _) & (bound & R) & L).
destruct(rollback_warm_members s hp bound ev msg old fresh warm a b _ W Group R L)as(_ & Ta & Tb).
destruct R as(A & B & _);rewrite <-A,<-B.
change(w2n hp<=scratchStart)in Lim.
assert(Bound:forall r,reusable_instance_ready s hp r ->w2n(table_address r)+32<=scratchStart).
{ intros r (Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str (table_address r) 88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
lia. }
exact(conj(Bound a(proj1 Ta))(Bound b(proj1 Tb))).
Qed.

Lemma paid_rejoin (pre t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ev child cr:
paid_read_heap pre bs pl rows n bo arr tx log builder msg fence first t ->
message_warm_order pre msg ->child_message_links pre ev msg ->
active_child t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell t child 168=panSem.Word(load_table(memory pre)ev 168) ->
gas_cell t child 176=panSem.Word(load_table(memory pre)ev 176) ->
(exists e r,startup_stack t e r) ->read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros (((T & _) & _ & Slots & _) & Reads) Order (A & B) Ev Cur Fr Lo Gap AA AK (e & r & St).
pose proof St as(E & C & _);unfold active_child in *;rewrite Ev in E;injection E as <-.
rewrite Cur in C;injection C as <-.
assert(M:forall i,i=152 \/i=160 ->load_table(memory t)msg i=load_table(memory pre)msg i).
{ intros i I;unfold load_table;f_equal;apply Slots;destruct I as[->| ->];cbn;auto. }
refine(reads_to_head t child cr bs pl rows n bo arr tx log builder msg fence first T _ Reads Fr Lo Gap St _).
- unfold message_warm_order;rewrite !M by auto;exact Order.
- unfold child_message_links;rewrite !M by auto;rewrite <-A,<-B.
unfold load_table at 1 3;unfold gas_cell in AA,AK;rewrite AA,AK;auto.
Qed.
End Qz28db.

Module Qz28dc.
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
Import Qz239c Qz238c Qz2565 Qz1a44 Qz28b9 Qz2245 Qz25ef Qz2100 Qz21b3 Qz2388 Qz23a7 Qz210f Qz28cf Qz28d9 Qz23a5 Qz260f Qz225a Qz232e Qz28da Qz28db Qz21c1 Qz23a4 Qz1a55 Qz28b7 Qz2014 Qz2068 Qz2432 Qz243b Qz2430 Qz2444 Qz243d Qz243f Qz28c5 Qz2248 Qz1f41 Qz2398 Qz1f42 Qzd62 Qzdb Qz3 Qz13ce Qz436 Qzd91 Qz1bf Qzdf8 Qz2e3 Qzd8a Qz473 Qz1ba9 Qzd57 Qz1ad0 Qz45f Qzf42 Qz17 Qz2a3 Qz90 Qz2ff Qz1c3f Qz60f Qzef9 Qz7e Qz9ff Qz50 Qz51 Qz843 Qz1a3 Qz5 Qz1d Qz9ec Qz1830 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem paid_dispatch_head_reads cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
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
(exists e c,startup_stack t e c) ->read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (Target0 & Marks & _)
Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs Post.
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
refine(launch_dispatch_reads s t op bs pl rows n bo arr tx log builder msg fence first
Ms ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(paid_exit_reads s bs pl rows n bo arr tx log buf address msg fence first lo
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

pose proof(paid_context_joint s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as JointPre.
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
pose proof(paid_child_reads pre bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop ev sys
input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt
(mapped_preserved _ _ _ _ Exec Mh) Gpre E Good L0 PL BO BA FL Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Root Path) Inp FP FB
(joint_to_reads pre bs pl rows n bo arr tx log builder msg fence first JointPre))as Heap.
destruct(linked_warm_bound pre bs pl rows n bo arr tx log builder msg fence first ev a b New)as(BA0 & BK0).
assert(LenLog:log_between en ev rec).
{ unfold log_between,gas_cell;rewrite (f_equal fst Same:memory en=memory pre);exact Log. }
assert(Cen:current_chain en ev rec tail).
{ exact(conj (proj1(proj1 St))(conj (proj1(proj2(proj1 St)))
(spill_chain_memory pre en ev rec _ (f_equal fst Same) (proj2(proj2 PreChain))))). }
assert(K:forall i,gas_cell en ev i=panSem.Word(load_table(memory pre)ev i)).
{ intros i;unfold gas_cell;rewrite(f_equal fst Same:memory en=memory pre);exact(load_cell_word pre ev i). }
destruct(paid_handle_publication input ctxt s0 k lower en mid ev rec tail root stack _ _ D U P Here Clock
(K 168)(K 176) BA0 BK0 Cen N Men Aen Fr Sep St LenLog
(reached_message_site_mode false en mid ev rec (proj1 Men) Aen Fr Sep St LenLog Logic.I Gen) Rows)
as(ch & cr & ActC & CurC & Fc & LowC & GapC & AA & AK).
refine(paid_rejoin pre mid bs pl rows n bo arr tx log builder msg fence first ev ch cr Heap (proj1(proj1(proj2 Gpre))) (proj2(proj2 New)) ActC CurC Fc LowC GapC AA AK _).
destruct Post as(e & c & S0).
exists e,c;exact(startup_stack_frame_eq t mid e c (eq_sym(eq_trans(End value Ret)Out)) S0).
Qed.
End Qz28dc.

Module Qz28dd.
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
Import Qz1ef2 Qz1ef1 Qz1cc4 Qz22b1 Qz2414 Qz2626 Qz2565 Qz1f40 Qz21b1 Qz20fd Qz1d6e Qz1f1f Qz1f41 Qz21ae Qz2157 Qzd62 Qz3 Qz436 Qz1a85 Qz1bf Qzdf8 Qzd57 Qzdfe Qz60f Qz7e Qz50 Qz5 Qz1181 Qz1d Qz9ec Qz162 Qz1c8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem guard_storage input ctxt initial k sys d (s a en z t:S) ca lower kb m (fp:word 64) root site
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)en ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
reached root a site en ->globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->
creation_trace en ca z ->state_frame t=state_frame z ->
storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->
storage_layout boot t bs pl rows n bo arr tx log buf address msg fence first lo kb /\Step t.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Stored Old.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall ws item L,cache_placed a ws bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
floored_rows a bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
cache_prefix a ws item kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\cache_placed t ws bs).
{ intros ws item L Placed Gap Ra Ca.
pose proof Stored as(w & q & _ & Work & _ & _ & _ & C & _).
destruct(live_cache_unique a ws item w q (proj1 Ca)(proj1 C))as(-> & ->).
destruct(cache_slot_below_block a ws bs item(proj1 Ca)Placed)as(Base & Span).
pose proof(reached_domain _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(trace_storage_layout input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock
(storage_layout_frame boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Tables K Floor Order High After Work Base Span Gap _ _ Trace)as Result.
- pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+ constructor;[exact H|unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|
rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+ intros key [<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+ intros key [<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros;apply Outside;lia.
- destruct Result as(Rz & Cz & Band).
refine(conj(rows_frame_step z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End Rz)
(conj(cache_frame_eq z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Cz)_)).
apply(cache_placed_slab a t ws bs item kb pl rows n bo arr tx log builder msg fence first Ca Placed).
pose proof Ca as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max.
intros q Bottom Top;rewrite(f_equal memory End:memory t=memory z),(Band q ltac:(lia) Top);apply Outside;lia. }
split.
- destruct Stored as(ws & item & L & Work & PW & Placed & LL & C & Gap & Rows).
destruct(Move ws item L Placed Gap Rows C)as(Rt & Ct & Pt).
exists ws,item,L;exact(conj Work(conj PW(conj Pt(conj LL(conj Ct(conj Gap Rt)))))).
- intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Ra & Ca).
pose proof Stored as(w & q & _ & _ & _ & Pa & _ & C & _).
destruct(live_cache_unique a ws item w q (proj1 Ca)(proj1 C))as(-> & ->).
destruct(Move ws item L Pa (proj1 Gap) Ra Ca)as(Rt & Ct & _);exact(conj Rt Ct).
Qed.
End Qz28dd.

Module Qz28de.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz232c Qz232b Qz2330 Qz2316 Qz225a Qz232e Qz2322 Qz285e Qz1f41 Qz21ae Qzd62 Qz3 Qz1 Qz1cad Qz13ce Qze5 Qzd57 Qz7 Qz17 Qz2ff Qz7e Qz50 Qz51 Qz843 Qzf83 Qzf0b Qz5 Qz64.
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

Theorem creation_warm_storage (start x t:S) ev rec ca kb:
let a:=(ev+n2w 112)%w in
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word x(strlit "contract_address")ca ->
warm_relative_key x(load_table(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(warm_call,x)=(None,t) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros a M Fr Gap Cls Before After Key Safe ((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga) Write Layout.
destruct(creation_site x ev rec 112 Fr Gap (proj1(proj2 Wa)) eq_refl)as(_ & _ & _ & _ & Cell).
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
exact(storage_layout_frame start z (set_locals (locals x)z) bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl
(warm_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a warm_args p l sh _
M Fr Gap Cls Before After Lx Bf Ga Cell Enter Body I (ex_intro _ ca(conj Arg Safe)) Layout)).
Qed.
Definition storage_warmed_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists u w final,
reached after_sender post gc_rest1 u /\state_frame u=state_frame post /\
evaluate(warm_call,u)=(None,w) /\reached after_sender post after_warm w /\
has_word w(strlit "contract_address")ca /\Live ev rec (ev+n2w 112)%w w /\
storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb /\
record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,runtime_tables_owning w bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_warm,w)=(o,final) /\state_frame last=state_frame final.

Theorem reach_warm_storage (start:S) kb (post last:S) ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word post(strlit "contract_address")ca ->warm_relative_key post(load_table(memory post)ev 168)ca ->
Live ev rec (ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,runtime_tables_owning post bs tx msg fence first owns /\owns ca 24) ->
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_warming post last o ->storage_warmed_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm.
destruct(reach_warm s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u & w & final & At & Eq & Call & Site & Kw & Lw & Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:has_word u(strlit "contract_address")ca)by(unfold has_word in Kw;rewrite (discard_call_locals _ _ _ _ Call) in Kw;exact Kw).
assert(SafeU:warm_relative_key u(load_table(memory u)ev 168)ca).
{ change(warm_relative_key(state_frame u)(load_table(memory(state_frame u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After (f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)L)as Lu.
exact(creation_warm_storage start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call
(storage_layout_frame start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)).
Qed.
End Loss.
End Qz28de.

Module Qz28df.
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
Import Qz21c5 Qz2331 Qz232b Qz28de Qz21b1 Qz2316 Qz20fd Qz225a Qz232e Qz2340 Qz261c Qz25d4 Qz1f41 Qz2157 Qzd62 Qz3 Qz1 Qz13d6 Qz13ce Qz436 Qze5 Qzd57 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qzf0b Qz5 Qz1d Qz64.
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

Definition storage_alive_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post after_alive v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\
storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_alive,v)=(o,final) /\state_frame last=state_frame final.

Theorem reach_alive_storage input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
storage_warmed_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
storage_alive_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(u & w & fin & _ & _ & _ & At & Key & L & LayoutX & _ & High & (owns & R & Own) & Run & Exit).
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
exists v,final;refine(conj (reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block w ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique w ws item w0 q (proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:setter_band en z ws bs).
{ exact(resident_alive_band ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q (N.le_trans _ _ _ (executing_stack_floor s ev rec St) Q))).
- exists more;exact(conj(owning_state_frame z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qz28df.

Module Qz28e0.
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
Import Qz2344 Qz2342 Qz232b Qz28df Qz2343 Qz2318 Qz225a Qz25f2 Qz21c6 Qz1f41 Qzd62 Qzdb Qz1 Qze5 Qz1c32 Qzd57 Qz17 Qzed4 Qz2ff Qz7e Qz50 Qz1a3 Qzf0b Qz5.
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

Lemma gas_refund_path x z ev:frame_record ev ->gas_step x z ev ->refund_path x z.
Proof.
intros Fr (G & D & B & W).
refine(refund_memory x z(conj G(conj D(conj B _)))).
intros a A;apply W;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia].
Qed.

Definition storage_deploy_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post deploy_site v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_site,v)=(o,final) /\state_frame last=state_frame final.

Theorem reach_deploy_storage start kb post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
storage_alive_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
(exists v,Live ev rec (ev+n2w 112)%w v /\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\local_refund ev rec v last /\refund_path v last) \/
storage_deploy_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F (v & final & At & Key & L & Lv & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(gas_cut ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self (fun _ _=>eq_refl) F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(gas_positions post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:local_refund ev rec v final).
{ refine(refund_fields_step ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
split;[|exact(refund_trans v final last (gas_refund_path v final ev Fr (conj G(conj D(conj B W))))(refund_same final last Exit))].
exact(refund_join ev rec v final last Back(refund_equal ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(gas_positions post v u ev rec Fr Gap High Move)as(Rec & Fields).
pose proof(refund_storage start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (gas_refund_path v u ev Fr Move) Lv)as StoredU.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Rec(conj Fields(conj _ (conj Tail(eq_trans Exit End))))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qz28e0.

Module Qz28e1.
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
Import Qz21c5 Qz22b0 Qz21b1 Qz20fd Qz225a Qz232e Qz234b Qz25d9 Qz1f41 Qz2157 Qzd62 Qz3 Qz1 Qz436 Qze5 Qz22 Qzd57 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz51 Qzc2c Qz1a3 Qzf0b Qz5 Qz1d.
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

Theorem deploy_account_storage input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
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
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->
C en ->evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
exists x last,reached (function_body guestFn_account_deployable) en deploy_checks x /\has_word x(strlit "addr")target /\
Held x /\C x /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\state_frame z=state_frame last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored (owns & R & Own) Live Run.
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
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(owning_state_frame mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block en ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof Live as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique en ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Le as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries e bs tx msg fence first target
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Al (proj2(proj2 Ix)))as(Tk & Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
pose proof(resident_getter_band input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top (proj1 Ix) Work Sponge Tk Bk eq_refl Get (N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
Qed.
End Qz28e1.

Module Qz28e2.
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
Import Qz21c5 Qz2344 Qz2342 Qz232b Qz28e0 Qz28e1 Qz234d Qz2316 Qz225a Qz232e Qz1f41 Qz21ae Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qz436 Qze5 Qzd57 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qzf0b Qz5 Qz1d Qz64.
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

Definition storage_checked_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\has_word x(strlit "addr")ca /\
Live ev rec (ev+n2w 112)%w x /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell x ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
state_frame z=state_frame exit /\reached after_sender post gc_t2 z /\
has_word z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_checks_storage input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
storage_deploy_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
storage_checked_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & Stored & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(run_deployable w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(deploy_account_storage input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(Qz21ae.storage_layout_frame start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & StoredX & Keep & Rest & Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(gas_positions w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qz28e2.

Module Qz28e3.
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
Import Qz21c5 Qz2344 Qz2342 Qz232b Qz22b0 Qz28e2 Qz2354 Qz261e Qz21b1 Qz2316 Qz20fd Qz225a Qz232e Qz2358 Qz25d4 Qz1f41 Qz235b Qz2157 Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qz436 Qze5 Qzd57 Qz17 Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d Qz64.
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

Definition storage_collision_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\has_word z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec (ev+n2w 112)%w z /\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell z ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_collision_storage input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
storage_checked_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
storage_collision_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & Stored & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q0 & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q0 (proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec (ev+n2w 112)%w).
set(Hold:=fun u:S=>runtime_tables_owning u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u /\Hold u /\setter_band x u ws bs /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,state_frame b=state_frame a ->Ok a ->Ok b).
{ intros a b E (I & H & Band & Keep).
refine(conj (paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal (@memory_globals HostMemory.HostMemory)E)(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)I)
(conj (owning_state_frame a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj (fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Mx) Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & Bm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries m bs tx msg fence first ca (ex_intro _ owns(conj Rm Own)) Al (proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark) Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
pose proof(deploy_mark_band ws m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj (fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q))))).
destruct(Move y a Ea Oy)as(La & Ra & Ba & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
pose proof(root_paid_band ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj (fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q)))))). }
destruct(Move exit z Ez Result)as(Lz & Rz & Bz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(gas_positions x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj (ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- pose proof Lz as((_ & ((R1 & C1) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia) High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qz28e3.

Module Qz28e4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2378 Qz21c5 Qz237e Qz2618 Qz237d Qz2324 Qz2874 Qz23c2 Qz2377 Qz21b1 Qz20fd Qz21c8 Qz225a Qz21c1 Qz235f Qz2433 Qz242d Qz2322 Qz232f Qz25f2 Qz21c6 Qz223f Qz2240 Qz224f Qz21c7 Qz285e Qz1f41 Qz21ae Qz2157 Qzd62 Qzdb Qz3 Qz2f5 Qz1569 Qz437 Qz2da Qz13ce Qz436 Qz1bf Qze5 Qz113c Qz22 Qzd57 Qz1bed Qz1c94 Qz400 Qz1cab Qz45f Qz1f24 Qzf1e Qzf42 Qz17 Qzdfe Qz944 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz51 Qz1a3 Qz435 Qz5 Qz1d Qz5f.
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

Theorem creation_storage_prefix input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->
reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(Qz235f.creation_cut early second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
Live ev rec watch pre /\record_words s pre rec /\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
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
pose proof(creation_storage_buffers s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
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
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(checked_pair_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre (reached_root _ _) _ Run Flow).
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
intros site f args Name Here x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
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

apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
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
End Qz28e4.

Module Qz28e5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz2324 Qz28e4 Qz2316 Qz225a Qz21c1 Qz2430 Qz2322 Qz2248 Qz2397 Qz223f Qz224f Qz1f41 Qz2387 Qz2398 Qzd62 Qzdb Qz3 Qz2da Qz13ce Qz1b19 Qz436 Qz1bf Qze5 Qz2e3 Qz113c Qzd57 Qz1bed Qz45f Qzf42 Qzdfe Qz13a3 Qz60f Qz7e Qz50 Qz5 Qz1d Qz162 Qz5f Qz64.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem creation_storage_setup input ctxt s0 k sys d lower h pre second r ev rec kb tail root stack l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->
reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(creation_prefix second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->current_chain s ev rec tail ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_launcher bs tx msg fence first s ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\upper_switch s pre ev rec /\
readable_launcher bs tx msg fence first pre /\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap St
Nest Xs Chain Hp Hi LayoutTick Init Seed Old.
pose proof(proj1 Old ev (proj1 Chain))as Target.
destruct Init as(a0 & b0 & Linked).
pose proof(ex_intro _ a0(ex_intro _ b0 Linked):root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev)as Init.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->copy_clear ev rec' watch ->
handler_outside ev rec' watch ->cellP s ev rec' watch(memory s watch) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre /\
Qz2322.record_words s pre rec' /\storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros rec' watch Gap' Cls Hand Cell.
exact(creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow
Before After Buf Arena Fr Gap' (proj1 Cell) Cls Hand Cell LayoutTick Init Seed Target). }
destruct(creation_site s ev rec 112 Fr Gap (proj1 Xs) eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre & Keep & LayoutPre).
pose proof LivePre as(((Pres & Stack & _ & Slot) & (Data & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _).
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
pose proof(setup_upper s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell s msg i).
{ intros i [<-|I];[exact Msg|].
refine(saved_handles s pre ev msg (proj2(proj2 Linked)) (proj2(proj2 New)) _ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up)) j ltac:(cbn;lia)). }
refine(conj LivePre(conj Keep(conj Up(conj _ LayoutPre)))).
refine(readable_local s pre ev rec tail root stack bs tx msg fence first
Chain Nest (proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack) _
(regions_to_reserved _ _ _ _ _ _ _ Pres) Handles (fun i I=>Keep i ltac:(lia)) Slot (fun _=>Marks) Old).
intros q ([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
Qed.
End Setup.
End Qz28e5.

Module Qz28e6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c3f BBCopy Qz20b5 Qz20ff Qz20fe Qz2097 Qz3 Qz1cad Qz1b19 Qz1bf Qz1c6 Qz2e3 Qz113c Qz13c1 Qz17 Qz2a3 Qz13a3 Qz90 Qz60f Qz62f Qz7e Qz50 Qz1b90 Qz1a3 Qz5 Qz1d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
End Qz28e6.

Module Qz28e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1cb6 Qz1ef1 Qz20fd Qz1ef3 Qz1f41 Qz21ae Qzd62 Qz3 Qz2f5 Qz1 Qz1caf Qz2df Qz1bf Qz473 Qzd57 Qz45b Qz1ca8 Qz17 Qz90 Qz10 Qz1911 Qzef9 Qz7e Qz50 Qz51 Qz13e8 Qz1919 Qz5 Qzc Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma launch_storage_dispatch (start s u:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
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
exact(storage_layout_frame start t (set_locals (locals s) z) bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin (proj1(Step h t _ At En Hr I (fun _ _=>Fin)))).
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
destruct(storage_layout_frame start t entry bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin Layout)
as(ws & item & items & Work & PW & Placed & Loc & Cache & Sep & Rows).
destruct(startup_stack_data t entry ev rec (f_equal (@memory_globals _) Fin) St)as(Ev & Cur & Empty & _).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(storage_layout_frame start last u bs pl rows n bo arr tx log buf address msg fence first lo kb Before After End).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Sep _)))))).
+ apply(cache_placed_slab entry last ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Words;change(w2n heap_limit)with scratchStart in Max;lia.
+ refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first entry last _ _ D B _ Cache).
* intros key J0;apply Keys;apply in_or_app;now left.
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Exec).
* intros q Bound;apply Words;lia.
+ apply(rows_dispatch_words bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo items Before After entry last (function_body guestFn_frame_exception) _ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ ((function_body guestFn_frame_exception),entry)(proj1 Mz) _ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros q Bound;apply Words;lia.
Qed.
End Qz28e7.

Module Qz28e8.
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
Import Qz21c5 Qz20b5 Qz2327 Qz2324 Qz235d Qz28e4 Qz28e5 Qz28e6 Qz1a44 Qz28e7 Qz21b3 Qz2316 Qz20fe Qz225a Qz21c1 Qz235f Qz2447 Qz2430 Qz2322 Qz1f41 Qz21ae Qz2387 Qz1843 Qzd62 Qz3 Qz1cad Qz13ce Qz436 Qz1bf Qz2b2 Qze5 Qzd8a Qz473 Qz1ba9 Qzd57 Qz45b Qz1ad0 Qz1cab Qzf42 Qz191 Qz17 Qz2a3 Qz90 Qz2ff Qz60f Qz1911 Qzef9 Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz64.
Import Qz242d.
Import Qz2388 Qz13a3 Qz2e3.
Import Qz2100 Qz25ef.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_storage_case (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->readable_target bs tx msg fence first s ev ->
log_between s ev rec ->
(exists tail root stack,current_chain s ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid y r ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
record_words s pre rec ->upper_switch s pre ev rec ->readable_launcher bs tx msg fence first pre ->Q pre ->
evaluate(gc_body,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
readable_sender_getter en mid ev bs tx msg fence first o ->
Q y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem creation_storage_dispatch op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=240 \/op=245) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
creation_storage_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) Old
Layout Good SP Next.
pose proof Old as(Target0 & Marks & _).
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
refine(launch_storage_dispatch start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,function_body(opcode_decl op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
pose proof(creation_storage_setup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
destruct(creation_run h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as((((_ & St & _) & _) & _) & _ & _ & _ & Y).
split;[exact Y|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Read)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame y=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans (Throw ex Fail)(eq_trans Back (eq_sym Eq)))as Y.
split;[exact(storage_layout_frame start pre y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Y LP)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(startup_stack_data pre y ev rec(f_equal (@memory_globals _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz64.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep (proj1 X) (Target0 ev E)
(log_between_packet _ _ _ (proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N)))) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _).
change(w2n hp<=scratchStart)in Hi.
exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qz28e8.

Module Qz28e9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23ee Qz28e3 Qz2344 Qz2342 Qz232b Qz28e0 Qz23ef Qz225a Qz242d Qz25f2 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qze5 Qzd57 Qz17 Qz2ff Qz7e Qz50 Qz1a3 Qzf0b Qz5.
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

Definition storage_nonce_entry (start:S) kb (post last:S) ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\readable_key bs tx msg fence first en addr /\
Live ev rec (ev+n2w 112)%w en /\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell en ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_nonce_storage start kb (x z last:S) ls rt val addr ev rec ca o:
code x=guest_table ->
Qz7e.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
storage_collision_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
storage_nonce_entry start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & Stored & Rec & Fields & (owns & R & Own) & Run & End).
pose proof(collision_sender x z p ls rt val addr C Ent A (proj1 M) At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp (proj1(proj1 St)) F Run)as(hit & u & stop & To & Step & Loc & Arm & Exit).
assert(K:has_word u(strlit "sender_address")addr)by(unfold has_word;rewrite Loc by(right;reflexivity);exact Sender).
destruct(nonce_run u stop hit addr o (path_mapped _ _ _ _ Mp To) K F Arm)
as(en & fin & rv & after & Site & Init & Arg & Body & Out & Names & Next & Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G & D & B & W).
refine(conj(eq_trans(f_equal (@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal (@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal (@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le & _ & Hold).
destruct(gas_positions p p en ev rec Fr Gap (fun _ _=>eq_refl) G)as(Re & Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
pose proof(refund_storage start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (gas_refund_path p en ev Fr G) Stored)as Storage.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj (readable_key_regions bs tx msg fence first s en addr (proj1(proj1(proj1 Le))) Key)(conj Le(conj Storage(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
End Loss.
End Qz28e9.

Module Qz28ea.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz21c5 Qz23a1 Qz232a Qz22b1 Qz21b1 Qz2316 Qz20fd Qz225b Qz225a Qz232e Qz244d Qz242d Qz25d9 Qz25d4 Qz1f41 Qz2157 Qzd62 Qz3 Qz1 Qz1cad Qz13ce Qz436 Qze5 Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qzed4 Qz60f Qz7e Qz9ff Qz50 Qz1a3 Qz1a51 Qz5 Qz1d Qz64.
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

Theorem creation_sender_storage input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached Qz1d.entry_call start main sys ->reached main sys gc_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
state_frame pre=state_frame en ->Live ev rec a pre ->clear_step en x ev ->
reached gc_body en(function_body guestFn_get_account)g ->
has_word g(strlit "addr")target ->readable_key bs tx msg fence first en target ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post.
pose proof(proj1(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls z val target
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_ & ((Rz & Cz) & _) & _) & _).
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:clear_step pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold clear_step;rewrite(f_equal globals E:globals pre=globals en),(f_equal (@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal (@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(clear_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block pre ws bs item (proj1 Cx) Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique pre ws item w q (proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0 (Rz rows0 Alive))))))).
apply(cache_placed_slab pre post ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
assert(High:w2n bs<=scratchStart).
{ destruct(proj1(proj1 Ix))as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi;lia. }
enough(Band:setter_band g z ws bs).
{ intros q0 Low0 High0;change(memory z q0=memory pre q0).
rewrite(Band q0 ltac:(lia) High0).
apply(proj2(proj2(proj2 Frame)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Addr Low End (proj1(proj1 Ix))).
+ assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ R (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct(created_key_reads g bs tx msg fence first target Key (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End (proj1(proj1 Ix)) Work Floor Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End Qz28ea.

Module Qz28eb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cc4 Qz22b1 Qz2578 Qz2565 Qz1f40 Qz21b1 Qz20fd Qz225a Qz242d Qz1f1f Qz1f41 Qz2608 Qz1f42 Qz2157 Qzd62 Qz3 Qz1eb6 Qz1 Qz1a85 Qz1bf Qze5 Qz1baa Qzd57 Qz17 Qzdfe Qz7e Qz1a3 Qz5 Qz1d Qz9ec.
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

Theorem storage_nonce_commit input ctxt s0 k d kb ev rec (u t:S) v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_modify_state_commit)u ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped u ->has_word u(strlit "addr")addr ->readable_key bs tx msg fence first u addr ->
Live ev rec (ev+n2w 112)%w u ->
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run.
destruct LiveU as(((_ & Stack & _) & ((Rows & Cache) & _) & ((Ix & _) & Fields & Links) & _) & _).
destruct Layout as(ws & item & L & Work & PW & Placed & LL & Cx & Sep & Seed).
destruct Stored as(w & q & items & _ & _ & Pu & _ & Cu & _).
destruct(live_cache_unique u ws item w q (proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(row_transfer_tables u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
pose proof At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
assert(Kind:separated_account_commit_key tx addr \/created_key u bs tx msg fence first addr).
{ destruct Key as[[Older|Upper]|Made];[left;left;lia|left;right;exact Upper|now right]. }
destruct(transfer_early_commit u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Kind Run)as(_ & _ & _ & _ & _ & _ & Band).
assert(Step:forall w q labels,cache_placed s w bs ->
Qz1f1f.storage_cache_gap bs pl bo tx log msg fence labels q ->
Qz1a85.floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels ->
cache_prefix s w q kb bs pl rows n bo arr tx log builder msg fence first ->
Qz1a85.floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels /\
cache_prefix t w q kb bs pl rows n bo arr tx log builder msg fence first).
{ intros w q labels Pl Gap0 Rs Cs.
destruct(cache_slot_below_block s w bs q (proj1 Cs)Pl)as(Low & Top).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr labels w q kb
M0 (reached_trans _ _ _ _ _ _ Site Path) Low Top Gap0 Order High After
(conj RM(conj Index(conj Floor All))) K (Rows labels Rs)(Cache w q kb Cs) Arg Key Run). }
split;[|intros w q labels Pl G;exact(Step w q labels Pl (proj1 G))].
destruct(Step ws item L Placed Sep Seed Cx)as(Rt & Ct).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj LL(conj Ct(conj Sep Rt)))))).
apply(cache_placed_slab u t ws bs item kb pl rows n bo arr tx log builder msg fence first Cu Pu).
destruct(cache_slot_below_block s ws bs item (proj1 Cx)Placed)as(Low & Top).
intros a L1 H1;apply Band;lia.
Qed.
End Loss.
End Qz28eb.

Module Qz28ec.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz21c2 Qz21c5 Qz22b1 Qz2437 Qz2345 Qz234a Qz21b1 Qz2316 Qz23f2 Qz20fd Qz225b Qz225a Qz232e Qz242d Qz1a59 Qz234b Qz25d9 Qz244c Qz25d4 Qz1f41 Qz2157 Qzd62 Qz3 Qz1 Qz13ce Qz436 Qze5 Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz1aa7 Qz60f Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d6a Qz1d Qz162 Qz64.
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

Theorem storage_nonce_read input ctxt s0 k sys lower kb ev rec (x t:S) rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=function_body guestFn_increment_nonce in
reached Qz1d.entry_call start main sys ->reached main sys nonce x ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
mapped x ->has_word x(strlit "addr")addr ->readable_key bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(function_body guestFn_modify_state_commit)u /\has_word u(strlit "addr")addr /\
readable_key bs tx msg fence first u addr /\Live ev rec a u /\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L (owns & R & Own) Run.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(function_body guestFn_get_account)g ->
state_frame g=state_frame x ->has_word g(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\preserves_regions g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Key.
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr (proj1 Key) (proj2(proj2 Key)) Le Get)as(_ & Lz & High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg & St & _) & (_ & aa & ak & Linked) & (Ix & Fields & _) & _) & _).
destruct(created_key_reads g bs tx msg fence first addr Key (proj2(proj2(proj1 Ix))))as(Tk & Bk).
destruct(executing_scratch_ptr g ev rec St)as(sp & Sp & Low & Cap).
destruct(resident_setter_post input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia) Get)as(_ & _ & _ & _ & Preserve & _).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(paid_getter input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Reads).
destruct(key_facts_of_lookup g bs tx addr Reads KeyArg)as(Kp & Kb).

exact(account_region_frame input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Get ltac:(lia) St RM Floor addr Kp Kb Addr). }
unshelve epose proof(nonce_to_commit x t rv addr M Arg _ Run)as Case.
2: destruct Case
as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & Key & Out & Edit & End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid & Preserve & High).
destruct(fresh_paid s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(owning_state_frame x g bs tx msg fence first owns E R))as(more & Rz & Ext).
assert(KeyU:readable_key bs tx msg fence first u addr).
{ apply(readable_key_keep z u _ _ _ _ _ addr Keep).
apply(readable_key_regions bs tx msg fence first g z addr Preserve).
exact(readable_key_keep x g _ _ _ _ _ addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
pose proof Finish as((_ & ((R1 & C1) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia) ltac:(lia)).
rewrite <-(f_equal memory E:memory g=memory x).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
enough(Band:setter_band g z ws bs)by exact(Band q0 ltac:(lia) High0).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get (N.le_trans _ _ _ Time T) Work Floor addr Kp Kb Addr Low Top (proj1(proj1 Ix))).
+ pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Held.
destruct(created_key_reads g bs tx msg fence first addr Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top (proj1(proj1 Ix)) Work Floor Kp Kb Addr Get (N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj (ex_intro _ more(conj (Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qz28ec.

Module Qz28ed.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e4 Qz239f Qz232b Qz28e9 Qz2565 Qz2566 Qz2437 Qz23ef Qz28eb Qz28ec Qz1d6f Qz225a Qz244e Qz242d Qz1a59 Qz1f41 Qz21ae Qzd62 Qzdb Qz3 Qz1 Qz13ce Qz436 Qz1bf Qz46 Qze5 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d6a Qz1181 Qz1d Qz9ec.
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

Definition storage_nonce_exit (start:S) kb (post last:S) ev rec ca o (hit:bool):Prop:=
exists u after stop addr,
Live ev rec (ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell u ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_storage_nonce_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
exists hit,storage_nonce_exit start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Stored & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(storage_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run)
as(u & t & v & At & A & KeyU & Lu & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(storage_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) M0 KeyGap Order Before After Layout StoredU
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(StoredT & Step).
destruct(readable_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After Layout
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal (@memory_globals _) E:memory_globals after=memory_globals t)as Data.
pose proof(preserve_reservations_trans u t after bs tx msg fence first Keep
(preserve_reservations_frame t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans (Hi i (proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans (Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(indexed_transfer_tables_same_data t after _ _ _ _ _ _ _ _ _ _ _ _ Data (f_equal memaddrs E)(f_equal be E) Tables)|].
split;[exact(executing_stack_data t after ev rec Data St)|].
split;[exact(storage_layout_frame start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(Qz1d6f.operand_heap(state_frame t)(state_frame after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End Qz28ed.

Module Qz28ee.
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
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_open_case (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
creation_exit y r stop o ->reached(creation_body second)h (nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->executing_stack_state after ev rec ->
indexed_transfer_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
has_word after(strlit "sender_address")sender ->readable_key bs tx msg fence first after sender ->
has_word after(strlit "contract_address")ca ->created_key after bs tx msg fence first ca ->
log_between after ev rec ->gas_cell after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,current_chain after ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
Q after ->destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Q y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem creation_storage_warm op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->creation_open_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_storage_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold creation_storage_case.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs (tail & root & stack & Chain & Nest) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit).
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(creation_sender_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP)as Fresh.
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(insufficient_refund_path _ _ ev rec o Mp Fr Sep (proj1(proj2(proj1(proj1 LivePost)))) Flow Tail)as[(Refund & Steps)|Warm].
- assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St & Back).
split;[exact(refund_storage start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Fresh)|].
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
pose proof(reach_alive_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(reach_warm_storage s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey (Transfer ca Safe) LivePost Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Fresh Warm))as Alive.
destruct(reach_deploy_storage s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v & Lv & Sv & Rec & Handles & Reject & Path)|Deploy].
{ assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St & Back).
split;[exact(refund_storage start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Sv)|].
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
pose proof(reach_checks_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy)as Checks.
pose proof(reach_collision_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks)as Collision.
pose proof(reach_nonce_storage s bs pl rows n bo arr tx log buf address msg fence first lo start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(reach_storage_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site (reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce)
as(hit & entry & after & stop & sender & LiveU & Band & Slots & Held & Tables & St & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(collision_refund after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(collision_refund_path after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y after stop ev rec r Me Fr Sep F Out (eq_trans Exit Final) Rf Pf)as(Sy & Back).
split;[exact(refund_storage start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Stored)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log (BuilderKeyBuffer buf) RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->gas_cell after ev i=gas_cell entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(creation_exit_run _ _ _ _ _ _ _ Out Body (eq_trans Exit Final))
(reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA)) RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step).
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
End Qz28ee.

Module Qz28ef.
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
Import Qz22b1 Qz23fa Qz242a Qz28dd Qz2623 Qz28ee Qz240c Qz2414 Qz25b5 Qz2565 Qz2437 Qz2388 Qz242d Qz1f41 Qz21ae Qzd62 Qzdb Qz2b9 Qz3 Qz1 Qz13ce Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qzdf8 Qz2e3 Qz1cb1 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qzf5b Qz7e Qz9ff Qz51 Qz1a3 Qz1a51 Qz5 Qz1d6a Qz1181 Qz1d Qz9ec Qz1c8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_launch_case (start s:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall (a z last:S) ev rec ca sender sp m v,
reached frame_dispatch_call s open_target z /\evaluate(open_target,z)=(Some(panSem.Return v),last) /\
mapped z /\frame_record ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
empty_word z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\has_word z(strlit "child_mark")sp /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\
gas_cell z m 16=panSem.Word sender /\gas_cell z m 32=panSem.Word ca /\
indexed_transfer_tables z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
readable_key bs tx msg fence first z sender /\created_key z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\executing_stack_state a ev rec /\executing_stack_state z ev rec /\
log_between a ev rec /\gas_cell a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start last bs pl rows n bo arr tx log buf address msg fence first lo kb.

Theorem creation_open_guard op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->creation_launch_case start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_open_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold creation_open_case.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(creation_open_storage a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(creation_trace_run en fin m ca child (proj1 Me) Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(guard_storage input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step)as(Sz & Dz).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(guarded_creation_stack a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia) Hi Stack)as Ready.
destruct(creation_depth en z last m child (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(storage_layout_frame start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Sz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(executing_stack_data z y ev rec (f_equal (@memory_globals _) E) Ready))))). }
split;[|intros;destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];congruence].
refine(storage_layout_frame start last y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (eq_trans Back Exit) _).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach (reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I Hv;unfold has_word;rewrite(proj2 Loc)by auto;exact Hv. }
apply(Next a z last ev rec ca sender sp m v).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key [<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Contract]|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(readable_key_keep a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qz28ef.

Module Qz28f0.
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
Import Qz239f Qz2621 Qz2622 Qz241d Qz28ef Qz241e Qz241f Qz241c Qz2565 Qz2566 Qz2437 Qz21b1 Qz21b3 Qz20fd Qz260e Qz2451 Qz242d Qz1a59 Qz25d4 Qz1f41 Qz260d Qz2157 Qzd62 Qzdb Qz3 Qz2f5 Qz436 Qz1bf Qz46 Qz2b2 Qzdf8 Qzd57 Qz17 Qzdc8 Qz60f Qz1911 Qz7e Qz9ff Qz50 Qz1a3 Qz5 Qz1d Qz162 Qz1c8 Qz5f.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma creation_open_global_check:forallb(fun k=>forallb(Qz2f5.entry_ok k opening_calls)(functions guestAst) &&
Qz2f5.keeps_key k opening_calls (function_body guestFn_frame_open))storage_globals=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst guest_table.
Theorem creation_launch_storage input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
driver_stack_placed s ->creation_launch_case boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good (parent & pr & _ & _ & _ & E0 & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(reached_return_time _ _ _ _ Dispatch))as Time.
unfold creation_launch_case.
intros a z last ev rec ca sender sp m v (Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_start_site frame_dispatch_call s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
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
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender (proj1 Sw) Sender). }
assert(Keys:forall key,In key storage_globals ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:destruct_layout_step s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(world_step s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H (Hp hp H) Al
(conj(N.le_refl _)Lim) (eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
pose proof(creation_child_layout z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(Last:destruct_layout_step s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(reached_domain _ _ _ _ At);exact(reached_domain _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo boot parent kb Layout Good E0)
as(w & q & list0 & P0 & G0 & F0 & C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid & CacheMid).
destruct Stored as(ws & item & L & Work & PW & Placed & Loc & Prefix & _).
destruct(live_cache_unique z ws item w q (proj1 Prefix) (proj1(proj2(Prior w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;refine(conj Work(conj PW(conj _(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
apply(cache_placed_slab z last ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
destruct(cache_slot_below_block z ws bs item(proj1 Prefix)Placed)as(Bot & Top).
assert(Name:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite Keys by(cbn[storage_globals List.In];auto 8).
destruct Prefix as((_ & _ & _ & _ & _ & N0 & _) & _);exact N0. }
assert(Band0:setter_band z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1 & old1 & fresh1 & warm1 & _ & _ & Lim1 & BT & TF & FM & MF & FH & _).
change(w2n hp1<=scratchStart)in Lim1;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Bot Top Work (proj1 Work) Name Band0 Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke)as(_ & Band).
intros q I Jq;rewrite(f_equal fst End:memory last=memory final);apply Band;lia.
Qed.
End Qz28f0.

Module Qz28f1.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz72 Qz5f Qz433 Qz431 Qz1d Qz7 Qza Qz1a2.
Import Qz50 Qz19d Qz2c8 Qz51 Qz1af Qz160a Qz3a2 Qzd95 Qz248 Qzdb.
Import Qz998 Qz160b Qz160c Qz1d25.

(* pre_hdr_buf immediately follows evm_key_buf.  Use the exact aligned
   end of those allocations as the lower bound for all fork operands. *)
Theorem evm_installs_exact {F}(s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->
exists key hp,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals t)evm_key_name=Some(ValWord key) /\heap_ptr_at t hp /\
w2n hp=w2n key+128.
Proof.
intros M A Run;destruct evm_key_prefix_checked as(Checked & Good).
destruct(normal_tail_path _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u & last & Path & At & _ & Tail).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Tail)as(z & Same & Exit);rewrite Run in Same;injection Same as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(c & Prefix & SameGlobals).
destruct(marked_check_sound checkpoint_env checkpoint_env_sound _ [] Good s c None M A (fun k I=>False_rect _ I)Prefix Logic.I)
as(key & fp & sp & (H & _) & Base & Limit & _ & _ & _ & Al & _).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(returning_sequence (allocate_global_bytes evm_key_name 32) _ u last ret eq_refl Tail)as(b & Key & Rest).
destruct(allocate_global_layout u b evm_key_name 32 key C H Limit eq_refl Key)as(Grow & High & _ & G).
set(next:=heap_next key(n2w 32))in *.
destruct(returning_sequence (allocate_global_bytes(strlit "pre_hdr_buf")96) _ b last ret eq_refl Rest)as(y & Header & End).
assert(P:heap_ptr_at b next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' & High' & _ & G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
exists key,(heap_next next(n2w 96));refine(conj Base(conj Al(conj _(conj _ _))));[| |].
- change(FLOOKUP(globals(state_frame t))evm_key_name=Some(ValWord key));rewrite Exit;change(FLOOKUP(globals y)evm_key_name=Some(ValWord key));rewrite G',G,!FLOOKUP_UPDATE;reflexivity.
- change(heap_ptr_at(state_frame t)(heap_next next(n2w 96)));rewrite Exit;change(heap_ptr_at y(heap_next next(n2w 96)));unfold heap_ptr_at;rewrite G',!FLOOKUP_UPDATE;reflexivity.
- apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
change(w2n key<=2952790016)in Limit.
pose proof(aligned_heap_next_words key 4 Al ltac:(change(dimword 64)with 18446744073709551616;lia))as First.
change(w2n next=w2n key+32)in First.
assert(Next:w2n next mod 8=0)by(rewrite First,N.add_mod by lia;rewrite Al;reflexivity).
pose proof(aligned_heap_next_words next 12 Next ltac:(change(dimword 64)with 18446744073709551616;lia))as Second.
change(w2n(heap_next next(n2w 96))=w2n next+96)in Second;lia.
Qed.
Lemma evm_start_exact {F}(s t:state 64 F):
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
exists key hp,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals t)evm_key_name=Some(ValWord key) /\heap_ptr_at t hp /\w2n hp=w2n key+128.
Proof.
intros M A Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & z & Args & Look & Ev & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "evm_init")=Some([],(function_body guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(evm_installs_exact(set_locals ls(dec_clock s))z v M A Ev)as(key & hp & B & Al & K & P & Range);exists key,hp;refine(conj B(conj Al(conj K(conj P _))));lia.
Qed.
End Qz28f1.

Module Qz28f2.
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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import Qz72 Qz5dc Qz433 Qz3 Qz2f5 Qz437 Qz160b Qz2f4 Qz46b Qz22 Qz5da Qz99a Qz160d Qz99b Qz431 Qz7 Qz400 Qz43a Qz17 Qz2ff Qz19d Qz31f Qz7e Qz9b3 Qz40a Qz5f2 Qz46c Qz1a3 Qz160c Qz890 Qz5 Qz1d Qz434 Qz9e2 Qz9b4 Qz162 Qz1a2 Qz8c Qz5f Qz12f7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz1a47 Qz1d25 Qz28f1.
Definition fork_boundary {F}(x u:state 64 F)p:=
reached after_key_startup x p u /\
exists key hdr hp,FLOOKUP(globals x)evm_key_name=Some(ValWord key) /\
FLOOKUP(globals x)header_key=Some(ValWord hdr) /\heap_ptr_at x hp /\
w2n hdr+96<=w2n hp /\w2n hp=w2n key+128.

Lemma spine_boundary {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site decoder_call_mark key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->decoder_call_mark p=true ->reached(key_spine xs)e p u ->
let x:=key_startup_state e(List.app xs [evm_start])in reached(key_spine xs)e after_key_startup x /\fork_boundary x u p.
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(input_key_action_before evm_start after_key_startup e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
destruct(evm_start_exact e t M A Run)as(kb & hp & _ & _ & B & Ptr & Eq).
destruct(evm_header_global e t M A Run)as(hdr & top & W & H & Bound).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
split;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run)]|].
split;[exact R|exists kb,hdr,hp;split;[exact B|split;[exact W|split;[exact Ptr|lia]]]].
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(input_key_action_before a(key_spine rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R)
as(Seen & End).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;split;[|exact End].
eapply reached_trans;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run)]|exact Seen].
Qed.

Theorem decoder_boundary {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->decoder_call_mark p=true ->reached Qz1d.entry_call start p u ->
reached Qz1d.entry_call start after_key_startup (installed_evm_key_state start) /\fork_boundary (installed_evm_key_state start) u p.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(input_key_action_before first_initializer _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(spine_boundary key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest)as(Seen & End).
unfold installed_evm_key_state,key_startup_state;fold en;cbn[List.fold_left];rewrite Mem;split;[|exact End].
eapply reached_trans;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact(seq_right_run _ _ _ _ Mem)]|exact Seen].
Qed.
End Qz28f2.

Module Qz28f3.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1a47 Qz4 Qz5dc Qz3 Qz2f5 Qz1cf6 Qz2f4 Qz436 Qz31a Qz316 Qz43b Qz1cf8 Qz17 Qz5dd Qz78e Qz5d6 Qz1b Qz19d Qz31f Qz7e Qz40a Qz435 Qz5 Qz434 Qz1244 Qz9bf Qz162.
Open Scope N_scope.
Import panLang.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.

Import alignment.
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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import Qz72 Qz5dc Qz433 Qz3 Qz2f5 Qz437 Qz160b Qz2f4 Qz46b Qz22 Qz5da Qz99a Qz160d Qz99b Qz431 Qz7 Qz400 Qz43a Qz17 Qz2ff Qz19d Qz31f Qz7e Qz9b3 Qz40a Qz5f2 Qz46c Qz1a3 Qz160c Qz890 Qz5 Qz1d Qz434 Qz9e2 Qz9b4 Qz162 Qz1a2 Qz8c Qz5f Qz12f7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Definition fork_prefix_mark(p:prog 64):=match p with
|Seq (panLang.Call _ f _) _=>bool_decide(f=strlit "fork_init")
|_=>false end.
Example fork_prefix_marks:
forallb(excluded_entry fork_prefix_mark key_startup_callees)(functions guestAst)=true /\
forallb(excluded_entry fork_prefix_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma fork_prefix_before {F} p q(e u:state 64 F)target:
fork_prefix_mark (Seq p q)=false ->code e=guest_table ->excludes_site fork_prefix_mark key_startup_callees p=true ->fork_prefix_mark target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros Skip C Check Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 fork_prefix_marks) _ _ _ _ C Check Tail);congruence|eauto].
Qed.
Local Definition before_ripe:=fst(split_sequence 6 after_sponge_startup).
Local Definition from_ripe:=snd(split_sequence 6 after_sponge_startup).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=
match p with Seq (panLang.Call _ f _) _=>bool_decide(f=strlit "ripemd160_init")|_=>false end.

Local Example late_checks:
forallb(excluded_entry fork_prefix_mark fork_startup)(functions guestAst)=true /\
init_spine fork_prefix_mark fork_startup 6 after_sponge_startup=true /\
init_spine fork_prefix_mark fork_startup 2 from_ripe=true /\
forallb(excluded_entry ripe_mark writer_family)(functions guestAst)=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)late_sizes=true /\
excludes_site mem_init_mark after_memory_init after_blake=true /\
check_marks [] after_blake=true /\writes_other_heap after_blake=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 main_body)) &&
(snd gc<=?w2n sponge_frontier))late_sizes=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.

Theorem late_at_fork {F}(s u:state 64 F) p:
mapped s ->base_addr s=n2w sourceBase ->
(forall key span,In(key,span)late_sizes ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->
fork_prefix_mark p=true ->reached main_body s p u ->
exists hp,heap_ptr_at u hp /\late_rooms u (w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed & First & Next & Ripe & Keeps & NoInit & Marks & Pure & Old).
change(reached(function_body guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(fork_prefix_before first_initializer _ s u p eq_refl (proj1 M) eq_refl Mark Path)as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
destruct(fork_prefix_before sha_start _ a u p eq_refl (proj1 Ma) eq_refl Mark T1)as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
destruct(fork_prefix_before sponge_start _ b u p eq_refl (proj1 Mb) eq_refl Mark T2)as(c & Sponge & T3).
pose proof(post_sponge_cursor s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(mapped_preserved _ _ _ _ Sponge Mb))as Cc.
destruct(skipped_init_spine _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d & Before & T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(split_sequence_tail 6 after_sponge_startup c d Before)as ToD.
pose proof(path_code _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem & Early & Mk & Wr).
assert(Heap:allocated_through(w2n sponge_frontier)(globals d)).
{ refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
destruct Heap as(hd & Ptr & Low & High).
assert(Members:forall key span,In(key,span)late_sizes ->In(key,span)statT).
{ unfold late_sizes,statT;cbn[In];tauto. }
assert(Initial:late_rooms d (w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K & Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 main_body),s)=(None,d))by
exact(join_none _ _ _ _ _ Mem (join_none _ _ _ _ _ Sha (join_none _ _ _ _ _ Sponge Before))).
rewrite(run_keeps_key _ _ (stat_closed_g _ _ (Members _ _ I)) (fst(split_sequence 9 main_body),s) (proj1 M) K _ _ Run)in G;cbn[snd]in G;rewrite (Zero _ _ I)in G.
injection G as <-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(skipped_init_spine _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e & Both & Tail).
change(evaluate(Seq ripe_start(Seq blake_start panLang.Skip),d)=(None,e))in Both.
destruct(seq_done _ _ _ _ Both)as(mid & R & Rest).
destruct(seq_done _ _ _ _ Rest)as(last & B & Stop).
rewrite evaluate_eqn in Stop;injection Stop as <-.
destruct(late_init_install d mid last hd CodeD Ptr High Initial R B)as(he & Pe & (_ & Max) & Rooms).
pose proof(path_code from_ripe d CodeD _ _ (split_sequence_tail 2 from_ripe d last Both))as Ce.
assert(End:allocated_through(w2n he)(globals u)).
{ refine(runtime_heap_floor after_blake last (w2n he) Ce _ fork_prefix_mark
(proj2 fork_prefix_marks) Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(excluded_reach _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp & Q & Le & _);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ (Members _ _ I)) after_blake last p u Ce
(proj1(forallb_forall _ _)Keeps(key,span)I) Tail))in G.
exact(N.le_trans _ _ _ (Rooms key span v I G) Le).
Qed.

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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qz1cb6 Qz25f7 Qza Qz3 Qz2f5 Qz169c Qz1cf6 Qz437 Qz22 Qz1d25 Qz99a Qz431 Qz5eb Qz1698 Qz7 Qz400 Qz1cf8 Qz43a Qz17 Qz2ff Qz19d Qz12f8 Qz7e Qz9b3 Qz5f2 Qz46c Qz5 Qz1d Qz1244 Qz9b4 Qz162 Qz1a2 Qz8c Qz12f7.
Open Scope N_scope.
Local Opaque evaluate.
Theorem initialized_fork_late input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) after_key_startup u ->
exists hp,heap_ptr_at u hp /\late_rooms u (w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in *.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(declaration_base _ _ _ D).

destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)late_sizes ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold late_sizes in I;unfold statT;cbn[List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(declared_literal_sound key (n2w 0)guestAst _ _ false
(fun Bad=>False_rect _(Bool.diff_false_true Bad)) D (proj1(proj1(andb_true_iff _ _ )Check))). }
destruct(late_at_fork entry u after_key_startup M Base Zero eq_refl Tail)as(q & Hq & Room).

exists q;auto.
Qed.
End Qz28f3.

Module Qz28f4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qz1cb6 Qz25f7 Qz25f8 Qz3 Qz2f5 Qz169c Qz1cf6 Qz437 Qz22 Qz1d25 Qz99a Qz431 Qz5eb Qz1698 Qz7 Qz400 Qz1cf8 Qz43a Qz17 Qz2ff Qz19d Qz12f8 Qz7e Qz9b3 Qz5f2 Qz46c Qz5 Qz1d Qz1244 Qz9b4 Qz162 Qz1a2 Qz8c Qz12f7.
Import Qz5ea Qz28ba Qz28bb Qz28b7 Qz28bc Qzbfa Qzc18 Qza Qz99b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example input_globals:
root_keeps input_call=true /\root_keeps after_decode=true /\
keeps_key workspace_key(sallow workspace_key)input_call=true /\keeps_key workspace_key(sallow workspace_key)after_decode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz28f2 Qz28f3 Qz1a48 Qzd2f Qz160d Qz160c Qz160b.
Local Example stat_after_key:root_keeps after_key_startup=true.
Proof. vm_compute;reflexivity. Qed.

Theorem fork_workspace_order input ctxt s0 k st pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start initialized_attempt_tail st ->
installed_key_before start pl ->digit_workspace_before start pl ->
exists digits hdr,FLOOKUP(globals st)(strlit "u256_ws")=Some(ValWord digits) /\w2n digits+640<=w2n pl /\
FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n pl /\late_rooms st (w2n pl).
Proof.
intros D start Site Key Dig.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base guestAst _ s0 D)as Base.
destruct(reach_first _ _ _ _ Site)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Path:reached Qz1d.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(main_setup_crosses_decoder HostMemory _ start _ st _ M Path Tail eq_refl)as(d & c & At & Run & Suffix).
destruct(input_digit_workspace start d input_call M Base (declared_workspace_zero _ _ D) eq_refl At)as(dg & Hdg & GD & _).
destruct(decoder_boundary start d input_call M Base eq_refl At)as(Reach & Visit & kb & hdr & hp & K & GH & Ptr & Limit & Size).
destruct(initialized_fork_late input ctxt s0 k _ D Reach)as(base3 & H3 & Rooms).
unfold heap_ptr_at in Ptr,H3;rewrite Ptr in H3;injection H3 as <-.
pose proof(Key kb K)as Bound.
pose proof(Dig dg Hdg)as DigitBound.
pose proof(path_code _ _ (proj1 M) _ _ Reach)as C0.
destruct input_globals as(G1 & G2 & D1 & D2).
pose proof(path_code _ _ (proj1 M) _ _ At)as CodeD.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) CodeD)as Cc.
assert(Keep:forall key span,List.In(key,span)statT ->FLOOKUP(globals st)key=FLOOKUP(globals(installed_evm_key_state start))key).
{ intros key span Member.
unfold root_keeps in G1,G2;rewrite forallb_forall in G1,G2.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ Member) _ _ _ _ Cc (G2 _ Member) Suffix)).
rewrite(run_keeps_key _ _ (stat_closed_g _ _ Member)(input_call,d) CodeD (G1 _ Member) _ _ Run).
pose proof stat_after_key as G3;unfold root_keeps in G3;rewrite forallb_forall in G3.
exact(proj2(reached_keeps_key _ _ (stat_closed_g _ _ Member) _ _ _ _ C0 (G3 _ Member) Visit)). }
exists dg,hdr;refine(conj _(conj DigitBound(conj _(conj _ _)))).
- rewrite(proj2(reached_keeps_key _ _ ws_closed _ _ _ _ Cc D2 Suffix)).
rewrite(run_keeps_key _ _ ws_closed(input_call,d) CodeD D1 _ _ Run);exact GD.
- rewrite(Keep header_key 96 ltac:(right;right;left;reflexivity));exact GH.
- lia.
- intros key span value I G.
rewrite(Keep key span ltac:(unfold statT;cbn[List.In]in I|-*;tauto))in G.
pose proof(Rooms key span value I G);lia.
Qed.
End Qz28f4.

Module Qz28f5.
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
Import Qz1f46 Qz1cb6 Qz25f9 Qz1cff Qz1d0f Qz1b77 Qz3 Qz1d02 Qz2f5 Qz169c Qz1247 Qz1cf6 Qz436 Qze5 Qz2b8 Qz46b Qzd8a Qz1d25 Qz39b Qz1d28 Qz169a Qz1cfb Qz99b Qz1698 Qz45b Qz1d09 Qz1d08 Qz1d24 Qz1d12 Qz1d1d Qz1ced Qz1cf5 Qz1cf1 Qz13a5 Qz1b6f Qz1b6e Qz4b3 Qz1699 Qz2ee Qz1242 Qz1d03 Qz19d Qz31f Qz1db0 Qz7e Qz1d16 Qz16be Qz16bf Qz1a3 Qz5 Qz1cfc Qz1d Qz1244 Qz162 Qz2b7 Qz169f.
Import Qz28b7 Qz28bd.
Open Scope N_scope.
Local Opaque evaluate.
(* A paid prologue may have moved ether before calling the precompile.
   Take the allocation frontier at the dispatch itself. *)
Import Qz28f4 Qz1a48 Qzd2f.
Theorem fork_dispatch_word input ctxt s0 k s head child bs hp a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue s ->
reached prologue s precompile_dispatch head ->
active_child head child -> frame_record child ->
w2n sponge_frontier<=w2n bs ->installed_key_before start bs ->digit_workspace_before start bs ->
heap_ptr_at head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->
evaluate(precompile_dispatch,head)=(r,t) ->finish_or_error r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Key Digits Ptr High Above Bound Run Flow.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0084.Qz1cfb.quiet_after_init as(_ & _ & _ & _ & K).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Init).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Qz1f46.prologue_requires_initialization Site)as(q & st & Q & InitAt & Path).
pose proof(reached_selected tail_marker _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(fork_workspace_order input ctxt s0 k st bs D InitAt Key Digits)as(ws & hdr & Dig & Fit & Header & Limit & Rooms).
pose proof(path_code _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:late_rooms head (w2n a)).
{ refine(late_rooms_reached _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(path_code _ _ C _ _ Root)as Code.
refine(dispatch_keeps_assertion head t r (word_points_to a(memory head a)) Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(portable_call_origin head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qz1247.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qz1247.bodyof name=Qz13a5.bodyof name)by(unfold Qz1247.bodyof,Qz13a5.bodyof;reflexivity).
rewrite Alias in Enter |- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,
reached (Qz13a5.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail) z ->
exists hp',heap_ptr_at z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(reached_precompile_heap_fits handler z name (w2n hp) y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:late_rooms handler (w2n a))by exact HeadRooms.
assert(Caller:reached Qz1d.entry_call start p head)by exact(reached_trans _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:portable_precompile_call p=true).
{ destruct p;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(installed_precompile_caller_workspaces input ctxt s0 k p head D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qz13a5.bodyof(strlit "pre_sha256")=function_body guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_sha_older head actual als art child _ (w2n hp) M Gsha Enter A Fr Below ltac:(lia) _ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached Qz1d.entry_call start (precompile_dispatch) head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(reached_ripe_workspace input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(late_rooms_rmd head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:rmd_globals head h x pad)by exact RG.
assert(B:Qz13a5.bodyof(strlit "pre_ripemd160")=function_body guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_rmd_older head actual als art child _ (w2n hp) h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:table_writes_separate (Qz13a5.bodyof b2R) handler a).
{ refine(blake_separated head actual als art child a Code Enter A Fr Below ltac:(lia) HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof b2R,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval). }
destruct(after_hash_cases name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n sponge_frontier<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ ws_closed _ _ _ _ Cs (proj2(proj2(proj2 ws_order_checks))) ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,
reached (Qz13a5.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail') z ->
exists ptr,heap_ptr_at z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0085.Qz1d28.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(kzg_older_checked kzg_contract kzg_in head actual als art child a (proj1 kzg_check) kzg_fall M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(bn_addmul_apart head name actual als art child a InBn (proj1 M) Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval).
- exact(p256_older head actual als art child a ws M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- destruct(initialized_precompile_heap_and_sponge input ctxt s0 k p head D Caller Mark)as(_ & Layout).
exact(recovery_older head actual als art child a ws Layout FrontA M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- refine(pairing_older head actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(initialized_bn_workspaces input ctxt s0 k p head D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root p head)
(call_child p head _ actual _ als art Called Enter)) VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ MemberH) _ _ _ _ Cs (K _ MemberH) ToHead));exact Header. }
refine(modexp_older head actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros key span v [Eq|[]] V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold apart_span;lia. }
assert(Full:table_writes_separate (Qz13a5.bodyof name) handler a).
{ refine(closed_above head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval).
Qed.
End Qz28f5.

Module Qz28f6.
Import Qz436.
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
Import Qzd6b Qz1cba Qz2579 Qz20fd Qz1f41 Qz2157 Qzd62 Qz16f4 Qzd57 Qz260 Qz1ccc Qz11fa Qz14f4 Qzdea Qz5 Qz67b Qz162 Qz4b.
Import Qz1a86 Qz1a55 Qzdb Qz46 Qz13e7 Qz19a2 Qz1175 Qz19b1 Qz17.
Import Qzd6c.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

(* The payload precedes the witness workspace. Only its last two
   words require a separate frame outside the block-state interval. *)
Lemma runtime_world {F}(head x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped x ->heap_ptr_at x hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
(forall a,(w2n bs<=w2n a \/w2n sponge_frontier<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory x a) ->
gas_cell t pl 48=gas_cell x pl 48 ->gas_cell t pl 56=gas_cell x pl 56 ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem P48 P56
(p & old & fresh & warm & Lay) (Pair & (Warm & Fields) & Early).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[left;exact(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(beacon_key_transfer x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia) After _ LK).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros [];apply Keys;cbn;tauto.
+ intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(transaction_field_floor_frame x t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply LK;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit).
destruct Hit as[Hit|(_ & Bound & LowWord & _)];[|apply Mem;lia].
destruct Hit as[<-|[<-|[<-|[<-|[]]]]];[exact P48|exact P56| |];apply Mem;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz28f6.

Module Qz28f7.
Import Qz9e3 Qz891 Qz1a4a.
Import Qz436.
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
Import Qzd6b Qz1cba Qz2579 Qz20fd Qz1f41 Qz2157 Qzd62 Qz16f4 Qzd57 Qz260 Qz1ccc Qz11fa Qz14f4 Qzdea Qz5 Qz67b Qz162 Qz4b.
Import Qz1a86 Qz1a55 Qzdb Qz46 Qz13e7 Qz19a2 Qz1175 Qz19b1 Qz17.
Import Qzd6c.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

Lemma runtime_root_world {F}(head x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped x ->heap_ptr_at x hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory x a) ->
(forall a,driver_input_word head bs pl bo a ->memory t a=memory x a) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem Protect
(p & old & fresh & warm & Lay) (Pair & (Warm & Fields) & Early).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[exact(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(beacon_key_transfer x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia) After _ LK).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros [];apply Keys;cbn;tauto.
+ intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(transaction_field_floor_frame x t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply LK;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit).
exact(Protect a Hit).
Qed.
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
Import Qz21c2 Qz21c5 Qz21b1 Qz21c8 Qz225a Qz1a59 Qz2357 Qz1f41 Qz2356 Qz2157 Qzd62 Qz436 Qzd57 Qzea5 Qz60f Qzef9 Qz7e Qz9ff Qz1a3 Qz1d6a Qz1d.
Import Qz28f6 Qz1a55 Qz1830 Qz22.
Import Qz238c Qz2388 Qz239a Qzdb Qz3 Qz2f5 Qz2a5 Qz13ce Qz1717 Qzd91 Qz150 Qz46 Qz2b2 Qze5 Qz2e3 Qzd8a Qz1b1a Qz4aa Qz260 Qz17 Qz13a3 Qz2b4 Qzef7 Qz2ff Qz50 Qz51 Qz4b7 Qzeba Qz5 Qz96d Qzf53 Qz5f Qz25f0.
Import Qz13e7 Qz13e5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") || bool_decide(key=strlit "ts") then no_fresh_tx else after_builder_name.
Local Example stable_keys:forallb(fun key=>forallb(Qz2f5.entry_ok key (allowed key))(functions guestAst) &&
keeps_key key (allowed key) (function_body guestFn_ws_storage_root_of))stable=true.
Proof. vm_compute;reflexivity. Qed.
Lemma root_builder_keys (s t:S) r:
mapped s ->evaluate((function_body guestFn_ws_storage_root_of),s)=(r,t) ->
forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Run key I.
pose proof(proj1(forallb_forall _ _)stable_keys key I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(run_keeps_key _ _ Closed((function_body guestFn_ws_storage_root_of),s)(proj1 M)Checked _ _ Run).
Qed.
Import SourceSemantics Parameters.
Theorem root_catalog head cell dir floor packet limit input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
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
let Cat:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->Cat en ->Cat z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout
(((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga) Run Cat PL O BA LowFloor FB SP NibOrder OriginHead Cen.
pose proof(proj1(proj1(proj1 Tables)))as RM.
destruct Layout as(ws & item & items & Work & _ & Placed & _ & Original & _).
pose proof(cache_slot_below_block o ws bs item (proj1 Original)Placed)as(_ & Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof RM as(hp & _ & _ & _ & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(root_window input ctxt s0 k en z lower pl hp nib sp rec ret D (reached_trans _ _ _ _ _ _ Sys Visit)
U P ltac:(lia) H Al ltac:(lia) SP Now (NibOrder nib Nib) Run Low Cap Sp)as(stop & Out).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
destruct Out as[_ Ptr Align Span _ Dom Byte Mem _].
refine(runtime_root_world head en z hp stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
M H Ptr Align Span Dom Byte (root_builder_keys en z _ M Run) Before ltac:(lia) LowFloor O BA FB _ _ RM Cen).
- intros;apply Mem;lia.
- intros x [Early|(Small & BoundX & FrontX & _ & Nx)].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Mem;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct(root_window input ctxt s0 k en z lower x hp nib sp rec ret D (reached_trans _ _ _ _ _ _ Sys Visit)
U P ltac:(lia) H Al ltac:(lia) FrontX Now (Nx nib (eq_trans OriginHead Nib)) Run Low Cap Sp)as(next & OutX).
destruct OutX as[_ _ _ _ _ _ _ Keep _];apply Keep;lia.
Qed.
End Qz28f7.

Module Qz28f8.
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
Import Qz1f46 Qz1cb6 Qz25f9 Qz1cff Qz1d0f Qz1b77 Qz3 Qz1d02 Qz2f5 Qz169c Qz1247 Qz1cf6 Qz436 Qze5 Qz2b8 Qz46b Qzd8a Qz1d25 Qz39b Qz1d28 Qz169a Qz1cfb Qz99b Qz1698 Qz45b Qz1d09 Qz1d08 Qz1d24 Qz1d12 Qz1d1d Qz1ced Qz1cf5 Qz1cf1 Qz13a5 Qz1b6f Qz1b6e Qz4b3 Qz1699 Qz2ee Qz1242 Qz1d03 Qz19d Qz31f Qz1db0 Qz7e Qz1d16 Qz16be Qz16bf Qz1a3 Qz5 Qz1cfc Qz1d Qz1244 Qz162 Qz2b7 Qz169f.
Import Qz28b7 Qz28bd.
Open Scope N_scope.
Local Opaque evaluate.
(* A paid prologue may have moved ether before calling the precompile.
   Take the allocation frontier at the dispatch itself. *)
Theorem payload_dispatch_word input ctxt s0 k s head child bs hp a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue s ->
reached prologue s precompile_dispatch head ->
active_child head child -> frame_record child ->
w2n sponge_frontier<=w2n bs ->input_floor_before start bs ->
heap_ptr_at head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->
evaluate(precompile_dispatch,head)=(r,t) ->finish_or_error r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Name Ptr High Above Bound Run Flow.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0084.Qz1cfb.quiet_after_init as(_ & _ & _ & _ & K).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Init).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Qz1f46.prologue_requires_initialization Site)as(q & st & Q & InitAt & Path).
pose proof(reached_selected tail_marker _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(payload_workspace_order input ctxt s0 k st bs D InitAt Name)as(ws & hdr & Dig & Fit & Header & Limit & Rooms).
pose proof(path_code _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:late_rooms head (w2n a)).
{ refine(late_rooms_reached _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(path_code _ _ C _ _ Root)as Code.
refine(dispatch_keeps_assertion head t r (word_points_to a(memory head a)) Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(portable_call_origin head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qz1247.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qz1247.bodyof name=Qz13a5.bodyof name)by(unfold Qz1247.bodyof,Qz13a5.bodyof;reflexivity).
rewrite Alias in Enter |- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,
reached (Qz13a5.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail) z ->
exists hp',heap_ptr_at z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(reached_precompile_heap_fits handler z name (w2n hp) y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:late_rooms handler (w2n a))by exact HeadRooms.
assert(Caller:reached Qz1d.entry_call start p head)by exact(reached_trans _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:portable_precompile_call p=true).
{ destruct p;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(installed_precompile_caller_workspaces input ctxt s0 k p head D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qz13a5.bodyof(strlit "pre_sha256")=function_body guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_sha_older head actual als art child _ (w2n hp) M Gsha Enter A Fr Below ltac:(lia) _ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached Qz1d.entry_call start (precompile_dispatch) head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(reached_ripe_workspace input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(late_rooms_rmd head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:rmd_globals head h x pad)by exact RG.
assert(B:Qz13a5.bodyof(strlit "pre_ripemd160")=function_body guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_rmd_older head actual als art child _ (w2n hp) h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:table_writes_separate (Qz13a5.bodyof b2R) handler a).
{ refine(blake_separated head actual als art child a Code Enter A Fr Below ltac:(lia) HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof b2R,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval). }
destruct(after_hash_cases name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n sponge_frontier<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ ws_closed _ _ _ _ Cs (proj2(proj2(proj2 ws_order_checks))) ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,
reached (Qz13a5.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail') z ->
exists ptr,heap_ptr_at z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0085.Qz1d28.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(kzg_older_checked kzg_contract kzg_in head actual als art child a (proj1 kzg_check) kzg_fall M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(bn_addmul_apart head name actual als art child a InBn (proj1 M) Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval).
- exact(p256_older head actual als art child a ws M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- destruct(initialized_precompile_heap_and_sponge input ctxt s0 k p head D Caller Mark)as(_ & Layout).
exact(recovery_older head actual als art child a ws Layout FrontA M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- refine(pairing_older head actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(initialized_bn_workspaces input ctxt s0 k p head D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root p head)
(call_child p head _ actual _ als art Called Enter)) VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ MemberH) _ _ _ _ Cs (K _ MemberH) ToHead));exact Header. }
refine(modexp_older head actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros key span v [Eq|[]] V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold apart_span;lia. }
assert(Full:table_writes_separate (Qz13a5.bodyof name) handler a).
{ refine(closed_above head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval).
Qed.
End Qz28f8.

Module Qz28f9.
Import Qz28f5 Qz1a49 Qz1a4a Qz28f7.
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
Import Qz239f Qz21be Qz21bc Qzd59 Qzdb Qz3 Qz2f5 Qz1176 Qz99a Qz1ebf Qz17 Qz7e Qz51 Qz1957 Qz1a51 Qz5 Qz1181 Qz96d Qz162 Qz889.
Import Qz2ff Qz22 Qzd62 Qz23e0 Qz23e1 Qz1a59 Qze5 Qz45b Qz60f Qz2ee Qz50 Qz31f Qz1a3 Qz1d Qzdf8 Qzd8a.
Import Qz23e2 Qz21e5 Qz21e7 Qz13ae Qz2a5 Qz1aab Qz1adc Qzde9 Qz46.
Import Qz23e3 Qzdff Qz467 Qz1b8e Qz1b33 Qz1c44 Qzd8b Qz13af Qz19d Qz12c7 Qz945 Qz944 Qz1247 Qz461.
Import Qz23e6 Qz23e7 Qz1b65 Qz4b3 Qz319 Qz31a Qz437 Qz43d Qz9e5 Qzb06 Qz4b.
Import Qz25ff Qz260e Qz23e8 Qz260d Qz2565 Qz1f41 Qz1cba Qz21b1 Qzd57 Qz172b Qz436.
Import Qz28f6 Qz1a55 Qz28f8 Qz28b7 Qz13e7 Qz13e5 Qz1717.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") || bool_decide(key=strlit "ts") then no_fresh_tx else after_builder_name.
Local Example stable_keys:forallb(fun key=>forallb(Qz2f5.entry_ok key (allowed key))(functions guestAst) &&
keeps_key key (allowed key) precompile_dispatch)stable=true.
Proof. vm_compute;reflexivity. Qed.
Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Lemma paid_dispatch_catalog head cell dir floor packet limit input ctxt s0 k (p:S) child sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
(exists q,reached (function_body guestFn_process_unchecked_system_transaction) sys q head) ->
reached Qz1d.entry_call start prologue p ->active_child p child ->frame_record child ->
sourceBase<=w2n bs ->w2n sponge_frontier<=w2n pl ->input_floor_before start pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p (fun u=>Ready u /\G u) site(strlit "run_precompile")args.
Proof.
intros D start Sys (q & HeadPath) Root Ev Fr BaseBs Front Input PL Before After Low O BA FB G site args Here x b ls rt r y At (Init & Old) Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz1247.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(stop & End & Span).
assert(Range:heap_in_range en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Pure:writes_other_heap precompile_dispatch=true)by(vm_compute;reflexivity).
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
(precompile_dispatch,en)Hit Pure _ _ Run (finish_resumes r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).


pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Mx.
assert(Keep:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Above Below;exact(payload_dispatch_word input ctxt s0 k p en child pl hp a r y D Root Visit A Fr Front Input Ptr Lim Above Below Run Flow). }
split.
- exact(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr BaseBs site args Here x precompile_dispatch ls rt r y At Init Enter Run Flow).
- refine(runtime_root_world head x y hp stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
Mx Ptr End Align Span Dom Byte _ Before ltac:(lia) Low O BA FB _ _ (proj1(proj1 Init)) Old).
+ intros key I0.
pose proof(proj1(forallb_forall _ _)stable_keys key I0)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(run_keeps_key _ _ Closed(precompile_dispatch,en) C Checked _ _ Run).
+ intros;apply Keep;lia.
+ intros a [Early|(Small & Bound & SP & Work & _)].
* destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* destruct(proj1(system_workspace_order input ctxt s0 k sys q head a D Sys HeadPath) Work)as(Dig & Key).
exact(fork_dispatch_word input ctxt s0 k p en child a hp a r y D Root Visit A Fr SP Key Dig Ptr Lim
(N.le_refl _) ltac:(lia) Run Flow).
Qed.
End Prologue.
End Qz28f9.

Module Qz28fa.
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
Import Qz239f Qz23e2 Qz23e4 Qz25d4 Qzd62 Qz3 Qz2f5 Qz2df Qz2da Qz2d9 Qz352 Qz46 Qz2b2 Qze5 Qzd8a Qz2f0 Qz45b Qz17 Qz2ee Qz7e Qz50 Qz5 Qz1181 Qz1b1b Qz1b24 Qz2ed Qzed0 Qz4b.
Import Qz1cb6 Qz1ef1 Qz1ef3 Qz2565 Qz2566 Qz13e8 Qzd57 Qz51.
Import Qz1a55 Qz1a6b Qz13e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (head:S) (bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Step:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Lemma start_catalog_frame (x y:S):state_frame y=state_frame x ->Step x ->Step y.
Proof. exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y). Qed.

Lemma paid_start_catalog (s t:S) ev rec ret:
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
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before /\Step before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
split;[change(mapped(state_frame before));rewrite S0;exact(mapped_preserved _ _ _ _ B Men)|].
exact(start_catalog_frame z before S0 (Keep en z _ Site Entry B Logic.I)).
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
split;[change(mapped(state_frame before));rewrite Res;exact(mapped_preserved _ _ _ _ Hand Mst)|].
apply(start_catalog_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop st u
Mst D Byte Keys _ _ (start_catalog_frame z st Hst (Keep en z _ Site Entry B eq_refl))).
+ set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key (builder_index_name true) allow _ (function_body guestFn_frame_exception,st)(proj1 Mst) _ _ _ Hand);vm_compute;reflexivity.
+ intros q Bound;apply Words;lia. }
destruct Pre as(R & Mb & Prev).
apply(start_catalog_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop before last Mb D Byte _ _ _ Prev).
- intros;now rewrite G.
- now rewrite G.
- intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Prologue.
End Qz28fa.

Module Qz28fb.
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
Import Qz239f Qz21be Qz21bc Qzd59 Qz1176 Qz99a Qz1ebf Qz51 Qz1957 Qz1181 Qz96d Qz889.
Import Qz22 Qz23e0 Qz23e1 Qz1a59 Qz45b Qz60f Qz2ee Qz50 Qz31f Qz1a3 Qzdf8.
Import Qz23e2 Qz13ae Qz1aab Qz1adc Qzde9.
Import Qz260d Qz172b Qz260.
Import Qz1cb6 Qz1cba Qz2565 Qz2581 Qz221b Qz21e5 Qz2582 Qz2583 Qz2580 Qz20b9 Qz21b3 Qz24a3 Qz1f41 Qzd62 Qzdb Qz3 Qz2f5 Qz2a5 Qze5 Qz1b09 Qzd8a Qzd57 Qz11fa Qz17 Qz2ff Qz7e Qz1a51 Qz5 Qz67b Qz1d Qz162.
Import Qz46 Qz1a55 Qz1a5e Qz21e7 Qz13e7 Qz19a2 Qz1175 Qz19b1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Lemma paid_emit_catalog head cell dir low packet stop input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop x ->
Ready x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After PL BO (Pair & (Warm & Fields) & Early) Init Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Lay).
pose proof Lay as(Ptr & Al & Lim & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Old:forall a,w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Low.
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
}
assert(Bs:FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
assert(Ts:FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
assert(Low:forall a,w2n a+8<=w2n fence ->memory y a=memory x a)by(intros;apply Old;lia).
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory y a=memory x a).
{ intros a I;apply Old;exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a I). }
split.
- refine(beacon_lookup_transfer x y bs pl rows n bo arr tx log buf cell dir msg fence first low _ hp top old fresh warm
Mx Pair Lay Stop Align Span Bs Ts _ _ Dom Byte Low LK).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_accounts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
+ intros [].
* exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_idx_stor") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
* exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_idx_accts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame x y msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(transaction_field_floor_frame x y tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply LK;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite frame_slot_offset by lia;lia.
Qed.
End Prologue.
End Qz28fb.

Module Qz28fc.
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
Import Qz239f Qz2601 Qz23e2 Qz23e5 Qz25d4 Qzd62 Qzdff Qz3 Qz2f5 Qz1247 Qz12c7 Qz13ae Qze5 Qz13af Qzd8a Qz22 Qz45b Qz17 Qz2ff Qz945 Qz1b33 Qz467 Qz2ee Qz1b8e Qz19d Qz31f Qz7e Qz461 Qz51 Qz1c44 Qz1a3 Qz5 Qz1181 Qz1d Qzd8b.
Import Qz260e Qz23e3 Qz2565 Qz2566 Qzd57.
Import Qz28d1 Qz28fb Qz1a55 Qz1a6b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (head:S)(buf cell dir:word 64)(low:N)(packet stop:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop).
Local Abbreviation Q:=(operand_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop).
Local Abbreviation Both:=(fun x:S=>Ready x /\G x).
Local Abbreviation Inv:=(fun x:S=>Ready x /\Q x).
Lemma paid_catalog_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Inv x ->Inv y.
Proof.
intros E D B (Init & Old);split.
- exact(paid_heap_data pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- refine(operand_catalog_step head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop x y _ Old).
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.

Lemma paid_prologue_catalog input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Both p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Both t) ->
(forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Before After PL BO Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof prologue_effect_shared as Check.
pose proof(operand_catalog_seed head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop)as Seed.
pose proof(operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop)as HereQ.
assert(Pass:forall x,mapped x ->Both x ->Inv x)by(intros x Mx (T & H);exact(conj T(Seed x Mx H))).
assert(Back:forall x,Inv x ->Both x)by(intros x (T & H);exact(conj T(HereQ x H))).
apply Back.
refine(checked_effects_sound prologue p Inv paid_catalog_data prologue_mutates _ Mp _ Check p r z (reached_root _ _)(Pass p Mp Init) Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(mutates_names f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;apply Pass;[exact(mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ Mp At))|exact(Move site x args b ls rt At Here Enter v y Body Good)].
- intros x b ls rt v y At Prev Enter Body Good;apply Pass;[exact(mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ Mp At))|].
exact(Precompile site args Here x b ls rt v y At (Back x Prev) Enter Body Good).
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
assert(B:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz1247.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x (set_locals ls(dec_clock x)) eq_refl (proj1 Prev))as TablesX.
apply Pass;[exact(mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ Mp At))|].
split.
+ exact(paid_emit_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F TablesX Body).
+ exact(paid_emit_catalog pre bs pl rows n bo arr tx log buf msg fence first head cell dir low packet stop input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F Before After PL BO
(HereQ _ (proj2(paid_catalog_data x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev))) TablesX Body).
Qed.
End Prologue.
End Qz28fc.

Module Qz28fd.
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
Import Qz239f Qz22b1 Qz2425 Qz2565 Qz2566 Qz2437 Qz2614 Qz2611 Qz23e2 Qz2610 Qz242d Qz1a59 Qz1f41 Qz2612 Qzd62 Qzdb Qz3 Qz4ac Qz1247 Qz12c7 Qz13ae Qz436 Qz46 Qze5 Qzd8a Qz22 Qzd57 Qz2f0 Qz17 Qz946 Qz2ff Qz60f Qz1ec9 Qz19d Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz1d.
Import Qz28c9 Qz28f9 Qz28fa Qz28fc Qz1a55 Qz1a6b Qz28b7 Qz1830 Qz21b3.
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

Lemma creation_child_catalog head cell dir floor packet stop parent sys input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_frame_start)entry ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
active_child origin parent ->log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists q,reached (function_body guestFn_process_unchecked_system_transaction) sys q head) ->input_floor_before start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Parent Packet L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB Gentry.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(paid_start_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry final child cr out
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
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E Gentry)as Gp.
pose proof(transfer_switch_catalog head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main Pro) Layout Initial Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key) Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as KeepCatalog.
refine(proj2(paid_prologue_catalog pre bs pl rows n bo arr tx log head buf cell dir floor packet stop msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ Before After FP FB (conj Seed Gp) Body Flow Cut _
(paid_dispatch_catalog pre bs pl rows n bo arr tx log buf msg fence first head cell dir floor packet stop input ctxt s0 k p child sys D Sys HeadPath Visit Act Fr Low Front Input PL Before After ltac:(lia) ltac:(lia) BA FB))).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia) _).
intros u y rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Visit Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(proj1(KeepCatalog site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qz28fd.

Module Qz28fe.
Import Qz9e3 Qz891.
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
Import Qz239f Qz2621 Qz2622 Qz241d Qz28ef Qz241e Qz241f Qz241c Qz2566 Qz21b1 Qz21b3 Qz20fd Qz260e Qz2451 Qz1a59 Qz25d4 Qz260d Qz2157 Qz2f5 Qzdc8 Qz1911 Qz50 Qz162 Qz5f.
Import Qz22b1 Qz23fa Qz242a Qz28dd Qz2623 Qz28ee Qz240c Qz2414 Qz25b5 Qz2565 Qz2437 Qz2388 Qz242d Qz1f41 Qz21ae Qzd62 Qzdb Qz2b9 Qz3 Qz1 Qz13ce Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qzdf8 Qz2e3 Qz1cb1 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qzf5b Qz7e Qz9ff Qz51 Qz1a3 Qz1a51 Qz5 Qz1d6a Qz1181 Qz1d Qz9ec Qz1c8.
Import Qz22 Qz28f0 Qz1a55 Qz28b7 Qz28fd Qz1830 Qz13e8 Qz13e7.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_launch_catalog_case (head:S) cell dir floor packet stop (start s:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall (a z last:S) ev rec ca sender sp m v,
reached frame_dispatch_call s open_target z /\evaluate(open_target,z)=(Some(panSem.Return v),last) /\
mapped z /\frame_record ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
empty_word z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\has_word z(strlit "child_mark")sp /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\
gas_cell z m 16=panSem.Word sender /\gas_cell z m 32=panSem.Word ca /\
indexed_transfer_tables z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
readable_key bs tx msg fence first z sender /\created_key z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\executing_stack_state a ev rec /\executing_stack_state z ev rec /\
log_between a ev rec /\gas_cell a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last.

Local Opaque evaluate guestAst guest_table.
Theorem creation_launch_catalog head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
driver_stack_placed s ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order boot pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key ->(exists q,reached (function_body guestFn_process_unchecked_system_transaction) sys q head) ->input_floor_before boot pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
creation_launch_catalog_case head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good (parent & pr & _ & _ & _ & E0 & _) L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(reached_return_time _ _ _ _ Dispatch))as Time.
unfold creation_launch_catalog_case.
intros a z last ev rec ca sender sp m v (Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior) Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_start_site frame_dispatch_call s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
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
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender (proj1 Sw) Sender). }
assert(Keys:forall key,In key storage_globals ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)Qz28f0.creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:destruct_layout_step s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(world_step s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H (Hp hp H) Al
(conj(N.le_refl _)Lim) (eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
assert(Ge0:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry).
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z entry Mz
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) _ _ _ Gz).
- intros key I0;rewrite G,<-Ge.
refine(run_keeps_key key opening_calls _ (function_body guestFn_frame_open,op) (proj1 Mop) _ _ _ Open);
destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- rewrite G,<-Ge.
refine(run_keeps_key (builder_index_name true) opening_calls _ (function_body guestFn_frame_open,op) (proj1 Mop) _ _ _ Open);vm_compute;reflexivity.
- intros;apply Lower;lia. }
pose proof(creation_child_catalog z bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop parent sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke E0 Good L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB Ge0)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(Mf:mapped final)by exact(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ (path_mapped _ boot _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)) Site) At)).
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final last Mf _ _ _ _ _ Final).
- rewrite Dl,Df,(reached_domain _ _ _ _ At);exact(reached_domain _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal snd End:globals last=globals final).
- now rewrite(f_equal snd End:globals last=globals final).
- intros;now rewrite(f_equal fst End:memory last=memory final).
Qed.
End Qz28fe.

Module Qz28ff.
Import Qz9e3 Qz891.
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
Import Qz1ef2 Qz1cc4 Qz22b1 Qz2401 Qz25ad Qz2578 Qz2579 Qz23f2 Qz2222 Qz1a59 Qz1d6e Qz1f1f Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qz1bf Qz22 Qz1176 Qz1baa Qzd57 Qz17 Qz946 Qzdfe Qz60f Qz7e Qz9ff Qz12f9 Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec.
Import Qz2ff Qz1a55 Qz1a6b Qz28f6 Qz271d Qz271f Qz2345 Qz1830 Qz46 Qzdb Qz162.
Import Qz270b Qz271a Qz2704 Qz11fa Qzde9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).

Theorem creation_nonce_catalog head cell dir floor packet stop input ctxt initial k sys d (s t:S) ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->storage_cache_gap bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order boot pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\replay_extension s t bs tx msg.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call L0 PL Out BA FL Nib OriginHead SP FB Gs.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Site.
pose proof(reached_return_time _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\preserves_reservations s z bs tx msg fence first /\Rows z /\Cache z).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(preserve_reservations_frame s g bs tx msg fence first E)as Pass.
pose proof(created_key_keep s g _ _ _ _ _ _ Pass Key)as K.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P Tg Arg K Floor Get ltac:(lia))as(New & Keep & Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(creation_account_layout input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Sub At) U P Clock Floor Before After Work Arg (proj1(proj2 Tg)) K
(rows_frame_step s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)
(cache_frame_eq s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs) Get). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Own & Rz & Cz).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:preserves_reservations s u bs tx msg fence first)by
(intros X H;exact(proj1(relocation_heap z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
Fresh Floor (proj1 Work) Before After Rz Cz)as(Ru & Cu).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(initialized_dispatch_storage_key input ctxt initial k d _ u D Sd (reached_trans _ _ _ _ _ _ Path At))as(base & BG & K).
pose proof(proj1 New)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
rewrite B in BG;injection BG as <-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).

pose proof(transfer_getter_catalog input ctxt initial k head cell dir floor packet stop sys g z val lower bs pl rows n bo arr tx log buf address msg fence first lo L ca
D Sys (reached_trans _ _ _ _ _ _ Sub Visit) U P Get ltac:(pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Get);lia)
Floor Before After (indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)
Arg (or_intror(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g bs tx msg fence first E) Key))
(rows_frame_step s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)
PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s g E Gs))as Gz.
assert(Gu:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u).
{ destruct Fresh as[Ptr EndU Al Growth Keys Dom Byte Old _].
pose proof Live as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MT & FH & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
refine(runtime_world head z u hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
(mapped_preserved _ _ _ _ Get (path_mapped _ _ _ _ M Visit)) Ptr EndU Al Growth Dom Byte _ Before ltac:(lia) ltac:(lia) ltac:(lia) BA FB _ _ _ Live Gz).
- intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;apply Old;lia.
- unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(ReadZ:replay_extension s z bs tx msg).
{ refine(replay_trans s g z bs tx msg (replay_frame s g bs tx msg E) _).
intros Reads.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Get).
exact(proj2(getter_pinned_reads g input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D (reached_trans _ _ _ _ _ _ Site Visit) U P (proj1 Tg) Arg
(or_intror(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g bs tx msg fence first E) Key))
Floor Get ltac:(lia) (conj Reads(fun _ _=>eq_refl)))). }
assert(ReadU:replay_extension z u bs tx msg).
{ destruct Frame as[Ptr Hp _ Span0 _ _ Dom Byte Old].
destruct Live as(h & old & fresh & warm & Lay).
pose proof(proj1 Lay)as H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
refine(layout_replay z u bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Hp (proj1 Span0) Dom Byte _).
intros q InQ;apply Old;exact(lookup_layout_below z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q InQ). }
enough(C:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last /\replay_extension u last bs tx msg).
{ split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last t End (proj1 C)).
- exact(replay_trans s z t bs tx msg ReadZ (replay_trans z u t bs tx msg ReadU
(replay_trans u last t bs tx msg (proj2 C)(replay_frame last t bs tx msg End)))). }
refine(transfer_commit_replay input ctxt initial k head u last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ca v
D M0 (reached_trans _ _ _ _ _ _ Site At) Gu _ PL Before After Out BA FL Order
(or_intror(created_key_keep s u _ _ _ _ _ _ Pass Key)) A Body).
destruct Ru as(prior & (rn & State) & Fl);subst lo;exists prior;split;[exists rn,L;exact State|exact Fl].
Qed.
End Qz28ff.
