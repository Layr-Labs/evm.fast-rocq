From Candidate Require Import ProofBatch0106 ProofBatch0023 ProofBatch0084 ProofBatch0000 ProofBatch0066 ProofBatch0058 ProofBatch0009 ProofBatch0018 ProofBatch0036 ProofBatch0014 ProofBatch0098 ProofBatch0005 ProofBatch0129 ProofBatch0076 ProofBatch0095 ProofBatch0010 ProofBatch0074 ProofBatch0004 ProofBatch0024 ProofBatch0128 ProofBatch0015 ProofBatch0026 ProofBatch0027 ProofBatch0105 ProofBatch0089 ProofBatch0054 ProofBatch0046 ProofBatch0083 ProofBatch0099 ProofBatch0001 ProofBatch0045 ProofBatch0122 ProofBatch0042 ProofBatch0057 ProofBatch0016 ProofBatch0022 ProofBatch0121 ProofBatch0080 ProofBatch0092 ProofBatch0091 ProofBatch0019 ProofBatch0006 ProofBatch0063 ProofBatch0003 ProofBatch0120 ProofBatch0007 ProofBatch0123 ProofBatch0060 ProofBatch0090 ProofBatch0096 ProofBatch0079 ProofBatch0053 ProofBatch0035 ProofBatch0043 ProofBatch0062 ProofBatch0055 ProofBatch0097 ProofBatch0107 ProofBatch0070 ProofBatch0038 ProofBatch0039 ProofBatch0034 ProofBatch0013 ProofBatch0075 ProofBatch0033 ProofBatch0082 ProofBatch0086 ProofBatch0011 ProofBatch0037 ProofBatch0088 ProofBatch0047 ProofBatch0051 ProofBatch0077 ProofBatch0127 ProofBatch0126 ProofBatch0124 ProofBatch0030 ProofBatch0100 ProofBatch0114 ProofBatch0103 ProofBatch0081 ProofBatch0118 ProofBatch0087 ProofBatch0093 ProofBatch0059 ProofBatch0012 ProofBatch0056 ProofBatch0041 ProofBatch0073 ProofBatch0078 ProofBatch0102 ProofBatch0067 ProofBatch0069 ProofBatch0068 ProofBatch0104 ProofBatch0020 ProofBatch0094 ProofBatch0071 ProofBatch0111 ProofBatch0052 ProofBatch0029 ProofBatch0125 ProofBatch0112 ProofBatch0044 ProofBatch0061 ProofBatch0065 ProofBatch0049 ProofBatch0072 ProofBatch0025 ProofBatch0028 ProofBatch0064 ProofBatch0032 ProofBatch0116 ProofBatch0110.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qdxc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfW Qaz3 QbaL Qcmx QcbY QbvR QbL3 QbvQ Qb7 QDk QT Qdo QkY Qaq Qbu Qjp Qct QaL QQ Qab QaJn QJ Qac Qag Qbeq Qaeq QN Qaaf QaaR QNK Qax.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_value_view (s h:S) op ev rec rest:
let f0:=opcode_decl op in
(op=241 \/op=242) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_value_writes h f0 ev rec ->
len_aligned s ev ->let body:=function_body f0 in reached body h (after_reserve body) rest ->
access_view s ev rec rest.
Proof.
intros f0 Op H Buffer Arena Mh Fr Gap Stack Writers Len body R.
pose proof(expansion_path op h rest Op (proj1 Mh) R)as Exp.
assert(Cut:prefix_target (fun p=>funds_mark p ||paid_expand_mark p) [] body=Some(after_reserve body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(funds_expansion_path _ _ _ _ Exp Cut ltac:(unfold body,f0;destruct Op as[->| ->];reflexivity))as E.
set(pre:=before_mark funds_mark body)in *.
assert(A:prefix_target (fun p=>paid_expand_mark p ||pricing_mark p) [] pre=Some(after_access pre))
by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ E A ltac:(unfold pre,body,f0;destruct Op as[->| ->];reflexivity))as(v & Price & More).
assert(B:prefix_target (fun p=>paid_expand_mark p ||request_mark p) [] (after_access pre)=Some(value_request(reserve_tail pre)))
by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ More B eq_refl)as(x & Middle & EndPath).
assert(V:access_view s ev rec v).
{ destruct(before_mark_state _ _ _ _ _ Price)as(z & Exec & Eq).
apply(access_view_data s z v ev rec (eq_sym Eq)).
refine(access_view_keep _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
- refine(access_view_data s s h ev rec (f_equal (@memory_globals _) H) _).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Check:value_prefix request_mark value_middle (after_access pre)=true)
by(unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity).
destruct(value_request_budget s h f0 ev rec Mh Fr Gap Writers _ v x _
(cut_path_reaches _ _ _ _ _ Price) Middle Check V)as(Vx & _).
pose proof(path_mapped _ _ _ _ Mh (cut_path_reaches _ _ _ _ _ Price))as Mv.
pose proof(path_mapped _ _ _ _ Mv (cut_path_reaches _ _ _ _ _ Middle))as Mx.
destruct(before_mark_state _ _ _ _ _ EndPath)as(y & Eval & Same).
apply(access_view_data s y rest ev rec (eq_sym Same)).
refine(access_view_keep _ x y s ev rec None _ Mx Fr Gap Vx Eval Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
Qed.
End Qdxc.

Module QbR2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qaz3 QbQZ QWt QaQZ QbLJ QcbY QDk Qlc QlR QY QT Qdo QkY QZ Qaq Qbbv Qjp Qct Qpa Q7K Qa1 QaL QQ Qab Qan QJ Qac Qa9h Qbeq Qdxa Qdxb Qdxc Qaeq Qaa QN QG QbD QhV Qax.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_value_funds (s h start:S) op ev rec site target:
let f0:=opcode_decl op in let body:=function_body f0 in
(op=241 \/op=242) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->mapped start ->reached QG.entry_call start body h ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_value_writes h f0 ev rec ->
(forall x node args,calls_here node (strlit "get_account") args ->
above_continuation (funds_setup op) h x ev rec node (strlit "get_account") args) ->
len_aligned s ev ->caller_path funds_mark target site body h ->
access_view s ev rec site /\
exists a b c d gas,FLOOKUP(locals site)(strlit "value")=Some(call_value a b c d) /\
eval site forwarded_field=Some(ValWord gas) /\
spendable site ev+w2n gas+100+value_premium(call_value a b c d)<=spendable s ev.
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Ms:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
destruct(light_value_budget s site h op ev rec target Op Fr Path H Buffer Arena Ms Gap Stack Len Writers)
as(a & b & c & d & gas & rest & Val & Field & Walk & R & Er & Budget).
pose proof(light_value_view s h op ev rec rest Op H Buffer Arena Mh Fr Gap Stack Writers Len R)as View.
assert(Shape:after_reserve body=Seq(discard "extend_memory"[quote_arg])(value_expanded body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h (after_reserve body)rest)in R.
change(caller_path funds_mark target site (after_reserve body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(caller_path_seq_inv _ _ _ _ _ _ Walk eq_refl)as(z & Call & Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(expansion_view start rest z s ev rec _ M0 (reached_trans _ _ _ _ _ _ Hit Rc)
Fr Gap View Call)as(_ & Vz & Down).
assert(Sh:value_expanded body=after_transfer_expansion op)by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))as At.
rewrite Sh in At,Next.
enough(sender_access_credit op h s ev rec)as Sender.
{ destruct(access_credit_to_funds op h z site s ev rec target Op Mh Fr Gap Sender At Vz Next)as(V & Same).
split;[exact V|exists a,b,c,d,gas;split;[exact Val|split;[exact Field|]]].
rewrite Same;clear -Budget Down;lia. }
intros node x args p ls rt val fin Visit Mark Here Enter Run (((St & Obs) & B & A) & L).
destruct(Getter x node args Here x p ls rt _ fin (cut_path_reaches _ _ _ _ _ Visit)
(conj(conj St(fun _ _=>eq_refl))(conj B A)) Enter Run Logic.I)as(((Sf & _) & Bf & Ga) & Keep).
split.
2:{ unfold spendable,cell_nat,gas_cell.
destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite !Keep by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
refine(conj(conj(conj Sf _)(conj Bf Ga))(len_aligned_keep x fin ev L _)).
- intros q I;rewrite <- (Obs q I);apply Keep.
destruct I as([(off & Low & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
- apply Keep;rewrite frame_slot_offset by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbR2.

Module QbMS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qaz3 QWt QatV Qaus Qaru QaQZ QaP4 QbWM QDk Qlc Qjn QY QT QU Qdo QkY Qaq Qbbv Qbu Qjp Qct QZz QPT QVG QaL QQ Qab Qan QJ Qac Qag Qa9h Qbeq Qb48 QbR2 QN QG QbD QhV Qlm QXH Qax.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_value_outcome (s h start:S) op ev rec t r:
let f0:=opcode_decl op in let body:=function_body f0 in
(op=241 \/op=242) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->mapped start ->reached QG.entry_call start body h ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_value_writes h f0 ev rec ->
(forall x node args,calls_here node (strlit "get_account") args ->
above_continuation (funds_setup op) h x ev rec node (strlit "get_account") args) ->
len_aligned s ev ->
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
value_exit s t ev rec r \/
exists u target a b c d gas en mid,
caller_path funds_mark target u body h /\
FLOOKUP(locals u)(strlit "value")=Some(call_value a b c d) /\
eval u forwarded_field=Some(ValWord gas) /\
reached body h begin_generic en /\memory_globals en=memory_globals u /\
paid_addresses u en /\has_word en(strlit "gas")gas /\access_view s ev rec en /\
spendable en ev+w2n gas+100+value_premium(call_value a b c d)<=spendable s ev /\
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
state_frame t=state_frame mid /\(exists v,r=Some(panSem.Return v)).
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Run Flow.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(C:exists target,prefix_target funds_mark [] body=Some target).
{ unfold body;destruct Kind as[->| ->];[exists call_target;exact(proj1 call_cut)|exists cc_target;exact(proj1 cc_cut)]. }
destruct C as(target & Cut).
assert(Split:(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(before_mark funds_mark body,h)=(r,t)) \/
exists u last,caller_path funds_mark target u body h /\reached body h target u /\evaluate(target,u)=(r,last)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;exists ex;auto|now right]. }
destruct Split as[(ex & -> & Early)|(u & last & Path & Site & Bind)].
{ left;assert(Ms:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
exact(light_value_early s h op ev rec t ex Op H Buffer Arena Ms Fr Gap Stack Writers Len Early). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(light_value_funds s h start op ev rec u target Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path)
as(View & a & b & c & d & gas & Val & Field & Budget).
destruct(value_suffix s h u last f0 target r ev rec gas Kind Cut Mh Fr Gap View Field ltac:(lia) Site Bind Flow)
as[Done|(en & mid & Reach & Data & Addr & Amount & V & _ & Gen & Frame & Ret)].
- left;destruct Flow as[(v & ->)|(ex & ->)].
+ change(launch_result s (state_frame t) ev rec);rewrite Exit;exact Done.
+ change(launch_fault s (state_frame t) ev rec);rewrite Exit;exact Done.
- right;exists u,target,a,b,c,d,gas,en,mid.
refine(conj Path(conj Val(conj Field(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj _(conj Gen(conj (eq_trans Exit Frame) Ret))))))))))).
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Data:memory en=memory u);exact Budget.
Qed.
End QbMS.

Module QbIj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbpx Qbpz QbC3 QWt Qaus Qav1 Qbkd QaP4 Qb7 QT Qdo QkY Qaq Qjp Qct Qak QQ QcZ Qab QaAV Qai QfE Qan QJ Qac Qa9h Qbeq QbMS Qaa QN QG Qax.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_value_launch input ctxt s0 k sys lower (s h:S) op ev rec t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached QG.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_value_writes h f0 ev rec ->
(forall x node args,calls_here node (strlit "get_account") args ->
above_continuation (funds_setup op) h x ev rec node (strlit "get_account") args) ->
QaAV.paid_ready h f0 ->len_aligned s ev ->let body:=function_body f0 in
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
value_exit s t ev rec r.
Proof.
intros D start main f0 Sys Handler U P Time Op H Buffer Arena Fr Gap Stack Writers Getter Ready Len body Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(light_value_outcome s h start op ev rec t r Op H Buffer Arena M (reached_trans _ _ _ _ _ _ Sys Handler)
Fr Gap Stack Writers Getter Len Run Flow)
as[Done|(u & target & a & b & c & d & gas & en & mid & Path & _ & _ & Hit & Data & Addr & Arg &
(((StackEn & Obs) & _ & Ga) & Align) & Credit & Body & Frame & v & ->)];[exact Done|].
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Mg).
pose proof(handler_readable_launch_rows _ _ _ _ _ _ Exec Hit Mg (eq_trans Data(eq_sym Mg)) Addr
(Ready pre u target Exec Path Mg))as Rows.
pose proof(reached_trans _ _ _ _ _ _ Handler Hit)as At.
destruct(generic_start_endowment s en mid ev rec gas (proj1(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At)))
Fr Gap Ga StackEn Obs Align Arg ltac:(lia) Body)
as(u0 & fin & value & m & fp & bank & Site & Child & Same & Cm & Kind & Keys & Ev & Cur & Sp & Fp & Floor0 & Fits & Below & Gas & Bank & _ & Transfer & Globals & Old & Seen & Al & Paid).
pose proof(endowed_rows en u0 m Ga Site Transfer Globals Old Rows)as Rows0.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Reach.
pose proof(N.le_trans _ _ _ Time(reached_exit_clock _ _ _ _ Entry))as Bound.
pose proof(child_arenas input ctxt s0 k lower u0 D U P Reach Bound)as G0.
assert(EndTime:lower<=clock fin).
{ destruct(evaluate(main,sys))as[ret last]eqn:Whole;cbn [snd] in Time.
exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Entry Whole Child)). }
change(launch_result s (state_frame t) ev rec);rewrite Frame,Same.
exact(child_debit input ctxt s0 k s u0 fin value ev rec m fp bank gas D M Fr Gap G0 Reach Child Cm Kind Keys Ev Cur Sp Fp Floor0 Fits Below Gas Bank
(or_intror(conj Rows0(ex_intro _ lower (conj U(conj P EndTime))))) Seen Al Paid).
Qed.
End QbIj.

Module QbDH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaCO Qjm Qc6 QT Qay Qdo QaU Qaq Qb5 Qjp Qct QLx QQ QmY QaUQ Qai Qan QJ Qac QaZK Qbeq QaH QN QG Qpb Qax.
Open Scope N_scope.
Import SourceSemantics Parameters.
Local Opaque evaluate guestAst guest_table.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma value_writer_sites input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
light_value_writes e (opcode_decl op) ev rec.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ
site name args x b ls rt val z W Here At Ix Enter Run.
assert(Ne:name<>strlit "extend_memory")by(destruct W as[->|[->|[->| ->]]];discriminate).
assert(Wm:member_name setup_writers name=true \/name=strlit "get_account" \/op=241 /\name=strlit "is_account_alive").
{ destruct W as[->|[->|[->|Al]]];try (left;reflexivity).
right;right;split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
exact(paid_record_writers x input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here x b ls rt _ z At Ix Enter Run Logic.I).
Qed.
End QbDH.

Module Qbz1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmG QaoZ Qs8 BBCopy QatV Qaus QauU Qjm QaP4 QgR QlR QT Qdo QkY QaU Qfs Qbf QbM Qaq Qc5 Qaj QaK Qjp Qct Qak QaP QI3 QeE Qb4 QbB QQ QcZ QaS QiO Qab Qay9 QaAV QzU Qai QaO QJ Qg6 Qac Qol QaZK QKx QbIj QbDH Qaa QN Qun Qwi QG QaF QKf QqT QUa QVM Qax.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma payment_value_dispatch input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start (lower+1) ->payment_light_sites start (lower+1) ->selected_transfer_targets start (lower+1) ->
forall head x y j,reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->(lower+1)<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->
reached (function_body guestFn_process_unchecked_system_transaction)sys frame_dispatch_call a ->
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
len_aligned a ev ->launch_result a u ev rec.
Proof.
intros D start U P AWH (_ & _ & _ & _ & _ & _ & Lookup) GS
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena Disp Sys TimeSys Align.
pose proof(lookup_call_part _ _ (lookup_account_part _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower+1<=clock u)in Cut;lia).
assert(High:lower+1<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:(lower+1)<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:(lower+1)<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head (lower+1) Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
Lop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ & Carry).
destruct(selected_warm_links a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(handles_from_core (dec_clock x) bs pl rows n bo arr tx log builder msg fence first
(runtime_msg_state_frame a (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Core)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:readable_target bs tx msg fence first a ev)by exact(readable_target_frame bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached frame_dispatch_call a(function_body(opcode_decl(w2n op)))h ->
state_frame h=state_frame(dispatch_entry a(n2w(w2n op))) ->paid_ready h(opcode_decl(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:(lower+1)<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.

destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & L).
rewrite Prefix in RunW;injection RunW as <-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells & Reg) & Tables & Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mhandler.
refine(readable_input_rows h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold active_child;rewrite(f_equal (@globals _ _) En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(runtime_readable_sender 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En
(runtime_msg_state_frame a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Targ (fun _=>Cells)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first x pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Lop as[->| ->];cbn[List.In];auto).
assert(Outcome:forall h z r,reached frame_dispatch_call a(function_body(opcode_decl(w2n op)))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl(w2n op)),h)=(r,z) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
value_exit a z ev rec r).
{ intros h z r Hit H Eval Flow.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Hit))as Mhit.
refine(light_value_launch input ctxt s0 k sys lower a h (w2n op) ev rec z r D Sys
(reached_trans _ _ _ _ _ _ Disp Hit) U P TimeSys Lop H Pb Arena Fr Gap Ex _ _ (Ready h Hit H) Align Eval Flow).
- exact(value_writer_sites input ctxt s0 k lower a u h (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA).
- intros o node args Here.
exact(paid_record_writers o input ctxt s0 k lower a u h (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
node (strlit "get_account") args D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA
(or_intror(or_introl eq_refl)) ltac:(discriminate 1) Here). }
refine(activation_credit_dispatch (w2n op) frame_dispatch_call a a u ev rec Kind (reached_root _ _)
Fa (path_mapped _ _ _ _ M Site) Fr Gap _ _ Body).
- intros h z v Hit H Eval;exact(Outcome _ _ _ Hit H Eval (or_introl(ex_intro _ v eq_refl))).
- intros h z ex Hit H Eval;exact(Outcome _ _ _ Hit H Eval (or_intror(ex_intro _ ex eq_refl))).
Qed.
End Qbz1.

Module QbXC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjH QWi QaDs QbaD Qadi Qa4D Qdd QfL Qas QkI QY QT QU Qap QaU QQ Qai QJ Qac Qalr Qaa QN Qam Qhr QG QxH.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Theorem history_guard_rows input ctxt s0 k d u (entry result:S) m ca o lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (function_body guestFn_start_child)entry ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals d)(strlit "journal")=Some(ValWord log) ->
mapped entry ->Tables entry ->Key entry ca ->
has_word entry(strlit "cm")m ->has_word entry(strlit "kind")(n2w 2) ->
gas_cell entry m 32=panSem.Word ca ->FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->
create_flow o ->evaluate(function_body guestFn_start_child,entry)=(o,result) ->
exists z last,state_frame result=state_frame last /\creation_locals entry z /\creation_keys entry z /\
(forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q) /\
Tables z /\Key z ca /\preserves_reservations entry z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory entry a) /\
reached(function_body guestFn_start_child)entry create_guard z /\evaluate(create_guard,z)=(o,last).
Proof.
intros D start Site Route U P Run Time Floor J M T K0 Cm Kind Cell Ptr Flow EntryRun.
destruct(creation_prelude entry result m o (proj1 M) Cm Kind Flow EntryRun)
as(z & last & _ & Cx & Init & Guard & Tail & Exit).
set(x:=set_var(strlit "csnap")(ValWord(n2w 0))entry)in *.
assert(Path:reached frame_dispatch_call d child_prelude x).
{ refine(reached_trans _ _ _ _ _ _ Route _).
rewrite start_child_exn_shape;eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
assert(Kx:has_word x(strlit "kind")(n2w 2)).
{ unfold x,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kind. }
assert(Pre:evaluate(child_prelude,x)=(None,z)).
{ rewrite evaluate_eqn;cbn[child_prelude function_body guestFn_start_child body evaluate_body eval].
rewrite Kx;exact Init. }
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ x _ D Site Path(proj1 journal_globals_fixed))J).
destruct(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u x z
D U P Site Path Run Time M
(indexed_transfer_tables_same_data entry x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl T)
Jx Floor Cx Cell (created_key_keep entry x _ _ _ _ _ _ (preserve_reservations_frame entry x _ _ _ _ _ eq_refl)K0)
Kx Ptr Pre)as(W & Tz & Kz & Hold & Keys & Hi).
exists z,last;refine(conj Exit(conj(creation_init_locals _ _ Kind Init)(conj Keys(conj Hi(conj Tz(conj Kz(conj _ (conj W(conj Guard Tail))))))))).
exact(preserve_reservations_trans entry x z _ _ _ _ _ (preserve_reservations_frame entry x _ _ _ _ _ eq_refl)Hold).
Qed.
End Entry.
End QbXC.

Module QbR3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjH Qa4E QWi Qadi QaBi Q66 QatV Qahp Qjm Qdd QfL Qas QY Qhb QT QU QhB Qap QkY QaU QZ QbL Qaq Qbg QKO QaK Qak Qpf QQ Qab Qai QPk QJ Qac QbXC Qaa QqI QN Qhr QG QbD QhV Qbs.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Lemma history_creation_depth input ctxt s0 k d u lower ev rec (a entry result:S) m sp fp sender ca bank gas o r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->frame_record ev ->w2n rec+104<=w2n ev ->
reached frame_dispatch_call d (nonce_tail false) a ->
reached (nonce_tail false) a (function_body guestFn_start_child) entry ->
evaluate(function_body guestFn_start_child,entry)=(r,result) ->
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) ->
has_word entry(strlit "kind")(n2w 2) ->scalar_locals entry resume_args ->
has_word entry(strlit "out_start")(n2w 0) ->has_word entry(strlit "out_size")(n2w 0) ->
qbb d ev rec a ->len_aligned a ev ->spendable a ev+w2n gas+2<=spendable d ev ->
w2n sponge_frontier<=w2n bs ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
indexed_transfer_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_key bs tx msg fence first a sender ->created_key a bs tx msg fence first ca ->
has_word entry(strlit "cm")m ->has_word entry(strlit "contract_address")ca ->
has_word entry(strlit "child_mark")sp ->has_word entry(strlit "child_mem_mark")fp ->
scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n sp ->w2n sp<=w2n rec ->
globals entry=globals a |+ (strlit "scratch_ptr",ValWord m) ->
gas_cell entry m 16=panSem.Word sender ->gas_cell entry m 32=panSem.Word ca ->
gas_cell entry m 152=gas_cell a ev 168 ->gas_cell entry m 160=gas_cell a ev 176 ->
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory entry q=memory a q) ->
gas_cell entry m 40=panSem.Word gas ->gas_cell entry m 48=panSem.Word bank ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault d result ev rec) \/
exists z final m bank rv sender sp,
o=Some(panSem.Return(ValWord(n2w 1))) /\
reached frame_dispatch_call d open_target z /\evaluate(open_target,z)=(Some(panSem.Return rv),final) /\
state_frame result=state_frame final /\Tables z /\Key z ca /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\
has_word z(strlit "child_mark")sp /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\gas_cell z m 32=panSem.Word ca /\
gas_cell z m 16=panSem.Word sender /\readable_key bs tx msg fence first z sender /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=w2n rec /\
gas_cell z m 40=panSem.Word gas /\gas_cell z m 48=panSem.Word bank /\
active_child z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
empty_word z /\observed_equal d z ev rec /\len_aligned z ev /\
spendable z ev+w2n gas+2<=spendable d ev.
Proof.
intros D start Site U P Call Cut Fr Gap Path Next Run Outcome Kind Scalars Start Size ((St & Prior) & Buf) Len Credit
Floor J T KeyA Created Cm Ca Ms Fs Low Fits Room Cap Gl From To A B Outside Gas Bank.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Dispatch.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)). pose proof(path_mapped _ _ _ _ M0 Site)as Md.
pose proof(path_mapped _ _ _ _ Md Dispatch)as Me.
pose proof(creation_tables a entry _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
assert(Pass:preserves_reservations a entry bs tx msg fence first).
{ intros owns R.
refine(runtime_tables_heap_frame a entry bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
pose proof(created_key_keep a entry bs tx msg fence first ca Pass Created)as K.
assert(Ptr:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Rflow:create_flow r)by(destruct Outcome as[(_ & Ret)|(ex & -> & ->)];[now left|right;exists ex;reflexivity]).
destruct(history_guard_rows bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k d u entry result m ca r lower
D Site Dispatch U P Call Cut Floor (eq_trans (eq_sym(dispatch_journal input ctxt s0 k d _ a _ D Site Path(proj1 journal_globals_fixed)))J)
Me Te K Cm Kind To Ptr Rflow Run)
as(z & final & Exit & Loc & Keys & Hi & Tz & Kz & Hold & Words & Guard & Tail).
assert(High:forall q,w2n m<=w2n q ->memory z q=memory entry q)by(intros;apply Hi;lia).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Fields:forall i,i<280 ->gas_cell z ev i=gas_cell entry ev i)by(intros;apply High;rewrite frame_slot_offset by lia;lia).
pose proof(proj1 St)as(Ev & Cur & (w & Empty) & _).
assert(Active:active_child z ev)by(unfold active_child;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Ev|cbn[frame_keys List.map List.In];auto 8]).
assert(Current:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Cur|cbn[frame_keys List.map List.In];auto 8]).
assert(Em:empty_word z)by(exists w;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Empty|cbn[frame_keys List.map List.In];auto 8]).
assert(Seen:observed_equal d z ev rec).
{ intros q I;assert(H:w2n rec<=w2n q).
{ destruct I as([(i & Small & ->)|Big] & _);[rewrite frame_slot_offset by lia|];lia. }
rewrite High by lia;rewrite Outside by(right;lia);exact(Prior q I). }
assert(SameCredit:forall i,i=32 \/i=64 \/i=192 ->gas_cell z ev i=gas_cell a ev i).
{ intros i I;rewrite Fields by lia;unfold gas_cell;apply Outside;right;rewrite frame_slot_offset by lia;lia. }
assert(Le:len_aligned z ev)by exact(len_aligned_keep a z ev Len(SameCredit 32 ltac:(auto))).
assert(Paid:spendable z ev+w2n gas+2<=spendable d ev)by(unfold spendable,cell_nat;rewrite !SameCredit by auto;exact Credit).
destruct(creation_depth entry z final m r (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm Rflow Tail)
as[(ex & Err & Same)|(rv & dep & Ret & Cell & Depth & Open & Body)].
- left;exists ex.
destruct Outcome as[(_ & val & V)|(_ & _ & V)];[rewrite Err in V;discriminate V|].
split;[now rewrite <-V|].
change(launch_fault d (state_frame result) ev rec);rewrite Exit,Same.
exact(conj Active(conj Current(conj Em(conj Seen(conj Le (N.le_trans _ _ _ (N.le_add_r _ _) (N.le_trans _ _ _ (N.le_add_r _ _) Paid))))))).
- right;exists z,final,m,bank,rv,sender,sp.
destruct Outcome as[(One & _)|(ex & Err & V)];[|rewrite V,Err in Ret;discriminate Ret].
rewrite Ret in Body.
refine(conj One(conj(reached_trans _ _ _ _ _ _ Dispatch(reached_trans _ _ _ _ _ _ Guard Open))(conj Body(conj Exit(conj Tz(conj Kz _)))))).
destruct Loc as(Snap & Names).
split;[unfold has_word;rewrite Names by auto;exact Cm|].
split;[unfold has_word;rewrite Names by auto;exact Kind|].
split.
{ intros key [<-|In];[exact Snap|].
destruct(Scalars key In)as(w0 & H);exists w0;unfold has_word;rewrite Names by auto;exact H. }
split;[unfold has_word;rewrite Names by(right;right;left;reflexivity);exact Ms|].
split;[exact Room|split;[exact Cap|]].
split;[unfold has_word;rewrite Names by(right;right;cbn[resume_args List.map List.In];auto 8);exact Start|].
split;[unfold has_word;rewrite Names by(right;right;cbn[resume_args List.map List.In];auto 8);exact Size|].
split;[unfold has_word;rewrite Names by(right;right;cbn[resume_args List.map List.In];auto 8);exact Ca|].
split;[unfold gas_cell;rewrite High;[exact To|rewrite frame_slot_offset by lia;lia]|].
split;[unfold gas_cell;rewrite High;[exact From|rewrite frame_slot_offset by lia;lia]|].
split.
{ refine(readable_key_keep entry z bs tx msg fence first sender Hold _).
exact(readable_key_keep a entry bs tx msg fence first sender Pass KeyA). }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
split;[lia|split;[lia|]].
pose proof(w2n_lt ev).
split;[unfold gas_cell;rewrite High;[exact Gas|rewrite frame_slot_offset by lia;lia]|].
split;[unfold gas_cell;rewrite High;[exact Bank|rewrite frame_slot_offset by lia;lia]|].
exact(conj Active(conj Current(conj Em(conj Seen(conj Le Paid))))).
Qed.
End Entry.
End QbR3.

Module Qb49.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbaL Qa0N QXh Qac1 QaTT Qb3D QbmV QcTc QbmW QbQZ Qaru QaqE QbC2 Qazi QY QXs QkY QZ Qaq Qbu Q7K QOW Qtl QaL QQ Qan QJ Qa9h Qaa QN QG QbD QhV QNK.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_creation_middle (start s h:S) ev rec:
mapped start ->reached QG.entry_call start (creation_body false)h ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall o site args,calls_here site(strlit "get_account")args ->
above_continuation(creation_prefix false)h o ev rec site(strlit "get_account")args) ->
after_expansion_meter s h false ev rec.
Proof.
intros M0 At Fr Gap Getter next x Early To More View.
assert(Cut:prefix_target (fun p=>ca_mark p ||account_mark p) [] (creation_body false)=Some creation_account_node)
by reflexivity.
destruct(split_before_stop _ _ _ _ _ _ _ To Cut eq_refl)as(y & ToY & Bind).
assert(First:prefix_target (fun p=>account_mark p ||after_cost_mark p) [] (creation_body false)=Some(price_tail false))
by reflexivity.
destruct(split_before_stop _ _ _ _ _ _ _ ToY First eq_refl)as(z & ToZ & Rest).
pose proof(caller_path_deterministic _ _ _ _ _ _ ToZ Early)as ->.
destruct(caller_path_seq_inv _ _ _ _ _ _ Rest eq_refl)as(mid & Extend & DecMsg).
pose proof(reached_trans _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Early))as Visit.
destruct(expansion_view start next mid s ev rec [RField 1(Var Local(strlit "x"))] M0
(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _)) Fr Gap View Extend)as(Mm & Vm & Paid).
destruct(caller_path_dec _ _ _ _ _ _ _ _ DecMsg eq_refl)as(v & ReadMsg & Last).
pose proof(caller_path_deterministic _ _ _ _ _ _ Last(at_mark account_mark creation_account_node (set_var(strlit "msg")v mid)eq_refl))as Eq.
destruct(reserve_binding_path ca_mark(ca_node false)x y (strlit "a")One(strlit "get_account")[from_target](ca_node false)eq_refl Bind)
as(p & ls & rt & val & out & Entry & Run & Final & _).
pose proof(caller_path_deterministic _ _ _ _ _ _ Final(at_mark ca_mark(ca_node false)(set_var(strlit "a")val(set_locals(locals y)out))eq_refl))as End.
pose proof(creation_getter_path _ _ _ _ ToY eq_refl eq_refl)as Pick.
assert(Ix:rjbL y ev rec y).
{ rewrite Eq;destruct Vm as(((St & _) & Bf & Ga) & _).
exact(conj(conj St(fun _ _=>eq_refl))(conj Bf Ga)). }
destruct(Getter y (before_mark create_mark creation_account_node) [from_target] (conj eq_refl eq_refl)
y p ls rt _ out (cut_path_reaches _ _ _ _ _ Pick) Ix Entry Run Logic.I)as(LiveOut & Keep).
assert(High:forall q,w2n rec<=w2n q ->memory x q=memory mid q)by(intros q Bound;rewrite End;change(memory out q=memory mid q);rewrite(Keep q Bound),Eq;reflexivity).
pose proof Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Slots:forall i,i<=192 ->gas_cell x ev i=gas_cell mid ev i).
{ intros i Bound;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ unfold spendable,QbD.cell_nat;rewrite !Slots by lia;exact Paid. }
destruct Vm as(((St & Obs) & Bf & Ga) & Len).
refine(conj(conj(conj _ _) _)(len_aligned_keep mid x ev Len(Slots 32 ltac:(lia)))).
- rewrite End;exact(proj1(proj1 LiveOut)).
- intros q W;rewrite <-(Obs q W);apply High;destruct W as[[(i & I & ->)|Hi] _];[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- rewrite End;exact(proj2 LiveOut).
Qed.
End Qb49.

Module Qdxd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa0N QaqE Qjr Qay Qap QaU Qcx QbR Qce Qgg QgU Qan QJ QaN QN Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Example address_floor_checked:
check_marks [] frame_dispatch_call=true /\writes_other_heap frame_dispatch_call=true /\
excludes_site mem_init_mark after_memory_init frame_dispatch_call=true /\
List.forallb(excluded_entry ca_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma reached_address_floor {F}(d x:state 64 F) second:
code d=guest_table ->allocated_through (w2n sponge_frontier)(globals d) ->
reached frame_dispatch_call d (ca_node second)x ->
forall hp,heap_ptr_at x hp ->w2n sponge_frontier<=w2n hp.
Proof.
intros Code Alloc Site hp Ptr.
destruct address_floor_checked as(Marks & Pure & NoInit & Table).
assert(NoReset:forall q y args,reached frame_dispatch_call d q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Mark:ca_mark(ca_node second)=true)by(destruct second;reflexivity).
destruct(runtime_heap_floor frame_dispatch_call d _ Code NoReset ca_mark Table Marks Pure Alloc _ _ Site Mark)
as(h & H & Bound & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;exact Bound.
Qed.
End Qdxd.

Module Qb5a.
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
Import Qaz3 QbaL Qa0N QXh Qac1 QcTg Qb3D QbmV QbmW QaqE QS6 Qazi Qah QhB Qdo Qap QkY QaU Qaq QbU QOW QaL QQ Qab QJ Qac Qdxd QaN Qaa Qie QN QG QhV QNK.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Theorem light_creation_post_charge (start s d h u next pre:S) second ev rec:
mapped start ->reached QG.entry_call start(creation_body second)h ->
Scratch h ->code d=guest_table ->allocated_through (w2n sponge_frontier)(globals d) ->
reached frame_dispatch_call d (creation_body second)h ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
caller_path after_cost_mark(price_tail second)next(creation_body second)h ->
access_view s ev rec next ->
evaluate(creation_prefix second,h)=(None,pre) ->

after_expansion_meter s h second ev rec ->
observed_equal s pre ev rec /\len_aligned pre ev /\spendable pre ev<=spendable next ev.
Proof.
intros M At ScratchH Code Alloc Inside Fr Gap Stack Path Early View Exec Middle.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Cut:prefix_target (fun p=>create_mark p ||ca_mark p) [] (creation_body second)=Some(ca_node second))
by(destruct second;reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ Path Cut ltac:(destruct second;reflexivity))as(x & To & Rest).
assert(Cut2:prefix_target (fun p=>ca_mark p ||after_cost_mark p) [] (creation_body second)=Some(price_tail second))
by(destruct second;reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ To Cut2 ltac:(destruct second;reflexivity))as(y & To2 & More).
pose proof(caller_path_deterministic _ _ _ _ _ _ To2 Early)as ->.
destruct(Middle next x Early To More View)as(Vx & Paid).
pose proof(cut_path_reaches _ _ _ _ _ To)as Site.
assert(Layout:Scratch x).

{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
assert(Q:keeps_key(strlit "keccak_st")after_keccak_init(creation_body second)=true /\
keeps_key(strlit "keccak_pad")after_keccak_init(creation_body second)=true)
by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(reached_keeps_key _ _ Cs _ h _ x(proj1 Mh)(proj1 Q)Site))as A.
pose proof(proj2(reached_keeps_key _ _ Cp _ h _ x(proj1 Mh)(proj2 Q)Site))as B.
unfold keccak_scratch_layout;rewrite A,B;exact ScratchH. }

pose proof(reached_address_floor d x second Code Alloc (reached_trans _ _ _ _ _ _ Inside Site))as Low.
destruct(creation_address_view s x u second ev rec (path_mapped _ _ _ _ Mh Site) Fr Gap Vx Layout Low Rest)
as((((_ & Obs) & _) & Al) & Cost).
destruct(before_mark_frame _ _ _ _ _ Path)as(z & Normal & End).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as <-.
change(observed_equal s (state_frame pre) ev rec /\len_aligned (state_frame pre) ev /\
spendable(state_frame pre) ev<=spendable next ev).
rewrite End;refine(conj Obs(conj Al _));change(spendable u ev<=spendable next ev);lia.
Qed.
End Qb5a.

Module QbIk.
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
Import Qaz3 QXh Qac1 QbmV QbQ9 Qadi QbmW QaP4 QS6 QT Q2q QaW4 Qnp QaMb Qav QhB Qdo Qap QkY QaU Qaq QaK Qak QauG QbU QOW QaL QQ Qab Qai QJ Qac Qb49 Qb5a Qa9h QaN Qaa QN QG QhV.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_meter_tail (s h t:S) second ev rec r:=
forall pre u ls rt mid,let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid t r ->
observed_equal s pre ev rec ->len_aligned pre ev ->spendable pre ev+2<=spendable s ev ->
value_exit s t ev rec r.

Theorem light_creation_outcome input ctxt s0 k lower (s d result h t:S) second r ev rec bs pl rows n bo arr tx log msg fence first builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (creation_body second)h ->state_frame d=state_frame s ->state_frame h=state_frame s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(frame_dispatch_call,d)=(None,result) ->lower<=clock result ->
allocated_through (w2n sponge_frontier)(globals d) ->
executing_stack_state s ev rec ->create_flow r ->
frame_record ev ->w2n rec+104<=w2n ev ->access_view s ev rec s ->
(second=false ->sender_scan h ev rec bs pl rows n bo arr tx log msg fence first builder h) ->
creation_meter_tail s h t second ev rec r ->
evaluate(creation_body second,h)=(r,t) ->value_exit s t ev rec r.
Proof.
intros D start Dispatch Via State E U P DRun Low Alloc Stack Fl Fr Gap View Seed Tail Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Dispatch Via))as M.
destruct(creation_run h t second r M Fl Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & _ & Path & Entry & At & Out)].
- destruct Fl as[(v & ->)|(e & ->)].
+ assert(Cut:prefix_target create_mark [] (creation_body second)=Some(creation_binding second))
by(destruct second;[exact create2_cut|exact create_cut]).
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(x & last & Path & _).
destruct(before_mark_frame _ _ _ _ _ Path)as(z & Normal & _).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Early in Normal;discriminate Normal.
+ assert(Ms:mapped s)by(change(mapped(state_frame s));rewrite <-E;exact M).
exact(creation_early_fault s h t second ev rec ex E Ms Fr Gap View Early).
- destruct(before_mark_frame _ _ _ _ _ Path)as(z & Normal & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as <-.
assert(Act:active_child h ev)by(change(active_child(state_frame h)ev);rewrite E;exact(proj1(proj1 Stack))).
destruct(creation_charge_site h u second ev M Fr Path Act)as(next & AfterCharge & Early & Visit & V & Pay).
pose proof(creation_initial_normal s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity)
Dispatch)as Scratch.
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(reached_trans _ _ _ _ _ _ Dispatch Via)as AtH.
assert(Middle:after_expansion_meter s h second ev rec).
{ destruct second;[exact(create2_middle start s h ev rec M0 AtH Fr Gap)|].
refine(light_creation_middle start s h ev rec M0 AtH Fr Gap _).
intros o node args Here.
refine(readable_record_anch input ctxt s0 k lower d result h o ev rec create_mark (function_body guestFn_op_create)
node args D U P Dispatch Via DRun Low Fr Gap Here _).
intros y q vs ret Hit CallE.
destruct(Seed eq_refl)as(Ix & (Idx & Target) & _).
exact(creation_runtime start h y ev rec bs pl rows n bo arr tx log builder msg fence first node args q vs ret
(proj1 M0) AtH M Fr Gap Ix Idx Target Hit Here CallE). }
destruct(light_creation_post_charge start s d h u next pre second ev rec M0 AtH ScratchH
(proj1(path_mapped _ _ _ _ M0 Dispatch)) Alloc Via Fr Gap Stack Path Early Start Exec Middle)as(Seen & Len & Cost).
change(spendable next ev+12000<=spendable(state_frame h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Budget:spendable pre ev+2<=spendable s ev)by lia.
exact(Tail pre u ls rt mid Exec Eq Path Entry At Out Seen Len Budget).
Qed.
End QbIk.

Module Qbp8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmG QaoZ QzV Qs8 BBCopy QXh QjH Qadi QatV Qaus Qjm QaP4 QgR QT QU Qnp Qaom Qdo QtD Qap QkY QaU Qfs Qbf QbM Qaq Qc5 Qaj Qjp Qct Qak QaP QeE Qts QawN QPq Qtl Qb4 QbB QQ QaS QiO Qab Qai QaO QJ Qac Qag QbIk QaQ9 QaAW QaN QN Qwi QG QaF Q67 Qbgi Qax.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_tail_cases (a:S) op ev rec:=
forall d e t r,op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
evaluate(creation_handler d,e)=(r,t) ->create_flow r ->
forall bs tx msg fence first,
(forall pre,evaluate(creation_prefix d,e)=(None,pre) ->launch_cell e ev rec msg 32 pre) ->
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152) ->
creation_meter_tail a e t d ev rec r.

Lemma payment_creation_dispatch input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start (lower+1) ->all_creation103 start (lower+1) ->
forall head x y j,reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->(lower+1)<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->
len_aligned a ev ->creation_tail_cases a (w2n op) ev rec ->launch_result a u ev rec.
Proof.
intros D start U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Pb Fr Gap Arena Align Tail.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower+1<=clock u)in Cut;lia).
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Journal & Fields & Links).
pose proof(proj1 Ix)as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Site)as(block & B & Floor).
fold a in Bs;rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:(lower+1)<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:(lower+1)<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head (lower+1) Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(creation_active_slot a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Link)as Init.
assert(Alloc:allocated_through (w2n sponge_frontier)(globals a))by(exists hp;split;[exact Ptr|split;[clear -Floor Fit Thp Fm Size First;lia|exact Lim]]).
assert(Targ:readable_target bs tx msg fence first a ev)by exact(readable_target_frame bs tx msg fence first x a ev eq_refl Target).
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Eop as[->| ->];cbn[List.In];auto 8).
assert(Outcome:forall e t r,reached frame_dispatch_call a(function_body(opcode_decl(w2n op)))e ->
state_frame e=state_frame a ->evaluate(function_body(opcode_decl(w2n op)),e)=(r,t) ->
create_flow r ->value_exit a t ev rec r).
{ intros e t r Handler Ea Eval Flow.
set(d:=(w2n op=?245)%N).
assert(Op:w2n op=(if d then 245 else 240))by(unfold d;destruct Eop as[->| ->];reflexivity).
assert(Decl:function_body(opcode_decl(w2n op))=creation_handler d)by(rewrite Op;destruct d;reflexivity).
rewrite Decl in Handler,Eval.
destruct(receipt_handler_sender input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Targ Link Init Journal Fields Links d e Handler Ea)as(Prefix & Sender).
refine(light_creation_outcome input ctxt s0 k lower a a u e t d r ev rec bs pl rows n bo arr tx log msg fence first builder
D Site Handler eq_refl Ea U P Body Low Alloc Ex Flow Fr Gap (conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))Align)
_ (Tail d e t r Op Handler Ea Eval Flow bs tx msg fence first (fun p B=>Prefix p None B Logic.I) Sender) Eval).
intro Is.
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
exact(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Targ))(conj eq_refl(conj eq_refl(fun H=>H))))). }
refine(activation_credit_dispatch (w2n op) frame_dispatch_call a a u ev rec Kind (reached_root _ _)
Fetch (path_mapped _ _ _ _ M Site) Fr Gap _ _ Body).
- intros h z v Hit H Eval;exact(Outcome _ _ _ Hit H Eval (or_introl(ex_intro _ v eq_refl))).
- intros h z ex Hit H Eval;exact(Outcome _ _ _ Hit H Eval (or_intror(ex_intro _ ex eq_refl))).
Qed.
End Qbp8.

Module QbXD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 QaUE Qjm Qdd QY QT QU Qnp Qaom Qa4R Qfg QhB Qnl Qdo QaU QZ QPq QcZ Qakz Qay9 Qaf9 Qawt Qai QJ Qaa QN Qqc QG QbD QhV Qa6.
Import Qvm Qpf Qct.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Theorem light_creation_getter_credit input ctxt s0 k lower (a u h x:S) ev rec bs tx msg fence first ls z val addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
named_indexed_sender a h ev bs tx msg fence first ->executing_stack_state h ev rec ->w2n rec+104<=w2n ev ->
placed_frame_buffer h ev ->clear_step h x ev ->
let g:=set_locals ls(dec_clock x)in
reached gc_body h(function_body guestFn_get_account)g ->
has_word g(strlit "addr")addr ->readable_key bs tx msg fence first h addr ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
qbb h ev rec post /\observed_equal h post ev rec /\gas_cell post ev 32=gas_cell h ev 32 /\
spendable post ev=spendable h ev.
Proof.
intros Decl start U P Site Rd DRun Cut
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & LoSp & Le & Link & Tables & Journal)
Stack Gap Buf Clear g Child Addr Key0 Body post.
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity) D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
pose proof(lookup_indexes_frame x g _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ig.
assert(Kg:readable_key bs tx msg fence first g addr).
{ refine(readable_key_regions bs tx msg fence first x g addr _ Key).
intros owns R;exists owns;exact(conj(preserve_reservations_frame x g bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
assert(Phase:readable_phase true g tx addr).
{ destruct(readable_key_reads bs tx msg fence first g addr Kg (proj2(proj2 Ig)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup g bs tx addr (proj2(proj2 Ig))(band_lookup_key g bs pl rows n bo arr tx log builder msg fence first addr Ig Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ig)))High).
- right;exact Res. }

destruct(executing_scratch_ptr h ev rec Stack)as(cur & Cur & Lower & Upper).
assert(Sg:FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord cur)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord cur));now rewrite(proj1 Clear). }
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros q I.
exact(readable_account_high input ctxt s0 k g z val q cur lower bs pl rows n bo arr tx log builder msg fence first
Decl (reached_trans _ _ _ _ _ _ Site Hit) (proj1 Ig) addr Phase Addr Sg ltac:(lia) ltac:(lia) U P Body ltac:(lia)). }
assert(Watch:forall q,w2n rec<=w2n q ->(forall i,List.In i [144;152;216] ->q<>(ev+n2w i)%w) ->
memory post q=memory h q).
{ intros q I Away;transitivity(memory x q);[exact(High q I)|exact(proj2(proj2(proj2 Clear))q Away)]. }
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
split.
{ assert(Bx:qbb h ev rec x).
{ refine(qbb_write h x h ev rec Fr Gap (proj1 Clear) _ (conj(conj Stack(fun _ _=>eq_refl))Buf)).
intros q Q;apply(proj2(proj2(proj2 Clear)));intros i I Same;subst q.
destruct Q as[Lo|[Hi|(j & J & Eq)]].
- cbn in I;rewrite frame_slot_offset in Lo by lia;lia.
- cbn in I;rewrite frame_slot_offset in Hi by lia;lia.
- apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I,J;lia. }
exact(qbb_data h z post ev rec eq_refl
(readable_account_light input ctxt s0 k g z h ev rec val cur lower bs pl rows n bo arr tx log builder msg fence first
Decl (reached_trans _ _ _ _ _ _ Site Hit) U P Body ltac:(lia) Fr Gap (proj1 Ig) addr Phase Addr Sg Lower Upper
(qbb_data h x g ev rec eq_refl Bx))). }
split.
- intros q (See & _);apply Watch.
+ destruct See as[(i & I & ->)|Hi];[rewrite frame_slot_offset by lia|];lia.
+ intros i I;apply separated_live_slot;[exact(observation_outside ev rec q Gap See)|exact Top|cbn in I;lia].
- assert(W:forall i,i=32 \/i=64 \/i=192 ->gas_cell post ev i=gas_cell h ev i).
{ intros i I;apply Watch;[rewrite frame_slot_offset by lia;lia|].
intros j J Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
split;[apply W;auto|unfold spendable,cell_nat;rewrite !W by auto;reflexivity].
Qed.
End QbXD.

Module QbkK.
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
Import Q9X QaKL QaUE QaTT QjH Qbh4 Qadi QbQ8 QatV Qaus QaDW Qjm QaP4 QY QT QU Qnp Qaom QhB Qdo QtD QkY QaU Qak QaL QQ Qab Qai QJ Qac Qbp8 QbXD Qaa QN QG QhV.
Import QbQ7 Qa4B Qct Qpf.
Import Qvm Qbil QavH.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition after_sender_debits (a:S) ev rec :=
forall w last o,
reached frame_dispatch_call a gc_rest1 w ->mapped w ->
creation_warm_row w ev ->creation_index_entry a w ev ->
qbb a ev rec w ->len_aligned w ev ->spendable w ev+2<=spendable a ev ->
create_flow o ->evaluate(gc_rest1,w)=(o,last) ->
creation_rejected w last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result a last ev rec).

Lemma light_creation_tail input ctxt s0 k lower (a result:S) op ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,result) ->lower<=clock result ->
w2n rec+104<=w2n ev ->after_sender_debits a ev rec ->creation_tail_cases a op ev rec.
Proof.
intros D start U P Site DRun Low Gap Callback second h t r Kind Via E Run0 Fl bs tx msg fence first Prefix Sender
pre u ls rt mid en Exec Eq Origin Entry At Out Prior Len Budget.
destruct(Sender en At)as(Named & ca & LocalKey & KeyCa & Link).
pose proof Named as(pl & rows & n & bo & arr & log & builder & sp & Fr & A & Empty & Idx & Target & _).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
pose proof(proj1(proj1(proj1(Prefix pre Exec))))as Stack.
pose proof(proj1 Stack)as(Ev & Cur & Emp & _).
assert(StackEn:executing_stack_state en ev rec)by(change(executing_stack_state(state_frame en)ev rec);rewrite <-Eq;exact Stack).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Via At)as Rd.
pose proof(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Site Rd))as Me.
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame t=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Run].
- pose proof(eq_trans (eq_trans (Throw ex Fail)Back)(eq_sym Eq))as Same.
assert(R: r=Some(Exception(strlit "EvmErr")ex)).
{ destruct Out as[(e & -> & Err & _)|(v & w & Ok & _)];rewrite Fail in Body;[rewrite Body in Err;injection Err as Equal;now rewrite Equal|rewrite Body in Ok;discriminate Ok]. }
subst r;change(launch_fault a (state_frame t) ev rec);rewrite Same.
refine(conj Ev(conj Cur(conj Emp(conj Prior(conj Len _))))). exact(N.le_trans _ _ _ (N.le_add_r _ _) Budget).
- destruct(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A Empty Target ltac:(lia) Flow Run)
as(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & Arg & (Key & _) & Read & Post & Tail & Exit).
assert(Buf:placed_frame_buffer en ev).
{ change(placed_frame_buffer(state_frame en)ev);rewrite <-Eq;exact(proj1(proj2(proj1(Prefix pre Exec)))). }
destruct(light_creation_getter_credit input ctxt s0 k lower a result en x ev rec bs tx msg fence first ls' z val addr
D U P Site Rd DRun Low Named StackEn Gap Buf Clear Visit Arg Key Read)as(Banks & Obs & Size & Debit).
set(post:=set_var(strlit "sender")val(set_locals(locals x)z))in *.
assert(Seen:observed_equal a post ev rec).
{ intros q I;rewrite (Obs q I),<-(f_equal memory Eq:memory pre=memory en);exact(Prior q I). }
assert(AlignPost:len_aligned post ev).
{ refine(len_aligned_keep pre post ev Len (eq_trans Size _));unfold gas_cell;now rewrite(f_equal memory Eq:memory pre=memory en). }
assert(Credit:spendable post ev+2<=spendable a ev).
{ rewrite Debit;change(spendable(state_frame en)ev+2<=spendable a ev);rewrite <-Eq;exact Budget. }
assert(Result:creation_rejected post last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result a last ev rec)).
{ destruct(insufficient_credit post last ev rec o (path_mapped _ _ _ _ Me Post) Fr Gap
(proj1(proj1 Banks)) Flow Tail)as[Reject|Warm];[now left|].
destruct Warm as(w & fin & VisitW & Fw & _ & RunW & Fend).
pose proof(reached_trans _ _ _ _ _ _ Post VisitW)as PathW.
destruct(index_from_sender input ctxt s0 k lower a result en w ev bs tx msg fence first
D U P Site Rd DRun Low Me Named PathW)as(Row & Index).
assert(Q:qbb a ev rec post)by exact(conj(conj(proj1(proj1 Banks))Seen)(proj2 Banks)).
assert(Lw:len_aligned w ev)by(change(len_aligned(state_frame w)ev);rewrite Fw;exact AlignPost).
assert(Cw:spendable w ev+2<=spendable a ev)by(change(spendable(state_frame w)ev+2<=spendable a ev);rewrite Fw;exact Credit).
pose proof(Callback w fin o (reached_trans _ _ _ _ _ _ Rd PathW) (path_mapped _ _ _ _ Me PathW)
Row (Index ca LocalKey KeyCa Link) (qbb_frame a post w ev rec Fw Q) Lw Cw Flow RunW)as Paid.
change(creation_rejected (state_frame w) (state_frame fin) ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault a (state_frame fin) ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result a (state_frame fin) ev rec))in Paid.
rewrite Fw,<-Fend in Paid;exact Paid. }
destruct Out as[(ex & -> & Err & Back)|(v & w & Return & Started & Back)].
+ rewrite Body in Err;injection Err as ->.
change(value_exit a (state_frame t) ev rec (Some(Exception(strlit "EvmErr")ex)));rewrite Back,Exit.
destruct Result as[Reject|[(ex0 & _ & Fault)|(Bad & _)]];[|exact Fault|discriminate Bad].
exact(creation_stopped a post last ev rec _ Flow Seen AlignPost ltac:(clear -Credit;lia) Reject).
+ rewrite Body in Return;injection Return as ->.
change(value_exit a (state_frame t) ev rec r);rewrite Back.
refine(creation_tail_result a post last u mid w ev rec v r (mapped_preserved _ _ _ _ Body Me) Fr Gap Fl Seen AlignPost ltac:(clear -Credit;lia) Exit Started _).
destruct Result as[Reject|[(ex & Bad & _)|(Ok & Good)]];[now left|discriminate Bad|].
injection Ok as ->;now right. }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QbkK.

Module QbR4.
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
Import Qa0Y Qbp QT QU Qaq QKO Qak Qalc Qpf Qvm QQ QcZ QbO Qab Qaf9 Qai QJ Qaa QPb QaH QN QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem alive_readable_keep input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_phase true en tx key ->has_word en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z /\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs & Ps).
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached (function_body guestFn_is_account_alive) en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.

pose proof(runtime_tables_data en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(get_account_optional_returns_scratch x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite (f_equal fst Data:memory last=memory u).
exact(readable_optional_high input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ At0 At) Rx Phase eq_refl Sp ltac:(lia) ltac:(lia) U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_introl eq_refl)).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_introl eq_refl))).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_intror(or_intror eq_refl)))).
+ rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
split;[|exact High].
exact(qbb_data o last _ ev rec eq_refl (high_keys_banks o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
End QbR4.

Module QbkL.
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
Import QXt Q1M Qbh4 Qadi QatV Qaus QY Qbil Qa88 QaFU QavH QkY QaU QZ Qalc QIK Qpf Qvm QxD QQ QeK QbA QJ Qac QbkK Qup QN Qqc Qar QbD QhV Qad Qae.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_warm_credit (a w t:S) ev rec:
mapped w ->w2n rec+104<=w2n ev ->creation_warm_row w ev ->creation_index_entry a w ev ->
qbb a ev rec w ->evaluate(Q1M.warm_call,w)=(None,t) ->
deploy_index a t /\qbb a ev rec t /\gas_cell t ev 32=gas_cell w ev 32 /\spendable t ev=spendable w ev.
Proof.
intros M Gap (hp & row & Cell & Ready & Hp & Lim) Index Q Warm.
split;[exact(warmed_index a w t ev M Index Warm)|].
destruct Index as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & Fr & Ev & _ & _ & K & _).
destruct(creation_setter_view w t ev (table_address row) ca M K Ev
(conj(scalar_frame_access w ev 168 M Fr ltac:(lia) eq_refl)Cell)Warm)
as(en & fin & rv & Entry & Exit & _ & Tab & Key & Value & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hpe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Hp).
pose proof(reusable_set_high en fin hp row ca (n2w 1) rv (reusable_ready_frame w en hp row Entry Ready)
Hpe Lim Me Tab Key Value Body)as High.
destruct(executing_scratch_ptr w ev rec (proj1(proj1 Q)))as(sp & _ & Low & HighSp).
assert(HL:w2n heap_limit<=w2n rec)by(change(w2n heap_limit)with scratchStart;lia).
split.
- pose proof(qbb_frame a w en ev rec Entry Q)as(B & P).
exact(qbb_frame a fin t ev rec Exit(high_keys_banks a en fin ev rec Fr Gap
(htab_set_frame_keys en fin _ (proj1 Me)Body)(fun q I=>High q ltac:(lia))B P)).
- assert(Keep:forall i,i=32 \/i=64 \/i=192 ->gas_cell t ev i=gas_cell w ev i).
{ intros i I;unfold gas_cell;rewrite (f_equal memory Exit:memory t=memory fin),<-(f_equal memory Entry:memory en=memory w).
apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[apply Keep;auto|unfold spendable,cell_nat;rewrite !Keep by auto;reflexivity].
Qed.

Definition after_warming_debits (a:S) ev rec :=
forall t last o,
reached frame_dispatch_call a after_warm t ->mapped t ->deploy_index a t ->
qbb a ev rec t ->len_aligned t ev ->spendable t ev+2<=spendable a ev ->
create_flow o ->evaluate(after_warm,t)=(o,last) ->
creation_rejected t last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result a last ev rec).

Lemma credit_after_warm (a:S) ev rec:
w2n rec+104<=w2n ev ->after_warming_debits a ev rec ->after_sender_debits a ev rec.
Proof.
intros Gap Next u last o At Mu Row Index Q Len Credit Flow Run.
rewrite warm_shape in Run.
destruct(seq_split _ _ _ _ _ Run)as[(w & Warm & Tail)|(_ & Bad)].
2:{ exfalso;pose proof Bad as B.
unfold Q1M.warm_call in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(evm_free_sound(Q1M.warm_call,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(creation_warm_credit a u w ev rec Mu Gap Row Index Q Warm)as(Deploy & Banks & Size & Debit).
rewrite warm_shape in At.
destruct(Next w last o (reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Warm))
(mapped_preserved _ _ _ _ Warm Mu)Deploy Banks (len_aligned_keep u w ev Len Size)
ltac:(rewrite Debit;exact Credit) Flow Tail)as[((Stack & Obs) & L & Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size) _)).
- intros q I;rewrite (Obs q I),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End QbkL.

Module Qbp9.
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
Import QbP QaMF Q1M QjH Qbh4 Qadi QatV Qaus QY QT Qbwb Qa88 QkY QaU QZ Qaq Qpf Qvm QPq QQ QcZ Qaf9 Qai QJ Qac QbR4 QbkL Qaa QN Qqc QG QbD QhV.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition after_alive_debits (a:S) ev rec :=
forall t last o,
reached frame_dispatch_call a after_alive t ->mapped t ->deploy_index a t ->
qbb a ev rec t ->len_aligned t ev ->spendable t ev+2<=spendable a ev ->
create_flow o ->evaluate(after_alive,t)=(o,last) ->
creation_rejected t last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result a last ev rec).

Lemma credit_after_alive input ctxt s0 k lower (a u:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->after_alive_debits a ev rec ->after_warming_debits a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last o At M Index Q Len Credit Flow Run.
rewrite alive_shape in At,Run.
destruct(quiet_binding_run t last (strlit "alive") One (strlit "is_account_alive") Q1M.warm_args
after_alive o (proj1 M) ltac:(vm_compute;reflexivity) Flow Run)
as(b & ls & rt & z & val & fin & Entry & Body & Shape & Ty & Tail & Exit).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ t _ _ _ Entry))as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Visit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(alive_index input ctxt s0 k lower a t z b ls rt val D U P Visit M Index Entry Body ltac:(lia))as Post.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ t _ _ _ _ _ Entry Body Shape Ty))as Path.
destruct Index as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & child & sp &
Floor & Ix & Created & K & Order & Fc & Ev & Sp & Lo & Rest).
destruct Entry as(vs & Args & Look & _).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Q1M.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock t))in *.
set(post:=set_var(strlit "alive")val(set_locals(locals t)z))in *.
destruct(executing_scratch_ptr t ev rec (proj1(proj1 Q)))as(cur & Cur & _ & Upper).
rewrite Sp in Cur;injection Cur as <-.
pose proof(proj1(created_key_reads t bs tx msg fence first ca Created (proj2(proj2 Ix))))as Res.
destruct(alive_readable_keep input ctxt s0 k en z a ev rec val sp lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Body ltac:(lia) Fr Gap (proj1(lookup_indexes_frame t en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))
ca (readable_frame true t en tx ca eq_refl (or_intror Res)) Addr Sp Lo Upper (qbb_data a t en ev rec eq_refl Q))as(Bz & High).
pose proof(qbb_data a z post ev rec eq_refl Bz)as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->gas_cell post ev i=gas_cell t ev i).
{ intros i I;apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Debit:spendable post ev=spendable t ev)by(unfold spendable,cell_nat;rewrite !Keep by auto;reflexivity).
pose proof(Next post fin o Path (mapped_preserved _ _ _ _ Body M)Post Banks
(len_aligned_keep t post ev Len (Keep 32 ltac:(auto))) ltac:(rewrite Debit;exact Credit) Flow Tail)as Paid.
change(creation_rejected post (state_frame fin) ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault a (state_frame fin) ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result a (state_frame fin) ev rec))in Paid.
rewrite <-Exit in Paid.
destruct Paid as[((Stack & Obs) & L & Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L (Keep 32 ltac:(auto))) _)).
- intros q I;rewrite (Obs q I:memory last q=memory post q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End Qbp9.

Module Qbny.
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
Import QXt Q1M Qbh4 Qadi QatV Qaus QY Qbil Qa88 QaFU QavH QkY QaU QZ Qalc QIK Qpf Qvm QxD QQ QeK QbA QJ Qac QbkK Qup QN Qqc Qar QbD QhV Qad Qae.
Import QbR4 QbkL Qbwb QaMF QbP QjH Qaf9 QPq QcZ QG Qai Qaa QT Qaq Qao QbO QU.
Import Qbp9 QbQ1 QaqW Qab QawS QQI Qtl QgK Qa6 QhB.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma creation_fee_frame (a t w:S) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->gas_step t w ev ->qbb a ev rec t ->
qbb a ev rec w /\gas_cell w ev 32=gas_cell t ev 32.
Proof.
intros Fr Gap (G & _ & _ & W) (B & P).
assert(K:forall i,i<=40 ->gas_cell w ev i=gas_cell t ev i).
{ intros i Bound;apply W;intros j J Eq;apply offset_equal in Eq;
change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
refine(conj(conj(light_refund_keep t w a ev rec Fr Gap G _ B)
(buffer_fields_transfer t w ev _ _ P))(K 32 ltac:(lia))).
- intros q Away;apply W;intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto.
- now rewrite G.
- intros i I;apply K;destruct I as[->|[->| ->]];lia.
Qed.

Definition deploy_debits (a:S) ev rec :=
forall w last gas o,
reached frame_dispatch_call a deploy_site w ->mapped w ->deploy_index a w ->
qbb a ev rec w ->len_aligned w ev ->has_word w(strlit "create_gas")gas ->
spendable w ev+w2n gas+2<=spendable a ev ->
create_flow o ->evaluate(deploy_site,w)=(o,last) ->
creation_rejected w last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result a last ev rec).

Lemma credit_after_fee (a:S) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->deploy_debits a ev rec ->after_alive_debits a ev rec.
Proof.
intros Fr Gap Next t last o At M Index Q Len Credit Flow Run.
pose proof(proj1(proj1(proj1(proj1 Q))))as Act.
destruct(creation_fee_split t last ev o M Fr Act Flow Run)as[(Step & Loss)|(w & fin & gas & Visit & Step & Names & Arg & Bound & Tail & Exit)].
- destruct(creation_fee_frame a t last ev rec Fr Gap Step Q)as(((Stack & Obs) & _) & Size).
left;refine(conj(conj Stack _)(conj Size Loss)).
intros q I;rewrite (Obs q I);symmetry;exact(proj2(proj1 Q)q I).
- destruct(creation_fee_frame a t w ev rec Fr Gap Step Q)as(Banks & Size).
pose proof(Next w fin gas o (reached_trans _ _ _ _ _ _ At Visit)(path_mapped _ _ _ _ M Visit)
(gas_index a t w ev Index Act Step Names) Banks (len_aligned_keep t w ev Len Size) Arg ltac:(lia) Flow Tail)as Paid.
change(creation_rejected w (state_frame fin) ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault a (state_frame fin) ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result a (state_frame fin) ev rec))in Paid.
rewrite <-Exit in Paid.
destruct Paid as[((Stack & Obs) & L & Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size) _)).
+ intros q I;rewrite (Obs q I:memory last q=memory w q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
+ change(spendable last ev<=spendable w ev)in Loss;lia.
Qed.
End Qbny.

Module Qbqa.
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
Import QaTU Qb2R Qa5W Qajg Qacu QT QU QaW3 Qb4v Qbnd Qaq Qak Qpf Qvm QQ QcZ Qab Qaf9 Qai Qaf QJ Qg6 Qac Qeu Qpr Qaa QaH QN Qqc Qj3 QG Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Theorem deploy_storage_high input ctxt s0 k (s t o:S) ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
frame_record ev ->w2n rec+104<=w2n ev ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
qbb o ev rec s ->forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Ms) Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ intros addr _;now rewrite (f_equal memory Eq:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(runtime_msg_state_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(block_read_mark_layout x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(qbb_frame o s x ev rec Ex I)as Ix.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Sp & Floor & Cap).
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(create_root_nibble input ctxt s0 k a D Root)as(owner & nib & Bs & Nib & Nlo).
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name setter_layout_keys ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite (Ka _ (or_introl eq_refl)),BG in Bs;injection Bs as <-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold setter_layout_keys;cbn[List.map List.In];tauto]. }
assert(Ha:heap_ptr_at a hp)by(change(heap_ptr_at(state_frame a)hp);rewrite Ea;exact H).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ra Run Read)as Time.
intros addr Hi.
rewrite(f_equal memory Et:memory t=memory b),<-(f_equal memory Ex:memory x=memory s).
transitivity(memory a addr).
- refine(root_high_cell input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia) Ha Fit Spa ltac:(lia) U P ltac:(lia) Nib _ Read).
change(w2n heap_limit)with scratchStart in Lim;lia.
- rewrite(f_equal memory Ea:memory a=memory y).
apply(block_read_mark_high x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n heap_limit)with scratchStart;lia.
Qed.
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem deploy_high input ctxt s0 k (en z o:S) ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_account_deployable)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->deploy_seed en ->qbb o ev rec en ->forall addr,w2n rec<=w2n addr ->memory z addr=memory en addr.
Proof.
intros D start Visit U P Run Low Fr Gap
(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & target & Sponge & RM & Tk & Bk & Addr) I.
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
pose proof(runtime_msg_state_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(table_resident_key_frame en e _ _ _ _ eq_refl Tk)as Te.
pose proof(resident_account_tables input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target
D Root U P ltac:(lia) Sponge Re Te (table_resident_key_frame en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 I)))as(sp & Sp & Floor & Cap).
pose proof(readable_account_light input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Fr Gap Re target (or_intror Te)eq_refl Sp Floor Cap(qbb_frame o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:has_word x(strlit "addr")target)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
intros addr Hi;rewrite(f_equal memory Frame:memory z=memory last).
transitivity(memory x addr).
2:{ exact(readable_account_high input ctxt s0 k e mid value addr sp lower bs pl rows n bo arr tx log builder msg fence first
D Root Re target (or_intror Te)eq_refl Sp ltac:(lia) ltac:(lia) U P Get ltac:(lia)). }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(deploy_storage_high input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Post) U P Tail ltac:(lia) Fr Gap Key
(runtime_msg_state_frame mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(qbb_frame o mid x ev rec eq_refl Im)addr Hi).
Qed.
End Qbqa.

Module Qbqb.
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
Import QbP Q1M QjH Qbh4 QWi Qadi QawS QatV Qaus Qdd QfL QY QT QU Qnp QaW3 Qa88 QaLx Qbwc QkY QaU QZ Qaq Qpf Qvm QPq QQ QcZ Qai QJ Qac Qbny Qbqa Qaa QN QG QbD QhV.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition collision_debits (a:S) ev rec :=
forall t last gas o,
reached frame_dispatch_call a gc_t2 t ->mapped t ->(exists child,contract_index t child) ->
qbb a ev rec t ->len_aligned t ev ->has_word t(strlit "create_gas")gas ->spendable t ev+w2n gas+2<=spendable a ev ->
create_flow o ->evaluate(gc_t2,t)=(o,last) ->
creation_rejected t last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result a last ev rec).

Lemma credit_after_deploy input ctxt s0 k lower (a u:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->collision_debits a ev rec ->deploy_debits a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last gas o At M Index Q Len Arg Credit Flow Run.
unfold deploy_site in At,Run.
destruct(quiet_binding_run t last (strlit "deployable") One (strlit "account_deployable") Q1M.warm_args
gc_t2 o (proj1 M) ltac:(vm_compute;reflexivity) Flow Run)
as(b & ls & rt & z & val & fin & Entry & Body & Shape & Ty & Tail & Exit).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ t _ _ _ Entry))as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Visit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ t _ _ _ _ _ Entry Body Shape Ty))as Path.
pose proof(deploy_contract_pass input ctxt s0 k lower a t z b ls rt val D U P Visit M Index Entry Body ltac:(lia)
(dispatch_journal input ctxt s0 k a _ _ _ D Site Path (proj1 journal_globals_fixed)))as Post.
destruct Index as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & child & sp &
Floor & Ix & Created & K & Order & Fc & Ev & Sp & Lo & Rest).
destruct Entry as(vs & Args & Look & _).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Q1M.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock t))in *.
set(post:=set_var(strlit "deployable")val(set_locals(locals t)z))in *.
assert(Seed:deploy_seed en).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
pose proof(lookup_indexes_frame t en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
assert(Ce:created_key en bs tx msg fence first ca)by exact(created_key_keep t en bs tx msg fence first ca
(preserve_reservations_frame t en _ _ _ _ _ eq_refl)Created).
destruct(created_key_reads en bs tx msg fence first ca Ce (proj2(proj2 Ie)))as(Tk & Bk).
exact(conj Floor(conj(proj1 Ie)(conj Tk(conj Bk Addr)))). }
pose proof(qbb_data a t en ev rec eq_refl Q)as Qe.
pose proof(deploy_light input ctxt s0 k en z a ev rec val lower D Visit U P Body ltac:(lia) Fr Gap Seed Qe)as Bz.
pose proof(deploy_high input ctxt s0 k en z a ev rec val lower D Visit U P Body ltac:(lia) Fr Gap Seed Qe)as High.
assert(ArgPost:has_word post(strlit "create_gas")gas).
{ unfold post,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Arg. }
pose proof(qbb_data a z post ev rec eq_refl Bz)as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->gas_cell post ev i=gas_cell t ev i).
{ intros i I;apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Debit:spendable post ev=spendable t ev)by(unfold spendable,cell_nat;rewrite !Keep by auto;reflexivity).
pose proof(Next post fin gas o Path (mapped_preserved _ _ _ _ Body M)Post Banks
(len_aligned_keep t post ev Len (Keep 32 ltac:(auto))) ArgPost ltac:(rewrite Debit;exact Credit) Flow Tail)as Paid.
change(creation_rejected post (state_frame fin) ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault a (state_frame fin) ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result a (state_frame fin) ev rec))in Paid.
rewrite <-Exit in Paid.
destruct Paid as[((Stack & Obs) & L & Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L (Keep 32 ltac:(auto))) _)).
- intros q I;rewrite (Obs q I:memory last q=memory post q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End Qbqb.

Module Qbqc.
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
Import Qa3e QjH QbQ2 Qbh4 QWi Qadi QbQ3 Q66 QatV Qaus Qahp Qjm Qdd QfL QY QU QaLx QaEA Qaeh QavG QaKT QkY QaU QZ Qaq QaK Qalc Qpf Qvm QQ QcZ Qab Qai QJ Qac Qbqb Qbny Qaa QN Qqc QG QbD QhV.
Open Scope N_scope.

Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition after_nonce_debits (a:S) ev rec :=
forall t last gas o,
reached frame_dispatch_call a (nonce_tail false) t ->mapped t ->contract_index t ev ->
qbb a ev rec t ->len_aligned t ev ->has_word t(strlit "create_gas")gas ->spendable t ev+w2n gas+2<=spendable a ev ->
create_flow o ->evaluate((nonce_tail false),t)=(o,last) ->
creation_rejected t last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault a last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result a last ev rec).

Lemma credit_after_nonce input ctxt s0 k lower (a u:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->after_nonce_debits a ev rec ->collision_debits a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last gas o At M (child & Index) Q Len Arg Credit Flow Run.
pose proof(proj1(proj1(proj1(proj1 Q))))as Act.
assert(EvEq:child=ev).
{ destruct Index as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & _ & A & _).
unfold active_child in A,Act;rewrite Act in A;now injection A. }
subst child.
destruct(nonce_budget_route t last ev o M Act Flow Run)as(hit & x & stop & To & Step & Names & Gas & Debit & Arm & Exit).
destruct(creation_fee_frame a t x ev rec Fr Gap Step Q)as(Qx & Lx).
destruct(contract_gas_index t x ev Index Step Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender &
_ & Ax & T & Addr & Key & J & Floor & Ca & New).
pose proof(path_mapped _ _ _ _ M To)as Mx.
destruct(nonce_run x stop hit sender o Mx Addr Flow Arm)as(en & fin & rv & after & SiteN & Init & KeyN & Nonce & Out & Loc & Path & Tail).
pose proof(reached_trans _ _ _ _ _ _ At To)as Rd.
pose proof(reached_trans _ _ _ _ _ _ Rd SiteN)as Visit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(prelude_frame_tables x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te & Ke).
pose proof(path_mapped _ _ _ _ Mx SiteN)as Me.
assert(Read:readable_key bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(created_key_keep x en _ _ _ _ _ _ (preserve_reservations_frame x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
pose proof(qbb_frame a x en ev rec Init Qx)as Qe.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Qe)))as(sp & Sp & Lower & Upper).
destruct(indexed_nonce_high input ctxt s0 k a en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv sp
D Site Visit U P Me Te KeyN Read Je Sp Floor Nonce ltac:(lia))as(_ & High).
pose proof(qbb_frame a fin after ev rec Out
(high_keys_banks a en fin ev rec Fr Gap (nonce_keys_keep en fin sp rv Me Sp Nonce)
(fun q H=>High q ltac:(lia) ltac:(lia))(proj1 Qe)(proj2 Qe)))as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->gas_cell after ev i=gas_cell x ev i).
{ intros i I;unfold gas_cell;rewrite(f_equal memory Out:memory after=memory fin),<-(f_equal memory Init:memory en=memory x).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Size:gas_cell after ev 32=gas_cell t ev 32)by exact(eq_trans(Keep 32 ltac:(auto))Lx).
assert(Budget:spendable after ev=spendable t ev).
{ rewrite <-Debit;unfold spendable,cell_nat;rewrite !Keep by auto;reflexivity. }
pose proof(path_mapped _ _ _ _ Mx Path)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Rd Path)as After.
enough(creation_rejected after stop ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault a stop ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result a stop ev rec))as Paid.
{ change(creation_rejected after (state_frame stop) ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault a (state_frame stop) ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result a (state_frame stop) ev rec))in Paid.
rewrite <-Exit in Paid.
destruct Paid as[((Stack & Obs) & L & Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size) _)).
- intros q I;rewrite (Obs q I:memory last q=memory after q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Budget in Loss. }
destruct hit.
- left;pose proof(proj1(proj1 Banks))as St.
exact(conj(proj1(collision_refund after stop ev rec o Ma Fr Gap St Flow Tail))
(collision_credit after stop ev rec o Ma Fr Gap St Flow Tail)).
- refine(Next after stop gas o After Ma _ Banks (len_aligned_keep t after ev Len Size) _ ltac:(rewrite Budget;exact Credit) Flow Tail).
2:{ unfold has_word;rewrite Loc,Gas;exact Arg. }
destruct(indexed_nonce_reserved input ctxt s0 k a en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Me Te KeyN Read Je Floor Nonce ltac:(lia))as(Tf & Pres).
destruct(prelude_frame_tables fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(created_key_keep en fin _ _ _ _ _ _ Pres Ke))as(Ta & Ka).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj(proj1(proj1(proj1(proj1 Banks))))(conj Ta(conj _(conj _(conj _(conj Floor(conj _ Ka)))))))).
+ unfold has_word;rewrite Loc;exact Addr.
+ exact(readable_key_keep en after bs tx msg fence first sender
(preserve_reservations_trans en fin after _ _ _ _ _ Pres(preserve_reservations_frame fin after _ _ _ _ _ Out))Read).
+ rewrite(dispatch_journal input ctxt s0 k a _ after _ D Site After (proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k a _ en _ D Site Visit (proj1 journal_globals_fixed));exact Je.
+ unfold has_word;rewrite Loc;exact Ca.
Qed.
End Qbqc.

Module Qbqd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjH QaL6 QbL4 QatV Qaus Qahp Qjm QY Qhb QT QU Qap QkY QaU Qpf Qab QJ Qac Qbqc Qaa QN Qqc Qhr QhV.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition child_start_debits (d:S) ev rec :=
forall (a site final:S) m sp fp sender ca bank gas o r bs pl rows n bo arr tx log builder msg fence first,
reached frame_dispatch_call d (nonce_tail false) a ->
reached (nonce_tail false) a (function_body guestFn_start_child) site ->
evaluate(function_body guestFn_start_child,site)=(r,final) ->
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) ->
has_word site(strlit "kind")(n2w 2) ->scalar_locals site resume_args ->
has_word site(strlit "out_start")(n2w 0) ->has_word site(strlit "out_size")(n2w 0) ->
qbb d ev rec a ->len_aligned a ev ->spendable a ev+w2n gas+2<=spendable d ev ->
w2n sponge_frontier<=w2n bs ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
indexed_transfer_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_key bs tx msg fence first a sender ->created_key a bs tx msg fence first ca ->
has_word site(strlit "cm")m ->has_word site(strlit "contract_address")ca ->
has_word site(strlit "child_mark")sp ->has_word site(strlit "child_mem_mark")fp ->
scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n sp ->w2n sp<=w2n rec ->
globals site=globals a |+ (strlit "scratch_ptr",ValWord m) ->
gas_cell site m 16=panSem.Word sender ->gas_cell site m 32=panSem.Word ca ->
gas_cell site m 152=gas_cell a ev 168 ->gas_cell site m 160=gas_cell a ev 176 ->
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) ->
gas_cell site m 40=panSem.Word gas ->gas_cell site m 48=panSem.Word bank ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault d final ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result d final ev rec).

Lemma credit_child_start (d:S) ev rec:
w2n rec+104<=w2n ev ->child_start_debits d ev rec ->after_nonce_debits d ev rec.
Proof.
intros Gap Next a stop gas o Path Ma
(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender &
Fr & Act & T & Sender & Key & J & Floor & Ca & New) Q Len Arg Budget Flow Run.
pose proof(proj1(proj1 Q))as Stack.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Cap).
rewrite Sp in Ptr;injection Ptr as <-.
destruct(creation_gas_marks a stop sp fp ca sender o gas Ma Sp Fp Ca Sender Arg Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Gx & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(creation_message_gas x z ev sp fp ca sender o gas Mx ltac:(rewrite G;exact Ev)
ltac:(rewrite G;exact Sp) ltac:(rewrite G;exact Fp) Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Gx Flow Body)as(m & caller & mid & bank & Visit & Cm & Cs & Ms & Fs & _ & Fits & Room & Gl & From & To & A & B & Outside & Gas & Bank & Tail & Exit).
rewrite G in Gl;unfold gas_cell in A,B;rewrite W in A,B,Outside.
pose proof(path_mapped _ _ _ _ Mx Visit)as Mc.
destruct(creation_kind caller mid m sp fp ca o (proj1 Mc) Cm Ms Fs Cs Flow Tail)
as(site & final & r & Site & Frame & Msg & Kind & MarkSite & MemMark & Start & Size & Contract & Scalar & Child & End2 & Result).
assert(Back:state_frame stop=state_frame final)by exact(eq_trans End(eq_trans Exit End2)).
right;change((exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault d (state_frame stop) ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result d (state_frame stop) ev rec)).
rewrite Back.
refine(Next a site final m sp fp sender ca bank gas o r bs pl rows n bo arr tx log builder msg fence first Path
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Site)) Child Result Kind Scalar Start Size
Q Len Budget Floor J T Key New Msg Contract MarkSite MemMark Low Fits Room Cap _ _ _ _ _ _ _ _).
all:try (rewrite(f_equal globals Frame:globals site=globals caller);exact Gl).
all:unfold gas_cell;rewrite(f_equal memory Frame:memory site=memory caller);assumption.
Qed.
End Qbqd.

Module Qbww.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9X QbQ4 QWi Qaz1 Qadi Qbzq QaCP QbQ5 Qaz2 QbdU Q66 QatV Qaus QbQ6 QbaM QaWM Qarx Qjm Qrq QfL Qas QY QhB Qap QkY QaU QZ QbL Qaq Qbg Qak QaE QbS QQ Qa7 Qab Qai QJ QaY Qac Qag Qaa QN QG QhV Qbs Qax.
Import QbR3 Qbqd Qdd QjH Qahp Qpf Qhr.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Theorem history_child_start input ctxt s0 k d u lower ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->frame_record ev ->w2n rec+104<=w2n ev ->
child_start_debits d ev rec.
Proof.
intros D start Site U P CallD CutClock Fr Gap a e last m0 sp0 fp sender0 ca bank0 gas o r bs pl rows n bo arr tx log builder msg fence first
Route Next Run Outcome Kind0 Scalars Start0 OutSize Q Len Credit Floor J0 T KeyA Created Cm0 Ca0 Ms Fs Low0 Fits Room0 Cap0 Gl From0 To0 A B Outside Gas0 Bank0.
assert(Time:lower<=clock(snd(evaluate(frame_dispatch_call,d))))by(now rewrite CallD).
destruct(history_creation_depth bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k d u lower ev rec
a e last m0 sp0 fp sender0 ca bank0 gas o r D Site U P CallD CutClock Fr Gap Route Next Run Outcome Kind0 Scalars Start0 OutSize
Q Len Credit Floor J0 T KeyA Created Cm0 Ca0 Ms Fs Low0 Fits Room0 Cap0 Gl From0 To0 A B Outside Gas0 Bank0)
as[Fault|
(z & done & m & bank & rv & sender & sp & Ret & Reach & Eval & Back & Tbl & K & Cm & Kind & Sc & Sp & Room & Cap &
Off & Size & Ca & Target & From & Sender & Ptr & Low & Below & Gas & Bank & Ez & Cz & Empty & Obs & Length & Budget)].
{ now left. }
right;split;[exact Ret|].
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Top Site) Reach)as Mz.
destruct(creation_start_site frame_dispatch_call d z done m ca ev rec sp rv Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ & Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt ev);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact Target) Msg Tag Open G C Other)
as(Fc & Bottom & Sep & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower.
pose proof(indexed_transfer_tables_same_data z op bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)Tbl)as Tp.
pose proof(created_key_keep z op bs tx msg fence first ca (preserve_reservations_frame z op _ _ _ _ _ E)K)as Kp.
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.

destruct(creation_open_gas op opened entry m ca ev rec child cr gas bank Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact Target) Msg Tag Open G C Other
ltac:(unfold gas_cell;rewrite Me;exact Gas) ltac:(unfold gas_cell;rewrite Me;exact Bank))as(Zero & Total).
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach (proj1 journal_globals_fixed)).
rewrite <-(dispatch_journal input ctxt s0 k d _ a _ D Site Route(proj1 journal_globals_fixed));exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ refine(readable_key_keep z entry bs tx msg fence first sender _ Sender).
intros owns Rt;exact(proj1 Switch owns(preserve_reservations_frame z op bs tx msg fence first E owns Rt)). }
assert(Start:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Visit ltac:(cbn;auto))as Em.
pose proof(paid_start_debit input ctxt s0 k lower entry final child cr out m D Top Visit Em Act C Fc Sep Bottom Link Start U P TimeE Call)as Paid.
refine(opened_launch_result d z entry final last ev rec m child cr (n2w 2) Fr Gap Below Fc Sep Cut ltac:(discriminate)
Record Zero Upper (eq_trans(f_equal (@memory_globals _) Back)End) _ Length _ Paid).
- exact Obs.
- rewrite Total;exact Budget.
Qed.
End Qbww.

Module QO6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qss BBPc QaKF QbmS Qaus QaPV QnJ QT QkY QaU Qfs Qbf Qc5 Qaj QaK QeE QQ QaS QcW QdL QbO Qab Qai QaO QeI QJ Qac QMA Q12 Qps Q0b Qol QhQ Qqm Qbz1 Qaa QRZ QaQ QN Qsx QG QaF.
Import Qbww Qbqd Qbqc Qbqb Qbny QbkL Qbp9 QbkK Qbp8 Qdo Qaq Qct Qax.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition history_remaining_meter (start head:S) lower (Inv Active:S->Prop):=
history_pending_edges start head lower Inv Active cleanup_step.

Theorem history_value_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first (Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->payment_seeds start lower ->
(forall x,Inv x ->exists owns,runtime_tables_owning x bs tx msg fence first owns /\receipt_root_query head msg owns) ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
history_remaining_meter start head lower Inv Active ->
history_pending_edges start head lower Inv Active history_value_pending.
Proof.
intros D start main M Sys Path U P TimeSys Seeds Owners Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In)];[exact(Other Done)|].
assert(Code:w2n b=241 \/w2n b=242 \/w2n b=240 \/w2n b=245)by(cbn[List.In]in In;intuition congruence).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(buffer_prefix_reached head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Root Loop)as At.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Inside:reached driver head frame_iteration(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop (while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(iteration_launch_results_pc _ head(dec_clock x)y C Inside Run)
as[Fin|(q & result & Q & Loc & RunCall & EndClock)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done1 & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(NoPrice:~priced_stack_at a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(payment_unpriced_byte b _ ltac:(lia) ltac:(lia) ltac:(lia) Price).
destruct Code as[->|[->|[->| ->]]];reflexivity. }
assert(Writer:List.In(w2n b)packet_writers)by(destruct Code as[->|[->|[->| ->]]];cbn[packet_writers List.In];auto 24).
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & Light & Launch & _).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first Inv Root Owners)as(GS & Creates & AWH & _).
pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:len_aligned x ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold active_child in E,A;rewrite E in A;injection A as <-;exact L. }
assert(Result:launch_result x y ev rec).
{ change(launch_result a (state_frame y) ev rec);rewrite EndClock.
destruct(classical_dec(w2n b=241 \/w2n b=242))as[Paid|Unpaid].
2:{ assert(Cr:w2n b=240 \/w2n b=245)by tauto.
assert(Low:lower<clock result)by(rewrite EndClock in Time;exact Time).
exact(payment_creation_dispatch input ctxt s0 k lower D U P AWH Creates head x y j Root Prefix On Run Next
ltac:(lia) (proj1(proj1 Heads)) Work pc result b AS NC N1 N2 (fun X=>Skip(proj1 X)) NK Pc Site RunCall EndClock Fetch Cr
ev rec Live Buf Fr Gap Arena Aligned
(light_creation_tail input ctxt s0 k lower a result (w2n b) ev rec D U P Site RunCall ltac:(lia) Gap
(credit_after_warm a ev rec Gap
(credit_after_alive input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia) Fr Gap
(credit_after_fee a ev rec Fr Gap
(credit_after_deploy input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia) Fr Gap
(credit_after_nonce input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia) Fr Gap
(credit_child_start a ev rec Gap (history_child_start input ctxt s0 k a result lower ev rec D Site U P RunCall (N.lt_le_incl _ _ Low) Fr Gap))))))))). }
exact(payment_value_dispatch input ctxt s0 k sys lower D U P AWH Light GS head x y j Root Prefix On Run Next
ltac:(lia) (proj1(proj1 Heads)) Work pc result b AS NC N1 N2 (fun X=>Skip(proj1 X)) NK Pc Site RunCall EndClock Fetch Paid
ev rec Live Buf Fr Gap Arena (reached_trans _ _ _ _ _ _ Path Loc) Sys TimeSys Aligned). }
destruct(runnable_or_cleanup(dec_clock x)y j Run Work)as[Done|Ready];[contradiction|].
destruct Result as(Obs & Len & [(Et & Rt & Pay)|(child & fresh & kind & childmsg & Et & Rt & FrC & Room & Below & NZ & Link & LenC & Pay)]).
- split.
+ exact(stationary_alignment x y base credit ev rec Meter E R Gap Obs Et Rt (or_intror Len)).
+ intros _ _ _ _ _;exact(nested_credit x y ev rec tail root stack credit Nest (conj E(conj R Spill)) Et Rt Obs (Ready ev rec E R) Pay (proj1 Meter)).
- destruct(launch_credit x y ev rec tail root stack base credit child fresh kind childmsg Nest (conj E(conj R Spill)) Et Rt FrC Room Below NZ Link Len LenC Obs (Ready ev rec E R) Pay Meter)as(Align & Debit).
split;[exact Align|intros _ _ _ _ _;exact Debit].
Qed.
End QO6.

Module QQe.
Import QEE QaEC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QoT QgR QY QhB Qfs Qbf QbM Qdm QaK Qb4 QbB QaS Qai QJ QN QG QbD.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition cleanup_bank_words (x y:S):=
forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
active_child y parent /\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\
observed_equal x y parent prev /\gas_cell y parent 32=gas_cell x parent 32.

Lemma cleanup_bank_from_watch input ctxt s0 k cut head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from QG.entry_call start(cut+1) ->
saved_pair_words QG.entry_call start(cut+1) ->clean_residuals start cut ->
reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut+1<=clock y ->
banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->
cleanup_bank_words x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(timed_clean_bank_watch input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(Obs:observed_equal x y parent prev)by(intros a A;exact(W a(or_introl A))).
intros c r p b tail (A & B & Ch0).
pose proof(proj1 Ex)as(Ev & Cur & _);unfold active_child in Ev.
rewrite Ev in A;injection A as <-;rewrite Cur in B;injection B as <-.
pose proof(chain_determined x _ _ _ Ch _ Ch0)as Eq;injection Eq as <- <- <-.
refine(conj R5(conj R6(conj Obs _))).
apply W;right;exists 32;split;[cbn;tauto|reflexivity].
Qed.
End QQe.

Module Q4R.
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

Import QiF QD0 QQe QalH QbWE Qaq Qae QZ QaK Qdm Qcu Qa3a QrB QmN QNy QgR QY QjL Qg1 Qd8 Qc2 QpT Qfs Qbf QbM QbB QQ QcZ QeI QJ Qac QaBR QqY Qqu Qaa QhV Qdq.
Import QaEG Q75 QOg QQx Qas QaG Qr0 Qc6 QkG QvL Qs5 Q1k Q5U QalM QbD.
Import Qbs4 Qaqm Qacz QjA QN QU.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem watched_pop_meter (start s en z t:S) child top p r tail base n:
banked_buffer_head start s ->current_chain s child top ((p,r)::tail) ->
metered_frame s base n ->epilogue_protected s en ->
mapped z ->driver_stack_placed t ->
(state_frame t=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame t=state_frame u) ->
cleanup_bank_words s t ->frame_record p ->scratchStart<=w2n r ->w2n r+104<=w2n p ->
spendable z p<=spendable en p+spendable en child ->
aligned_at t base /\uncovered_debit s t n.
Proof.
intros Bank Current Meter Protection M (v & b & _ & _ & _ & Stack) End Words Fr Lo Gap Paid.
destruct(Words child top p r tail Current)as(A & C & Obs & Len).
pose proof Stack as(V & B & _);unfold active_child in V,A;rewrite A in V;injection V as <-;rewrite C in B;injection B as <-.
assert(Tail:spendable t p<=spendable z p).
{ change(spendable(state_frame t)p<=spendable(state_frame z)p).
destruct End as[Eq|(h & u & H & Run & U)];[rewrite Eq;reflexivity|].
assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(L:startup_stack u p r)by(change(startup_stack(state_frame u)p r);now rewrite <-U).
rewrite U,<-H;exact(proj2(caught_meter h u p r Mh L Fr Gap Run)). }
refine(epilogue_pop_meter start s en t child top p r tail base n Bank Current Meter Protection A C _ _
(N.le_trans _ _ _ Tail Paid)).
all:pose proof(proj1 Protection)as High;change(w2n heap_limit)with scratchStart in High.
- intros a H;rewrite Obs by exact H;symmetry;apply High.
destruct H as([(i & Small & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt p);lia)|];lia.
- rewrite Len;unfold gas_cell;symmetry;apply High;destruct Fr as(_ & Hi & _).
change(w2n p+280<=2965299200)in Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Section Cleanup.
Context (bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Lemma history_return_bank (start pre en:S) child0 rec0 p0 prev0 tail:
banked_buffer_head start pre ->current_chain pre child0 rec0 ((p0,prev0)::tail) ->
frame_record p0 ->epilogue_protected pre en ->return_bank en p0 prev0.
Proof.
intros Bank Chain Fp Hentry.
pose proof(child_has_parked_bank start pre child0 rec0 p0 prev0 tail
(banked_buffer_launch start pre Bank) Chain)as Bk.
destruct(proj1(suspended_bank_exact pre p0 prev0 tail)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))
as((base & sp & cap & B & _ & K & _ & _ & Side) & Room).
assert(Slot:forall i,i<=232 ->gas_cell en p0 i=gas_cell pre p0 i).
{ intros i Small;unfold gas_cell;rewrite(proj1 Hentry).
- reflexivity.
- destruct Fp as(LowP & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- unfold parent_push_fits,cell_nat;rewrite !Slot by lia;exact Room.
- intros a c Ab Ac.
rewrite Slot,B in Ab by lia;injection Ab as <-.
rewrite Slot,K in Ac by lia;injection Ac as <-;exact Side.
Qed.

Definition history_finish_credit (x:S) (cut:N):=
(forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qc2.finish_body en ->mapped en ->caller_table_links en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qc2.finish_body,en)=(Some result,z) ->cut<=clock z ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(kind=n2w 2 ->forall sn t,reached Qc2.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")m ->
evaluate(creation_finish_prefix,sn)=(None,t) ->cut<=clock t ->
returned_deposit en en t child m ->
history_publication_effect en t child rec m bs tx msg fence first [(p,r)])).

Lemma history_cleanup_credit (start x y:S) base credit j:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->caller_table_links x ->
payment_packet start bs tx msg fence first x ->
receipt_journal x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall p rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word p ->holds(suspended_output p rec)(memory x)) ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
payment_created_head x bs tx msg fence first ->banked_buffer_head start x ->driver_stack_placed y ->metered_frame x base credit ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->cleanup_bank_words x y ->history_finish_credit x (clock y) ->
aligned_at y base /\uncovered_debit x y credit.
Proof.
intros M Geo Links Packet Journal Outputs Storage Created Bank St Meter Run On Clean Words Site.
destruct(continuing_cleanup (dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(state_frame mid=state_frame x)in Eq.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Eq).
pose proof Bank as(ev & cur & rest & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(Act & C & _).
pose proof(Storage ev cur rest (conj Act(conj C Spill)))as Head.
destruct(history_epilogue_links mid ep bs pl rows n bo arr tx log buf msg fence first _ floor
Mid Geo (caller_table_links_frame x mid Eq Links)
(storage_head_eq _ _ _ _ _ _ _ _ _ _ _ _ x mid _ Eq Head) Epi)as(Ge & Prot & _).
pose proof(epilogue_trans x mid en (epilogue_frame x mid Eq)
(epilogue_trans mid ep en Prot (epilogue_frame ep en Same)))as Protection.
destruct(selected_parent start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)).
pose proof(caller_table_links_frame ep en Same Ge)as Gen.
assert(End:state_frame y=state_frame fin)by(rewrite Out;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Hit (reached_trans _ _ _ _ _ _ A At))as SitePath.
pose proof Parent as(_ & _ & _ & _ & Lo & Between & Room & Fr & Gap & _).
assert(Low:scratchStart<=w2n r)by lia.
pose proof(history_return_bank start x en child rec p r tail Bank (proj1 Parent) Fr Protection)as RoomBank.
assert(Debit:forall result,evaluate(Qc2.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
spendable z p<=spendable en p+spendable en child).
{ intros result Call Flow.
pose proof(Site mid ep en z result child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(reached_subrun_clock _ _ _ _ _ _ _ _ SitePath Run Call) Flow)as Creation.
destruct(history_parked start x mid ep en child rec p r tail kind m bs pl rows n bo arr tx log buf msg fence first floor
M Bank Parent Packet Journal Geo (Storage child rec _ (proj1 Parent)) Eq Epi Same
(Outputs p rec (proj1(proj2(proj1 Parent))) (proj1(proj1(proj2 Parent)))))as(Park & Ready).
destruct(classic(kind=n2w 2))as[K|K].
{ subst kind.
exact(history_creation_return x en z bs pl rows n bo arr tx log buf msg fence first child rec p r m tail result (clock y)
Parent Me (history_deposit_rejoin x en bs pl rows n bo arr tx log buf msg fence first
child rec p r m tail (clock y) Parent Me RoomBank Ready (deposit_effect_at_finish start x en bs pl rows n bo arr tx log buf msg fence first floor
child rec p r m tail (clock y) Me Bank Protection Parent Gen Geo Ready Park
(payment_finish_head start x mid ep en bs tx msg fence first (proj1 Mid) Eq Bank Created Epi Test Same Prot)
(Creation eq_refl))) Flow Call
(reached_subrun_clock _ _ _ _ _ _ _ _ SitePath Run Call)). }
exact(history_message_debit x en z bs pl rows n bo arr tx log buf msg fence first child rec p r kind m tail result
Parent K RoomBank Me Ready Flow Call). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- pose proof(Debit _ Call
(or_introl(ex_intro _ rv eq_refl)))as Pay.
exact(watched_pop_meter start x en z y child rec p r tail base credit Bank (proj1 Parent)
Meter Protection (mapped_preserved _ _ _ _ Call Me) St (or_introl(eq_trans End Back)) Words Fr Low Gap Pay).
- pose proof(Debit _ Call
(or_intror(ex_intro _ exn eq_refl)))as Pay.
refine(watched_pop_meter start x en z y child rec p r tail base credit Bank (proj1 Parent)
Meter Protection (mapped_preserved _ _ _ _ Call Me) St _ Words Fr Low Gap Pay).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Q4R.

Module QFn.
Import Q9B.
Import Qsj QOh Qis Qxa Qqu QNz.
Import BBCopy QaP.
Import Qaa Qac QnY.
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

Lemma covered_incl {F}(s:state 64 F)dir lo hi (small large:word 64->N->Prop):
(forall p len,small p len ->large p len) ->
covered_reads dir lo hi small s ->covered_reads dir lo hi large s.
Proof.
intros Incl (h & ps & rs & zs & ix & Ptr & Fr & RegionSpan).
exists h,ps,rs,zs,ix;split;[exact Ptr|split;[exact Fr|]].
intros p len Piece;destruct(RegionSpan p len Piece)as(Pick & RegionBounds).
exact(conj(Incl p len Pick)RegionBounds).
Qed.

Definition history_finish_debits (start head:state 64 HostMemory.HostMemory) lower (Live:state 64 HostMemory.HostMemory->Prop)
bs pl rows n bo arr tx log buf msg fence first :=
forall cut x,lower<cut ->cut<clock x ->past_meter head cut ->
Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->live_history Live head x ->Live x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
history_finish_credit bs tx msg fence first x cut.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Local Abbreviation S := (state 64 HostMemory.HostMemory).
 
Definition writer_reads (x:S):=
covered_reads dir (w2n arr+128) (w2n tx) owns x /\
exists sel,covered_reads dir (w2n arr+128) (w2n tx) sel x /\cache_clear_of sel x /\
forall b len,sel b len ->owns b len.

Definition writer_input (start head a:S)(op:word 8) lower:=
exists pre,Qb4.driver_prefix head pre /\enters_loop frame_guard pre=true /\
lower+1<=clock pre /\state_frame a=state_frame pre /\live_history L head pre /\
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L pre /\
storage_chains bs pl rows n bo arr tx log buf msg fence first pre /\
((w2n op=60 \/List.In(w2n op)log_bytes) ->copy_ready a) /\
writer_reads pre.

 
Definition writers_before (s:S) lower cut :=
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a cut ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).

Definition writers_at_head (start s:S) lower :=
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->writer_input start s a op lower ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).


Definition prior_heads (start s:S) cut:=
forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x /\
storage_chains bs pl rows n bo arr tx log buf msg fence first x /\
writer_reads x.

Theorem writer_induction (start s:S) lower:
code start=guest_table ->reached QG.entry_call start driver s ->
writers_at_head start s lower ->
(forall cut,lower<=cut ->payment_meter_origin s cut L ->
writers_before s lower (cut+1) ->prior_heads start s cut) ->
forall cut,lower<=cut ->payment_meter_origin s cut L ->writers_before s lower cut.
Proof.
intros Code At Writers Build.
enough(All:forall budget:nat,forall cut,lower<=cut ->clock s<=cut+N.of_nat budget ->
payment_meter_origin s cut L ->writers_before s lower cut).
{ intros cut Le;exact(All (N.to_nat(clock s)) cut Le ltac:(lia)). }
induction budget as[|budget IH];intros cut Le Size Fuel.
- intros a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time (pre & Past & On & Tick & Same & Hist).
pose proof(path_clock_bound _ _ _ _ (buffer_prefix_reached s pre Past));lia.
- assert(Previous:writers_before s lower (cut+1)).
{ apply IH;[lia|lia|].
intros x Past On Tick;exact(Fuel x Past On ltac:(lia)). }
pose proof(Build cut Le Fuel Previous)as Heads.
intros a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time (pre & Past & On & Tick & Same & Hist) Live.
refine(Writers a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time _ Live).
destruct(Heads pre Hist On Tick)as(Active & Storage & Limit).
exists pre;refine(conj Past(conj On(conj _(conj Same(conj Hist(conj Active(conj Storage(conj _ Limit))))))));[lia|].
intro Need;exact(proj1(payment_dispatch_ranges start a pre Code
(reached_trans _ _ _ _ _ _ At Hit) Same (Fuel pre Past On Tick Hist a op Same Hit Fetch (or_intror Need)))).
Qed.
Lemma history_payment_meter input ctxt s0 k sys (s:state 64 HostMemory.HostMemory) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->code start=guest_table ->reached QG.entry_call start driver s ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning s bs tx msg fence first owns ->receipt_root_query s msg owns ->
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) ->
(forall child,active_child s child ->child_message_links s child msg) ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->balance_target_owned owns s ->
payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
(lower+1<=clock s ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames s)) ->
metered_head(initial_frames s) ->
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys driver s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
history_finish_debits start s lower L bs pl rows n bo arr tx log buf msg fence first ->
(forall cut,lower<=cut ->payment_meter_origin s cut L ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,payment_origin L s a cut ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,cache_clear_of sel s ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin L s a cut ->cache_clear_of sel a) ->
forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
writer_reads x) ->
writers_at_head start s lower ->
payment_meter_origin s lower L /\writers_before s lower lower.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Seed Sys Path TimeSys Log Pending Limits Supply.
assert(Map:mapped start)by exact(conj Code(declaration_domain guestAst _ s0 D)).
assert(Block:forall x:state 64 HostMemory.HostMemory,runtime_tables_owning x bs tx msg fence first owns ->local_block x).
{ intros x(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
exists bs;split;[exact Bs|change(w2n heap_limit)with scratchStart in Hi;lia]. }
assert(After:w2n log+journal_bytes<=w2n tx)by(destruct Geo as(_ & JEnd & Gap & Rest);lia).
pose proof(N.le_trans _ _ _ Sponge Low)as Front.
assert(Build:forall cut,lower<=cut ->payment_meter_origin s cut L ->
writers_before s lower (cut+1) ->prior_heads start s cut).
{ intros cut Le Fuel Dispatch.
assert(Uc:unpaired_releases_from QG.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:saved_pair_words QG.entry_call start cut)
by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(BalanceAt:payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s cut).
{ intros a u op Hit Fetch Eq T Run End;exact(Balance a u op Hit Fetch Eq T Run ltac:(lia)). }
assert(DispatchAt:(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->cut<=clock b ->payment_origin L s a (cut+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op cut))).
{ intros a b op Hit Fetch Price Read Byte Case Self Height Change Run End (pre & Prefix & Guard & Tick & Same & Hist) Live Writer
wide Choice More steps dest fn args ret Route Site res z Call Flow Z.
exact(Dispatch a b op Hit Fetch Price Read Byte Case Self Height Change Run ltac:(lia)
(ex_intro _ pre(conj Prefix(conj Guard(conj Tick(conj Same Hist))))) Live Writer wide Choice More
steps dest fn args ret Route Site res z Call Flow ltac:(lia)). }
pose proof(history_creation_bindings bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s cut D Uc Pc (fun h H=>Seeds h ltac:(lia)) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0
Initial Links0 Empty M Own Room Target BalanceAt (fun T=>Entry ltac:(lia)) Fuel DispatchAt)as Step.
destruct(history_payment_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s cut D Uc Pc (fun h H=>Seeds h ltac:(lia)) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0
Initial Links0 Empty M Own Room Target BalanceAt (fun T=>Entry ltac:(lia)) Fuel Step DispatchAt)as(Regions & Heads).
destruct(Seeds cut Le)as(_ & _ & _ & _ & Light & LaunchReady & Layout & Clean).
assert(Uc1:unpaired_releases_from QG.entry_call start (cut+1))
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc1:saved_pair_words QG.entry_call start (cut+1))
by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(Tables:forall y,L y ->runtime_tables_owning y bs tx msg fence first owns /\
runtime_message_tables y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links y).
{ intros y ((R & Link) & _);exact(conj(proj1 R)(conj(runtime_subset y bs tx msg fence first _ owns (proj1 R) Sub)Link)). }
destruct(history_storage_motion input ctxt s0 k cut s bs pl rows n bo arr tx log buf msg fence first floor owns L
D At Uc1 Pc1 Front (proj1 Geo) After Bound Geo (fun z Pr G Time=>Fuel z Pr G ltac:(lia)) Query0 Journal Tables
Heads Light LaunchReady Regions Layout Clean)as(Packets & Buff & Writers & Motion & Steps).
assert(Every:forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x).
{ intros x Hist On T;exact(protected_chains input ctxt s0 k s (cut+1) bs pl rows n bo arr tx log buf msg fence first L
D At (proj1 Geo) After (fun B=>Entry ltac:(lia)) Packets Steps x Hist On T). }
assert(Storage:forall a,payment_origin L s a cut ->exists frames,
storage_head bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a (x & Pr & On & T & Same & Hist).
destruct(proj1(proj1(Heads x Hist On T)))as(ev & rec & tail & root & stack & Exec & _ & Spill & _).
pose proof(proj1 Exec)as(E & Cur & _).
exists (cons (ev,rec) tail).
exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Same
(Every x Hist On T ev rec tail (conj E(conj Cur Spill)))). }
assert(Moves:forall last,live_history L s last ->cut<clock last ->history_relocations s (clock last-1)).
{ refine(inclusive_prefix_relocations input ctxt s0 k s cut bs pl rows n bo arr tx log buf msg fence first L
D Map At Uc Pc Front (proj1 Geo) After Fuel Buff Motion _).
intros x Pr On Time Hist.
destruct(proj1(proj2(Heads x Hist On ltac:(lia))))as(Full & Stack & Own0 & Order).
exact(conj Full(conj Stack(conj Own0(conj Order(Every x Hist On ltac:(lia)))))). }
intros x Hist On T;split;[exact(Heads x Hist On T)|split;[exact(Every x Hist On T)|]].
exact(Limits cut Le Fuel Heads Every Storage
(fun sel=>origin_cache_clear s cut bs pl rows n bo arr tx log buf msg fence first L sel M
Storage Moves) x Hist On T). }
pose proof(writer_induction start s lower Code At Supply Build)as Derive.
assert(Banks:forall cut,lower<=cut ->payment_meter_origin s cut L ->
forall x,live_history L s x ->enters_loop frame_guard x=true ->cut<clock x ->payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x).
{ intros c Le Fuel x H On T.
apply(proj1(Build c Le Fuel (Derive (c+1) ltac:(lia) (fun z Past Guard Tick=>Fuel z Past Guard ltac:(lia))) x H On ltac:(lia))). }
assert(Chains:forall cut,lower<=cut ->past_meter s cut ->
forall x,live_history L s x ->enters_loop frame_guard x=true ->cut<clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x).
{ intros c Le Prev x Hist On T.
pose proof(history_meter_sites s c L Prev)as Fuel.
exact(proj1(proj2(Build c Le Fuel (Derive (c+1) ltac:(lia) (fun z Past Guard Tick=>Fuel z Past Guard ltac:(lia))) x Hist On ltac:(lia)))). }
assert(Cleanup:history_remaining_meter start s lower L (payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L)).
{ intros x y Prefix On Run Next Time Hist Lx Ly Past Active Arena base credit Meter Cap j Work Clean.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Strong:clock y<clock x)by lia.
pose proof(Chains (clock y) (N.lt_le_incl _ _ Time) Past x Hist On Strong)as Store.
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & _ & _ & Layout & Residual).
assert(BW:cleanup_bank_words x y).
{ refine(cleanup_bank_from_watch input ctxt s0 k lower s x y j D Layout _ _ Residual At Prefix On Run Next ltac:(lia) (proj1(proj1 Active)) Clean).
- intros p w f args b ls sh C0 S A E B;exact(U p w f args b ls sh C0 S A E ltac:(lia)).
- intros tag w sp fp S B;exact(P tag w sp fp S ltac:(lia)). }
exact(history_cleanup_credit bs pl rows n bo arr tx log buf msg fence first floor start x y base credit j
(path_mapped _ _ _ _ M(buffer_prefix_reached s x Prefix)) Geo (proj2(proj1 Lx))
(proj1(proj2 Active)) (proj2(proj2(proj2 Active)) Prefix Lx x eq_refl)
(proj1(Residual s x y j At Prefix On Run Next Clean ltac:(lia) (proj1(proj1 Active)))) Store
(payment_active_key bs tx msg fence first x (proj2(proj1 Active))) (proj1(proj1 Active)) (proj2 Ly) Meter Run Next Clean BW
(Pending (clock y) x Time Strong Past Prefix On Hist Lx Active Store)). }
pose proof(history_account_debits input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path TimeSys Front U P Log After
(history_sload_debits input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path TimeSys U P Chains
(history_store_debits input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path Seeds
(history_target_debits input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first owns L
D Map Sys Path TimeSys U P Query0 (fun x Live=>proj1(proj1(proj1 Live)))
(history_destruct_debits input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path U P Seeds
(history_quiet_debits input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path TimeSys U P
(history_value_debits input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L
D Map Sys Path U P TimeSys Seeds
(fun x Live=>ex_intro _ owns (conj(proj1(proj1(proj1 Live)))Query0)) Cleanup)))))))as Debits.
assert(Move:history_meter_edges start s lower L (banked_buffer_head start)).
{ intros x y Pfx On Run Next Time Hist A B Prev _.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
exact(Debits x y Pfx On Run Next Time Hist A B Prev
(Banks (clock y) ltac:(lia) (history_meter_sites s _ L Prev) x Hist On ltac:(lia))). }
enough(Fuel:payment_meter_origin s lower L)by exact(conj Fuel(Derive lower (N.le_refl _) Fuel)).
intros last Past On End History.
assert(Prev:past_meter s (clock last-1)).
{ refine(history_meter_cut input ctxt s0 k s lower L (clock last-1) D Map At U P Seed ltac:(lia) _ (fun c Le F x H G T=>proj1(proj1(Banks c Le F x H G T))) Move).
intros x Prefix Guard Time.
pose proof(earlier_history L s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E Live Succ];subst.
- destruct(Block s Reg)as(w & WordAt & Small);exists w;exact(conj WordAt Small).
- exact(Block x (proj1(proj1(proj1(Succ Guard))))). }
exact(history_meter_sites s _ L Prev last Past On ltac:(lia) History).
Qed.
End Driver.
End QFn.

Module Qaek.
Import Qb4 Qps QNy QmN Qbs4 Qacz Qg1.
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
Import Qdd QY Qd8 Qc2 QZ QaK QeE QQ QaS QdL Qab QeI QJ QaY Qac QaAX QYq QFn QaGs Qum QdB Qhi QiZ Qaa QN Qaz Qdq Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Theorem history_creation_setter start head lower:
mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached driver head Qc2.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)) ->
forall x a ep en z result child rec parent prev pm tail,
Qb4.driver_prefix head x ->L x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x ->
state_frame a=state_frame x ->evaluate(Qg1.epilogue_call,a)=(None,ep) ->
state_frame en=state_frame ep ->mapped en ->epilogue_protected x en ->
reached driver head Qc2.finish_body en ->
return_parent x en child rec parent prev (n2w 2) pm tail ->
evaluate(Qc2.finish_body,en)=(result,z) ->lower<=clock z ->
forall mid,returned_deposit en en mid child pm ->
history_publication_effect en mid child rec pm bs tx msg fence first [(parent,prev)].
Proof.
intros M Owned Room Bound Geo Setter x a ep en z result child rec parent prev pm tail
Prefix Lx ((Bank & _) & (Full & Floor & Own & _) & _ & Journal)
Same Epi Entry Me High At
(Chain & _ & _ & Fc & LowRec & Gap & Ahead & Fr & RoomP & _)
Run Time mid Ret.
pose proof(buffer_prefix_reached head x Prefix)as Loop.
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
assert(Ma:mapped a)by(change(mapped(state_frame a));now rewrite Same).
assert(ZeroX:gas_cell x child 160=panSem.Word(n2w 0)).
{ pose proof(proj1 Ret)as Clean.
unfold gas_cell in Clean;rewrite(proj1 High)in Clean;[exact Clean|].
change(w2n heap_limit)with scratchStart.
destruct Fc as(Low & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
assert(A:active_child a child)by(change(active_child(state_frame a)child);rewrite Same;exact(proj1 Chain)).
assert(Z:gas_cell a child 160=panSem.Word(n2w 0))by(change(gas_cell(state_frame a)child 160=panSem.Word(n2w 0));rewrite Same;exact ZeroX).
pose proof(eq_trans Entry(eq_trans(payment_clean_epilogue a ep child (proj1 Ma) A Z Epi) Same))as Frame.
destruct(Journal Prefix Lx en Frame)as(_ & _ & _ & _ & _ & _ & _ & Names).
pose proof(registered_message_frame x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame (proj1(proj1 Lx)))as Reg.
pose proof(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own)) child rec _ Chain)as Reserve.
pose proof Bank as(ev & slot & frames & root & stack & Ex & _).
pose proof(proj1 Ex)as(E & Cur & _).
unfold active_child in E;rewrite(proj1 Chain)in E;injection E as <-.
rewrite(proj1(proj2 Chain))in Cur;injection Cur as <-.
pose proof(proj1(proj2 Ex))as(base & cap & top & _ & _ & Cursor & Limit0 & _).
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
assert(Gu:G u).
{ exact(conj(registered_table_heap_frame en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
Me Reg Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
destruct(Setter en At Names u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as((Move & Keep) & Preserve & Caller).
assert(Order:forall q:word 64,w2n rec<=w2n q ->history_order u q).
{ intros q LimitQ.
destruct(proj1 Ex)as(_ & _ & _ & base0 & h & cap0 & fp & sp & _ & _ & _ & _ & _ & _ & _ & S0 & F0 & _ & Ord & _).
rewrite S0 in Cursor;injection Cursor as <-.
exists fp,sp;split;[rewrite FpStep,(proj1(proj2 High)) by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High)) by(cbn;tauto);exact S0|lia]. }
split;[intros q Q;exact(proj2(Preserve q ltac:(lia)(Order q Q)))|].
destruct Geo as(_ & _ & _ & Tx & _).
split;[exact(proj1(Preserve rec LowRec (Order rec(N.le_refl _))))|].
split;[exact Caller|split;[lia|split]].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p r [I|[]] b size Rel q Cell;injection I as <- <-.
destruct Reserve as(O & R & Seg).
assert(Old:relocated_segment x parent b size)by(change(relocated_segment(state_frame en)parent b size)in Rel;now rewrite Frame in Rel).
destruct(Seg parent prev (or_intror(or_introl eq_refl)) b size Old)as(Held & Above).
refine(Keep O (Pass O (preserve_reservations_frame x en _ _ _ _ _ Frame O R)) b size q Held _ Cell).
destruct R as(h & os & fs & ws0 & _ & _ & _ & _ & TF & FM & _);lia.
Qed.

Theorem history_finish_setters start head lower:
mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached driver head Qc2.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)) ->
history_finish_debits start head lower L bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Owned Room Bound Geo Setter cut x Before After Past Prefix On Hist Lx
Active Storage
a ep en z result child rec parent prev kind pm tail Hit Same Epi Test Path Entry Here Me Links High
Parent
Run Time Flow Kind sn mid Reach Eq K Kid Msg Pre TimeM Ret.
pose proof(buffer_prefix_reached head x Prefix)as Loop.
destruct(QdL.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Inside Hit)
(reached_trans _ _ _ _ _ _ Path Here))as At.
subst kind.
exact(history_creation_setter start head lower M Owned Room Bound Geo Setter x a ep en z (Some result)
child rec parent prev pm tail Prefix Lx Active Same Epi Entry Me High At Parent Run ltac:(lia) mid Ret).
Qed.
End Driver.
End Qaek.

Module Qbz2.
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
Import QI6 Qy8 QLq QKB Qa9 QxB QdR QzM Qdv QlY QjA QqX Qnz QsD Qnu QtP Qwf QY Qmy Qaq QaK Qan QdN QdV QQ Qcu QbL Qad QN QT QJ Ql7 QU Qab Qaa Qci QbE QgK.
Open Scope N_scope.
Import QMC Qf8 Qvg Q2o QAd QMU QEQ Qau QaF QaO Qb0 Qar Qh4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QAc QcY.
Lemma creation_prefix_bindings {F}(en sn:state 64 F) rec child parent prev kind message:
lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->
frame_link en rec parent prev kind message ->
has_word sn(strlit "child")child /\has_word sn(strlit "kind")kind /\has_word sn(strlit "msg")message.
Proof.
intros R Cur Act (_ & _ & Tag & Msg).
pose proof(Qa9.lr0(function_body guestFn_finish_child)en)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)en bd en)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E & _)|[Rl|(w & _ & _ & Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,creation_finish_prefix<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(lreach_self _ _ _ NW Rl)as ->.

change(FLOOKUP(globals en)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.
change(FLOOKUP(globals en)(strlit "ev")=Some v0)in Ev0;rewrite Act in Ev0;injection Ev0 as <-.
lazymatch type of Ev2 with eval ?st _=Some _=>
assert(H:has_word st(strlit "rec")rec)by(unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(record_value st rec 16 kind v2 H Tag Ev2)as K;subst v2;clear H
end.
lazymatch type of Ev3 with eval ?st _=Some _=>
assert(H:has_word st(strlit "rec")rec)by(unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(record_value st rec 40 message v3 H Msg Ev3)as Q;subst v3
end.
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity.
- exfalso;refine(no_reach_sz _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
End Qbz2.

Module QahN.
Import QiF Qaq.
Import Qaek Qbz2 QaEG Q1s Q75 QaBR QqY Qqu Qaqm QrA Quf QbM QbB QC7 Qm0 QpT Qa9 QjA QU QcY QaG Qr0 Qcu Qas QgR.
Import Qb4 Qps QNy QmN Qbs4 Qacz Qg1.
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
Import Qdd QY Qd8 Qc2 QZ QaK QeE QQ QaS QdL Qab QeI QJ QaY Qac QaAX QYq QFn QaGs Qum QdB Qhi QiZ Qaa QN Qaz Qdq Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.



Theorem history_replay_event start head lower:
mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached driver head Qc2.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)) ->
forall a ep en z result child rec parent prev,
payment_origin L head a lower ->L a ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
evaluate(Qg1.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->state_frame en=state_frame ep ->
reached driver head Qc2.finish_body en ->mapped en ->caller_table_links en ->
evaluate(Qc2.finish_body,en)=(result,z) ->lower<=clock z ->
finish_entry_facts en child rec parent prev ->
forall sn mid,lreach Qc2.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->lower<=clock mid ->
history_deposit_frame en mid child rec parent prev [] bs tx msg fence first /\deposit_reads en mid bs tx msg child.
Proof.
intros M Owned Room Bound Geo Setter a ep en z result child rec parent prev
(x & Past & On & Tick & Same & Hist) Ga Heads Storage Epi Test Entry Site Me Links Run Time Facts
sn mid Path Eq Kind Pre Cut.
pose proof(Heads x Hist On Tick)as Active.
pose proof Active as((Bank & Keys) & Packet & _ & Journal).
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head x Past))as Mx.
assert(Ma:mapped a)by(change(mapped(state_frame a));now rewrite Same).
assert(Lx:L x).
{ destruct Ga as((R & W) & ev & slot & Fr & Small & Gap & Stack).
split;[split;[exact(registered_message_frame a x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Same) R)|exact(caller_table_links_frame a x (eq_sym Same) W)]|].
exists ev,slot;refine(conj Fr(conj Small(conj Gap _))).
change(startup_stack(state_frame x)ev slot);rewrite <-Same;exact Stack. }
assert(High:epilogue_protected x en /\epilogue_protected a ep).
{ destruct Bank as(ev & slot & tail & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(A & C & _).
pose proof(Storage x Hist On Tick ev slot tail (conj A(conj C Spill)))as Head.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Geo (proj2(proj1 Ga)) (storage_head_eq _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head) Epi)as(_ & Protected & _).
exact(conj(epilogue_trans x a en(epilogue_frame x a Same)
(epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))Protected). }
destruct High as(High & Protected).
destruct(selected_parent start x ep en Bank Test Entry High)
as(kid & slot & par & prev0 & kind & pm & tail & Parent).
pose proof Parent as(Chain & _ & _ & Fc & Low & Gap & Ahead & Fr & RoomP & Act & Cur & Link).
destruct Facts as(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & _).
unfold active_child in Act;rewrite Act in H2;injection H2 as <-.
rewrite Cur in H3;injection H3 as <-.
rewrite(proj1 Link)in H4;injection H4 as <-.
destruct(creation_prefix_bindings en sn slot kid par prev0 kind pm Path Cur Act Link)as(Ch & Tag & Msg).
unfold has_word in Tag,Kind;rewrite Tag in Kind;injection Kind as ->.
assert(Output:holds(suspended_output par slot)(memory x)).
{ refine(holds_local _ (memory en)(memory x) _ H26).
intros q [(i & I & ->)|(i & I & ->)];symmetry;apply(proj1 High);change(w2n heap_limit)with scratchStart;
destruct Fr as(_ & End & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity);
rewrite frame_slot_offset by(cbn in I;lia);lia. }
destruct(history_parked start x a ep en kid slot par prev0 tail (n2w 2) pm bs pl rows n bo arr tx log buf msg fence first floor
Mx Bank Parent Packet (Journal Past Lx x eq_refl) Geo (Storage x Hist On Tick kid slot _ Chain) Same Epi Entry Output)as(Park & Ready).
pose proof(payment_finish_head start x a ep en bs tx msg fence first (proj1 Ma) Same Bank
(payment_active_key bs tx msg fence first x Keys) Epi Test Entry Protected)as Frames.
assert(Effect:history_deposit_effect en bs tx msg fence first kid slot par prev0 pm lower).
{ refine(deposit_effect_at_finish start x en bs pl rows n bo arr tx log buf msg fence first floor
kid slot par prev0 pm tail lower Me Bank High Parent Links Geo Ready Park Frames _).
intros s t _ _ _ _ _ _ _ Ret.
exact(history_creation_setter bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head lower M Owned Room Bound Geo Setter
x a ep en z result kid slot par prev0 pm tail Past Lx Active Same Epi Entry Me High Site Parent Run Time t Ret). }
destruct(Effect sn mid (lreach_reached _ _ _ _ Path) Eq Tag Ch Msg Pre Cut)as((Words & Kept & Move & Parked) & Reads & _).
split;[|exact Reads].
split;[exact Words|split;[exact Kept|split;[exact Move|]]].
intros p r [I|[]];injection I as Eq1 Eq2;subst p r;exact(Parked par prev0 (or_introl eq_refl)).
Qed.
End Driver.
End QahN.

Module Q8I.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcA QaCS Qjr Qay Qbf QbM Qcx QbR Qce QeE Qb4 QbB QaS Qgg QgU Qan QJ Qbeg QnI QaN QeC Qaa QN.
Import Qab Qd4 Qah Qby QdL Qis Qm0 Qdf Qad Qam QQ Qac Qae QOh Qaf QiB QjX Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example directory_checks:
forallb(entry_ok(strlit "bal_accounts")after_builder_name)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")after_builder_name frame_iteration=true /\
forallb(entry_ok(builder_index_name false)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)after_builder_name frame_iteration=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qrx Qsj Q1l Qj5 Qln QrE Qcw.







 
End Q8I.

Module QP3.
Import Base Classical.
Import words.
Import panSem.
Import QYD QMX QHA QbW Qar QY QaD.
Open Scope N_scope.

 
Lemma prior_target_floor {F}(s:state 64 F)bs arr hp q c len:
merge_target_floor s bs arr ->block_target s bs (table_address q) ->
instance_ready s hp q ->instance_segments q c len ->w2n arr+128<=w2n c.
Proof.
intros ((bw & Slot & ns & nx & (_ & Nodes) & (_ & Next) & Values) & _)
(tab & ns0 & nx0 & i & Row & (_ & Nodes0) & (_ & Next0) & It & Leaf & Value) Ready Seg.
rewrite Slot in Row;injection Row as <-.
rewrite Nodes in Nodes0;injection Nodes0 as <-.
rewrite Next in Next0;injection Next0 as <-.
exact(N.le_trans _ _ _ (Values i _ It Leaf Value)
(reusable_segment_above_address s hp q c len (fresh_instance_is_reusable s hp q Ready) Seg)).
Qed.
End QP3.

Module QFY.
Import Qq6.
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
Import Qaw Qkz QcA QmJ QaeL Qdd QmN Qa5U Qas QY Qg1 Qah QQ QkB QnI Qqu QN Qam Qar Qlf Qad.
Import Qcd7 QaZx QqW Qpp Qdi Qoa Qu4 QJ Qac Qdq Qd8 Qh6 QaH.
Import QqC Qzj Qq9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition history_seed_rows {F}(item:table_instance)(seed:word 64->N->Prop)(low:N)(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first :=
exists hp0 outer sources hp old fresh warm,
(forall p k,seed p k <->scan_high_arrays (history_cut arr) item p k \/ storage_iterator_segments sources p k) /\
heap_ptr_at t hp0 /\storage_iterator_directory t tx hp0 outer sources /\
storage_iterator_rows t hp0 sources(storage_iterator_segments sources) /\
(forall w q,live_cache before w q ->apart_from(storage_iterator_segments sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) /\
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) /\
runtime_lookup_layout t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm /\
forall row,List.In row sources ->table_bytes row=32 ->
low<=w2n(table_address row) /\
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)((old++fresh)++warm))row.

Theorem history_select_seed {F}(item:table_instance) low (t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:
history_iterator_at low t before bs pl rows n bo arr tx log buf msg fence first ->
exists seed,history_seed_rows item seed low t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(h & outer & src & hp & old & fresh & warm & Rows).
exists (fun p k=>scan_high_arrays (history_cut arr) item p k \/ storage_iterator_segments src p k).
exists h,outer,src,hp,old,fresh,warm;split;[intros;reflexivity|exact Rows].
Qed.
End QFY.

Module Q6o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qmb Qq9 QaIN QYm QpM Qam Qad.
Open Scope N_scope.

 
Definition scan_band (buf tx packet p:word 64) k :=
w2n buf+64<=w2n p /\(w2n p+k<=w2n tx \/ w2n packet+96<=w2n p).

Lemma scan_band_seed (bs arr buf tx packet cut:word 64) item:
w2n bs<w2n cut+176 ->history_bands bs arr tx packet item ->
(forall p k,scan_high_arrays cut item p k ->w2n buf+64<=w2n p) ->
forall p k,scan_high_arrays cut item p k ->scan_band buf tx packet p k.
Proof.
intros Low Bands Floor p k J;split;[exact(Floor p k J)|].
destruct J as(Seg & H);specialize(Bands p k Seg);lia.
Qed.

Lemma scan_band_clear (buf tx msg packet p:word 64) k:
w2n tx+72<=w2n msg ->w2n msg+176<=w2n packet ->scan_band buf tx packet p k ->
segment_apart tx 72 p k /\segment_apart msg 176 p k /\segment_apart buf 64 p k /\segment_apart p k packet 96.
Proof. unfold scan_band,segment_apart;intros;lia. Qed.

Lemma scan_band_growth {F}(s t:state 64 F)ws bs pl cut item next hp buf tx packet:
heap_ptr_at s hp ->w2n packet+96<=w2n hp ->w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->
(forall p k,scan_high_arrays cut item p k ->scan_band buf tx packet p k) ->
scan_cache_data t ws bs pl cut (read_mark_regions s t (scan_high_arrays cut item)) next ->
scan_cache_data t ws bs pl cut (scan_band buf tx packet) next.
Proof.
intros H Fit Low High Old Data.
refine(scan_data_extend t ws bs pl cut _ _ next Data _).
intros p k _ [Prior|(_ & _ & From & _)];[exact(Old p k Prior)|].
pose proof(From hp H);unfold scan_band;lia.
Qed.

Lemma scan_band_exit {F}(s:state 64 F)ws bs pl cut item buf tx packet:
w2n tx<=w2n packet ->scan_cache_data s ws bs pl cut (scan_band buf tx packet) item ->
scan_cache_data s ws bs pl cut (fun p k=>segment_apart p k packet 96) item.
Proof.
intros T Data;refine(scan_data_extend s ws bs pl cut _ _ item Data _).
intros p k _ (_ & Gap);unfold segment_apart;lia.
Qed.
End Q6o.

Module Qayj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qmb Qq9 QY5 Qby Qas Qdu Qbl Qapf Qto Qvh Qhy QaQ Qam Qar Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qbkq QKP Qiz QF1 Qpp QaJ1 QBS QuA.

 
Definition scan_high_at {F} cut(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources item :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
(forall p k,scan_high_arrays cut item p k ->
(forall b len,scan_live_regions s sources b len ->segment_apart b len p k) /\
forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b len,instance_segments ix b len ->segment_apart b len p k) /\
runtime_tables_owning s bs tx msg fence first(scan_high_arrays cut item) /\
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>indexed_storage_scan_ownership X s dir packet h ps rs zs /\
forall p k,scan_high_arrays cut item p k ->catalog_protected_region ps rs zs p k).
End Qayj.

Module QAk.
Import Q6o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qmb Qq9 QY5 Qby Qas Qdu Qbl Qapf Qto Qvh Qhy QaQ Qam Qar Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import QJ9 Qiz QHL QNh QbW Qp0 Qh5 QvJ QaH Qpp.

Import QbHO Qayj QaIN.

Import QbK.
 
Definition scan_array_origin {F}(mid:state 64 F) ws bs pl cut (tx:word 64) item :=
forall original,scan_cache_data mid ws bs pl cut (scan_high_arrays cut original) original ->
forall p k,scan_high_arrays cut item p k ->w2n p<w2n tx ->scan_high_arrays cut original p k.

Lemma scan_origin_start {F}(s:state 64 F)ws bs pl cut tx item:
scan_cache_data s ws bs pl cut (scan_high_arrays cut item) item ->
scan_array_origin s ws bs pl cut tx item.
Proof.
intros(_ & _ & (_ & A) & _ & _ & (h & R) & _) other
(_ & _ & (_ & B) & _ & _ & (g & Q) & _).
rewrite A in B;injection B as Same.
pose proof(reusable_address_unique s h g item other(fresh_instance_is_reusable s h item R)
(fresh_instance_is_reusable s g other Q)Same)as Eq.
subst other;intros p k J _;exact J.
Qed.

Definition scan_payload_at {F}(cut:word 64)(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources :=
88<=w2n pl /\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
scan_cache_data s ws bs pl cut X item /\
((forall p k,scan_high_arrays cut item p k ->scan_band buf tx packet p k) /\
scan_array_origin mid ws bs pl cut tx item) /\
scan_high_at cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.

Lemma scan_payload_at_entry {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (X:word 64->N->Prop) sources ws item:
let High:=scan_high_arrays cut item in
88<=w2n pl ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall p k,High p k ->X p k) ->
scan_cache_data s ws bs pl cut High item ->
(forall p k,High p k ->scan_band buf tx packet p k) ->
scan_high_at cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
scan_payload_at cut s s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros High Low W Cover Data Clear A.
split;[exact Low|exists ws,item].
exact(conj W(conj(scan_data_extend s ws bs pl cut High X item Data(fun p k H _=>Cover p k H))(conj (conj Clear (scan_origin_start s ws bs pl cut tx item Data)) A))).
Qed.
End QAk.

Module QaMV.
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
Import Qiq Qcm8 QaPT QBu Qazv Qb1 Qci QbF Qb3 QY Qah QU QbI Qak QaP QaZ QQ Qab Qai Qc9 Qab9 Qaf QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Import extra.
Import Qb30 Qmb QcA QnI QbW QbK Q8F.

 
Lemma history_world_floor input ctxt s0 k lower out pl p s ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->lower<=clock out ->has_word out(strlit "pl")pl ->
reached output_init out p s ->live_cache s ws item ->w2n pl+64<=w2n ws.
Proof.
intros D start U P At Cut Pl Path (h & _ & _ & _ & _ & Key & _).
destruct(output_payload_world input ctxt s0 k lower out pl D U P At Cut Pl)as(w & W & End).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ At)as C.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) output_init out p s C eq_refl Path)),W in Key.
injection Key as <-;lia.
Qed.

Lemma history_data_payload {F}(s:state 64 F)ws bs pl0 pl cut X item:
w2n pl+64<=w2n ws ->live_cache s ws item ->
scan_cache_data s ws bs pl0 cut X item ->scan_cache_data s ws bs pl cut X item.
Proof.
intros Low (h & _ & _ & _ & _ & _ & _ & _ & Older & Ready)
(_ & Place & Slot & Size & Order & Table & Loc & High).
refine(conj Low(conj Place(conj Slot(conj Size(conj Order(conj Table(conj _ High))))))).
intros b len Seg.
destruct(Loc b len Seg)as[(_ & Stop)|Upper];[left|now right].
pose proof(proj1(inner_segment_span s h item b len (fresh_instance_is_reusable s h item Ready) Seg)).
split;lia.
Qed.
End QaMV.

Module Qbs5.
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
Import SourceSemantics Parameters.
Import QVv Qa25 Qa0Q Qa80 QauR Qaw QcSD QbF QUG Qa8Z Qd4 Qas Qid QY QT QU Qav Qbl Qap QZ Qak Qep QaN3 Q1q Qve QazW Qbvt QaJ1 QQ QFZ QuA Qcb QKA Qab Qai Qbd Qayu QcbN QczV ProtectedGlobal Qaf QJ QaY Qac QK9 QbRR Qb4M QbE QMT Qvh QdI Qhy Qaa QxR QaH QN QHF Qar QG Qaz Qtx QoA Qad QbRp.
Open Scope N_scope.
 
Theorem window_miss_carry (reserve:word 64->N->Prop) input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret
(X:word 64->N->Prop) prefix (fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):
let Carry:=fun u=>source_carry b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
Tables s ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation s msg ->
rows_at_base s bs arr ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
named_storage_window s dir buf tx reserve ->scan_index_separation s bs ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry s ->
evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros Carry owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Old EndPrefix Block Indexed Span InitialSep Above Cs Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
assert(Frame:forall u v,state_frame v=state_frame u ->Tables u ->Tables v).
{ intros u v Eq;exact(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
pose proof(initialized_prior_account_separation input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) (index_separation_same_frame s g msg En Stable) Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(index_separation_same_frame m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
pose proof(reached_trans _ _ _ _ _ _ Full A)as AR.
destruct(initialized_prior_account_rows input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) Ga Sg Rg Read ltac:(lia)(represented_rows_frame s g bs _ En R0)K88 KBo BoArr)as(RowsM & XM).
assert(SgT:=indexed_storage_ownership_frame s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Indexed).
assert(BlockG:forall h r,heap_ptr_at g h ->instance_ready g h r ->gas_cell g bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(heap_ptr_at(state_frame g)hp)in Hp;now rewrite En in Hp|change(instance_ready(state_frame g)hp r)in R;now rewrite En in R|change(gas_cell(state_frame g)bs 72=Word(table_address r))in S;now rewrite En in S]. }
destruct(window_initialized_prior_account_indexed_scan reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg (scan_window_frame s g dir buf tx reserve En Span)(scan_index_separation_frame s g bs En InitialSep) Read ltac:(lia))as(_ & OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).

destruct(source_carry_frame s g b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources En Cs)as(Sl & Ex & Ke & Ka).
destruct(prior_account_triple input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v fence0 len0 sources b0 D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (conj Sl(conj Ex Ke)) Ga Sg Rg
ltac:(intros p k1 Seg;specialize(Above p k1 Seg);lia) Read ltac:(lia))as(Sm & Em & Km).
assert(Cm:Carry m)by exact(conj Sm(conj Em(conj Km(kai_origin _ _ _ _ Origin Ka)))).
destruct(source_carry_frame m a b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources After Cm)as(SlA & Ea & Ka0 & Ka1).
destruct(allocation_carry start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret fence0 len0 sources b0 M
(declaration_base _ _ _ D) AR B Low Hi Align Key SlA Sa (represented_rows_frame m a bs _ After RowsM) Ea Ka0 Ka1 Above Alloc)
as(Sz & _ & Ez & Kz & Iz).
exact(source_carry_frame z t b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit (conj Sz(conj Ez(conj Kz Iz)))).
Qed.
Theorem window_index_carry (reserve:word 64->N->Prop) input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret (X:word 64->N->Prop) prefix fence0 len0 sources (b0:state 64 HostMemory.HostMemory):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y u dir packet) /\ named_storage_window u dir buf tx reserve /\scan_index_separation u bs /\load_table(memory u)tx 40=load_table(memory en)tx 40 /\storage_index_origin en u in
let Carry:=fun u=>source_carry b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x (function_body guestFn_idx_start_account) en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->account_index_tables_covered en bs X ->Reg en X ->
aligned 3 buf ->index_message_separation en msg ->
rows_at_base en bs arr ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry en ->
evaluate((function_body guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t -> Carry t.
Proof.
intros owns Reg Carry D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable R0 K88 KBo BoArr ArrBuf Above Cen Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X /\(covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup a bs tx msg owns X) /\account_index_tables_covered a bs X /\index_message_separation a msg).
assert(RegFrame:forall u v Y,state_frame v=state_frame u ->Reg u Y ->Reg v Y).
{ intros u v Y E (T & Span & S & W & OrU);split;[exact(indexed_storage_ownership_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(scan_window_frame u v dir buf tx reserve E Span)(conj(scan_index_separation_frame u v bs E S)(conj (eq_trans (f_equal(fun z=>load_table(memory z)tx 40) E) W)(storage_index_origin_trans en u v OrU(storage_index_origin_frame u v E))))). }
assert(Fr:forall a b,state_frame b=state_frame a ->Pre a ->Pre b).
{ intros a b E (T & Cx & Mk & A);refine(conj(RegFrame a b X E T)(conj (fun Ce=>lookup_coverage_same_frame a b bs tx msg owns X E(Cx Ce))(conj(account_index_covered_frame a b bs X E Mk)(index_separation_same_frame a b msg E A)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
assert(Move:forall a b,state_frame b=state_frame a ->Carry a ->Carry b).
{ intros a b E;exact(source_carry_frame a b b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources E). }
set(Full:=fun u=>Pre u /\rows_at_base u bs arr /\Carry u).
assert(Transfer:forall a b,state_frame b=state_frame a ->Full a ->Full b).
{ intros a b E (T & R & C);exact(conj(Fr a b E T)(conj(represented_rows_frame a b bs _ E R)(Move a b E C))). }
apply(Move(state_frame t)t(eq_sym(Id t))).
refine(builder_index_miss_post false en buf Full Carry _ Me _ _ t ret KB
(Transfer en _ (Id en)(conj (conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))) (conj R0 Cen))) Run).
- intros a (_ & _ & Ca);exact Ca.
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(builder_key_piece_frame a b buf p Piece (proj1 Ma) Key ltac:(pose proof(w2n_lt tx);lia) Ev)as(Loc & Words).
split;[exact Loc|apply(Transfer b _ (Id b))].
destruct(Transfer (state_frame a)a (eq_sym(Id a))Ta)as(((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa) & RowsA & CarryA).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
assert(Own:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals b=globals a).
{ apply fmap_ext;intro g;refine(ProtectedGlobal.globals_check_sound g _ (routine_keeps_global_sound g 5) p _ a b _ (proj1 Ma) Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(scratch_carry a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first buf 64 fence0 len0 sources b0 Ma CarryA
(or_introl(conj eq_refl eq_refl)) Low Hi Own G Dom Byte Words RowsA Above)as(CarryB & RowsB).
split;[|exact(conj RowsB CarryB)].
destruct(window_account_index_key_indexed_scan reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib & Origin & SpanB & WB).
pose proof(registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(account_key_keeps_index_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:scan_index_separation b bs).
{ apply(scan_index_separation_from_coverage a b bs Origin);[|exact(block_pointer_from_runtime b bs tx msg fence first owns (proj1 Ib))|exact SepA].
intros h r P0 Rq S0 W CW;exact(Adv W CW h r P0 Rq S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(storage_index_origin_trans en a b OrA Origin)))))).
refine(conj Rb(conj _ (conj Cb(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Sa Ev)))).
intro Ce;exact(account_index_key_lookup_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(account_index_miss_key start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx (proj1(proj1 Initial)) KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)nibble_key=Some(ValWord nib))by(rewrite(output_descendant_nibble_origin input ctxt s0 k out a _ D Root OA),<-(output_descendant_nibble_origin input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached (function_body guestFn_idx_start_account) en (builder_read_bind false)a)in Reach;pose proof(reached_return_time _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Move b _ (Id b));destruct(Transfer (state_frame a)a (eq_sym(Id a))Ta)as(((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa) & RowsA & CarryA).
exact(window_miss_carry reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix fence0 len0 sources b0 D Root OA Na L F I U P
(registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Arg Slot Row Key Low Hi Align Sa RowsA K88 KBo BoArr ArrBuf Xp Wide
(fun h r H R S=>Ca h r H R(or_introl S)) Ra SpanA SepA Above CarryA Ev ltac:(lia)).
Qed.
End Qbs5.

Module Qa6c.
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
Import QaRZ Qaw QbF Qd4 Qas Qid QPL QY QT Qah QU Qbl Qap Qak Qep Qrt Q1q QQ Qa7 Qcb QKA Qai Qaf QJ QaY Qac QE0 Qhy QdK Qaa QN QPt Qar QG Qaz Qp0 QaJ Qfl QbY Qbz Qbe QaR QIH Qw4 QGt Qcs.
Open Scope N_scope.
Local Abbreviation scan_loop:=(While outer_guard account_scan_body).
 

Theorem window_loop (reserve:word 64->N->Prop) input ctxt s0 k out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words b u tx /\forall a,wanted a ->memory u a=memory b a in
let Inv2:=fun u=>Inv u /\Carry u in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b scan_loop first_head ->state_frame first_head=state_frame b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock z ->
(forall u v,state_frame v=state_frame u ->Carry u ->Carry v) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_idx_start_account)u ->
evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(state_frame caller) ->InvX x(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(state_frame caller) ->InvX x(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
Carry b ->evaluate(scan_loop,first_head)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 InvX D start Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys Build)as OutB.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root OutB))as Cb.
destruct Init as(X0 & Inc0 & Strong & Mark0);pose proof(registered_scan_with_tables b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Strong))as Init.
destruct(proj1 Init)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Row & _).
destruct(row_binding_member b tx tx_rows fs (Build_record_table 16 20 24 32) Row (or_intror(or_introl eq_refl)))
as(pre & item & post & _ & (Cell & _)).
assert(Frame:forall u v,state_frame v=state_frame u ->Inv u ->Inv v).
{ intros u v E (((X & Inc & Tu & Mk) & Su) & Dsc & W).
split;[split;[exists X;split;[exact Inc|];split;[|exact(account_workspace_frame u v bs tx buf arr msg owns X E Mk)];exact(window_scan_frame reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Tu)|exact(index_separation_same_frame u v msg E Su)]|].
exact(scan_observations_trans b u v tx wanted(conj Dsc W)(scan_observations_same_frame u v tx wanted E)). }
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
assert(Frame2:forall u v,state_frame v=state_frame u ->Inv2 u ->Inv2 v)by(intros u v E [I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Start:Inv(state_frame first_head)).
{ apply(Frame b _ (eq_trans(Id first_head)Entry));exact(conj(conj (ex_intro _ X0(conj Inc0(conj Strong Mark0))) Stable)(scan_observations_same_frame b b tx wanted eq_refl)). }
assert(Start2:Inv2(state_frame first_head))by(exact(conj Start(CF b _ (eq_trans(Id first_head)Entry) Cb0))).
assert(Step:normal_frame scan_loop first_head Inv2 account_scan_body).
{ intros x u r It Ev Normal [Prior CPrior].
pose proof(CF _ x (eq_sym(Id x)) CPrior)as CPx.
pose proof(falls_through_sound account_scan_body account_scan_normal_fallthrough x u r Ev)as Ordinary.
assert(Er:r=None)by(destruct r as[[]|];cbn in Ordinary,Normal;tauto);subst r.
destruct(Frame _ x (eq_sym(Id x)) Prior)as((Tx & Sx) & Dsc & W).
pose proof(reached_trans _ _ _ _ _ _ Visit It)as At.
pose proof(captured_account_write_table b x tx (table_address item) Cb Ts Cell At)as Saved.
assert(Capture:forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw).
{ intros aw Arg;unfold has_word in Saved,Arg;rewrite Saved in Arg;injection Arg as <-;exact(eq_trans(proj1 Dsc)(proj2 Cell)). }
assert(Kx:FLOOKUP(globals x)builder_key=Some(ValWord buf)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ Cb account_scan_key_scope At));exact KB. }
assert(Nx:FLOOKUP(globals x)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out x _ D Root(reached_trans _ _ _ _ _ _ OutB At)),<-(output_descendant_nibble_origin input ctxt s0 k out b _ D Root OutB);exact Nib. }
pose proof(reached_return_time _ _ _ _ It)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(window_iteration reserve input ctxt s0 k out en b x u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry
D Base Root Sys Build At KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Tx Kx Nx L F I Before Hi Align Sx Words U P ltac:(lia) CF (LV x At Capture Tx Kx Nx) (LI x At Capture Tx Kx Nx) (LC x At Capture Tx Kx Nx) CPx Ev)as((End & Du & Wu) & Cu).
apply(Frame2 u _ (Id u));exact(conj(conj End(scan_observations_trans b x u tx wanted(conj Dsc W)(conj Du Wu)))Cu). }
apply(Frame2 _ z (eq_sym(Id z))).
exact(normal_frame_loop scan_loop first_head Inv2 outer_guard account_scan_body Step first_head z None (reached_root _ _) Run Logic.I Start2).
Qed.
Theorem window_builder (reserve:word 64->N->Prop) input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock final ->
(forall u v,state_frame v=state_frame u ->Carry u ->Carry v) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_idx_start_account)u ->
evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(state_frame caller) ->InvX x(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(state_frame caller) ->InvX x(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
Carry b ->
evaluate(builder_incorporation_call,b)=(None,final) ->
exists mid,reached builder_incorporation_call b storage_outer_tail mid /\(Inv mid /\Carry mid) /\
(withdrawal_empty_outer mid ->state_frame final=state_frame mid) /\exists last ret,evaluate(storage_outer_tail,mid)=(Some(panSem.Return ret),last) /\state_frame final=state_frame last /\clock final=clock last.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Build)))as C.
destruct(builder_account_and_storage_stages b final C Run)as(first_head & mid & Visit & Entry & Loop & Tail & Empty & Last).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,Loop in Time;cbn[snd]in Time.
exists mid;split;[exact Tail|split;[|exact(conj Empty Last)]].
exact(window_loop reserve input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry
D Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P ltac:(lia) CF LV LI LC Cb0 Loop).
Qed.
End Qa6c.

Module Qbnz.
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
Import SourceSemantics.
Import QVv QarI Qaw QfB QbF Qa3 Qby QdC Qd4 Qas Qid Qk9 QY QT Qah Qakp QYm QU Qbl Qap Qak Qep Qapa QQ Qa7 QkA QuA Qcb Qab Qai QcQ QJ QbK QK9 QcdP QE0 Qcof QbE Qvh QdI Qhy Qaa QaH Q4Y QN QHF QPt Qam Qar QG Qaz Qp0 Qtx QaJ QbY Qbz Qad Qbe QaR QbW Qasp QIH.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qah.entry_ok (builder_index_name true) vector_index_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
 

 

Theorem window_scan_vector_message {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
forall (stop:word 64) len0 (sources:word 64->N->Prop) b0,w2n msg+176<=w2n fence+len0 ->
source_carry b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources ->
message_warm_order u msg ->message_warm_order z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Low Rx Capture Retained BsBuf BufTx stop len0 sources b0 Fit ((Runtime & Cat) & _).
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first _ Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & _ & _ & _ & _ & _ & _ & _ & _ & _ & Regions & (_ & Slab) & _).
pose proof Runtime as(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tl & _ & Gr & ND & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(scan_catalog_key_operand u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) Operand)
as(top & more & rs & zs & Grow & _ & End & Keep).

apply(message_warm_order_frame u z msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep fence len0 a);[exact Slab|unfold contained_word in *;lia].
Qed.
Theorem window_scan_code_message (reserve:word 64->N->Prop) input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->
window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
account_scan_workspace u bs tx buf arr msg owns X ->
window_scan_state reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
message_warm_order u msg ->message_warm_order fin msg.
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong & Span & Apart & ReadFloor & CovIx).
destruct Rf as(StrongF & SpanF & SepF & FloorF & _).
destruct Wu as(Cover & Xb & Xp & Cov & LC).
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
pose proof(proj1 Tu)as(hu & os & fs & ws & H & A & L & BsTx & TxF & FM & MF & FH & Block & Ts & Bl & Tl & _ & Gr & ND & _).
rewrite Block in B;injection B as <-.
destruct(window_code_lookup reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X (read_mark_regions u fin X) Mu Sk Ord Low (proj1 Cover)(proj2 Cover) Strong Span KeyDir DirBuf ltac:(lia) ReadFloor Ev (fun hp top H T=>read_mark_regions_extend u fin hp top X H T))as(_ & Origin & _ & _).
set(key:=block_key_address bs)in *.
destruct Ord as(KeyLo & KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ fs spec Tl Member)as(xs & q & ys & Eq & Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->reusable_instance_ready u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,instance_segments q p size ->segment_apart key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold segment_apart in *;lia. }
destruct Rq as(Slot & _).
pose proof(w2n_lt fence).
destruct(code_lookup_physical_frame u fin hu tx key q rv Mu H A L Sk ltac:(lia) ltac:(lia) Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top & Pt & _ & Grow & _) & _ & Keep).

apply(message_warm_order_frame u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep msg 176 a);[lia|lia|lia|unfold segment_apart;lia| |exact C].
intros c w Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold segment_apart in *;lia.
Qed.
Theorem window_scan_index_message (reserve:word 64->N->Prop) input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (X:word 64->N->Prop) prefix Y:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x(function_body guestFn_idx_start_account)u ->
FLOOKUP(globals u)builder_key=Some(ValWord buf) ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->account_index_tables_covered u bs X ->
window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
aligned 3 buf ->index_message_separation u msg ->evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
window_scan_state reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
message_warm_order u msg ->message_warm_order fin msg.
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf.
destruct Ru as(Input & Span & Apart & ReadFloor & CovIx).
assert(Initial:registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X u dir packet) /\ named_storage_window u dir buf tx reserve /\scan_index_separation u bs /\load_table(memory u)tx 40=load_table(memory u)tx 40 /\storage_index_origin u u)
by exact(conj Input(conj Span(conj Apart(conj eq_refl(storage_index_origin_frame u u eq_refl))))).
pose proof(proj1 Input)as(hu & os & fs & ws & H & A & Lim & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & _ & Gr & ND & _).

set(K:=fun(b:word 64)(len:N)=>b=msg /\len=176).
assert(KBd:forall h b len,heap_ptr_at u h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b).
{ intros h b len Hh (-> & ->);assert(h=hu)by(unfold heap_ptr_at in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in *;change(w2n sponge_frontier)with 2701132496 in *. lia. }
assert(KBf:forall b len,K b len ->segment_apart b len buf 64)by(intros b len (-> & ->);right;lia).
assert(K72:forall h r,heap_ptr_at u h ->reusable_instance_ready u h r ->gas_cell u bs 72=Word(table_address r) ->apart_from K r).
{ intros h r Hh R Gr72.
destruct(bound_row_nth _ _ _ 6%nat account_index_table Bl eq_refl)as(q & J & ((_ & Slot) & _)).
change(gas_cell u bs 72=Word(table_address q))in Slot.
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;eapply List.nth_error_In;exact J).
assert(r=q)by(apply(reusable_address_unique u h hu r q R(proj1(proj1 Gr q Iq)));congruence);subst r.
intros b len c w (-> & ->) Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold segment_apart in *;lia. }
assert(KAI:forall h r,heap_ptr_at u h ->instance_ready u h r ->FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address r)) ->apart_from(with_builder_buffer K buf)r).
{ intros h r Hh R N b len c w [(-> & ->)|(-> & ->)] Sc.
- pose proof(proj1(Stable h r Hh N R c w Sc));unfold segment_apart in *;lia.
- destruct(proj2 Input)as(hc & parts & records & zones & old & fresh & ai & Pc & Dir & B & T & G & Strong & Sep & NameAI & WidthAI & StartAI & ReadyAI & ApartAI & BufAI & _).
assert(r=ai).
{ apply(reusable_address_unique u h hc r ai(fresh_instance_is_reusable u h r R)(fresh_instance_is_reusable u hc ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;exact(BufAI buf 64 c w(conj eq_refl eq_refl)Sc). }
pose proof(window_account_index_keeps reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
apply(message_warm_order_frame u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;exact(Kept msg 176 a(conj eq_refl eq_refl)C).
Qed.
End Qbnz.

Module QbnA.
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
Import SourceSemantics Parameters.
Import QarI Qaw QbF Qby Qd4 Qas Qid Qbf1 Qk9 QY QT Qah Qbd4 Qbkl QU Qa6T Qbl Qb2 Qap QZ Qak Qep Q1q Qapa QaGr QQ Qa7 QuA Qcb Qab Qai QcQ Qbd Qaf QJ Qac QE0 QMT QdI Qhy Qe0 Qaa QNh QaH QaQ QN QPt Qatg Qam Qar QG Qaz Qp0 QoA QbY Qbz Qad QbW Qasp QIH Qbf0 QP2 QbpI.
Open Scope N_scope.
 

Theorem window_ccode_rows_step (reserve:word 64->N->Prop) input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out account_scan_body x ->
w2n buf+64<=w2n tx ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n(block_key_address bs)+52<=w2n bo ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(state_frame caller) ->Inv(state_frame fin) ->
rows_at_base(state_frame caller)bs arr ->rows_at_base((state_frame fin))bs arr /\(forall y:word 64,contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))y ->lo<=w2n y ->w2n(block_key_address bs)+52<=w2n y ->memory (state_frame fin) y=memory(state_frame caller)y) /\forall off,16<=off /\off+8<=72 ->memory (state_frame fin)(bo+n2w off)%w=memory(state_frame caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan BufTx Ord Low BoArr ArrBuf KBo52 caller ls fin rv u At Ev Pre _ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
destruct Pre as(((X & Inc & T & Mk) & Sc) & _ & _).
destruct(window_scan_frame reserve (state_frame caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
destruct(proj1 Tu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root To))as Mu.
pose proof(represented_rows_frame(state_frame caller)u bs _ eq_refl Rc)as Ru.
destruct(code_lookup_registered_scan_rows u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ru Ev)as(_ & Rf).
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
split;[exact(represented_rows_frame fin(state_frame fin)bs _ (Id fin) Rf)|split].
2:{ pose proof(proj1 Ord)as Ob.
intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(state_frame caller)(bo+n2w off)%w).
rewrite(code_lookup_scan_word_x u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ltac:(unfold Qa6T.tx40_floor;lia)(bo+n2w off)%w ltac:(lia) ltac:(lia) ltac:(lia));reflexivity. }
intros y G Ly Ky.
assert(Y88:88<=w2n y)by(unfold contained_word in G;destruct Ord as(Ob & _);lia).
assert(YBuf:w2n y+24<=w2n buf)by(unfold contained_word in G;lia).
change(memory fin y=memory(state_frame caller)y).
rewrite(code_lookup_scan_word_x u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ltac:(unfold Qa6T.tx40_floor;lia) y Y88 YBuf Ky).
reflexivity.
Qed.

Theorem window_cv_rows_step (reserve:word 64->N->Prop)(start en b x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b account_scan_body x ->
sourceBase<=w2n msg ->runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
88<=w2n(block_key_address bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(block_key_address bs)<=w2n bo ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->
rows_at_base u bs arr ->rows_at_base(z)bs arr /\(forall y:word 64,contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))y ->lo<=w2n y ->w2n(block_key_address bs)+52<=w2n y ->memory z y=memory u y) /\forall off,16<=off /\off+8<=72 ->memory z(bo+n2w off)%w=memory u(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X & Inc & Rg & Mk) & Su) & Ret & _)_ Ru.
destruct Rg as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
destruct(account_vector_scan_rows start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv
M Base Root Target Look Build(reached_trans _ _ _ _ _ _ Scan At)Run Low Tu Key Ru)as(_ & Rz).
destruct(registered_scan_packet_view u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tu)as(Group & Cat).
destruct(scan_vector_word_frame start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv
M Base Root Target Look Build Scan At Run Group Cat Rx Capture Ret)as(Keep & _).
split;[exact Rz|split].
- intros y G Ly Ky;unfold contained_word in G;exact(Keep y ltac:(lia) ltac:(lia)).
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
exact(Keep(bo+n2w off)%w ltac:(lia) ltac:(lia)).
Qed.

Theorem window_cidx_rows_step (reserve:word 64->N->Prop) input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out account_scan_body x ->
FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
registered_scan_tables x bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
aligned 3 buf ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n bo+88<=w2n arr ->lo<=w2n bo ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_idx_start_account)u ->
evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(state_frame caller) ->Inv(state_frame fin) ->
rows_at_base(state_frame caller)bs arr ->rows_at_base((state_frame fin))bs arr /\(forall y:word 64,contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))y ->lo<=w2n y ->w2n(block_key_address bs)+52<=w2n y ->memory (state_frame fin) y=memory(state_frame caller)y) /\forall off,16<=off /\off+8<=72 ->memory (state_frame fin)(bo+n2w off)%w=memory(state_frame caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan KB Nib L F I Before Hi U P Capture Init Align K88 KBo BoArr ArrBuf BoArr88 LoBo caller ls fin rv u At Ev Time((_ & Sc) & _)_ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(account_index_entry_frame start x u (proj1 M) Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)builder_key=Some(ValWord buf))by(change(FLOOKUP(globals(state_frame u))builder_key=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame u))nibble_key=Some(ValWord nib));now rewrite Fr).
pose proof(represented_rows_frame(state_frame caller)u bs _ eq_refl Rc)as Ru.
destruct(initialized_account_index_observations_rows input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture
(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Init))
(registered_scan_tables_frame x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init) Align(index_separation_same_frame(state_frame caller)u msg eq_refl Sc)Ru K88 KBo BoArr ArrBuf Ev Time)
as((_ & Obs) & Rf & Xf).
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
split;[exact(represented_rows_frame fin(state_frame fin)bs _ (Id fin) Rf)|split].
- intros y G Ly Ky;change(memory fin y=memory(state_frame caller)y);rewrite(Xf y G Ly);reflexivity.
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(state_frame caller)(bo+n2w off)%w).
rewrite(proj2 Obs(bo+n2w off)%w);[reflexivity|].
split;[unfold lo in *;lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists bo,72;split;[left;left;left;unfold withdrawal_block_regions,journal_output_regions,request_output_regions;right;right;right;left;left;right;left;split;reflexivity|unfold contained_word;lia].
Qed.
Theorem window_cv_carry_step (reserve:word 64->N->Prop)(start en b x b0:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b account_scan_body x ->
sourceBase<=w2n msg ->runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
88<=w2n(block_key_address bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(block_key_address bs)<=w2n bo ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->
(forall b1 len,sources b1 len ->w2n fence0<=w2n b1 /\w2n b1+len<=w2n fence0+len0) ->
source_carry b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->
source_carry b0 z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X & Inc & Rg & Mk) & Su) & Ret & _) (((Y & _ & Rz & _) & _) & _) Inside (SlabU & Ex & Kb & Kai).
destruct Rg as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
set(ext:=fun p k=>owns p k \/ sources p k).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct(account_vector_scan_slab start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first ext f vs cmd ls rt rv fence0 len0
M Base Root Target Look Build Here Run Low (conj Ex(proj2 SlabU)) Key)as(Next & CatZ).
refine(conj (conj (proj1 (proj1 Rz)) CatZ) (conj Next (conj _ _))).
- exact(account_vector_source_keep start en b u z b0 bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv fence0 len0 sources
M Base Root Target Look Build Here Run Low SlabU Key Inside Kb).
- destruct SlabU as(Rt & Cat).
pose proof Rt as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & After & Bound & _).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H2 & Dir & B & T & Group & StrongU & Sep & Name & Width & Start & Ready & Away & Scratch & Safe & Floor & CatBound & Regions & ((Packet & Heat) & Slab0) & IX).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(vector_directory_and_protected_words start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)
(scan_catalog_key_operand u tx h old fresh _ parts records zones T Group Sep Key))
as(top & more & rs & zs & Grow & Step & End & Keep).
assert(Closed:keeps_key (builder_index_name false)vector_index_family cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Build Here)))as Code.
intros hz q Hz ReadyQ Nq.
pose proof(eq_trans (run_keeps_key _ _ vector_index_closed (cmd,u) Code Closed _ _ Run) Name)as Nz.
rewrite Nz in Nq;injection Nq as AddrEq.
assert(E:q=index).
{ refine(unchanged_row_header_identity u z h hz index q (fresh_instance_is_reusable u h index Ready)
(fresh_instance_is_reusable z hz q ReadyQ) ltac:(congruence) _).
intros a W;exact(Keep (table_address index) 88 a (Safe _ _ (or_introl(conj eq_refl eq_refl))) W). }
subst q;exact(Kai h index H Ready Name).
Qed.
End QbnA.

Module Qcd8.
Import QwI.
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
Import QarI Qaw QauI QbF Qbko Qbkp Qd4 Qas Qid Qk9 QT Qbkn Qbl Qap QBU Qak Qgo Qep Qrt Q1q QaGr QQ Qa7 QkA QuA Qcb Qab Qai QJ Qac Qbs5 Qa6c QE0 Qbnz QgM QbnA Qhy Qaa QaQ QPt Qam QG Qaz Qp0 Qtx Qth Qsu Qfl QoA QbY Qbz QaDX Qbcn QGt.
Open Scope N_scope.
 

 
 

Theorem window_handoff_interval (reserve:word 64->N->Prop) input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop) (slab:word 64)(len0:N)(sources:word 64->N->Prop):
let WarmAt:=fun u:state 64 HostMemory.HostMemory=>slab=fence ->w2n msg+176<=w2n fence+len0 ->message_warm_order u msg in
let Carry:=fun u=>source_carry b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock final ->
storage_index_protected b bs tx buf arr ->rows_at_base b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
(forall p k,sources p k ->w2n slab<=w2n p /\ w2n p+k<=w2n slab+len0) ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->WarmAt b ->Carry b ->
evaluate(builder_incorporation_call,b)=(None,final) ->
exists mid,reached builder_incorporation_call b storage_outer_tail mid /\(Inv mid /\(linked_block_index b bs ->linked_block_index mid bs) /\WarmAt mid /\Carry mid /\storage_outer_snapshot b mid tx /\account_snapshot b mid bs tx /\builder_rows_carry b bs bo arr tx buf lo mid /\(forall a,contained_word tx 72 a ->memory mid a=memory b a)) /\
(withdrawal_empty_outer mid ->state_frame final=state_frame mid) /\exists last ret,evaluate(storage_outer_tail,mid)=(Some(panSem.Return ret),last) /\state_frame final=state_frame last /\clock final=clock last.
Proof.
intros WarmAt Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above Warm Seed Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
assert(BsLow:88<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;lia).
destruct Ord as(OrdA & OrdB);pose proof(conj OrdA OrdB:storage_key_order bs tx)as Ord.
assert(K88:88<=w2n(block_key_address bs))by lia.
assert(LoBo:lo<=w2n bo)by lia.
assert(BoArr128:w2n bo<=w2n arr+128)by lia.
assert(KBo24:w2n(block_key_address bs)+24<=w2n bo)by lia.
assert(KeyBo:w2n(block_key_address bs)<=w2n bo)by lia.
assert(Move:forall u v,state_frame v=state_frame u ->Carry u ->Carry v).
{ intros u v E;exact(source_carry_frame u v b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources E). }
assert(KeyAbove:forall p k,sources p k ->w2n(block_key_address bs)+52<=w2n p).
{ intros p l S;specialize(Above p l S);lia. }
refine(window_builder reserve input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed(fun u=>(linked_block_index b bs ->linked_block_index u bs) /\WarmAt u /\Carry u /\storage_outer_snapshot b u tx /\account_snapshot b u bs tx /\builder_rows_carry b bs bo arr tx buf lo u /\(forall a,contained_word tx 72 a ->memory u a=memory b a))
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut _ _ _ _ (conj (fun I=>I)(conj Warm(conj Seed(conj(storage_outer_snapshot_start b tx)(conj(account_snapshot_start b bs tx)(conj(conj Cb(conj Rb(conj(fun _ _ _ _=>eq_refl)(fun _ _=>eq_refl))))(fun _ _=>eq_refl))))))) Run).
- intros u v E(Link & Mu0 & Src & Snap & Emp & (C1 & C2 & C3 & C4) & C5);split;[intro R;exact(block_index_frame u v bs E(Link R))|];split;[intros Eq Fit;change(message_warm_order(state_frame v)msg);rewrite E;exact(Mu0 Eq Fit)|];split;[exact(Move u v E Src)|];split;[exact(storage_outer_snapshot_frame b u v tx E Snap)|];split;[exact(account_snapshot_frame b u v bs tx E Emp)|];split;[split;[exact(storage_index_protected_frame u v bs tx buf arr E C1)|split;[exact(represented_rows_frame u v bs _ E C2)|split]]|].
+ intros y G Ly Ky;rewrite<-(C3 y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+ intros off FitOff;rewrite<-(C4 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
+ intros a Ca;rewrite<-(C5 a Ca);exact(f_equal(fun z=>memory z a)E).
- intros x Xr Cap Tx Kx Nx u z f vs cmd ls rt rv Tg Lk At Ex Iu Iz(Link & Mu0 & Src & Snap & Emp & (Cu & C2 & C3 & C4) & C5).
pose proof Iu as IuK;pose proof Iz as IzK.
destruct Iu as(((X & _ & Ru & _) & _) & Ret & _);destruct Iz as(((Y & _ & Rz & _) & _) & _).
destruct Tx as(X0 & _ & R0 & _).
pose proof(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1(registered_scan_with_tables x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 R0))))as Rx.
split.
{ intro Rb0.
refine(account_vector_index start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base
(reached_trans _ _ _ _ _ _ Root Sys) Tg Lk Build (reached_trans _ _ _ _ _ _ Xr At) Ex Msg
(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ru)) _ (Link Rb0)).
intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr))) Tg At K Cap Rx)as(h & r & Ptr & Row & Field & W & Read).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns (proj1(proj1 Ru)) Ret h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto.
}
split;[intros Eq Fit;specialize(Mu0 Eq Fit);subst slab;exact(window_scan_vector_message start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet f vs cmd ls rt rv M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Rx Cap Ret Before Hi stop len0 sources b Fit Src Mu0)|].
pose proof(window_vector_call_protected_tx72_outer reserve start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi Cu)as((Outer & Em) & P1 & T1).
destruct(window_cv_rows_step reserve start en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK C2)as(Rz2 & Wz & Bz).
split;[exact(window_cv_carry_step reserve start en b x b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed slab len0 sources M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK Inside Src)|].
split;[exact(storage_outer_snapshot_step b u z _ _ tx Snap Ex Outer)|].
split;[exact(account_snapshot_trans b u z bs tx Emp Em)|].
split;[split;[exact P1|split;[exact Rz2|split;[intros y G Ly Ky;rewrite(Wz y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bz off FitOff);exact(C4 off FitOff)]]]|intros a Ca;rewrite(T1 a Ca);exact(C5 a Ca)].
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ct Ip If(Link & Mu0 & Src & Snap & Emp & (Cp & C2 & C3 & C4) & C5).
pose proof Ip as IpK;pose proof If as IfK;pose proof Tx as TxK.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(account_index_entry_frame start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)builder_key=Some(ValWord buf))by(change(FLOOKUP(globals(state_frame u))builder_key=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame u))nibble_key=Some(ValWord nib));now rewrite Fr).
destruct Ip as(((X & _ & T & Mk) & Sc) & _).
pose proof(window_scan_frame reserve(state_frame caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
destruct(account_workspace_frame(state_frame caller)u bs tx buf arr msg owns X eq_refl Mk)as(_ & Xb & Xp & IndexCov & _).
destruct If as(((Y & _ & Tf & _) & _) & _).
pose proof(window_scan_frame reserve(state_frame fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
destruct Tx as(X0 & _ & R0 & _).
pose proof(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1(registered_scan_with_tables x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 R0))))as Rx.
pose proof(storage_index_protected_frame(state_frame caller)u bs tx buf arr eq_refl Cp)as Cu.
split.
{ intro Rb0.
apply(block_index_frame fin _ bs (Id fin)).
exact(initialized_idx_start_account_linked input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx
(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ru)) Align
(index_separation_same_frame(state_frame caller)u msg eq_refl Sc) (block_index_frame(state_frame caller)u bs eq_refl (Link Rb0)) Ev Ct).
}
destruct TxK as(X1 & _ & R1 & _).
destruct(window_cidx_rows_step reserve input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed D Root ToScan Kx Nx L F I Before Hi U P Cap
(registered_scan_with_tables x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 R1)) Align K88 KBo24 BoArr128 ArrBuf BoArr88 LoBo caller ls fin rv At Ev Ct IpK IfK C2)as(Rf2 & Wf & Bf).
split;[intros Eq Fit;specialize(Mu0 Eq Fit);change(message_warm_order fin msg);exact(window_scan_index_message reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in *;lia)IndexCov Ru Align
(index_separation_same_frame(state_frame caller)u msg eq_refl Sc)Ev Ct Rf Mu0)|].
split.
{ apply(Move fin _ (Id fin)).
destruct Ru as(RegU & SpanU & SepU & _).
exact(window_index_carry reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88) slab len0 sources b D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in *;lia) IndexCov
(conj RegU(conj SpanU(conj SepU(conj eq_refl(storage_index_origin_frame u u eq_refl))))) Align
(index_separation_same_frame(state_frame caller)u msg eq_refl Sc)(represented_rows_frame(state_frame caller)u bs _ eq_refl C2)
K88 KBo24 BoArr128 ArrBuf Above (Move (state_frame caller) u eq_refl Src) Ev Ct). }
enough(PT:(transaction_outer_words u fin tx /\account_snapshot u fin bs tx) /\storage_index_protected(state_frame fin)bs tx buf arr /\(forall a,contained_word tx 72 a ->memory fin a=memory(state_frame caller)a)).
{ destruct PT as((Outer & Em) & PT1 & PT2);split.
{ apply(storage_outer_snapshot_frame b fin _ tx (Id fin)).
exact(storage_outer_snapshot_step b u fin _ _ tx (storage_outer_snapshot_frame b (state_frame caller) u tx eq_refl Snap) Ev Outer). }
split;[exact(account_snapshot_frame b fin _ bs tx (Id fin)(account_snapshot_trans b u fin bs tx (account_snapshot_frame b (state_frame caller) u bs tx eq_refl Emp) Em))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
refine((fun Q=>conj(proj1 Q)(conj(storage_index_protected_frame fin(state_frame fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q))))
(window_idx_call_protected_tx72_outer reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in *;lia)IndexCov Ru Align
(index_separation_same_frame(state_frame caller)u msg eq_refl Sc)Ev Ct Rf Cu)).
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ip If(Link & Mu0 & Src & Snap & Emp & (Cp & C2 & C3 & C4) & C5).
pose proof Ip as IpK;pose proof If as IfK.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr))as ToScanC.
destruct(window_ccode_rows_step reserve input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed D Root ToScanC Hi Ord Low BoArr88 ArrBuf BO caller ls fin rv At Ev IpK IfK C2)as(Rf2 & Wf & Bf).
split.
{ intro Rb0.
pose proof(reached_trans _ _ _ _ _ _ ToScanC At)as To.
destruct Ip as(((X & _ & T & _) & _) & _).
pose proof(window_scan_frame reserve(state_frame caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ru))as Tu.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
destruct(proj1 Tu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root To))as Mu.
apply(block_index_frame fin _ bs (Id fin)).
exact(code_lookup_index u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu (block_index_frame(state_frame caller)u bs eq_refl (Link Rb0)) Ev).
}
split.
{ intros Eq Fit;specialize(Mu0 Eq Fit);change(message_warm_order fin msg).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build(reached_trans _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X & _ & T & Mk) & Sc) & _).
pose proof(window_scan_frame reserve(state_frame caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(account_workspace_frame(state_frame caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y & _ & Tf & _) & _) & _).
pose proof(window_scan_frame reserve(state_frame fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
exact(window_scan_code_message reserve input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Mu0). }
split.
{ pose proof(reached_trans _ _ _ _ _ _ ToScanC At)as To.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
pose proof(Move(state_frame caller)u eq_refl Src)as Su.
pose proof(proj1(proj1 Su))as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root To))as Mu.
exact(Move fin _ (Id fin)(proj1(code_lookup_carry u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv slab len0 sources b KeyAbove Mu Sk Ord Low Su
(represented_rows_frame(state_frame caller)u bs _ eq_refl C2)Ev))). }
enough(PT:(transaction_outer_words u fin tx /\account_snapshot u fin bs tx) /\storage_index_protected(state_frame fin)bs tx buf arr /\(forall a,contained_word tx 72 a ->memory fin a=memory(state_frame caller)a)).
{ destruct PT as((Outer & Em) & PT1 & PT2);split.
{ apply(storage_outer_snapshot_frame b fin _ tx (Id fin)).
exact(storage_outer_snapshot_step b u fin _ _ tx (storage_outer_snapshot_frame b (state_frame caller) u tx eq_refl Snap) Ev Outer). }
split;[exact(account_snapshot_frame b fin _ bs tx (Id fin)(account_snapshot_trans b u fin bs tx (account_snapshot_frame b (state_frame caller) u bs tx eq_refl Emp) Em))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build(reached_trans _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X & _ & T & Mk) & Sc) & _).
pose proof(window_scan_frame reserve(state_frame caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(account_workspace_frame(state_frame caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y & _ & Tf & _) & _) & _).
pose proof(window_scan_frame reserve(state_frame fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
pose proof(storage_index_protected_frame(state_frame caller)u bs tx buf arr eq_refl Cp)as Cu.
refine((fun Q=>conj(proj1 Q)(conj(storage_index_protected_frame fin(state_frame fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q))))
(window_get_code_call_protected_tx72_outer reserve input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Cu)).
Qed.

Theorem window_handoff_sources (reserve:word 64->N->Prop) input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop) (len0:N)(sources:word 64->N->Prop):
let Carry:=fun u=>source_carry b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock final ->
storage_index_protected b bs tx buf arr ->rows_at_base b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
(forall p k,sources p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0) ->
message_warm_order b msg ->w2n msg+176<=w2n fence+len0 ->Carry b ->
evaluate(builder_incorporation_call,b)=(None,final) ->
exists mid,reached builder_incorporation_call b storage_outer_tail mid /\(Inv mid /\(linked_block_index b bs ->linked_block_index mid bs) /\message_warm_order mid msg /\Carry mid /\storage_outer_snapshot b mid tx /\account_snapshot b mid bs tx /\builder_rows_carry b bs bo arr tx buf lo mid /\(forall a,contained_word tx 72 a ->memory mid a=memory b a)) /\
(withdrawal_empty_outer mid ->state_frame final=state_frame mid) /\exists last ret,evaluate(storage_outer_tail,mid)=(Some(panSem.Return ret),last) /\state_frame final=state_frame last /\clock final=clock last.
Proof.
intros Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Warm Fit Seed Run.
assert(Above:forall p k,sources p k ->w2n buf+64<=w2n p).
{ pose proof(proj1(proj1 Seed))as(h & os & fs & ws & _ & _ & _ & _ & HT & _).
intros p l S;destruct(Inside p l S);lia. }
destruct(window_handoff_interval reserve input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed fence len0 sources
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above (fun _ _=>Warm) Seed Run)
as(mid & Site & (At & Link & Order & Rest) & End).
exists mid;exact(conj Site(conj(conj At(conj Link(conj(Order eq_refl Fit)Rest)))End)).
Qed.
End Qcd8.

Module QbR5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qmb Qq9 QY5 Qby Qas Qdu Qbl Qapf Qto Qvh Qhy QaQ Qam Qar Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qbkq QKP Qiz QF1 Qpp QaJ1 QBS QuA.

Import Qayj QK9.
Lemma scan_high_from_window {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop cut:word 64) X sources item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let High:=scan_high_arrays cut item in
(forall p k,High p k ->source_carry b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k
(fun c l=>c=p /\l=k)) ->
named_storage_window s dir buf tx High ->
(forall p k,High p k ->forall q l,storage_iterator_segments sources q l ->segment_apart q l p k) ->
runtime_tables_owning s bs tx msg fence first High ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>indexed_storage_scan_ownership X s dir packet h ps rs zs /\
forall p l,High p l ->catalog_protected_region ps rs zs p l) ->
scan_high_at cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns High Carry Window Peer Tables Group.
split;[|exact(conj Tables Group)].
intros p k H;split.
- intros q l [I|(h & ix & Pt & Name & R & S)].
+ exact(Peer p k H q l I).
+ destruct(Window h ix Pt Name R q l S)as(_ & _ & _ & Clear);exact(Clear p k H).
- intros h ix Pt Name R q l S.
destruct(Carry p k H)as(_ & _ & _ & Kai).
destruct(Kai h ix Pt R Name p k q l (or_introl(conj eq_refl eq_refl)) S);[now right|now left].
Qed.
End QbR5.

Module QbR6.
Import Qaz.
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
Import QbF QT Qap QcJ Qcb QKA QJ Qde QN QG Qaw Qbd Qas Qbl Qrt Qfl Qam QbY Qad.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Definition history_cache_word (ws bs a:word 64):=
(w2n ws+24<=w2n a /\w2n a+8<=w2n bs) \/contained_word bs 72 a.

Theorem history_builder_words input ctxt s0 k out build ws bs pl rows n bo arr tx log buf
fence first packet stop nib (floor:N):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out builder_incorporation_call build ->
FLOOKUP(globals build)nibble_key=Some(ValWord nib) ->witness_cache_after_workspaces start ws ->
w2n bs+80<=floor ->w2n bs+80<=w2n buf ->w2n bs<=w2n arr ->
w2n bs+80<=w2n(block_key_address bs) ->lo<=w2n bs ->
(forall a,history_cache_word ws bs a ->104<=w2n a /\w2n a+8<=floor) /\
(forall a,history_cache_word ws bs a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) /\
(forall a,history_cache_word ws bs a ->index_scan_word owns lo bs arr buf a).
Proof.
intros owns lo D start Out Here Nib (Sponge & _ & _ & w & K & Bound) Floor Buf Order Key Before.
rewrite(output_descendant_nibble_origin input ctxt s0 k out build _ D Out Here)in Nib.
change(FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as <-.
unfold lo in *;change(w2n sponge_frontier)with 2701132496 in *.
unfold history_cache_word,contained_word.
split;[intros a A;lia|split;[intros a A;left;lia|]].
intros a A;split;[lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists(n2w 88),(w2n bs+80-88);split.
- left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QbR6.

Module Qbz3.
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
Import Qcw Qby Qdf Qio QbK Qac QiB QN Qam Qar Qad QbW.
Import QlV QJc QpD QOP QP2 Qhy Qds Qn9 QcA QdI Qdu Qdn.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_scan_region (b:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor
packet bytes msg fence first owns p k ws item:
registered_scan_tables b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
cache_read_layout b dir ->live_cache b ws item ->instance_segments item p k ->
(88<=w2n p /\24<=k /\forall h,heap_ptr_at b h ->w2n p+k<=w2n h) ->
(forall h,heap_ptr_at b h ->history_buffers b h dir p k) ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ ps rs zs=>catalog_protected_region ps rs zs p k).
Proof.
intros(T & hp & parts & records & zones & old & fresh & ix & H & D & B & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Pkt & Heat) & IX)
Layout Live Seg (Low & Sz & High) Buff.
destruct(history_interval_catalog b hp dir parts records zones p k ws item D Layout Live Seg
(Buff hp H) Low Sz (High hp H))as(New & Protected & Ret).
split;[exact T|exists hp,(protect_early_region parts p k),(necessary_record b hp dir),(history_zones zones p k),old,fresh,ix].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l (Sep r I c l S)).
- intros c l S;exact(Ret c l (Safe c l S)).
- destruct Floor as(L & A & Z);split;[exact L|split].
+ intros ad I;exact(A ad(I _ _ _ D)).
+ intros ad j c l I ((q & n0 & Q & Lo & Hi) & _).
exact(N.le_trans _ _ _ (Z ad j q n0 (I _ _ _ D) Q) Lo).
- destruct Regions as(C & A & E & F & I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- split;[split;[exact(Ret _ _ Pkt)|]|exact Protected].
destruct Heat as(M & warm & W & Each).
split;[exact(Ret _ _ M)|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Rd & Gap);split;[exact Rd|].
intros c l S;exact(Ret c l (Gap c l S)).
Qed.
End Qbz3.

Module QbR7.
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
Import Qcw QcA Qby Qdf Qio QbK Qac QiB QN Qam Qar Qad QbW.
Import QuA QaJ1 QdC Qkz Qiz Qdd Qh6 Qq9 Qzj QkB QlV QkL QaQ Qh5 Qas Qaw Qbl.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Theorem history_source_carry (s:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf
cell dir floor packet stop msg fence first fence0 len0 sources ws item:
source_carry s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->
receipt_cache_owner s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
cache_read_layout s dir ->live_cache s ws item ->
source_carry s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0
(fun p k=>sources p k \/scan_high_arrays (history_cut arr) item p k).
Proof.
intros (Slab & Rt & _ & Kai) (w & q & _ & _ & Cache & Tables)
(hp & parts & records & zones & index & D & N & R & Gap) Live.
destruct(live_cache_unique s w q ws item Cache Live)as(-> & ->).
split;[exact Slab|split].
- pose proof(join_reservations s bs tx msg fence first _ _ Rt Tables)as Both.
refine(runtime_subset s bs tx msg fence first _ _ Both _).
intros p k [O|[Source|(Seg & _)]].
+ left;now left.
+ left;now right.
+ right;right;now right.
- split;[intros p k a _ _;reflexivity|].
intros top ix Ptr Ready Name b len c k [[Source|(Seg & _)]|Buffer] I.
+ exact(Kai top ix Ptr Ready Name b len c k (or_introl Source) I).
+ assert(E:ix=index).
{ refine(reusable_address_unique s top hp ix index (fresh_instance_is_reusable s top ix Ready)
(fresh_instance_is_reusable s hp index R) _);rewrite N in Name;now injection Name. }
subst ix;destruct(Gap _ _ Live c k (or_intror I) b len Seg)as[L|H];[now right|now left].
+ exact(Kai top ix Ptr Ready Name b len c k (or_intror Buffer) I).
Qed.
End QbR7.

Module QaVQ.
Import Base Classical.
Import words.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qay QFL QGe Qdb QcM Qid Qbz Qa9.
 
Definition membc(f:mlstring)(l:list mlstring):=existsb(fun g=>bool_decide(g=f))l.
Lemma membc_in f l:membc f l=true ->In f l.
Proof. unfold membc;intros H;apply existsb_exists in H as(g & I & E);apply bool_decide_spec in E;subst;exact I. Qed.


Theorem unique_marked_closure mark outside(Closed:forallb(excluded_entry mark outside)(functions guestAst)=true){F} root(start:state 64 F)(C:list funname) p s t:
code start=guest_table ->
forallb(fun f=>membc f C)(Qdb.callees root)=true ->forallb(fun g=>forallb(fun f=>membc f C)(Qdb.callees(bodyof g)))C=true ->
forallb(separated mark outside)(subs root)=true ->forallb(fun g=>forallb(separated mark outside)(subs(bodyof g)))C=true ->
mark p=true ->reached root start p s ->reached root start p t ->s=t.
Proof.
intros Cst Cr Cc Sr Sc Mark A B.
assert(Croot:forall f,In f(Qdb.callees root) ->In f C).
{ intros f I;rewrite forallb_forall in Cr;exact(membc_in _ _(Cr f I)). }
assert(Cclosed:forall g f,In g C ->In f(Qdb.callees(bodyof g)) ->In f C).
{ intros g f Ig If;rewrite forallb_forall in Cc;pose proof(Cc g Ig)as H;rewrite forallb_forall in H;exact(membc_in _ _(H f If)). }
assert(All:forall a u,reached root start a u ->separated mark outside a=true).
{ intros a u V;destruct(reached_closure root start C Cst Croot Cclosed a u V)as[L|(g & Ig & Ia)].
- rewrite forallb_forall in Sr;exact(Sr a(Qdb.lreach_sub _ _ _ _ L)).
- rewrite forallb_forall in Sc;pose proof(Sc g Ig)as H;rewrite forallb_forall in H;exact(H a Ia). }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Mark;reflexivity).
exact(proj2(focused_unique mark outside Closed _ _ _ _ (marked_focused mark outside Closed _ _ _ _ Cst All A Live) Mark Cst _ _ (marked_focused mark outside Closed _ _ _ _ Cst All B Live) Mark)).
Qed.
Definition outer_mark(p:prog 64):=match p with
|Dec k _ (panLang.Load One (Op asm.Add [Var Global g; Const c])) (Seq (Assign Local x _) _)=>
bool_decide(k=strlit "outer")&&bool_decide(g=strlit "ts")&&bool_decide(c=n2w 32)&&bool_decide(x=strlit "cap") |_=>false end.
Definition outside_incorp f:=negb(existsb(fun n=>bool_decide(f=n))(List.map strlit ["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block";"process_general_purpose_requests";"process_withdrawals";"process_transaction";"process_checked_system_transaction";"process_unchecked_system_transaction";"incorporate_tx_into_block";"update_builder_from_tx"])).
Definition incorporation_closure:=Eval vm_compute in call_closure 5000 [] (Qdb.callees system_incorporate_call).
Example tail_unique_checks:
forallb(excluded_entry outer_mark outside_incorp)(functions guestAst)=true /\
forallb(fun f=>membc f incorporation_closure)(Qdb.callees system_incorporate_call)=true /\
forallb(fun g=>forallb(fun f=>membc f incorporation_closure)(Qdb.callees(bodyof g)))incorporation_closure=true /\
forallb(separated outer_mark outside_incorp)(subs system_incorporate_call)=true /\
forallb(fun g=>forallb(separated outer_mark outside_incorp)(subs(bodyof g)))incorporation_closure=true /\
outer_mark storage_outer_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem unique_incorporation_tail {F}(en u v:state 64 F):code en=guest_table ->
reached system_incorporate_call en storage_outer_tail u ->reached system_incorporate_call en storage_outer_tail v ->u=v.
Proof.
destruct tail_unique_checks as(Closed & Cr & Cc & Sr & Sc & Mark).
intros Cst A B;exact(unique_marked_closure outer_mark outside_incorp Closed system_incorporate_call en incorporation_closure _ u v Cst Cr Cc Sr Sc Mark A B).
Qed.

Import Qbr QbVV QaV.




 



Import QbY QTk Qf1 Qaa Qac QU.
 
End QaVQ.

Module Qdxe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QbMf QbRs Qcw Qvh Qhy Qad Qdu Qam QiP QdH Qn9 Qds.
Import Qar QaX Qg5.
Open Scope N_scope.

Section Joint.
Context {F}(s:state 64 F)(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(packet:word 64)(bytes:N)(msg fence first:word 64)(owns:word 64->N->Prop).

Definition scan_family (regions:word 64->N->Prop):=
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ ps rs zs=>forall p l,regions p l ->catalog_protected_region ps rs zs p l).

Lemma join_scan_family (lefts rights:word 64->N->Prop):
scan_family lefts ->scan_family rights ->scan_family (fun p l=>lefts p l \/rights p l).
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & A & D & B & Y & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Warm) & Left) & IX)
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
- split;[split;[exact(Ret _ _ Packet)|]|].
+ destruct Warm as(M & warm & Rows & Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R & P);split;[exact R|intros p len S;exact(Ret _ _ (P p len S))].
+ intros p l [S|S];apply Both;[left;exact(Left p l S)|right;exact(More p l S)].
Qed.

 
Lemma scan_instance_family item (regions:word 64->N->Prop):
scan_family (fun _ _=>False) ->
(forall p l,regions p l ->instance_segments item p l) ->
(forall p l,regions p l ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ ps rs zs=>catalog_protected_region ps rs zs p l)) ->
scan_family regions.
Proof.
intros Empty Sub Each.
assert(Weaken:forall P Q:word 64->N->Prop,scan_family P ->(forall p l,Q p l ->P p l) ->scan_family Q).
{ intros P Q (T & h & ps & rs & zs & old & fresh & ix & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & R & U & (Heat & More) & IX) Incl.
split;[exact T|exists h,ps,rs,zs,old,fresh,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|intros p l q;exact(More p l (Incl p l q))]|exact IX]. }
assert(One:forall b k,scan_family (fun p l=>regions p l /\(p=b /\l=k))).
{ intros b k;destruct(classic(regions b k))as[In|Out].
- destruct(Each b k In)as(T & h & ps & rs & zs & old & fresh & ix & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & R & U & (Heat & Gap) & IX).
split;[exact T|exists h,ps,rs,zs,old,fresh,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|intros p l (_ & -> & ->);exact Gap]|exact IX].
- refine(Weaken _ _ Empty _);intros p l (G & -> & ->);exact(Out G). }
set(a:=table_arrays_at item).
set(cap:=array_capacity a).
refine(Weaken _ _ (join_scan_family _ _ (One (table_address item)88)
(join_scan_family _ _ (One (array_keys a)((cap+1)*Qar.table_stride item))
(join_scan_family _ _ (One (array_nodes a)((cap+1)*32)) (One (array_order a)((cap+1)*8))))) _).
intros p l R;destruct(Sub p l R)as[A|[A|[A|A]]];auto 6.
Qed.
End Joint.
End Qdxe.

Module QbXE.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdi Qac Qad Qae.
Open Scope N_scope.


Import QaQ Qad.
Import QOQ QkL QqI.
Import QuA Qbkq Qdxe Qvh Qhy Qdu Qiz Qas Qar Qh5 QaJ1 Qaw Qbl.

Lemma point_reservations {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->
(forall p k,X p k ->runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/ (b=p /\n=k))) ->
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros Rt Each.
apply(runtime_tables_extend s bs tx msg fence first owns X Rt).
- intros hp old fresh warm P L1 L2 L3 Gr r I p k c l T Seg.
destruct(Each p k T)as(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds).
assert(E1:old=os).
{ apply(reusable_bound_rows_agree s hp h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(reusable_bound_rows_agree s hp h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(reusable_bound_rows_agree s hp h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact(proj2(proj1 G r I)p k c l (or_intror(conj eq_refl eq_refl)) Seg).
- intros b len O.
destruct(Each b len O)as(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds).
destruct(Bounds b len (or_intror(conj eq_refl eq_refl)))as(L & K & E);split;[exact L|split;[exact K|]].
intros hp P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact E.
Qed.

Theorem collect_history_segments {F}(b s:state 64 F) bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X item (regions:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(indexed_storage_scan_ownership X s dir packet) ->
(forall p k,regions p k ->instance_segments item p k) ->
(forall p k,regions p k ->source_carry b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k
(fun c l=>c=p /\l=k)) ->
runtime_tables_owning s bs tx msg fence first regions /\
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>indexed_storage_scan_ownership X s dir packet h ps rs zs /\
forall p l,regions p l ->catalog_protected_region ps rs zs p l).
Proof.
intros owns Reg Sub Each;split.
- refine(runtime_subset s bs tx msg fence first _ _
(point_reservations s bs tx msg fence first owns regions (proj1 Reg) _) (fun p k R=>or_intror R)).
intros p k R;exact(proj1(proj2(Each p k R))).
- apply(common_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X regions Reg).
refine(scan_instance_family s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns item regions _ Sub _).
+ destruct Reg as(T & h & ps & rs & zs & old & fresh & ix & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & R & U & (Heat & _) & IX).
split;[exact T|exists h,ps,rs,zs,old,fresh,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|intros p k []]|exact IX].
+ intros p k R;exact(proj1(Each p k R)).
Qed.
End QbXE.

Module Qxs.
Import QK9.
Import QgM.
Import QwI.
Import QFY.
Import Qus Qua QgX.
Import QvN Qsu Qgo QPt QBU.
Import Q6o QAk Qiq Qah.
Import QU Qam QaP.
Import QaMV Qmb Qh6 Qbs Qqa.
Import HostMemory.
Import Qag QqC QqW Qdi Qoa Qar.
Import Qayj Qpp.
Import QoZ Qacg QpM Qac Qu2 QE2.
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
Import Qaw QcA Qiz Qq9 QbF Qd4 Qas Qid Qdu QT Qbl Qap Qcd8 Qep QE0 QbR5 Qa7 QkA QuA Qcb Qai Qaf QJ Qde QbK QkB QbR6 Qzj QlV Qbz3 QbR7 QHp QnI Qhy Qaa QN QG Qaz Qp0 Qh5 Qth QoA QbY Qbz Qad QbW QaVQ.
Import QbXE QaQ Qvh.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition prior_account_transport (b mid:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first :=
forall p k,w2n buf+64<=w2n p ->
source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k (fun c l=>c=p /\l=k) ->
source_carry b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k (fun c l=>c=p /\l=k).

Theorem history_account_scan_over input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin(seed reserve original:word 64->N->Prop)
(Included:forall p k,original p k ->seed p k)
(HighSubset:forall p k,scan_high_arrays (history_cut arr) item p k ->reserve p k):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock final ->
storage_index_protected b bs tx buf arr ->rows_at_base b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->witness_cache_after_workspaces start ws ->message_warm_order b msg ->
state_frame b=state_frame en ->
receipt_cache_owner en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q) ->
builder_cache_layout en dir ->live_cache en ws item ->
history_source_publication tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_scan_limits en dir tx ->96<=w2n stop-w2n packet ->
iterator_publication tailfin en tx packet ->
history_seed_rows item original (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first ->
has_word out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(builder_incorporation_call,b)=(None,final) ->
reached builder_incorporation_call b storage_outer_tail mid ->
let High:=scan_high_arrays (history_cut arr) item in
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first /\
account_snapshot b mid bs tx /\storage_outer_snapshot b mid tx /\
index_message_separation mid msg /\scan_table_descriptor_words b mid tx /\
(linked_block_index b bs ->linked_block_index mid bs) /\
builder_rows_carry b bs bo arr tx buf lo mid /\
(forall a,contained_word tx 72 a ->memory mid a=memory b a) /\
(exists last ret,evaluate(storage_outer_tail,mid)=(Some(panSem.Return ret),last) /\state_frame final=state_frame last /\clock final=clock last) /\
(forall a,history_cache_word ws bs a ->memory mid a=memory b a) /\
owns_kept (scan_high_arrays (history_cut arr) item) b mid /\
(forall p k,scan_high_arrays (history_cut arr) item p k ->
source_carry b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k
(fun c l=>c=p /\l=k)) /\
runtime_tables_owning mid bs tx msg fence first High /\
exists X,(forall p k,seed p k ->X p k) /\Reg mid X /\account_scan_workspace mid bs tx buf arr msg owns X /\
exists hp0 outer sources hp old fresh warm,
heap_ptr_at tailfin hp0 /\storage_iterator_directory tailfin tx hp0 outer sources /\
storage_iterator_rows tailfin hp0 sources(storage_iterator_segments sources) /\
(forall w q,live_cache en w q ->apart_from(storage_iterator_segments sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) /\
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) /\
runtime_lookup_layout tailfin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm /\
(forall row,List.In row sources ->table_bytes row=32 ->
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)((old++fresh)++warm))row) /\
storage_iterator_directory mid tx hp0 outer sources /\
((forall row,List.In row sources ->table_bytes row=32 ->w2n packet+96<=w2n(table_address row)) /\
source_carry b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence (w2n hp0-w2n fence)
(storage_iterator_segments sources) /\
message_warm_order mid msg /\
storage_iterator_rows mid hp0 sources(storage_iterator_segments sources) /\
storage_iterator_rows mid hp0 sources X) /\
scan_cache_data mid ws bs pl (history_cut arr) High item /\
(forall p k,High p k ->scan_band buf tx packet p k) /\
scan_high_at (history_cut arr) mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item /\
(88<=w2n pl ->(forall p k,High p k ->seed p k) ->
scan_payload_at (history_cut arr) mid mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources).
Proof.
intros owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands (ReadEntry & ZoneEntry) LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run Site High.
assert(AtBuild:forall w q,live_cache en w q ->live_cache b w q).
{ intros w q Q;exact(live_cache_same en b w q Q (f_equal (@memory_globals HostMemory.HostMemory)Frame)
(f_equal (@memaddrs 64 HostMemory.HostMemory)Frame)(f_equal (@be 64 HostMemory.HostMemory)Frame)). }
assert(Owner:receipt_cache_owner b bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ destruct Entry as(w & q & Gaps & Placed & Cache & Group).
exists w,q;exact(conj Gaps(conj(cache_placed_eq en b w bs Frame Placed)(conj(AtBuild w q Cache)
(runtime_tables_frame en b bs tx msg fence first _ Frame Group)))). }
pose proof(layout_same en b dir Frame ReadEntry)as Layout.
pose proof(zone_layout_same en b dir Frame ZoneEntry)as Zones.
pose proof(AtBuild ws item LiveEntry)as Live.
pose proof(history_buffer_high bs buf item arr ltac:(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;lia)
Order (proj2(Bands ws item LiveEntry)))as Slabs.
destruct(history_builder_words input ctxt s0 fuel out b ws bs pl rows n bo arr tx log buf fence first packet stop nib floor
D Root (reached_trans _ _ _ _ _ _ Sys Build) Nib Work ltac:(lia) Before Order (proj1 Ord) L)as(Range & Selected & Words).
assert(C:code en=guest_table)by exact(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ (reached_trans _ _ _ _ _ _ Root Sys)).
assert(Walk:forall p k (pieces:word 64->N->Prop),
(forall c l,pieces c l ->c=p /\l=k /\w2n buf+64<=w2n c) ->
source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces ->
(account_snapshot b mid bs tx /\storage_outer_snapshot b mid tx /\index_message_separation mid msg /\scan_table_descriptor_words b mid tx /\
(linked_block_index b bs ->linked_block_index mid bs) /\builder_rows_carry b bs bo arr tx buf lo mid /\
(forall a,contained_word tx 72 a ->memory mid a=memory b a) /\
(exists last ret,evaluate(storage_outer_tail,mid)=(Some(panSem.Return ret),last) /\state_frame final=state_frame last /\clock final=clock last) /\
Tables mid /\forall a,history_cache_word ws bs a ->memory mid a=memory b a) /\
source_carry b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ intros p k pieces Parts Seed.
destruct(window_handoff_interval reserve input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib
(history_cache_word ws bs) seed p k pieces D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
ltac:(intros c l J;destruct(Parts c l J)as(-> & -> & _);lia)
(fun c l J=>proj2(proj2(Parts c l J))) (fun _ _=>Warm) Seed Run)
as(y & Visit & (((AtMid & SepAt) & Desc & Keep) & Linked & _ & Next & Snapshot & StableB & CarryAt & TxAt) & _ & EndTail).
assert(y=mid)by exact(unique_incorporation_tail en y mid C (reached_trans _ _ _ _ _ _ Build Visit)(reached_trans _ _ _ _ _ _ Build Site)).
subst y;split;[do 9(split;[assumption|]);exact Keep|exact Next]. }
split.
{ intros p k Above Seed;refine(proj2(Walk p k _ _ Seed)).
intros c l (-> & ->);auto. }
assert(One:forall p k (pieces:word 64->N->Prop),
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ ps rs zs=>catalog_protected_region ps rs zs p k) ->
(forall c l,pieces c l ->c=p /\l=k /\scan_high_arrays (history_cut arr) item c l /\w2n buf+64<=w2n c) ->
(account_snapshot b mid bs tx /\storage_outer_snapshot b mid tx /\index_message_separation mid msg /\scan_table_descriptor_words b mid tx /\
(linked_block_index b bs ->linked_block_index mid bs) /\builder_rows_carry b bs bo arr tx buf lo mid /\
(forall a,contained_word tx 72 a ->memory mid a=memory b a) /\
(exists last ret,evaluate(storage_outer_tail,mid)=(Some(panSem.Return ret),last) /\state_frame final=state_frame last /\clock final=clock last) /\
Tables mid /\forall a,history_cache_word ws bs a ->memory mid a=memory b a) /\
source_carry b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ intros p k pieces Slab Parts.
assert(Empty:source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k (fun _ _=>False)).
{ split;[exact Slab|split].
- refine(runtime_subset b bs tx msg fence first _ _ (proj1 Slab) _);intros c l [H|[]];exact H.
- split;[intros c l a _ _;reflexivity|].
destruct Slab as(_ & hp & ps & rs & zs & old & fresh & index & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _ & Scratch & _).
intros top ix Ptr R N c l d j [Bad|Buf] Seg;[destruct Bad|].
assert(E:ix=index).
{ refine(reusable_address_unique b top hp ix index (fresh_instance_is_reusable b top ix R)
(fresh_instance_is_reusable b hp index Ready) _);rewrite Name in N;now injection N. }
subst ix;exact(Scratch c l d j Buf Seg). }
destruct(history_source_carry b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k _ ws item Empty Owner Layout Live)
as(_ & Rt & _ & Apart).
assert(Seed:source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ split;[exact Slab|split].
- refine(runtime_subset b bs tx msg fence first _ _ Rt _).
intros c l [O|J];[now left|right;right;exact(proj1(proj2(proj2(Parts c l J))))].
- split;[intros c l a _ _;reflexivity|].
intros h r H R Name c l d j [J|Buf] Seg;refine(Apart h r H R Name c l d j _ Seg).
+ left;right;exact(proj1(proj2(proj2(Parts c l J)))).
+ now right. }
refine(Walk p k pieces _ Seed).
intros c l J;destruct(Parts c l J)as(-> & -> & _ & Above);auto. }
assert(LowKeep:account_snapshot b mid bs tx /\storage_outer_snapshot b mid tx /\index_message_separation mid msg /\scan_table_descriptor_words b mid tx /\
(linked_block_index b bs ->linked_block_index mid bs) /\builder_rows_carry b bs bo arr tx buf lo mid /\
(forall a,contained_word tx 72 a ->memory mid a=memory b a) /\
(exists last ret,evaluate(storage_outer_tail,mid)=(Some(panSem.Return ret),last) /\state_frame final=state_frame last /\clock final=clock last) /\
Tables mid /\forall a,history_cache_word ws bs a ->memory mid a=memory b a).
{ destruct Init as(X & _ & (R & _) & _).
destruct R as(T & hp & ps & rs & zs & old & fresh & ix & Facts).
refine(proj1(One packet (w2n stop-w2n packet) (fun _ _=>False) _ ltac:(intros c l []))).
split;[exact T|exists hp,ps,rs,zs,old,fresh,ix].
destruct Facts as(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & ((Pkt & Heat) & _) & IX).
do 17(split;[assumption|]);exact(conj(conj(conj Pkt Heat)Pkt)IX).
}
destruct LowKeep as(StableB & Snapshot & SepAt & Desc & Linked & CarryAt & TxAt & EndTail & (Y & Ext & RegY & WorkY) & Keep).
do 9(split;[assumption|]).
assert(All:forall p k,scan_high_arrays (history_cut arr) item p k ->
source_carry b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k (fun c l=>c=p /\l=k)).
{ intros p k J;pose proof(Slabs p k J)as Above.
pose proof(cache_zone_buffers b dir ws item Zones Live p k (proj1 J))as Buff.
destruct Init as(X & _ & (R & _) & _).
assert(Span:88<=w2n p /\24<=k /\forall h,heap_ptr_at b h ->w2n p+k<=w2n h).
{ destruct Live as(h & H & _ & _ & BaseW & _ & _ & _ & Older & Ready).
pose proof(inner_segment_span b h item p k (fresh_instance_is_reusable b h item Ready)(proj1 J))as B.
unfold sourceBase in BaseW;split;[lia|split;[lia|]].
intros top Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;lia. }
pose proof(Qbz3.history_scan_region b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns p k ws item
(registered_scan_with_tables b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) Layout Live (proj1 J) Span Buff)as S.
refine(proj2(One p k (fun c l=>c=p /\l=k) S _)).
intros c l (-> & ->);auto. }
split.
- intros p k a J;exact(proj1(proj2(proj2(All p k J)))p k a(conj eq_refl eq_refl)).
- split;[exact All|].
destruct(collect_history_segments b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Y item High
(proj1 RegY) (fun p l Q=>proj1 Q) All)as(Runtime & Together).
split;[exact Runtime|exists Y;refine(conj Ext(conj RegY(conj WorkY _)))].
destruct Iterator as(h0 & outer & sources & hp & old & fresh & warm & SeedParts & Ptr & Dir & Rows & Peer & Floor & Pair & Look & Both).
pose proof(fun r I W=>proj2(Both r I W))as Sep.
exists h0,outer,sources,hp,old,fresh,warm.
refine(conj Ptr(conj Dir(conj Rows(conj Peer(conj Floor(conj Pair(conj Look(conj Sep _)))))))).
destruct(history_iterator_at_builder tailfin en b tx packet h0 outer sources Published Frame Dir Rows)as(DirB & RowsB).
pose proof(proj1(proj1 RegY))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsMid & _).
split;[exact(storage_iterator_directory_snapshot b mid tx h0 outer sources DirB Snapshot TsMid)|].
split.
{ pose proof(fun r I W=>proj1(Both r I W))as Above;split;[exact Above|].
assert(Packet:runtime_registered_packet b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)).
{ destruct Init as(X & _ & ((T & h & ps & rs & zs & os & fs & ix & Facts) & _) & _).
exists h,ps,rs,zs,os,fs,ix.
destruct Facts as(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & ((Pkt & _) & _) & IX).
do 17(split;[assumption|]);exact(conj Pkt IX). }
destruct(history_source_seed tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm h0 sources
SourcePub Look Rows Ptr Sep Above Size FitPacket Packet Limits Warm Frame)as(Inside & Seed).
pose proof SourcePub as((h & _ & _ & _ & H & _ & _ & _ & _ & MF & Fst & Limit & _) & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(window_handoff_sources reserve input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib
(history_cache_word ws bs) seed (w2n h0-w2n fence) (storage_iterator_segments sources)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
ltac:(intros c l J;destruct(Inside c l J);lia) Warm ltac:(lia) Seed Run)
as(y & Visit & (_ & _ & OrderMid & Next & _) & _).
assert(y=mid)by exact(unique_incorporation_tail en y mid C (reached_trans _ _ _ _ _ _ Build Visit)(reached_trans _ _ _ _ _ _ Build Site)).
subst y;refine(conj Next(conj OrderMid _)).
pose proof(proj1(proj2(proj2 Next)))as Saved.
specialize(RowsB ltac:(intros c l J;destruct(Inside c l J);unfold segment_apart;lia)).
split.
- exact(proj2(history_iterator_after_accounts b mid tx h0 outer sources _ DirB RowsB Snapshot TsMid (fun _ _ J=>J) Saved)).
- exact(proj2(history_iterator_after_accounts b mid tx h0 outer sources Y DirB RowsB Snapshot TsMid
(fun p k Part=>Ext p k(Included p k(proj2(SeedParts p k)(or_intror Part)))) Saved)). }
assert(PW:w2n pl+64<=w2n ws).
{ refine(history_world_floor input ctxt s0 fuel lower out pl builder_incorporation_call b ws item D U P Root _ PLName
(reached_trans _ _ _ _ _ _ Sys Build) Live).
pose proof(path_clock_bound _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Build)).
pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct Owner as(w & q & _ & Place & Cache & Group).
destruct(live_cache_unique b ws item w q Live Cache)as(-> & ->).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
destruct(history_scan_data b ws item bs arr tx packet ltac:(unfold sourceBase in Msg;unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;lia)
Order ltac:(lia) ltac:(lia) Live Place (proj1(Bands ws item LiveEntry)))as(Data & Out).
assert(MidData:scan_cache_data mid ws bs pl (history_cut arr) High item).
{ refine(history_builder_data b mid ws bs pl (history_cut arr) High item Live
(reached_domain _ _ _ _ Site)(Qqa.reached_byte_order _ _ _ _ Site) _ _
(history_data_payload b ws bs _ pl _ _ item PW Live Data)).
- intros p k a J;exact(proj1(proj2(proj2(All p k J)))p k a(conj eq_refl eq_refl)).
- intros a A1 A2;exact(Keep a(or_introl(conj A1 A2))). }
assert(Band:forall p k,High p k ->scan_band buf tx packet p k).
{ refine(scan_band_seed bs arr buf tx packet (history_cut arr) item _ (proj1(Bands ws item LiveEntry)) Slabs).
unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L.
rewrite history_cut_end by lia;lia. }
refine(conj MidData(conj Band _)).
assert(Narrow:named_storage_window mid dir buf tx High).
{ intros hp1 ix P1 G1 R1 c len S1.
destruct(proj1(proj2 RegY) hp1 ix P1 G1 R1 c len S1)as(A1 & B1 & C1 & D1).
exact(conj A1(conj B1(conj C1(fun p k J=>D1 p k(HighSubset p k J))))). }
pose proof(scan_high_from_window b mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(history_cut arr) Y sources item All Narrow
(fun p k J q len S=>Peer ws item LiveEntry q len p k S(proj1 J)) Runtime Together)as Ready.
split;[exact Ready|].
intros PlLow SeedHigh.
refine(scan_payload_at_entry (history_cut arr) mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
Y sources ws item PlLow _ (fun p k J=>Ext p k(SeedHigh p k J)) MidData Band Ready).
pose proof Live as(_ & _ & _ & _ & _ & Name & _).
pose proof(path_code _ _ C _ _ Build)as Cb0.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) builder_incorporation_call b _ _ Cb0 eq_refl Site)).
exact Name.
Qed.

Definition history_account_scan input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin(seed:word 64->N->Prop) :=
history_account_scan_over input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin seed (scan_high_arrays (history_cut arr) item) seed
(fun _ _ J=>J)(fun _ _ J=>J).
End Qxs.

Module QPF.
Import QYD.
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
Import Qbj Qby Qd4 QY QT Qah QU QZ QcX QQ QqH Qai QJ Qac QMi QN Qam Qar QG Qh5 QaP5 Q8N Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qsf QcBO Qh6 QcA Qq9 Q8F.

Import QauV Qj5 Q1l QrE QiB.

Definition prior_boundary (z sys:S) bs (h:word 64) :=
exists bound dir,prior_frontier z bs dir bound /\w2n bound<=w2n h /\
history_reads_within sys dir (heap_reads bound).

Lemma boundary_reads_same (s t:S)dir bound:
state_frame t=state_frame s ->history_reads_within s dir (heap_reads bound) ->
history_reads_within t dir (heap_reads bound).
Proof.
intros Frame (hp & ps & rs & zs & D & Keep).
exists hp,ps,rs,zs;split;[exact(catalog_directory_same_frame s t hp dir ps rs zs Frame D)|].
change(catalog_reads_within (state_frame t) hp dir ps rs zs (heap_reads bound)).
rewrite Frame;exact Keep.
Qed.

 
Definition history_handoff (t:S) bs arr :=
exists ws item (z:S) h rows peers oldOwn oldTx (packet:word 64),
live_cache t ws item /\
top_state z h oldOwn bs oldTx arr rows peers /\
oldOwn (n2w 88:word 64)(w2n bs+80-88) /\oldOwn packet 96 /\
(forall b k,upper_cache bs item b k ->oldOwn b k) /\
(merge_target_floor z bs arr /\prior_boundary z t bs h /\(forall later:word 64,w2n h<=w2n later ->prior_block_inners z h bs later rows peers)) /\
(forall hp,heap_ptr_at t hp ->w2n h<=w2n hp) /\
w2n bs+80<=w2n packet /\memaddrs t=memaddrs z /\be t=be z /\
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory t a=memory z a).

Lemma history_handoff_same (s t:S) bs arr:
state_frame t=state_frame s ->history_handoff s bs arr ->history_handoff t bs arr.
Proof.
intros Frame (ws & item & z & h & rows & peers & oldOwn & oldTx & packet &
Live & Top & Prefix & Packet & More & (Old & (bound & dir & Front & Small & Reads) & Prior) & Floor & Low & Dom & Byte & Keep).
exists ws,item,z,h,rows,peers,oldOwn,oldTx,packet.
assert(Updated:prior_boundary z t bs h).
{ exists bound,dir;exact(conj Front(conj Small(boundary_reads_same s t dir bound Frame Reads))). }
refine(conj _(conj Top(conj Prefix(conj Packet(conj More(conj (conj Old(conj Updated Prior))(conj _(conj Low(conj _(conj _ _)))))))))).
- change(live_cache(state_frame t)ws item);now rewrite Frame.
- intros hp Ptr;apply Floor;change(heap_ptr_at(state_frame t)hp)in Ptr;now rewrite Frame in Ptr.
- exact(eq_trans(f_equal (@memaddrs 64 HostMemory.HostMemory)Frame)Dom).
- exact(eq_trans(f_equal (@be 64 HostMemory.HostMemory)Frame)Byte).
- intros a B N;exact(eq_trans(f_equal(fun x=>memory x a)Frame)(Keep a B N)).
Qed.

Theorem mark_history_handoff (start s t:S)lower packet hp rv bs arr ws item:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->heap_ptr_at s hp ->valid_heap_mark hp ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs+80<=w2n packet ->live_cache s ws item ->live_cache t ws item ->
(forall dir bound,history_reads_within s dir (heap_reads bound) ->
history_reads_within t dir (heap_reads bound)) ->
packet_cache_registry s bs arr packet ->history_handoff t bs arr.
Proof.
intros M Base U P Site Name Ptr Valid Run Cut Low Old New Transfer (w & q & Before & Packet).
destruct(live_cache_unique s ws item w q Old Before)as(-> & ->).
destruct Packet as(z & h & rows & peers & oldOwn & oldTx & Frame & Top & Prefix & Packet & More & Late & Prior).
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Name Ptr Valid Run Cut)
as(stop & Ht & Al & Span & Dom & Byte & _ & Write).
pose proof(proj1 Top)as Hz.
change(heap_ptr_at(state_frame s)hp)in Ptr;rewrite Frame in Ptr;change(heap_ptr_at z hp)in Ptr.
unfold heap_ptr_at in Ptr,Hz;rewrite Hz in Ptr;injection Ptr as <-.
exists ws,item,z,h,rows,peers,oldOwn,oldTx,packet.
assert(Updated:prior_boundary z t bs h).
{ destruct(proj2 Late)as(bound & dir & Front & Limit).
exists bound,dir;exact(conj Front(conj (Limit h Hz)
(Transfer dir bound (boundary_reads_same z s dir bound Frame (proj1 Front))))). }
refine(conj New(conj Top(conj Prefix(conj Packet(conj More(conj (conj Late(conj Updated Prior))(conj _(conj Low(conj _(conj _ _)))))))))).
- intros x Hx;unfold heap_ptr_at in Ht,Hx;rewrite Ht in Hx;injection Hx as <-;lia.
- exact(eq_trans Dom(f_equal (@memaddrs 64 HostMemory.HostMemory)Frame)).
- exact(eq_trans Byte(f_equal (@be 64 HostMemory.HostMemory)Frame)).
- intros a B N;exact(eq_trans(Write a B N)(f_equal(fun x=>memory x a)Frame)).
Qed.
End QPF.

Module Qbz4.
Import QaIN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmb Qq9 Qby Qrn QU QQ QJ QxR QaQ QN Qam Qar QG Qat6 Qh5 Qab8 Qad QaX Qae Qdn.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Theorem scan_data_alloc_at {F}(initial s t:state 64 F)hp buf ret bs cut ix ws pl X item:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial (index_record_alloc true) s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n hp ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n buf ->w2n buf+64<=w2n hp ->
(forall p k,scan_high_arrays cut item p k ->segment_apart buf 64 p k) ->
aligned 3 buf ->has_word s(strlit "kb")buf ->
scan_cache_data s ws bs pl cut X item ->witness_storage_cache s hp ws item ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
table_bytes ix=60 ->instance_ready s hp ix ->
(forall b len,instance_segments ix b len ->w2n bs<=w2n b /\ segment_apart buf 64 b len) ->
apart_from(instance_segments ix)item ->
evaluate(index_record_alloc true,s)=(Some(panSem.Return ret),t) ->
scan_cache_data t ws bs pl cut X item /\ (forall top,heap_ptr_at t top ->w2n hp<=w2n top).
Proof.
intros M Base Root H Al Limit Low L PL B T Clear Align K Data Cache Named Size Live Floor Gap Run.
set(Z:=fun (b:word 64) len=>(b=n2w 88 /\len=w2n bs-88) \/scan_high_arrays cut item b len).
assert(Valid:forall b n,Z b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [(-> & ->)|(J & _)];[change(w2n(n2w 88:word 64))with 88;lia|].
destruct Cache as(_ & _ & _ & _ & Start & _ & Str & R).
exact(table_contents_segments s hp _ _ _ _ R Start Str b n J). }
assert(Work:forall b n,Z b n ->segment_apart b n buf 64).
{ intros b n [(-> & ->)|J];[left;change(w2n(n2w 88:word 64))with 88;lia|].
destruct(Clear b n J);[now right|now left]. }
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
assert(Dz:scan_cache_data s ws bs pl cut Z item).
{ refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Ready(conj Loc _))))))).
intros b len J;now right. }
destruct(scan_cache_data_kept s t ws bs pl cut Z item L D Byte Keep Early Dz)
as(_ & New & S1 & _ & _ & R1 & _).
exact(conj PW(conj New(conj S1(conj Width(conj Older(conj R1(conj Loc High))))))).
Qed.

Lemma scan_data_scratch_at {F}(s t:state 64 F)ws bs pl cut X item buf:
88<=w2n pl ->w2n bs<=w2n buf ->(forall p k,scan_high_arrays cut item p k ->segment_apart buf 64 p k) ->
scan_cache_data s ws bs pl cut X item ->cache_scratch_frame buf s t ->
scan_cache_data t ws bs pl cut X item.
Proof.
intros L A B Data (Dom & Byte & Words).
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & High).
refine(scan_data_extend t ws bs pl cut (scan_high_arrays cut item) X item _ (fun b len J _=>High b len J)).
refine(scan_cache_data_kept s t ws bs pl cut _ item L Dom Byte _ _
(scan_data_extend s ws bs pl cut X (scan_high_arrays cut item) item Data(fun b len J _=>J))).
- intros b len a J C;specialize(B b len J);apply Words;unfold segment_apart in B;unfold contained_word in C;lia.
- intros a _ E;apply Words;left;lia.
Qed.
End Qbz4.

Module QaIU.
Import Qdu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qkz QczS QbHD Qbzn QaBk Q8F Qby Qas QQm Qbl Qto Qhy Qhu QOQ QaQ Qam Qar Qth Qab8 Qad QaX.
Open Scope N_scope.
Import alignment.

Import QbfT Qq9 Qayj Q6o Qmb QY5 QbK Qpp.

Definition scan_reservation_over {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) st item (Y:word 64->N->Prop):=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let both:=fun b len=>owns b len \/Y b len in
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) /\table_bytes st=60 /\
(forall h,heap_ptr_at s h ->instance_ready s h st) /\
cache_locations pl bs cut item /\apart_from(instance_segments st)item /\
(forall p k,Y p k ->w2n arr+128<=w2n p /\segment_apart tx 72 p k /\segment_apart msg 176 p k /\segment_apart buf 64 p k) /\
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun h ps rs zs=>(forall p k,Y p k ->catalog_protected_region ps rs zs p k) /\
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s h ix ->apart_from Y ix).

Definition scan_reservation_at {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) st item:=
scan_reservation_over cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
(reserved_pieces cut st item).

Theorem scan_reservation_from_cut {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources ws item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
w2n msg+176<=w2n packet ->w2n bs<w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
storage_index_protected s bs tx buf arr ->warm_index_gap s msg ->
scan_cache_data s ws bs pl cut X item ->
(forall p k,scan_high_arrays cut item p k ->scan_band buf tx packet p k) ->
scan_high_at cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
exists st,scan_reservation_at cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item.
Proof.
intros owns Fit A B T (Base & _ & (Pair & _) & _) Prot Warm
(_ & _ & _ & _ & _ & _ & Loc & _) Band (Peer & Cache & Group).
set(High:=scan_high_arrays cut item).
assert(Gap:forall h st,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s h st ->w2n arr+128<=w2n(table_address st) ->apart_from(instance_segments st)item).
{ intros h st Ptr N Ready Low b len p k S J.
destruct(Loc p k J)as[(_ & Stop)|Upper].
- pose proof(ready_segments_above s h st Ready b len S);right;lia.
- apply(proj1(Peer p k(conj J Upper))b len);right;exists h,st;auto. }
assert(Index:forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->apart_from High ix).
{ intros h ix Ptr N Ready p k b len J I.
destruct(proj2(Peer p k J)h ix Ptr N Ready b len I);[now right|now left]. }
destruct Group as(Runtime & h & ps & rs & zs & os & fs & ix & H & D & Bl & Tr & G & Strong & Sep & Name & Width & Lo & R & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat & (_ & st & Named & Size & Live & Cover) & Far) & Last).
destruct(Prot h os fs st H Bl Tr (fun q I=>proj1(proj1 G q I)) Named Live)as(Low & Away & Buf).
destruct(Warm h st H Named Live)as(Msg & Rows).
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & _).
exists st;refine(conj Named(conj Size(conj _ (conj Loc(conj(Gap h st H Named Live Low)(conj _ _)))))).
- intros hp P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact Live.
- intros p k [J|J].
2:{ destruct(scan_band_clear buf tx msg packet p k ltac:(lia) Fit (Band p k J))as(Tx & Message & Buffer & _).
split;[pose proof(proj1(Band p k J));lia|exact(conj Tx(conj Message Buffer))]. }
pose proof(ready_segments_above s h st Live p k J).
split;[lia|split;[exact(Away tx 72 p k(or_intror(or_introl(conj eq_refl eq_refl)))J)|]].
exact(conj(Msg p k J)(Buf buf 64 p k(conj eq_refl eq_refl)J)).
- split.
+ assert(Ext:runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/instance_segments st b n)).
{ refine(runtime_tables_extend s bs tx msg fence first owns(instance_segments st)Runtime _ _).
* intros hp old fresh warm P Block Tx W Group q I.
assert(hp=h)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst hp.
apply apart_instances;pose proof(proj1(proj1 Group q I))as Q.
apply in_app_or in I as[J|J];[|exact(Rows warm q W J Q)].
destruct(Prot h old fresh st H Block Tx (fun r L=>proj1(proj1 Group r(in_or_app _ _ _(or_introl L)))) Named Live)as(_ & Peers & _).
intros b len p k S;apply(Peers b len p k);right;right;exists q;auto.
* intros b len I;destruct Live as(BaseSt & _ & Str & C);pose proof(table_contents_segments s h _ _ _ _ C BaseSt Str b len I).
split;[lia|split;[lia|intros hp P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;lia]]. }
refine(runtime_table_restriction s bs tx msg fence first _ _ _ (combine_runtime_regions s bs tx msg fence first _ High Ext Cache)).
intros b len [I|[I|I]];[left;now left|left;now right|now right].
+ exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
* intros p k [J|J];[exact(Cover p k J)|exact(Far p k J)].
* intros q N S p k b len [J|J] I;[|exact(Index h q H N S p k b len J I)].
pose proof(Pair h q st H N Named S Live b len p k I J);unfold segment_apart in *;lia.
Qed.
End QaIU.

Module Qbs6.
Import QaIU Qayj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qmb Qq9 QY5 Qby Qas Qdu Qbl Qapf Qto Qvh Qhy QaQ Qam Qar Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qbkq QKP Qiz QF1 Qpp QaJ1 QBS QuA.

Import QaBk QbK QbW.

 
Lemma reservation_high_post_at {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64) X sources item st:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
scan_reservation_at cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
(forall p k,scan_high_arrays cut item p k ->forall q l,storage_iterator_segments sources q l ->segment_apart q l p k) ->
scan_high_at cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns (Reg & _) (Name & _ & Ready & _ & Apart & _ & Rt & hp & parts & records & zones & old & fresh & index &
H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & P & Q & R & (Heat & Protect & Ix) & IX) Peer.
split.
- intros p k High;split.
+ intros q l [S|(h & r & Ptr & N0 & Rd & Seg)];[exact(Peer p k High q l S)|].
rewrite Name in N0;injection N0 as Eq.
assert(r=st)by(exact(reusable_address_unique s h h r st(fresh_instance_is_reusable s h r Rd)
(fresh_instance_is_reusable s h st(Ready h Ptr))(eq_sym Eq))).
subst r;exact(Apart q l p k Seg(proj1 High)).
+ intros h r Ptr N0 Rd q l S.
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ix r N0 Rd p k q l(or_intror High)S);[now right|now left].
- split.
+ exact(runtime_subset s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+ apply(common_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _ Reg).
split;[exact(proj1 Reg)|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact IX].
intros p k High;exact(Protect p k(or_intror High)).
Qed.
End Qbs6.

Module Qbs7.
Import Qh5.
Import QaIU QbfS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw QaBk QczQ Qa3 QcbM QH0 Qas QY QT Qah QU Qbl QZ Qve QQ Qbd Qam Qar Qj3 Qasn QaJ Qad QaX.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).

Theorem scan_reservation_scratch_over {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item (pieces:word 64->N->Prop):
(forall p k,reserved_pieces cut st item p k ->pieces p k) ->mapped s ->
scan_reservation_over cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
scan_reservation_over cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces.
Proof.
intros Incl M (Named & Size & Live & Loc & Gap & Order & Both) Early Late Gl Dom Byte Words.
set(base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=apart_from pieces).
assert(Buf:both buf 64).
{ left;left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(registered_scratch_pieces s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid
M Both Early Late Buf Gl Dom Byte Words)as(Rt & Rest).
refine(conj _ (conj Size(conj _ (conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- now rewrite Gl.
- intros h H;unfold heap_ptr_at in H;rewrite Gl in H.
destruct(Live h H)as(Base & W & Wide & R);refine(conj Base(conj W(conj Wide _))).
refine(table_contents_frame s t h h _ _ _ (table_lanes st)_ R(N.le_refl _) W eq_refl Dom Byte _).
intros b len a J [L U];apply Words;destruct(Order b len(Incl b len(or_introl J)))as(_ & _ & _ & Of);unfold segment_apart in Of;lia.
Qed.





Lemma scan_words_scratch_at {F}(s t:state 64 F)(bs cut buf:word 64)item:
w2n bs<=w2n buf ->(forall b len,instance_segments item b len ->w2n cut+176<=w2n b ->segment_apart buf 64 b len) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
scan_words s t bs cut item.
Proof.
intros A B G D E Keep;refine(conj D(conj E(conj _ (conj _ _)))).
- intros;apply Keep;lia.
- intros b len a Seg L C;specialize(B b len Seg L);apply Keep;unfold contained_word in C;unfold segment_apart in B;lia.
- intros h top P Q;unfold heap_ptr_at in *;rewrite G,P in Q;now injection Q as <-.
Qed.

Theorem scan_reservation_set_over {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item tab aw key ret (pieces:word 64->N->Prop):
(forall p k,reserved_pieces cut st item p k ->pieces p k) ->mapped s ->
scan_reservation_over cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces ->
gas_cell s bs 72=Word tab ->gas_cell s tx 32=Word aw ->indexed_row_key s aw key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")(n2w 1) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
scan_reservation_over cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces /\
scan_words s t bs cut item /\owns_kept pieces s t.
Proof.
intros Incl M (Named & Size & Live & Loc & Gap & Order & Both) D S I Tk K V Run.
set(base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=apart_from pieces).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
assert(Q:block_set_query s tx account_index_table both key).
{ right;exists (Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(registered_block_query_set_frame s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table tab key(n2w 1)ret both pieces avoid
(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt & Rest) & Keep).
split.
2:{ split;[|intros p k a J C;exact(Keep p k a(or_intror J)C)].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(conj Dom(conj Byte(conj _ (conj _ _)))).
- intros a L U;apply(Keep (n2w 88)(w2n bs+80-88)a).
+ left;left;left;left;do 5 right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- intros b len a J H;exact(Keep b len a(or_intror(Incl b len(or_intror(conj J H))))).
- intros h top P Qtop;pose proof(proj1 Both)as(h0 & _ & _ & _ & Ptr & A & Lim & _).
assert(h0=h)by(unfold heap_ptr_at in P,Ptr;rewrite P in Ptr;now injection Ptr);subst h0.
destruct(setter_layout_globals s t h ret M P A Lim Run)as(_ & u & Pu & _ & Grow & _).
unfold heap_ptr_at in Qtop,Pu;rewrite Qtop in Pu;now injection Pu as <-. }
refine(conj _ (conj Size(conj _ (conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(function_body guestFn_htab_set,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact Named.
- intros top Pt;pose proof(proj1 Both)as(h & _ & _ & _ & Ptr & A & Lim & _).
destruct(setter_layout_globals s t h ret M Ptr A Lim Run)as(_ & h0 & P & _ & Grow & Cap).
assert(h0=top)by(unfold heap_ptr_at in P,Pt;rewrite Pt in P;now injection P);subst h0.
destruct(Live h Ptr)as(Base & W & Wide & R);refine(conj Base(conj W(conj Wide _))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(table_contents_frame s t h top _ _ _ (table_lanes st)_ R Grow W eq_refl Dom Byte _).
intros b len a J WordAt;exact(Keep b len a(or_intror(Incl b len(or_introl J)))WordAt).
Qed.
End Qbs7.

Module Qb5b.
Import Qh5 QaBk.
Import QaIU Qbs7.
Import Qad.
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
Import Qaw QcA QbWv Qas QT Qah QU Qbl Qaiw QQ QFZ Qab QRI QJ Qac QMT QdI Qam Qa9 Qlf QbVW Qdn.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Parameters.


Import QcbK QcbL QUG Qd4 Qbd QZ ProtectedGlobal QaJS.

Import Qcmn Qcmo Qbsq QjZ Qbe Qa3 QY Qar.
Import QbfS QaBk QczR Qrn Qhu QaQ.
Theorem reserved_mark_path_over {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item (pieces:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Reserve:=fun u=>scan_reservation_over cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces in
let Cache:=fun u=>Reserve u /\scan_words s u bs cut item /\owns_kept pieces s u in
(forall p k,reserved_pieces cut st item p k ->pieces p k) ->mapped s ->has_word s(strlit "addr")addr ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
indexed_transaction_address s tx addr ->Reserve s ->
reached index_body s after_storage_mark y ->Cache y.
Proof.
intros owns Reserve Cache Incl M Key KB Before After Ix R0 At.
assert(Ptr:forall u,Reserve u ->exists h,heap_ptr_at u h).
{ intros u (_ & _ & _ & _ & _ & _ & _ & h & _ & _ & _ & _ & _ & _ & H & _);eauto. }
assert(High:forall b len,instance_segments item b len ->w2n cut+176<=w2n b ->segment_apart buf 64 b len).
{ destruct R0 as(_ & _ & _ & _ & _ & Order & _).
intros b len S L;exact(proj2(proj2(proj2(Order b len(Incl b len(or_intror(conj S L))))))). }
assert(C:Cache s).
{ split;[exact R0|split;[|intros p k a J C0;reflexivity];exact(scan_words_scratch_at s s bs cut buf item ltac:(lia) High eq_refl eq_refl eq_refl (fun _ _=>eq_refl))]. }
assert(Scratch:forall a b,mapped a ->Cache a ->globals b=globals a ->memaddrs b=memaddrs a ->be b=be a ->
(forall z,w2n z+8<=w2n buf \/w2n buf+64<=w2n z ->memory b z=memory a z) ->Cache b).
{ intros a b Ma (Ra & Wa & Ka) G D B W;split.
- exact(scan_reservation_scratch_over cut a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces Incl Ma Ra Before After G D B W).
- split.
2:{ intros p k z J C0;rewrite <- (Ka p k z J C0);apply W.
destruct Ra as(_ & _ & _ & _ & _ & Order & _).
destruct(Order p k J)as(_ & _ & _ & Apart).
unfold segment_apart in Apart;unfold contained_word in C0;lia. }
exact(scan_words_trans s a b bs cut item (Ptr a Ra)Wa(scan_words_scratch_at a b bs cut buf item ltac:(lia) High G D B W)). }
assert(Frame:forall a b,mapped a ->state_frame b=state_frame a ->Cache a ->Cache b).
{ intros a b Ma E Ca;exact(Scratch a b Ma Ca (f_equal (@globals 64 F) E)(f_equal (@memaddrs 64 F) E)(f_equal (@be 64 F) E)
(fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(scan_mark_origin s y addr(proj1 M)Key At)as(x & en & fin & rv & L & Entry & Addr & Run & Exit).
assert(Base:forall u,Cache u ->runtime_tables_owning u bs tx msg fence first owns).
{ intros u ((_ & _ & _ & _ & _ & _ & R & _) & _).
exact(runtime_table_restriction u bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)R). }
pose(P:=fun u=>mapped u /\indexed_transaction_address u tx addr /\Cache u).
assert(Px:P x).
{ refine(scan_key_prefix s x buf P M KB _ _ (conj M(conj Ix C)) L).
- intros a b E (Ma & Ia & Ca).
refine(conj _ (conj(indexed_transaction_address_frame a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(state_frame b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev (_ & Ia & Ca).
destruct(builder_key_piece_frame a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc & Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
pose proof(scratch_keeps_indexed_transaction_address a b bs tx msg fence first owns buf addr (Base a Ca) Buf After Ia D Words)as Ib.
refine(conj Loc(conj(mapped_preserved _ _ _ _ Ev Ma)(conj Ib
(Scratch a b Ma Ca _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ a b _ (proj1 Ma) Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx & I & Cached).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin y (mapped_preserved _ _ _ _ Run Me) Exit).
pose proof(Base en Ce)as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member en bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark en fin bs (table_address q) rv (proj1 Me) Bs Slot Run)as(u & z & ret & key & Eu & Ez & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Eu;exact Me).
apply(Frame z fin (mapped_preserved _ _ _ _ Body Mu) Ez).
destruct(indexed_transaction_address_frame x u tx addr(eq_trans Eu Entry)I)as(aw & Cell & Index).
assert(D:gas_cell u bs 72=Word(table_address q))by(change(gas_cell(state_frame u)bs 72=Word(table_address q));rewrite Eu;exact(proj2 Slot)).
destruct(Frame en u Me Eu Ce)as(Ru & Wu & Ku).
destruct(scan_reservation_set_over cut u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item (table_address q) aw addr ret
pieces Incl Mu Ru D Cell Index T K V Body)as(Rz & Wz & Kz).
refine(conj Rz(conj(scan_words_trans s u z bs cut item (Ptr u Ru)Wu Wz)_)).
intros p k a J C0;exact(eq_trans(Kz p k a J C0)(Ku p k a J C0)).
Qed.

Theorem reserved_mark_path_at {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Reserve:=fun u=>scan_reservation_at cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in
let Cache:=fun u=>Reserve u /\scan_words s u bs cut item in
mapped s ->has_word s(strlit "addr")addr ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
indexed_transaction_address s tx addr ->Reserve s ->
reached index_body s after_storage_mark y ->Cache y.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
destruct(reserved_mark_path_over cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item
_ (fun _ _ J=>J) M Key KB Before After Ix R0 At)as(R & W & _).
exact(conj R W).
Qed.
End Qb5b.

Module Qbz5.
Import Qh5 Qb5b.
Import QaIU Qbs7.
Import Qad.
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
Import Qaw QcA QbWv Qas QT Qah QU Qbl Qaiw QQ QFZ Qab QRI QJ Qac QMT QdI Qam Qa9 Qlf QbVW Qdn.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Parameters.


Import QcbK QcbL QUG Qd4 Qbd QZ ProtectedGlobal QaJS.

Import Qcmn Qcmo Qbsq QjZ Qbe Qa3 QY Qar.
Import QbfS QaBk QczR Qrn Qhu QaQ.
Theorem reserved_scan_path_over {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item (pieces:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Reserve:=fun u=>scan_reservation_over cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces in
let Cache:=fun u=>Reserve u /\scan_words s u bs cut item /\owns_kept pieces s u in
(forall p k,reserved_pieces cut st item p k ->pieces p k) ->mapped s ->has_word s(strlit "addr")addr ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
indexed_transaction_address s tx addr ->Reserve s ->
reached index_body s (index_record_alloc true)y ->
Cache y \/ exists before last v,reached index_body s after_storage_mark before /\Cache before /\
evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) /\state_frame y=state_frame last.
Proof.
intros owns Reserve Cache Incl M Key KB Before After Ix R0 At.
destruct(scan_allocation_cases s y addr(proj1 M)Key At)as(x & L & Cases).
destruct Cases as[E|(en & fin & before & last & rv & v & Entry & Addr & Run & Exit & At0 & Ev & E)].
2:{ right;exists before,last,v;refine(conj At0(conj _ (conj Ev E))).
exact(reserved_mark_path_over cut s before bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item
pieces Incl M Key KB Before After Ix R0 At0). }
left.
pose(P:=fun u:state 64 F=>globals u=globals s /\memaddrs u=memaddrs s /\be u=be s /\
forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory u a=memory s a).
assert(Py:P y).
{ change(P(state_frame y));rewrite E;change(P x).
refine(scan_key_prefix s x buf P M KB _ _ _ L).
- intros a b Frame Pa;change(P(state_frame b));rewrite Frame;exact Pa.
- intros p a b Piece Ma K Ev (G & D & B & W).
destruct(builder_key_piece_frame a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc & Words).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
refine(conj Loc(conj _ (conj(eq_trans Dom D)(conj(eq_trans Byte B)_)))).
+ rewrite <- G;apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ a b _ (proj1 Ma) Ev).
destruct Piece as[->|[->| ->]];reflexivity.
+ intros z J;exact(eq_trans(Words z J)(W z J)).
- unfold P;repeat split;intros;reflexivity. }
destruct Py as(G & D & B & W).
split;[exact(scan_reservation_scratch_over cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item pieces Incl M R0 Before After G D B W)|].
destruct R0 as(_ & _ & _ & _ & _ & Order & _).
split.
- refine(scan_words_scratch_at s y bs cut buf item ltac:(lia) _ G D B W).
intros p k S L0;exact(proj2(proj2(proj2(Order p k(Incl p k(or_intror(conj S L0))))))).
- intros p k z J C;apply W;destruct(Order p k J)as(_ & _ & _ & Apart).
unfold segment_apart in Apart;unfold contained_word in C;lia.
Qed.

Theorem reserved_scan_path_at {F}(cut:word 64)(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Reserve:=fun u=>scan_reservation_at cut u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in
let Cache:=fun u=>Reserve u /\scan_words s u bs cut item in
mapped s ->has_word s(strlit "addr")addr ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
indexed_transaction_address s tx addr ->Reserve s ->
reached index_body s (index_record_alloc true)y ->
Cache y \/ exists before last v,reached index_body s after_storage_mark before /\Cache before /\
evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) /\state_frame y=state_frame last.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
destruct(reserved_scan_path_over cut s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item
_ (fun _ _ J=>J) M Key KB Before After Ix R0 At)as[(R & W & _)|(u & z & v & A & (R & W & _) & Run & E)].
- left;exact(conj R W).
- right;exists u,z,v;exact(conj A(conj(conj R W)(conj Run E))).
Qed.
End Qbz5.

Module QaZN.
Import QaIU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qa15 Q8F Qby Qas Qds Qdu Qdf Qbl QbK Qhy Qhu QkL Qbi Qam Qar Qh5 Qab8 Qad QbW.
Open Scope N_scope.
Import alignment.

Import QaBk Qa3k QxR.
Theorem reserved_scan_reads_for {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item (Y:word 64->N->Prop):
(forall p k,reserved_pieces cut st item p k ->Y p k) ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s h ->
scan_reservation_over cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
scan_region_property s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(fun X=>registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(reserve_reads s dir X Y) /\storage_index_live s h buf X /\apart_from X item /\apart_from(instance_segments st)item).
Proof.
intros Subset L PL B O A K F0 H (Named & Size & Live & Loc & Gap & Order & Runtime & hp & parts & records & zones & old & fresh & index &
Ptr & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Shield & Clear) & Last).
assert(hp=h)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
intros owns.
pose proof(runtime_table_restriction s bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)Runtime)as Base.
split;[exact Base|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R.
pose proof Runtime as(top & os & fs & ws & P & _ & _ & Bt & Tf & Fm & _ & _ & _ & _ & Block & Tx & Warm & Gr & _).
assert(top=h)by(unfold heap_ptr_at in P,H;rewrite H in P;now injection P);subst top.
set(X:=scan_read_regions s h bs tx msg pl bo owns dir parts records zones ix).
split.
{ split;[exact Runtime|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros b len C;do 5 right;left;exact C|exact(conj Shield Clear)]. }
assert(Disjoint:forall b len p k,X b len ->Y p k ->segment_apart b len p k).
{ intros b len p k C J;destruct(Order p k J)as(Low & Tx0 & Msg & Buf).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo & ff & ww & q & B0 & T0 & W0 & Gr0 & InQ & S)]]]]]]].
1-5:unfold segment_apart in *;lia.
- destruct(Shield p k J)as(Cov & Rec & Lists).
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(catalog_pieces_apart s h dir parts records zones p k Cat Cov Rec Lists b len D);unfold segment_apart in *;lia.
- pose proof(Clear ix N R p k b len J I);unfold segment_apart in *;lia.
- assert(oo=os)by(apply(reusable_bound_rows_agree s h h bs _ _ _ B0 Block);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(reusable_bound_rows_agree s h h tx _ _ _ T0 Tx);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws)by(apply(reusable_bound_rows_agree s h h msg _ _ _ W0 Warm);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(proj2(proj1 Gr q InQ)p k b len(or_intror J)S);unfold segment_apart in *;lia. }
split;[|split;[|exact Gap]].
- exists st;refine(conj Named(conj Size(conj(Live h H)_))).
intros b len p k [C|(-> & ->)] Seg;[exact(Disjoint b len p k C(Subset p k(or_introl Seg)))|exact(proj2(proj2(proj2(Order p k(Subset p k(or_introl Seg)))))) ].
- intros b len p k C Seg;destruct(Loc p k Seg)as[(StartP & EndP)|High].
+ assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
assert(index=ix)by(apply(reusable_address_unique s h h index ix(fresh_instance_is_reusable s h index Ready)(fresh_instance_is_reusable s h ix R));rewrite N in Name;now injection Name).
subst ix.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo & ff & ww & q & B0 & T0 & W0 & Gr0 & InQ & S)]]]]]]].
1-5:unfold segment_apart;lia.
* pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(catalog_read_piece_floor s h dir parts records zones floor Cat Floor b len D);right;lia.
* pose proof(ready_segments_above s h index R b len I);right;lia.
* pose proof(proj2(proj1 Gr0 q InQ)_ _ b len Q S)as Away.
destruct(proj1(proj1 Gr0 q InQ))as(Bq & _ & Wq & Rq).
pose proof(reusable_table_contents_segments s h _ _ _ _ Rq Bq Wq b len S).
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Away;lia.
+ exact(Disjoint b len p k C(Subset p k(or_intror(conj Seg High)))).
Qed.

Theorem reserved_scan_reads_at {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s h ->
scan_reservation_at cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Y:=reserved_pieces cut st item in
scan_region_property s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(fun X=>registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(reserve_reads s dir X Y) /\storage_index_live s h buf X /\apart_from X item /\apart_from(instance_segments st)item).
Proof.
exact(reserved_scan_reads_for cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item (reserved_pieces cut st item)(fun _ _ J=>J)).
Qed.

Lemma reserve_read_pack_for {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item (Y:word 64->N->Prop):
(forall p k,reserved_pieces cut st item p k ->Y p k) ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s h ->
scan_reservation_over cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y ->
exists X,registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(reserve_reads s dir X Y) /\
storage_index_live s h buf X /\apart_from X item /\
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\w2n pl<=w2n b /\segment_apart b len buf 64) /\
covers_runtime_lookup s bs tx msg owns X /\
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b n,instance_segments ix b n ->X b n).
Proof.
intros Subset owns L PL B O A K F0 H R.
destruct(scan_region_frame s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K F0 H
(reserved_scan_reads_for cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y Subset L PL B O A K F0 H R))
as(X & (Reg & Live & Gap & _) & Bounds & Cover & _ & Ic & _).
exists X;exact(conj Reg(conj Live(conj Gap(conj Bounds(conj Cover Ic))))).
Qed.
End QaZN.

Module Qb5c.
Import Qq9.
Import Qhy.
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
Import QkH Q8F Qa3 Qby Qas QY Qapf QbK QfS QkL Q1R Q4Y Qam Qar Qaz Qbpq Qa3g QaJ.
Import QaIU Qayj Qbs6 QAk Q6o Qad QaQ.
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
Import Qaw Qmb QbmP QbhW QY5 QCR QbfT QbhY Qd4 Qas QuI QT QYm QU Qbl Qap QabA Qto Qaiw Qa7 Qai QJ QbK QN QG Qp0 Qth Qpp QbW QdJ Qdn.
Import QaZN Qbzn Qa15.
Open Scope N_scope.

Theorem scan_separated_at {F}(cut:word 64)(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources ws item r st:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
account_scan_workspace en bs tx buf arr msg owns X ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
heap_ptr_at en hp ->retained_read_row en hp bo bo bs r ->
scan_cache_data en ws bs pl cut X item ->
scan_high_at cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
(forall p k,scan_high_arrays cut item p k ->scan_band buf tx packet p k) ->
scan_reservation_at cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
scan_cache_separated en hp bs tx arr buf msg dir packet X (scan_live_regions en sources) r item.
Proof.
intros owns Work (Lo & Hi) End L PL B0 O Floor Buf Tx0 H Ret
(_ & _ & _ & _ & _ & _ & Loc & Owned) (HighPeer & _ & Group) Bands Res.
assert(Reg:registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(cache_registered en bs dir packet X item)).
{ destruct Group as(Runtime & h & ps & rs & zs & os & fs & ix & P & D & Bl & Tr & G & Strong & Sep & Name & Width & Low & Ready & Apart & Scratch & Safe & Fl & Bound & Regions & (Heat & Own & Far) & Last).
split;[exact Runtime|exists h,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Own|]]|exact Last].
intros p k J;destruct(Loc p k J)as[(_ & E)|U];[now left|right].
exact(conj(Owned p k(conj J U))(Far p k(conj J U))). }
pose proof(cache_private_frame en hp bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X r item Reg Work ltac:(lia) Floor ltac:(lia) H Ret)as Private.
pose proof(reserved_scan_reads_at cut en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B0 O Buf Tx0 ltac:(lia) H Res)
as((h & os & fs & warm & Ptr0 & _ & _ & Bt & Tf & Fm & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _) & top & ps & rs & zs & os0 & fs0 & ix & P & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready0 & _ & _ & _ & _ & _ & _ & (_ & Protect) & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr0,H;rewrite H in Ptr0;now injection Ptr0);subst hp.
assert(top=h)by(unfold heap_ptr_at in P,H;rewrite H in P;now injection P);subst top.
destruct(Protect ix Name Ready0)as(_ & _ & Away & _).
destruct Ret as(_ & (_ & Field) & _ & _ & _ & R & _).
destruct Res as(_ & _ & _ & _ & _ & Order & _).
assert(Band:forall b len,w2n bs<=w2n b ->w2n b+len<=w2n buf+64 ->
forall p k,instance_segments item p k ->segment_apart b len p k).
{ intros b len L0 U p k Seg;destruct(Loc p k Seg)as[(_ & E)|High];[right;lia|].
pose proof(proj1(Bands p k(conj Seg High)));left;lia. }
assert(Rows:forall q,List.In q((os++fs)++warm) ->apart_from(instance_segments q)item).
{ intros q I b len p k S J;apply(Away b len p k);[do 7 right;exists os,fs,warm,q;exact(conj Bl(conj Tr(conj Wa(conj Gr(conj I S)))))|exact J]. }
right.
split.
{ destruct(bound_row_nth _ _ _ 6%nat account_index_table Bl eq_refl)as(q & J & ((_ & Slot) & _)).
change(gas_cell en bs 72=Word(table_address q))in Slot.
assert(I:List.In q((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact J).
assert(q=r)by(apply(reusable_address_unique en h h q r(proj1(proj1 Gr q I))R);congruence).
subst q;exact(apart_instances _ _ (Rows r I)). }
split;[intros b len p k (-> & ->) J;apply Band;[lia|lia|exact J]|split].
- intros b len p k [Peer|(h0 & q & Ready & Slot & Seg)] Piece.
+ destruct(storage_peer_region_cases en bs tx msg os fs warm ix b len Bl Tr Wa Name Peer)
as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & -> & -> & _)]]]];try solve[apply Band;[lia|lia|exact Piece]].
* apply(Away _ _ p k);[right;left;auto|exact Piece].
* apply(Away _ _ p k);[right;right;left;auto|exact Piece].
* apply(Away _ _ p k);[do 6 right;left;left;auto|exact Piece].
* apply(Rows q I _ _ p k);[left;auto|exact Piece].
+ destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(src & At & ((_ & Tx) & _)).
change(gas_cell en tx 32=Word(table_address src))in Tx.
assert(I:List.In src((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(reusable_address_unique en h0 h q src Ready(proj1(proj1 Gr src I)));congruence);subst q.
exact(Rows src I _ _ _ _ Seg Piece).
- split;[|exact Private].
intros b len Lower [Scope|[(-> & ->)|(h0 & old & r72 & fresh & Ptr & B & B72 & T & Rd & Keep)]] p k Piece.
+ destruct(Loc p k Piece)as[(_ & E)|U];[right;lia|exact(proj1(HighPeer p k(conj Piece U))b len Scope)].
+ apply Band;[lia|unfold receipt_region_size;lia|exact Piece].
+ assert(E:old++[r72]=os).
{ refine(reusable_bound_rows_agree en h0 h bs (block_rows++[account_index_table]) (old++[r72]) os _ Bl _ _).
- apply List.Forall2_app;[exact B|constructor;[exact B72|constructor]].
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
assert(G:fresh=fs).
{ apply(reusable_bound_rows_agree en h0 h tx _ _ _ T Tr).
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
destruct Keep as[(-> & ->)|[(-> & ->)|(q & I & Seg)]];try solve[apply Band;[lia|lia|exact Piece]].
1:apply(Away _ _ p k);[right;left;auto|exact Piece].
refine(Rows q _ b len p k Seg Piece).
rewrite <-E,<-G;repeat rewrite in_app_iff in *;tauto.
Qed.
End Qb5c.

Module QaYr.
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
Import Qcw Qaw QbhX Qbci Qmb QbQT Qq9 QbHD QaIN Qbv0 Qa15 Qbst Qbsu QbmP Qbpt QKP QbhW QbWx Qbsq QbaI QY5 QCR QJ9 QbWw QaBk Qbv4 QbfT Qbv2 Qbv1 QbmN Qbv3 QbfS Qa82 QbhY Qa3 Qby Qrn QdC Qd4 Qas QuI Qid QY QT Qah QYm QU QbdZ Qdf Qav Qbl Qap Qak QabA Qapf Qto Qaiw Qbb QjM QQ Qal9 Qa7 Qcb Qab Qai Qqg QRI QJ QaY Qde Qac QbK Qbz4 Q6o Qbs6 Qbz5 QaIU Qbs7 QAk Qayj QBK QdI Qhy Q1R Qaa QxR QHL Qbi QaH Q4Y QaQ QN Qam Qar QG Qlf Qaz Qp0 QaNm Qatf QajD Qh5 Qth Qab8 Qpp QaeH Qfl Qad QaX Qb0 QbW QdJ Qae Qdn.
Import Qb5c Qb5b QaZN QaP3.
Open Scope N_scope.
Import alignment.
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Local Opaque guest_table guestAst evaluate.
Theorem scan_inputs_at_cut (cut:word 64) input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->
account_scan_workspace en bs tx buf arr msg (add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) X ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
(exists addr,has_word en(strlit "addr")addr /\indexed_transaction_address en tx addr) ->
storage_index_protected en bs tx buf arr ->builder_storage_peer_facts en bs bo buf(storage_iterator_segments sources) ->
indexed_storage_loop_state en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) X ->
scan_headers en msg ->scan_cache_data en ws bs pl cut X item ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
(forall p len,scan_high_arrays cut item p len ->scan_band buf tx packet p len) ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
scan_high_at cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
beacon_scan_inputs start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (system_early_catalog_cells pl bo) X sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB (addr & Key & ArgIx) Prot Peers LoopU Heads Data World Band Ord KeyBound Old.
split;[exact Heads|].
intros hp r H Ret.
assert(L:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in Front;lia).
assert(Floor:w2n bs<=floor)by lia.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(system_scan_world input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair (proj1 Ret)World)as(End & Work).
destruct(scan_reservation_from_cut cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
Fit ltac:(lia) A K LoopU Prot (fun h q P N R=>proj2(Heads h q P N R)) Data Band Old)as(st & Res).
pose proof(scan_data_extend en ws bs pl cut X (scan_high_arrays cut item) item Data(fun p l J _=>J))as Exact.
assert(PacketBounds:w2n tx<=w2n packet /\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:witness_storage_cache en hp ws item).
{ refine(scan_cache_data_ready en ws bs pl cut _ item hp Exact World ltac:(lia) _).
pose proof(proj1(proj2 Old))as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(scan_separated_at cut en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item r st
Workspace Ord KeyBound L PL B O ArrFloor A K H Ret Data Old Band Res)as Safe.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
assert(Marked:forall u,reached index_body en after_storage_mark u ->
exists h,heap_ptr_at u h /\witness_storage_cache u h ws item /\
scan_region_property u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>apart_from Y item)).
{ intros u Hit.
destruct(reserved_mark_path_at cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia) K ArgIx Res Hit)as(Ru & Words).
pose proof Ru as(_ & _ & _ & _ & _ & _ & (h & _ & _ & _ & Ptr & _) & _).
exists h;split;[exact Ptr|split].
- refine(proj2(scan_data_prefix en u ws bs pl cut X item hp h L End H Ptr _ Data Cache Words)).
exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) index_body en after_storage_mark u (proj1 Me) ltac:(vm_compute;reflexivity) Hit)).
- destruct(reserved_scan_reads_at cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Ru)
as(Runtime & top & ps & rs & zs & os & fs & ix & P & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & R & Apart & Scratch & Safe0 & Fl & Bound & Reg & (Heat & Protect) & Last).
split;[exact Runtime|exists top,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros q N Q;exact(proj1(proj2(proj2(Protect q N Q)))). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n sponge_frontier)with 2701132496 in Low;unfold sourceBase;lia|exact(conj Cache(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Marked u Hit)as(top & Ptr & Ready & Regions).
assert(top=h)by(unfold heap_ptr_at in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
destruct(scan_region_frame u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Hu Regions)
as(Y & Away & Bounds & Look & RC & Ix & Early).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark u D Sys Site)as Eq.
pose proof Work as(_ & _ & _ & nib & N & _).
pose proof(Nib nib N).
exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top & os & fs & ws0 & Ptr & _ & Limit & _).
assert(top=h)by(unfold heap_ptr_at in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(cache_sites_from_owned_storage input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away
(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))).
- intros u h Hit Tables Hu.
destruct(reserved_scan_path_at cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia) K ArgIx Res Hit)
as[(Here & _)|(before & last & v & Seen & (Before & _) & Run & Exit)].
+ destruct(scan_region_frame u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Hu
(reserved_scan_reads_at cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here))
as(Y & (_ & Live & _) & Bounds & Look & RC & Ix & Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+ destruct(Marked before Seen)as(top & Ptr & Ready & _).
destruct(scan_region_frame before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K Floor Ptr
(reserved_scan_reads_at cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before))
as(Y & (_ & Live & Away & Gap) & Bounds & Look & RC & Ix & Early).
destruct Before as(Named & Size & St & Loc & _ & Order & (hp0 & _ & _ & _ & P & Al & Lim & Bt & Tf & Fm & Mf & Fh & _) & _).
assert(hp0=top)by(unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,scan_and_index before top Y b len ->Y b len \/instance_segments st b len).
{ intros b len [C|(q & Nq & Rq & S)];[now left|right].
assert(st=q)by(apply(reusable_address_unique before top top st q(fresh_instance_is_reusable before top st St)(fresh_instance_is_reusable before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Site)as Eq.
pose proof Work as(_ & _ & _ & nib & N & _).
pose proof(Nib nib N).
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in Front;lia).
exists Y;refine(allocation_ready_suffix input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y (system_early_catalog_cells pl bo)
D Sys Site U Pair Ptr Al Low Lim ltac:(now rewrite Eq) _ _ _ Run _ u h Exit Hu).
* split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
* intros b len C;destruct(Parts b len C)as[J|J];[pose proof(Bounds b len J);lia|].
destruct St as(Base & _ & Str & R).
pose proof(table_contents_segments before top _ _ _ _ R Base Str b len J).
pose proof(Order b len(or_introl J));lia.
* refine(cache_sites_from_owned_storage input ctxt s0 k sys before top ws item lower _ D Sys Site U Pair Ptr Lim Work Ready _ Clock).
intros b len p w C J;destruct(Parts b len C)as[T|T];[exact(Away b len p w T J)|exact(Gap b len p w T J)].
* rewrite Run in Clock;exact Clock.
- intros u mid q Hit Row Eq.
destruct(Marked u Hit)as(h & Hu & Ready & Runtime & top & ps & rs & zs & os & fs & ix & Ptr & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & R & Apart & Scratch & Safe0 & Fl & Bound & Reg & (Heat & Protect) & Last).
assert(top=h)by(unfold heap_ptr_at in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof Runtime as(top & os0 & fs0 & ws0 & Ptr & _ & Limit & _).
assert(top=h)by(unfold heap_ptr_at in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
refine(cache_sites_from_owned_storage input ctxt s0 k sys u h ws item lower _ D Sys Site U Pair Hu Limit Work Ready _
(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))).
intros b len p w C J;apply(Protect ix Name R b len p w);[|exact J].
exact(retained_scan_cover u h bs tx msg pl bo _ dir ps rs zs ix fence first mid q Runtime Hu Row b len C).
Qed.
End QaYr.

Module Qa07.
Import QaIU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qa15 Q8F Qby Qas Qds Qdu Qdf Qbl QbK Qhy Qhu QkL Qbi Qam Qar Qh5 Qab8 Qad QbW.
Open Scope N_scope.
Import alignment.

Import QaBk Qa3k QxR.
Import QaZN.

Definition watched_pieces (cut:word 64) st item (extra:word 64->N->Prop) p k :=
reserved_pieces cut st item p k \/extra p k.

 
Definition watched_reservation {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra :=
scan_reservation_over cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
(watched_pieces cut st item extra) /\
apart_from extra st /\apart_from extra item /\
(forall p k,extra p k ->w2n buf+64<=w2n p /\w2n p+k<=w2n tx).

Lemma watched_read_pack {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Y:=watched_pieces cut st item extra in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s h ->
watched_reservation cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
exists X:word 64->N->Prop,(forall p k,extra p k ->X p k) /\registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(fun p k=>owns p k \/Y p k)(reserve_reads s dir X Y) /\
storage_index_live s h buf X /\apart_from X item /\
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\w2n pl<=w2n b /\segment_apart b len buf 64) /\
covers_runtime_lookup s bs tx msg owns X /\
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b n,instance_segments ix b n ->X b n).
Proof.
intros owns Y L PL B O A K F0 H (Res & St & Cache & Band).
destruct(reserve_read_pack_for cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Y
(fun _ _ J=>or_introl J) L PL B O A K F0 H Res)
as(X & (Rt & hp & parts & records & zones & old & fresh & index & Ptr & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Read & Shield) & Last) & (r & Named & Size & Live & Gap) & Away & Bounds & Cover & Ic).
destruct Res as(Nst & _ & Sready & _).
assert(r=st).
{ refine(reusable_address_unique s h h r st (fresh_instance_is_reusable _ _ _ Live)
(fresh_instance_is_reusable _ _ _ (Sready h H)) _);rewrite Nst in Named;now injection Named. }
subst r.
exists (fun p k=>X p k \/extra p k).
split;[intros;now right|split].
- split;[exact Rt|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros p k J;left;exact(Read p k J)|exact Shield].
- split.
{ exists st;refine(conj Nst(conj Size(conj Live _))).
intros p k c l [[J|J]|J] S;[exact(Gap p k c l(or_introl J)S)|exact(St p k c l J S)|exact(Gap p k c l(or_intror J)S)]. }
split;[intros p k c l [J|J];[exact(Away p k c l J)|exact(Cache p k c l J)]|split].
+ intros p k [J|J];[exact(Bounds p k J)|].
destruct Rt as(top & _ & _ & _ & Pt & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
assert(top=h)by(unfold heap_ptr_at in Pt,H;rewrite H in Pt;now injection Pt);subst top.
specialize(Fits p k (or_intror(or_intror J)));specialize(Band p k J).
repeat split;try lia;right;lia.
+ split.
* intros h0 os fs ws P V T W Gr a Cell.
destruct(Cover h0 os fs ws P V T W Gr a Cell)as(p & k & J & C).
exists p,k;exact(conj(or_introl J)C).
* intros ix N R p k J;left;exact(Ic ix N R p k J).
Qed.
End Qa07.

Module QbIl.
Import Qa07.
Import QaIU QaZN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qmb Qq9 QY5 Qby Qas Qdu Qbl Qapf Qto Qvh Qhy QaQ Qam Qar Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qbkq QKP Qiz QF1 Qpp QaJ1 QBS QuA.

Import Qb4d Qb4e QaLe Qdf QaBk Qh5 QxR Qae QQ QboU QaX QbW QbK.
Import list.

Import Qa3k QbzB QbGy Qrn Qab QU Qaa QdC QG QJ Qah QauF QYm Qdn.
Import SourceSemantics.
Open Scope N_scope.

Theorem watched_allocation {F}(cut:word 64)(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64) h ws st item ret extra:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial (index_record_alloc true) s ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s h ->
sourceBase<=w2n h ->aligned 3 buf ->has_word s(strlit "kb")buf ->
watched_reservation cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
witness_storage_cache s h ws item ->
evaluate(index_record_alloc true,s)=(Some(panSem.Return ret),t) ->
exists next,watched_reservation cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop next item extra /\owns_kept extra s t.
Proof.
intros M Base Root L PL B O A K F0 H Low Align KB Res Cache Run.
destruct(watched_read_pack cut s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)
as(X & Adds & Reg & (ix & Name & Width & R & Gap) & _ & Bounds & Cover & Ic).
destruct Res as((Nst & Size & Live & Loc & Apart & Order & _) & St & CacheGap & Band).
assert(ix=st)by(apply(reusable_address_unique s h h ix st(fresh_instance_is_reusable s h ix R)(fresh_instance_is_reusable s h st(Live h H)));rewrite Name in Nst;now injection Nst).
subst ix.
pose proof(proj1 Reg)as(hp & _ & _ & _ & H0 & Al & Max & _ & Tx & FM & MF & FH & _).
assert(hp=h)by(unfold heap_ptr_at in H0,H;rewrite H in H0;now injection H0);subst hp.
assert(Entry:placed_index_live st h buf X s).
{ exists h,st;exact(conj H(conj Al(conj(conj(N.le_refl _)Max)(conj Name(conj Width(conj R(conj Gap(conj eq_refl(or_introl eq_refl))))))))). }
destruct(placed_index_allocation initial (index_record_alloc true) s h buf X M Base Root
ltac:(intros p k J;pose proof(Bounds p k J);lia) (fun p k J=>proj2(proj2(proj2(proj2(Bounds p k J)))))
ltac:(lia) ltac:(lia) Align Low st s t ret(reached_root _ _)KB Entry Run)
as((top & next & Ptr & Atop & Span & Named & SizeN & Ready & NextGap & Addr & Orig) & Kept).
assert(Origin:forall p k,instance_segments next p k ->instance_segments st p k \/
(88<=w2n p /\24<=k /\w2n h<=w2n p /\w2n p+k<=w2n top)).
{ intros p k Seg.
destruct(read_mark_relocated_segments s t h top (instance_segments st)st next H Ptr Ready Addr Orig
(fun _ _ S=>S)p k Seg)as[J|(J & Wide & From & To)].
- now left.
- right;exact(conj J(conj Wide(conj(From h H)(To top Ptr)))). }
exists next;split;[|intros p k a J C;exact(Kept p k a (Adds p k J) C)].
split.
2:{ split;[|exact(conj CacheGap Band)].
intros p k a l J S;exact(NextGap p k a l (or_introl(Adds p k J)) S). }
split;[exact Named|split;[exact SizeN|split]].
- intros x P;unfold heap_ptr_at in P,Ptr;rewrite Ptr in P;injection P as <-;exact Ready.
- split;[exact Loc|split].
+ intros p k q l Seg S;destruct(Origin p k Seg)as[J|(_ & _ & Fresh & _)].
* exact(Apart p k q l J S).
* destruct Cache as(_ & _ & _ & _ & Rd);right;exact(N.le_trans _ _ _ (ready_below s h item Rd q l S) Fresh).
+ split.
* intros p k [[Seg|J]|J];[|exact(Order p k(or_introl(or_intror J)))|exact(Order p k(or_intror J))].
destruct(Origin p k Seg)as[J|(_ & _ & Fresh & _)].
-- exact(Order p k(or_introl(or_introl J))).
-- unfold segment_apart;lia.
* destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(reserve_scan_growth s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h top X
(watched_pieces cut st item extra)(watched_pieces cut next item extra)Ms Reg H Ptr Atop Span Cover Ic _ D Byte Kept _).
-- intros key In;pose proof QauF.storage_allocation_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (_,s)(proj1 Ms)AtKey _ _ Run).
-- intros p k [[Seg|J]|J];[|left;left;now right|left;now right].
destruct(Origin p k Seg)as[S|S];[left;left;now left|now right].
Qed.
End QbIl.

Module Qbz6.
Import Qa07.
Import QaIU QaZN.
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
Import Qaw QbhX Qby Qrn Qas QcB QT Qah Qav Qbl Qap Qak Qe9 QQ Qcb Qab Qai QRI Qan QJ Qac Qcg Qaa Qam Qar QG QamQ QaKB QaeH Qad Qae.
Open Scope N_scope.

Import QaNm Qde Qasn QbCY Qmb Qq9 QaSW QYm QaX Q8F Qdn.

Import QbzB Qa3k QaBk QaIN QbaI Qbci Qh5.

Theorem watched_miss (cut:word 64) input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret ws item X st extra:
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start ws ->witness_storage_cache s hp ws item ->
scan_cache_data s ws bs pl cut X item ->
watched_reservation cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
watched_reservation cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra /\
witness_storage_cache t top ws next /\scan_cache_data t ws bs pl cut (read_mark_regions s t X) next /\owns_kept extra s t.
Proof.
intros Above Below Decl start Sys At U Pair H Al Low Limit Nib NB SB PL B O A K F0 Bs Work Ready Data Res Run Time.
assert(L:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in SB;lia).
destruct(watched_read_pack cut s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra L PL B O A K F0 H Res)
as(Y & Adds & Reg & _ & Away & Bounds & Cover & Ic).
destruct Res as((Named & Size & Live & Loc & Gap & Order & _) & St & CacheGap & Band).
pose proof(proj1 Reg)as(h & _ & _ & _ & Ptr & _ & _ & _ & Tx & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(scan_data_extend s ws bs pl cut X (scan_high_arrays cut item) item Data(fun p l J _=>J))as Exact.
destruct(scan_miss_index input ctxt s0 k sys s t bs pl cut hp nib lower ret ws item _ st Decl Sys At U Pair H Al Low Limit
Nib ltac:(lia) ltac:(lia) Bs ltac:(lia) ltac:(lia) Named (Live hp H)
ltac:(intros p l J;pose proof(proj1(Order p l(or_introl(or_introl J))));lia)
Work Ready Exact Gap Run Time)as(top & next & P & Al' & Span & Name' & Live' & Gap' & WC & DM).
assert(Keep:owns_kept Y s t).
{ pose proof(cache_sites_from_owned_storage input ctxt s0 k sys s hp ws item lower Y Decl Sys At U Pair H Limit Work Ready Away ltac:(rewrite Run;exact Time))as Sites.
intros p l a J C;pose proof C as(Q & E);destruct(Bounds p l J)as(F & W & End & Front & _).
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower Y Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists p,l;auto|exact Sites|exact Run|exact Time]. }
exists top,next;split;[exact P|split;[exact Al'|split;[exact Span|split]]].
2:{ split;[exact WC|split;[|intros p len a J C;exact(Keep p len a (Adds p len J) C)]].
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & InX).
refine(scan_data_extend t ws bs pl cut _ _ next DM _).
intros p l _ [J|J];[left;exact(InX p l J)|now right]. }
destruct DM as(_ & _ & _ & _ & _ & _ & Loc' & Origin).
split.
2:{ split;[exact St|split;[|exact Band]].
intros p len c l J S;specialize(Band p len J).
destruct(Loc' c l S)as[LowC|High];[right;lia|].
destruct(Origin c l(conj S High))as[Old|(_ & _ & From & _)].
- exact(CacheGap p len c l J (proj1 Old)).
- pose proof(From hp H);destruct(Bounds p len(Adds p len J))as(_ & _ & End & _);left;lia. }
split;[exact Name'|split;[exact Size|split]].
- intros x Pt;unfold heap_ptr_at in Pt,P;rewrite P in Pt;injection Pt as <-;exact Live'.
- split;[exact Loc'|split;[exact Gap'|split]].
+ intros p l [[J|J]|J];[exact(Order p l(or_introl(or_introl J)))| |exact(Order p l(or_intror J))].
destruct(Origin p l J)as[Old|(_ & _ & From & _)].
* exact(Order p l(or_introl(or_intror Old))).
* pose proof(From hp H);unfold segment_apart;lia.
+ assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(reserve_scan_growth s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top Y
(watched_pieces cut st item extra)(watched_pieces cut st next extra)Ms Reg H P Al' Span Cover Ic _ D Byte Keep _).
* intros key In;pose proof ProofBatch0104.Qbci.storage_witness_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|cbn in In|-*;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (_,s)(proj1 Ms)AtKey _ _ Run).
* intros p l [[J|J]|J];[left;left;now left| |left;now right].
destruct(Origin p l J)as[Old|(Q & W & From & To)];[left;left;now right|].
right;exact(conj Q(conj W(conj(From hp H)(To top P)))).
Qed.
End Qbz6.

Module Qbwx.
Import QbIl Qbz6 Qa07 Qh5.
Import Qbz5 Qbs7 QaIU Qbz4 Qq9.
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
Import Qmb QaIN Qbst Qbsu QbaI QaBk QbmN QbfS Qd4 QT Qah QYm QU Qav Qap Qak Qaiw QjM QQ Qab Qai QRI QJ QaY Qde Qac Qaa QN Qam Qar QG Qlf Qatf Qab8 Qad QdJ Qdn.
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
Import Qa82 Qbv0 Qbv1 Qbv2.
Theorem watched_scratch {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
mapped s ->
watched_reservation cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
watched_reservation cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros M (R & Other) A B G D E Keep.
split;[|exact Other].
exact(scan_reservation_scratch_over cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
(watched_pieces cut st item extra)(fun _ _ J=>or_introl J) M R A B G D E Keep).
Qed.

Theorem watched_return (cut:word 64) input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t extra:
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
aligned 3 buf ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
has_word en(strlit "addr")addr ->indexed_transaction_address en tx addr ->
watched_reservation cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
scan_cache_data en ws bs pl cut X item ->heap_ptr_at en hp ->witness_storage_cache en hp ws item ->
w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
exists next st',scan_cache_data t ws bs pl cut (read_mark_regions en t X) next /\
watched_reservation cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra /\owns_kept extra en t.
Proof.
intros Above Below D start root Sys At Time U Pair Nib Front PL B O A K F0 Align KB Key ArgIx (R & Static) Data Ptr Cache End Work Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(declaration_base _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in Front;lia).
assert(Clear:forall p l,scan_high_arrays cut item p l ->segment_apart buf 64 p l).
{ destruct R as(_ & _ & _ & _ & _ & Order & _).
intros p l J;exact(proj2(proj2(proj2(Order p l(or_introl(or_intror J)))))). }
destruct(scan_completed_global en addr buf Me ltac:(pose proof(w2n_lt tx);lia) t rv Key KB Run)
as[(Gl & Scratch)|(u & last & Hit & LocalK & Ev & E & Cl)].
- pose proof(scan_data_scratch_at en t ws bs pl cut X item buf L ltac:(lia) Clear Data Scratch)as AtT.
exists item,st;split.
{ exact(scan_data_extend t ws bs pl cut X _ item AtT(fun p l _ J=>or_introl J)). }
destruct Scratch as(Dom & Byte & Keep).
split.
2:{ intros p len a J C;apply Keep;pose proof(proj2(proj2 Static)p len J);unfold contained_word in C;lia. }
exact(watched_scratch cut en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra
Me (conj R Static) ltac:(lia) K Gl Dom Byte Keep).
- pose proof(reached_trans _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->heap_ptr_at z h ->scan_words en z bs cut item ->
scan_cache_data z ws bs pl cut X item /\witness_storage_cache z h ws item).
{ intros p z h Site H Words.
refine(scan_data_prefix en z ws bs pl cut X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) index_body en p z (proj1 Me) ltac:(vm_compute;reflexivity) Site)). }
destruct(reserved_scan_path_over cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item (watched_pieces cut st item extra)(fun _ _ J=>or_introl J) Me Key KB ltac:(lia) K ArgIx R Hit)
as[(R1 & Words & K1)|(before & mid & val & Seen & (R1 & Words & K1) & Mark & Exit)];
pose proof R1 as(Named & Size & Live & Loc & Gap & Order & (h & os & fs & ws0 & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & Bs & _) & _);
assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in Front;lia);
assert(Floor:forall b len,instance_segments st b len ->w2n bs<=w2n b /\segment_apart buf 64 b len)
by(intros b len J;destruct(Order b len(or_introl(or_introl J)))as(A0 & _ & _ & Away);split;[lia|exact Away]).
+ destruct(Prefix _ _ _ Hit H Words)as(DataU & CacheU).
destruct(scan_data_alloc_at start u last h buf rv bs cut st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia) ltac:(lia) Clear
Align LocalK DataU CacheU Named Size (Live h H) Floor Gap Ev)as(Final & _).
destruct(watched_allocation cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h ws st item rv extra
M Base Root L PL B O A K F0 H Low Align LocalK (conj R1 Static) CacheU Ev)as(st' & New & K2).
exists item,st';split.
{ refine(scan_data_frame last t ws bs pl cut _ item L E _).
exact(scan_data_extend last ws bs pl cut X _ item Final(fun p l _ J=>or_introl J)). }
split.
2:{ intros p len a J C;change(memory(state_frame t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite (K2 p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(watched_scratch cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' item extra
(mapped_preserved _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia) K (f_equal (@globals 64 _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
+ destruct(Prefix _ _ _ Seen H Words)as(DataB & CacheB).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Site)as Eq.
pose proof Work as(_ & _ & _ & nib & N & _).
pose proof(Nib nib N).
pose proof(reached_return_time _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd] in Clock.
destruct(watched_miss cut input ctxt s0 k sys before mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h nib lower val ws item X st extra
Above Below D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq) ltac:(lia) Front PL B O A K F0 Bs Work CacheB DataB (conj R1 Static) Mark ltac:(lia))
as(top & next & P & Al' & Grow & Rmid & WC & DM & Km).
assert(ClearNext:forall p l,scan_high_arrays cut next p l ->segment_apart buf 64 p l).
{ destruct (proj1 Rmid) as(_ & _ & _ & _ & _ & OrderM & _).
intros p l J;exact(proj2(proj2(proj2(OrderM p l(or_introl(or_intror J)))))). }
pose proof (proj1 Rmid) as(Name' & _ & Ready' & _ & Gap' & _).
pose proof(Ready' top P)as Live'.
pose proof(watched_scratch cut mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next extra
(mapped_preserved _ _ _ _ Mark(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Site))) Rmid ltac:(lia) K
(f_equal (@globals 64 _)Exit)(f_equal (@memaddrs 64 _)Exit)(f_equal (@be 64 _)Exit)
(fun a _=>f_equal(fun z=>memory z a)Exit))as Ru.
assert(Pu:heap_ptr_at u top)by(change(heap_ptr_at(state_frame u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal (@globals 64 _) Exit);rewrite <-Gu in Name'.
destruct(scan_data_alloc_at start u last top buf rv bs cut st ws pl (read_mark_regions before mid X) next M Base Root Pu Al' (proj2 Grow) ltac:(lia) L PL ltac:(lia) ltac:(lia) ClearNext
Align LocalK (scan_data_frame mid u ws bs pl cut _ next L Exit DM)(witness_cache_frame_eq mid u top ws next Exit WC)
Name' Size (Qab8.ready_frame mid u top st Exit Live') Floor Gap' Ev)as(Final & G).
destruct(watched_allocation cut start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top ws st next rv extra
M Base Root L PL B O A K F0 Pu ltac:(lia) Align LocalK Ru (witness_cache_frame_eq mid u top ws next Exit WC) Ev)as(st' & New & K2).
exists next,st';split.
{ refine(scan_data_frame last t ws bs pl cut _ next L E _).
refine(scan_data_extend last ws bs pl cut _ _ next Final _).
intros b len _ [J|(J & Wide & From & To)];[now left|right].
split;[exact J|split;[exact Wide|split]].
- intros q Q;exact(N.le_trans _ _ _ (proj2(proj2(proj2(proj2 Words)))q h Q H)(From h H)).
- intros q Q;apply(N.le_trans _ _ _ (To top P));apply G.
change(heap_ptr_at(state_frame last)q);rewrite <-E;exact Q. }
split.
2:{ intros p len a J C;change(memory(state_frame t)a=memory en a);rewrite E;change(memory last a=memory en a).
rewrite (K2 p len a J C).
change(memory(state_frame u)a=memory en a);rewrite Exit;change(memory mid a=memory en a).
rewrite (Km p len a J C).
exact(K1 p len a(or_intror J)C). }
exact(watched_scratch cut last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra
(mapped_preserved _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia) K (f_equal (@globals 64 _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
Qed.
End Qbwx.

Module QbMT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QbMf QbRs Qcw Qvh Qhy Qad Qdu Qam QiP QdH Qn9 Qds.
Open Scope N_scope.

 
Lemma join_protected_scans {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns other
(lefts rights:word 64->N->Prop):
let Guard:=fun area:word 64->N->Prop=>fun _ :word 64=>fun ps rs zs=>
forall p l,area p l ->catalog_protected_region ps rs zs p l in
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (Guard lefts) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first other (Guard rights) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(Guard(fun p k=>lefts p k \/rights p k)).
Proof.
intros Guard (T & hp & parts & records & zones & old & fresh & index & A & D & B & Y & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Warm) & Less) & IX)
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
- split;[split;[exact(Ret _ _ Packet)|]|].
+ destruct Warm as(M & warm & Rows & Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R & P);split;[exact R|intros p len S;exact(Ret _ _ (P p len S))].
+ intros p k [L|R];[exact(Ret _ _ (Less p k L))|apply Both;right;exact(More p k R)].
Qed.
End QbMT.

Module QLy.
Import QaIU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qa15 Q8F Qby Qas Qds Qdu Qdf Qbl QbK Qhy Qhu QkL Qbi Qam Qar Qh5 Qab8 Qad QbW.
Open Scope N_scope.
Import alignment.

Import QaBk Qa3k QxR.
Import QaZN.

Import QbMT Qa07 Qiz QQm QaQ.

Definition prior_scan_context {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64) item (extra:word 64->N->Prop) :=
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first extra
(fun _ ps rs zs=>forall p l,extra p l ->catalog_protected_region ps rs zs p l) /\
(forall flag h r,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name flag)=Some(ValWord(table_address r)) ->
instance_ready s h r ->apart_from extra r) /\
apart_from extra item /\
(forall p k,extra p k ->w2n buf+64<=w2n p /\w2n p+k<=w2n tx).

Lemma watch_scan_context {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
w2n arr+128<=w2n buf ->
scan_reservation_at cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
prior_scan_context s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->
watched_reservation cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra.
Proof.
intros Low (Name & Size & Live & Loc & Gap & Order & Reg) (Watch & Index & Cache & Band).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).
set(Y:=reserved_pieces cut st item).
set(both:=fun b len=>owns b len \/Y b len).
assert(Base:registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun _ ps rs zs=>forall p l,Y p l ->catalog_protected_region ps rs zs p l)).
{ destruct Reg as(T & hp & parts & records & zones & old & fresh & ix & H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & P & Q & R & (Heat & Protect & Ix) & IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,ix];do 17(split;[assumption|]).
exact(conj(conj Heat Protect)IX). }
pose proof(proj1 Reg)as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & _).
split;[|exact(conj(Index true h st Ptr Name(Live h Ptr))(conj Cache Band))].
refine(conj Name(conj Size(conj Live(conj Loc(conj Gap(conj _ _)))))).
- intros p k [J|J];[exact(Order p k J)|specialize(Band p k J);unfold segment_apart;lia].
- split.
+ refine(runtime_subset s bs tx msg fence first _ _ (combine_runtime_regions s bs tx msg fence first both extra (proj1 Reg)(proj1 Watch)) _).
intros p k [J|[J|J]];[left;now left|left;now right|now right].
+ destruct(join_protected_scans s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both extra Y extra Base Watch)
as(_ & hp & parts & records & zones & old & fresh & ix & H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & P & Q & R & (Heat & Protect) & IX).
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat(conj Protect _))IX).
destruct Reg as(_ & h0 & _ & _ & _ & _ & _ & _ & H0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Apart) & _).
assert(h0=hp)by(unfold heap_ptr_at in H,H0;rewrite H in H0;now injection H0);subst h0.
intros q Nq Ready p k a l [S|S];[exact(Apart q Nq Ready p k a l S)|exact(Index false hp q H Nq Ready p k a l S)].
Qed.
End QLy.

Module QbIm.
Import QaIU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qa15 Q8F Qby Qas Qds Qdu Qdf Qbl QbK Qhy Qhu QkL Qbi Qam Qar Qh5 Qab8 Qad QbW.
Open Scope N_scope.
Import alignment.

Import QaBk Qa3k QxR.
Import QaZN.

Import QbMT Qa07 Qiz QQm QaQ.

Import QLy.

Lemma unwatch_scan_context {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra:
watched_reservation cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra ->
scan_reservation_at cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item /\
prior_scan_context s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.
Proof.
intros ((Name & Size & Live & Loc & Gap & Order & Rt & hp & parts & records & zones & old & fresh & ix &
H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & P & Q & R & (Heat & Protect & Ix) & IX) & St & Cache & Band).
split.
- refine(conj Name(conj Size(conj Live(conj Loc(conj Gap(conj (fun p k S=>Order p k(or_introl S))_)))))).
split.
+ refine(runtime_subset s bs tx msg fence first _ _ Rt _).
intros p k [S|S];[now left|right;now left].
+ exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
refine(conj(conj Heat(conj _ _))IX).
* intros p k A;exact(Protect p k(or_introl A)).
* intros r Nr Ready p k a len A;exact(Ix r Nr Ready p k a len(or_introl A)).
- split;[split|split;[|exact(conj Cache Band)]].
+ exact(runtime_subset s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+ exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(conj(conj Heat(fun p k A=>Protect p k(or_intror A)))IX).
+ intros flag h r Ptr Nr Ready.
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct flag.
* assert(r=st).
{ apply(reusable_address_unique s hp hp r st(fresh_instance_is_reusable s hp r Ready)
(fresh_instance_is_reusable s hp st(Live hp H)));rewrite Name in Nr;now injection Nr. }
now subst r.
* intros p k a len A;exact(Ix r Nr Ready p k a len(or_intror A)).
Qed.
End QbIm.

Module QLU.
Import QaIU Qayj Qbwx QLy QbIm Qh5 Qbs6 QAk Q6o Qad QaQ.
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
Import Qaw Qmb QbmP QbhW QY5 QCR QbfT QbhY Qd4 Qas QuI QT QYm QU Qbl Qap QabA Qto Qaiw Qa7 Qai QJ QbK QN QG Qp0 Qth Qpp QbW QdJ Qdn.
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
Import Qbv3 Qbv4 Qbpt QaBk QKP Qq9 QaIN QJ9.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Local Opaque guest_table guestAst evaluate.
Definition prior_payload_at {F}(cut:word 64)(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources extra :=
88<=w2n pl /\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
scan_cache_data s ws bs pl cut X item /\
((forall p k,scan_high_arrays cut item p k ->scan_band buf tx packet p k) /\
scan_array_origin mid ws bs pl cut tx item) /\
scan_high_at cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item /\
prior_scan_context s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra.

Theorem prior_scan_step_at (cut:word 64) input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item rv t extra:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->
account_scan_workspace en bs tx buf arr msg (add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) X ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
(exists addr,has_word en(strlit "addr")addr /\indexed_transaction_address en tx addr) ->
storage_index_protected en bs tx buf arr ->builder_storage_peer_facts en bs bo buf(storage_iterator_segments sources) ->
indexed_storage_loop_state en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) X ->
scan_headers en msg ->scan_cache_data en ws bs pl cut X item ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
(forall p len,scan_high_arrays cut item p len ->scan_band buf tx packet p len) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
scan_high_at cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->
indexed_storage_loop_state t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop)
(read_mark_regions en t X) ->
forall mid:state 64 HostMemory.HostMemory,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->
scan_array_origin mid ws bs pl cut tx item ->
prior_scan_context en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item extra ->
owns_kept extra en t /\
prior_payload_at cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(read_mark_regions en t X) sources extra.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB (addr & Key & ArgIx) Prot Peers LoopU Heads Data World Band Run Old Post mid Wmid FromMid Watch.
assert(L:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in Front;lia).
destruct(indexed_storage_workspace_layout en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X
(proj1 LoopU) Workspace ltac:(lia) ArrFloor ltac:(lia) B ltac:(pose proof(w2n_lt arr);lia))
as(origin & registry & Rr & ks & ns & ord & half & parts1 & records1 & zones1 & hp & r & ix & Named & Width & (Ix & _) & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ret & _).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(system_scan_world input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair (proj1 Ret)World)as(End & Work).
destruct(scan_reservation_from_cut cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
Fit ltac:(lia) A K LoopU Prot (fun h q P N R=>proj2(Heads h q P N R)) Data Band Old)as(st & Res).
pose proof(scan_data_extend en ws bs pl cut X (scan_high_arrays cut item) item Data(fun p l J _=>J))as Exact.
assert(Bounds:w2n tx<=w2n packet /\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:witness_storage_cache en hp ws item).
{ refine(scan_cache_data_ready en ws bs pl cut _ item hp Exact World ltac:(lia) _).
pose proof(proj1(proj2 Old))as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(watch_scan_context cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item extra A Res Watch)as Watched.
destruct(watched_return cut input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(scan_high_arrays cut item) ws item st addr hp rv t extra Above Below
D Sys At Time U Pair Nib Front PL B O A K ltac:(lia) Align KB Key ArgIx Watched Exact H Cache End Work Run)as(next & st' & Result & Returned & Keep).
split;[exact Keep|].
destruct(unwatch_scan_context cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next extra Returned)as(New & PostWatch).
split;[exact L|exists ws,next;split;[exact Wmid|split]].
- pose proof Data as(_ & _ & _ & _ & _ & _ & _ & Owned).
refine(scan_data_extend t ws bs pl cut _ _ next Result _).
intros p len _ [J|J];[left;exact(Owned p len J)|now right].
- split.
{ split.
- destruct(scan_band_growth en t ws bs pl cut item next hp buf tx packet
H (proj2 Bounds) K (proj1 Bounds) Band Result)as(_ & _ & _ & _ & _ & _ & _ & NextBand).
exact NextBand.
- intros original Seed p width0 High Early.
destruct Result as(_ & _ & _ & _ & _ & _ & _ & Origin).
destruct(Origin p width0 High)as[J|(_ & _ & Fresh & _)].
+ exact(FromMid original Seed p width0 J Early).
+ pose proof(Fresh hp H);lia. }
split;[|exact PostWatch].
apply(reservation_high_post_at cut t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ sources next st' Post New).
destruct Result as(_ & _ & _ & _ & _ & _ & _ & Origin).
intros p len High q l S;destruct(Origin p len High)as[J|(_ & _ & Fresh & _)].
+ exact(proj1(proj1 Old p len J)q l(or_introl S)).
+ pose proof(proj1(Peers hp r ix H Ret Named Width Ix)q l S)as(_ & _ & Bound & _).
left;exact(N.le_trans _ _ _ Bound(Fresh hp H)).
Qed.
End QLU.

Module QbXF.
Import Qbkq QLU QLy QAk.
Import Q6o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qmb Qq9 QY5 Qby Qas Qdu Qbl Qapf Qto Qvh Qhy QaQ Qam Qar Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import QJ9 Qiz QHL QNh QbW Qp0 Qh5 QvJ QaH Qpp.




 
Import QbHO Qayj QaIN QbK.
Lemma prior_writer_at {F}(cut:word 64)(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Reg:=fun u extra=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra in
prior_payload_at cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
account_scan_workspace s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
(forall h p,heap_ptr_at s h ->heap_ptr_at t p ->w2n h<=w2n p) ->
memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) ->
(forall extra:word 64->N->Prop,(forall h,heap_ptr_at s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->
Reg s (fun h a b c=>indexed_storage_scan_ownership X s dir packet h a b c /\
forall p k,extra p k ->catalog_protected_region a b c p k) ->
Reg t (fun h a b c=>indexed_storage_scan_ownership X t dir packet h a b c /\
forall p k,extra p k ->catalog_protected_region a b c p k)) ->
prior_payload_at cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Proof.
intros owns Reg (L & w & item & W & Data & Clear & (Peer & Rt & C) & (Watch & IndexGap & Cache & Band)) (Initial & Cov & _) Work Order Grow D B Keep Name Post.
assert(Bounds:forall h,heap_ptr_at s h ->forall p l,scan_high_arrays cut item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
intros x P p l J;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact(proj2(proj2(Bound p l J))). }
pose proof(Post _ Bounds C)as Next.
assert(Carry:prior_scan_context t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched).
{ split;[|split;[|exact(conj Cache Band)]].
- assert(Old:Reg s (fun _ a b c=>forall p l,watched p l ->catalog_protected_region a b c p l)).
{ split;[exact(proj1 Initial)|exact(proj2 Watch)]. }
assert(Max:forall h,heap_ptr_at s h ->forall p l,watched p l ->w2n p+l<=w2n h).
{ destruct(proj1 Watch)as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
intros x P p l J;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact(proj2(proj2(Bound p l J))). }
destruct(Post watched Max(common_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X watched Initial Old))
as(_ & hp & parts & records & zones & old & fresh & ix & H & B0 & C0 & D0 & E & F1 & G & I & J & K & L0 & M & N1 & O & P & Q & R & (Heat & _ & Protect) & IX).
split;[exact(runtime_reserve_kept s t bs tx msg fence first buf arr owns X _ (proj1 Initial)(proj1 Next)(proj1 Watch) Work Grow D B Keep)|].
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(conj(conj Heat Protect)IX).
- destruct Initial as(_ & hp & parts & records & zones & old & fresh & ix & H & _ & _ & _ & _ & _ & _ & Nm & _ & _ & Ready & _ & _ & _ & _ & _ & _ & (_ & _ & st & Nx & _ & Rst & _) & _).
intros flag top r P N0 R;rewrite Name in N0;destruct flag.
+ rewrite Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(unchanged_row_header_identity s t hp top st r(fresh_instance_is_reusable s hp st Rst)(fresh_instance_is_reusable t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _ (or_introl(conj eq_refl eq_refl))) J)]).
subst r;exact(IndexGap true hp st H Nx Rst).
+ rewrite Nm in N0;injection N0 as Eq.
destruct Work as(_ & _ & _ & Index & _).
assert(r=ix)by(apply(unchanged_row_header_identity s t hp top ix r(fresh_instance_is_reusable s hp ix Ready)(fresh_instance_is_reusable t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _ (or_introl(conj eq_refl eq_refl))) J)]).
subst r;exact(IndexGap false hp ix H Nm Ready). }
split;[exact L|exists w,item;split;[exact W|split]].
- refine(scan_cache_data_kept s t w bs pl cut X item L D B Keep _ Data).
destruct Work as(_ & _ & Prefix & _).
intros a A E;apply(Keep _ _ a Prefix);unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- split;[exact Clear|split;[split|exact Carry]];[|exact(conj(runtime_reserve_kept s t bs tx msg fence first buf arr owns X _ (proj1 Initial)(proj1 Next)Rt Work Grow D B Keep)Next)].
destruct Initial as(_ & hp & parts & records & zones & old & fresh & ix & H & _ & _ & _ & _ & _ & _ & Nm & _ & _ & Ready & _ & _ & _ & _ & _ & _ & (_ & _ & st & Nx & _ & Rst & _) & _).
intros p k High;destruct(Peer p k High)as(Away & Accounts);split.
+ intros q l [I|(top & r & P & N0 & R & S)];[exact(Away q l(or_introl I))|].
rewrite Name,Nx in N0;injection N0 as Eq.
assert(r=st)by(apply(unchanged_row_header_identity s t hp top st r(fresh_instance_is_reusable s hp st Rst)(fresh_instance_is_reusable t top r R));[congruence|intros a J;exact(Keep _ _ a(Cov hp st H Nx Rst _ _ (or_introl(conj eq_refl eq_refl))) J)]).
subst r;apply Away;right;exists hp,st;auto.
+ intros top r P N0 R;rewrite Name,Nm in N0;injection N0 as Eq.
destruct Work as(_ & _ & _ & Index & _).
assert(r=ix)by(apply(unchanged_row_header_identity s t hp top ix r(fresh_instance_is_reusable s hp ix Ready)(fresh_instance_is_reusable t top r R));[congruence|intros a J;exact(Keep _ _ a(Index hp ix H Ready(or_intror Nm)_ _ (or_introl(conj eq_refl eq_refl))) J)]).
subst r;exact(Accounts hp ix H Nm Ready).
Qed.
End QbXF.

Module QaJA.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qauo Qfe QaZ QaS Qbh Qh1 Qas Qbk Qcm Qbl Qaw Qpw Qby QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.


Import Qasq QgX QrN QaQ QjX Qad.
Import Qbi QiB QX9 QaH Qar QacS Qby.
Import QdI Qn9 QfF Qhi.
Import QMT Qhy Qdu.

 
Lemma prior_regions_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra:word 64->N->Prop):
state_frame t=state_frame s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>forall p l,extra p l ->catalog_protected_region parts records zones p l) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>forall p l,extra p l ->catalog_protected_region parts records zones p l).
Proof.
intros Frame [Tables (hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & SlabE) & IX)].
assert(Move:forall h reg rs,reusable_instance_group s h reg rs ->reusable_instance_group t h reg rs).
{ intros h reg rs G;eapply runtime_group_data_frame;[exact G|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|].
intros;exact(f_equal(fun z=>memory z _) Frame). }
split.
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with |- (_ /\ catalog_warm_rows _ _ _ _ _ _) /\ _ =>split;[|exact SlabE] end.
all:try match goal with |- _ /\ catalog_warm_rows _ _ _ _ _ _ =>
split;[exact Packet|eapply catalog_warm_rows_after_growth;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _) Frame)]] end.
all:try exact(catalog_directory_same_frame s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
Qed.

Import QbXF QLU QLy.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaw Qmb Qq9 QKP QJ9 QbHO Qby QdC Qas QiB Qdu QjX QfF Qn9 QY QU QnG Qbl QZ QgX Qapf Qto QaZ QQ Qh1 Qfe QaS Qbh Qab Ql2 Qaf QJ Qac Qhi QX9 Qvh QdI Qhy Quj Qcm Qasq Qbi QaH QaQ QrN Qar QG Qp0 Qh5 QE2 Qad Qbk QyK Qpw QacS Qauo.
Import QAk QccF.
Open Scope N_scope.

Lemma prior_frame_at {F}(cut:word 64)(mid s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched:
state_frame t=state_frame s ->
prior_payload_at cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
prior_payload_at cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.
Proof.
intros E (L & w & item & W & Data & Band & (Peer & Rt & Reg) & Watch & Index & Cache & Bounds).
split;[exact L|exists w,item;split;[exact W|split;[exact(scan_data_frame s t w bs pl cut X item L E Data)|]]].
split;[exact Band|split].
2:{ split;[exact(prior_regions_frame s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first watched watched E Watch)|].
split;[|exact(conj Cache Bounds)].
intros flag h ix Pt Name R.
change(heap_ptr_at(state_frame t)h)in Pt.
change(FLOOKUP(globals(state_frame t))(builder_index_name flag)=Some(ValWord(table_address ix)))in Name.
change(instance_ready(state_frame t)h ix)in R;rewrite E in Pt,Name,R.
exact(Index flag h ix Pt Name R). }
split.
- intros p k High;destruct(Peer p k High)as(A & B);split.
+ intros q l J;apply(A q l);change(scan_live_regions(state_frame t)sources q l)in J;rewrite E in J;exact J.
+ intros h ix Pt Name R.
change(heap_ptr_at(state_frame t)h)in Pt.
change(FLOOKUP(globals(state_frame t))(builder_index_name false)=Some(ValWord(table_address ix)))in Name.
change(instance_ready(state_frame t)h ix)in R;rewrite E in Pt,Name,R.
exact(B h ix Pt Name R).
- split;[exact(runtime_tables_frame s t bs tx msg fence first _ E Rt)|].
exact(indexed_protected_frame s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X
(scan_high_arrays cut item) E Reg).
Qed.

Definition prior_writer_effect {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:=
forall mid sources watched,
prior_payload_at cut mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
prior_payload_at cut mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched.

Lemma apply_prior_writer_effect {F}(cut:word 64)(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Reg:=fun u (extra:word 64->N->Prop)=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h a b c=>indexed_storage_scan_ownership X u dir packet h a b c /\
forall p k,extra p k ->catalog_protected_region a b c p k) in
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
account_scan_workspace s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->
(forall extra:word 64->N->Prop,(forall h,heap_ptr_at s h ->forall p l,extra p l ->w2n p+l<=w2n h) ->
Reg s extra ->
(forall h p,heap_ptr_at s h ->heap_ptr_at t p ->w2n h<=w2n p) /\
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) /\
Reg t extra) ->
prior_writer_effect cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X.
Proof.
intros owns Reg Loop Work Order D B Kept Step mid sources watched Payload.
pose proof Payload as(_ & ws & item & _ & _ & _ & (_ & Rt & C) & _).
assert(Bounds:forall h,heap_ptr_at s h ->forall p l,scan_high_arrays cut item p l ->w2n p+l<=w2n h).
{ destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
intros x P p l J;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact(proj2(proj2(Bound p l J))). }
destruct(Step _ Bounds C)as(Grow & Name & _).
exact(prior_writer_at cut mid s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched
Payload Loop Work Order Grow D B Kept Name (fun e H R=>proj2(proj2(Step e H R)))).
Qed.
End QaJA.

Module QMY.
Import QaJA QLU.
Import QuF.
 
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

Import Qaw QMq QCR QaWV Qa3 Qby Qd4 Qag7 Qas Qh2 Q6O QuI Qid QY QT Qah QYm QU Qav Qbl Qap QZ QBU Qak Qgo Qep Qrt Q1q Qve QaBl QaJp QaJq QabA Qapf QaJr Qto Qaiw QQ QkA Qa2 QaPd Qai QcQ Qbd Qaf QJ QaY Qac QbK QaJA QAk QfS Qhy QkL Q1R QdK Q8h Qaa QaH QN Qam Qar QG Qt5 Qaz Qp0 QaJt QaeJ QajD Qh5 Qth QamW Qab8 QaJs QaPa QaUI QqW Qpp QaS3 Qsu QaS4 QaYc QwR QaWW QaOg QoG QoA Qad QbW.
Open Scope N_scope.


Definition prior_scan_state {F}(cut:word 64)(scan u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(X:word 64->N->Prop) sources (watched:word 64->N->Prop) :=
prior_payload_at cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched /\
(forall p k,watched p k ->X p k) /\owns_kept watched scan u.

Theorem returning_cut_tail_at_items {F}(cut:word 64)(initial scan last baseline:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (wanted:word 64->Prop) lo rv (Carry:(word 64->N->Prop)->state 64 F->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\account_scan_workspace u bs tx buf arr msg owns X /\Carry X u) /\index_message_separation u msg) /\index_scan_observations baseline u tx wanted /\storage_outer_snapshot scan u tx in
(forall X u v,state_frame v=state_frame u ->Carry X u ->Carry X v) ->
(forall X u v,memaddrs v=memaddrs u ->be v=be u ->owns_kept X u v ->Tables X u ->Tables X v ->account_scan_workspace u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(builder_index_name true)=FLOOKUP(globals u)(builder_index_name true) ->prior_writer_effect cut u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial storage_outer_tail scan ->Inv scan ->
w2n bs<=w2n arr+128 ->(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
(forall inner x s X key slot,reached storage_outer_tail scan builder_storage_scan inner ->Inv inner ->
reached builder_storage_scan inner storage_scan_body x ->Inv x ->reached storage_scan_body x (function_body guestFn_add_storage_write)s ->
Inv s ->Tables X s ->Carry X s ->account_scan_workspace s bs tx buf arr msg owns X ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->
owned_query 32 X slot) ->
(forall (vs:list(panSem.v 64)) p ls rt,lookup_code guest_table(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached storage_outer_tail scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,has_word s(strlit "addr")a ->indexed_transaction_address s tx a) ->Inv t) ->
evaluate(storage_outer_tail,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index Run.
assert(Frames:forall u v,state_frame v=state_frame u ->Inv u ->Inv v).
{ intros u v E (((X & Ts & Work & Extra) & Sep) & Obs & Snap);split;[split|].
- exists X;split;[exact(indexed_storage_loop_frame u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(account_workspace_frame u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(index_separation_same_frame u v msg E Sep).
- exact(conj(scan_observations_trans baseline u v tx wanted Obs(scan_observations_same_frame u v tx wanted E))(storage_outer_snapshot_frame scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,state_frame(state_frame u)=state_frame u)by(intros [];reflexivity).
pose proof AtStart as(((X0 & T0 & _) & _) & _).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached storage_outer_tail scan builder_storage_scan inner ->Inv(state_frame inner) ->
normal_frame builder_storage_scan inner Inv builder_storage_scan).
{ intros inner Inner StartInner.
destruct(Frames (state_frame inner) inner (eq_sym(Id inner))StartInner)as(_ & _ & SInner).
destruct(started_storage_inner_address initial scan inner bs tx msg fence first owns (proj1 M) Root Inner Runtime SInner)as(selected & Field & SelectedKey).
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(storage_scan_item_frame inner Inv (path_code _ _ (proj1 M) _ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Pin;pose proof(reached_trans _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _ (Id t)).
pose proof(reached_trans _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames (state_frame s) s(eq_sym(Id s))Pin)as Live.
unfold listed_builder_call,builder_storage_changes in Allow;cbn[existsb]in Allow.
pose proof Live as(((X & Ts & Work & Extra) & Sep) & Obs & Snap).
pose proof(storage_outer_key_between scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Live).
intros a Arg;unfold lookup_code in Look;destruct QajD.storage_index_caller_checked as(_ & _ & _ & _ & _ & Decl).
rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(inner_storage_index_caller_address initial inner s a (proj1 M) InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as <-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct QaeJ.add_decl as(ps & sh & Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(add_entry_caller initial scan s(proj1 M)Root R)as(caller & key & slot & idx & nv & _ & _ & _ & A & K & I & V & Shape & _).
pose proof(Keys inner x s X key slot Inner (Frames _ inner(eq_sym(Id inner))StartInner) Item (Frames _ x(eq_sym(Id x))InvX) InItem Live Ts Extra Work A K)as Qs.
pose proof(inner_add_entry_caller_address initial inner s key (proj1 M) InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as <-.
rename selected into key;destruct CurrentKey as(outer & SlotField & Indexed).
pose proof(indexed_storage_workspace_query s bs tx buf arr msg fence first owns X key outer (proj1(proj1 Ts)) Work SlotField Indexed)as Q.
assert(O:exists outer,gas_cell s tx 32=Word outer /\indexed_row_key s outer key)by(exists outer;auto).
destruct(indexed_storage_workspace_add initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(reached_trans _ _ _ _ _ _ Root R) Ts Sep Work Order A K I V Shape Q Qs O E)as((Post & Stable) & Wt & (Desc & Words) & Outer & Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct ProofBatch0112.QaBl.storage_add_keeps_true_index as(Checked & AtTrue).
pose proof(run_keeps_key _ _ Checked (_,s)(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root R)) AtTrue _ _ E)as Name.
assert(Effect:prior_writer_effect cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(apply_prior_writer_effect cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_ & _ & _ & Ic & Cover).
destruct(protected_storage_add_preserves_ownership initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more (fun _=>False) M Base(reached_trans _ _ _ _ _ _ Root R)
Bound Reg (proj1(proj2 Ts)) Sep Cover (fun h ix H N R0=>Ic h ix H R0(or_intror N))
ltac:(intros a Bad;contradiction) A K I V Shape Q Qs O E)as(Grow & Names & (End & _) & _).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(scan_observations_trans baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(storage_outer_snapshot_step scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps & sh & Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(indexed_storage_workspace_remove initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post & Stable) & Wt & (Desc & Words) & Outer & Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct ProofBatch0112.QaJq.storage_remove_keeps_true_index as(Checked & AtTrue).
pose proof(run_keeps_key _ _ Checked (_,s)(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root R)) AtTrue _ _ E)as Name.
assert(Effect:prior_writer_effect cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(apply_prior_writer_effect cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_ & _ & _ & Ic & Cover).
destruct(protected_storage_remove_preserves_ownership initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more (fun _=>False) M Root R
Bound Reg (proj1(proj2 Ts)) Sep Cover (fun h ix H N R0=>Ic h ix H R0(or_intror N))
ltac:(intros a Bad;contradiction) E)as(Grow & Names & (End & _) & _).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(scan_observations_trans baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(storage_outer_snapshot_step scan s t _ _ tx Snap E Outer))]. }
apply(Frames (state_frame last)last(eq_sym(Id last))).
exact(storage_outer_frame_from_scans initial scan Inv (proj1 M) Root Calls scan last _ (reached_root _ _) Run Logic.I (Frames scan _ (Id scan)AtStart)).
Qed.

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

Theorem returning_cut_stable_tail(cut:word 64)(initial scan last baseline bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (wanted:word 64->Prop) lo rv hp outer sources(wlo:N)(watched:word 64->N->Prop):
let Carry:=fun X u=>storage_iterator_rows u hp sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\(history_stable_rows scan u bs tx sources /\mark_step scan u bs tx) /\(message_warm_order scan msg ->scan_headers u msg) /\prior_scan_state cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched /\(linked_block_index bentry bs ->linked_block_index u bs) /\(builder_rows_carry bentry bs bo arr tx buf wlo u /\(forall a,contained_word tx 72 a ->memory u a=memory bentry a)) in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\account_scan_workspace u bs tx buf arr msg owns X /\Carry X u) /\index_message_separation u msg) /\index_scan_observations baseline u tx wanted /\storage_outer_snapshot scan u tx in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial storage_outer_tail scan ->Inv scan ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
storage_iterator_directory scan tx hp outer sources ->88<=w2n(block_key_address bs) ->w2n bo+88<=w2n arr ->
(forall (vs:list(panSem.v 64)) p ls rt,lookup_code guest_table(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached storage_outer_tail scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,has_word s(strlit "addr")a ->indexed_transaction_address s tx a) ->Inv t) ->
evaluate(storage_outer_tail,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index Run.
refine(returning_cut_tail_at_items cut initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R & P & (St & Mark) & Hdr & (Payload & Includes & Past) & Link & (Q & Rw & Wy & W24) & Tx);split;[exact(storage_iterator_rows_frame u v hp sources X E R)|split;[exact(builder_storage_peer_frame u v bs bo buf _ E P)|split;[exact(conj(history_stable_frame scan u v bs tx sources E St)(mark_step_trans scan u v bs tx Mark (mark_step_frame u v bs tx E)))|]]].
split;[intro Seed;exact(scan_headers_frame u v msg E(Hdr Seed))|split;[exact(conj(prior_frame_at cut scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched E Payload)
(conj Includes(fun p k a J C=>eq_trans(f_equal(fun z=>memory z a)E)(Past p k a J C))))|split;[intro I;exact(block_index_frame u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(storage_index_protected_frame u v bs tx buf arr E Q)|split;[exact(represented_rows_frame u v bs _ E Rw)|split]].
+ intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+ intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R & P & (St & Mark) & Hdr & (Payload & Includes & Past) & Link & (Q & Rw & Wy & W24) & Tx);split;[exact(storage_iterator_rows_kept u v hp sources X R D B W)|split].
+ refine(indexed_storage_peers_after_writer u v bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns X _ (proj1 Tu)(proj1 Tv) Work Order Floor Low Before Fit (proj1(proj2 Tu)) _ P W Name).
intros b len (row & Member & Width & Seg);exact(proj2(R row Member Width)b len Seg).
+ assert(MarkV:mark_step scan v bs tx).
{ refine(mark_step_trans scan u v bs tx Mark _).
exact(mark_step_writer u v bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns X
(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Tu))
(proj2(proj2(proj2(proj2 Work)))) W). }
split;[exact(conj(history_stable_writer scan u v bs tx msg fence first owns X sources (proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work)))) D B W St)MarkV)|].
split;[intro Seed;exact(scan_headers_kept u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(conj(Effect scan sources watched Payload)
(conj Includes(fun p k a J C=>eq_trans(W p k a(Includes p k J)C)(Past p k a J C))))|]].
split;[intro I;exact(kept_runtime_index u v bs tx msg fence first owns X (proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work)))) W D B (Link I))|].
split;[|intros a Ca;rewrite(owns_kept_tx72 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(storage_index_protected_step u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_ & _ & Prefix & _ & _).
split;[exact(owns_kept_rows u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X
(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
* intros y G Ly Ky;unfold contained_word in G.
rewrite(W _ _ y Prefix ltac:(unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold contained_word;lia) Ly Ky).
* intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _ (bo+n2w off)%w Prefix ltac:(unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0 & T0 & _) & _) & _).
destruct Ii as(_ & _ & Snapshot).
destruct Ix as(((Xi & Ti & Wi & RowsI & _) & _) & _).
apply(directory_iteration_slot_owned initial scan inner x en bs tx msg fence first owns hp outer sources X slot (proj1 M) Root Inner Item At Sl (proj1(proj1 T0)) Dir Snapshot).
+ intros row In Width Local;exact(proj1(RowsI row In Width)).
+ intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part) W).
Qed.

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

Import panLang.
Local Example directory_tail_index_entry:FLOOKUP guest_table(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_idx_start_storage,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

 

 
Theorem initialized_cut_tail (cut:word 64) input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (wanted:word 64->Prop) lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys storage_outer_tail scan ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\(history_stable_rows scan u bs tx sources /\mark_step scan u bs tx) /\(message_warm_order scan msg ->scan_headers u msg) /\prior_scan_state cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched /\(linked_block_index bentry bs ->linked_block_index u bs) /\(builder_rows_carry bentry bs bo arr tx buf wlo u /\(forall a,contained_word tx 72 a ->memory u a=memory bentry a))) /\index_message_separation u msg) /\index_scan_observations baseline u tx wanted /\storage_outer_snapshot scan u tx in
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
storage_iterator_directory scan tx hp0 outer sources ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(block_key_address bs) ->
(forall s X,reached storage_outer_tail scan (function_body guestFn_idx_start_storage)s ->Inv s ->Tables X s ->account_scan_workspace s bs tx buf arr msg owns X ->prior_scan_state cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
(forall addr,has_word s(strlit "addr")addr ->indexed_transaction_address s tx addr) ->
scoped_storage_sites start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X (scan_live_regions s sources) /\
forall t v,evaluate(function_body guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Tables (read_mark_regions s t X) t ->account_scan_workspace t bs tx buf arr msg owns (read_mark_regions s t X) ->
storage_iterator_rows t hp0 sources (read_mark_regions s t X) ->
prior_scan_state cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (read_mark_regions s t X) sources watched) ->
evaluate(storage_outer_tail,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
refine(returning_cut_stable_tail cut start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo watched M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Sys At) Entry Order Floor ltac:(unfold sourceBase in Low;lia) Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof Live as(((X & Ts & Work & Rows & G & (St & Mark) & Hdr & Cache & Link & ((Prot & Rws & Wy & W24) & TxS)) & Stable) & Obs & Snap).
assert(KB:FLOOKUP(globals s)builder_key=Some(ValWord buf))by(rewrite(system_builder_key_frame sys s _ (path_code _ _ (proj1 M) _ _ Sys)(reached_trans _ _ _ _ _ _ At Here));exact Key).
pose proof(Sites s X Here Live Ts Work Cache KB KeyAt)as(S & NextData).
destruct Ts as(Reg & Cov & Sep & Header).
assert(Room:forall h,heap_ptr_at s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_ & h0 & parts & records & zones & old & fresh & ix & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & _).
unfold heap_ptr_at in Ptr,P;rewrite P in Ptr;injection Ptr as <-;lia. }
pose proof(reached_return_time _ _ _ _ Here)as Time;rewrite Run,E in Time;cbn[snd]in Time.
pose proof(proj1(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(start_kept_geometry s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)
as(hu & os0 & r72 & fs & Hu & B0 & B72 & Tr & Rd & TxHu & Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=block_key_address bs /\len=receipt_region_size(block_key_address bs)arr).
set(extra:=fun b len=>(storage_iterator_segments sources b len \/start_kept bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])(os0++[r72]))
by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->reusable_instance_ready s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->instance_ready s hu r).
{ pose proof(proj2(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq & parts0 & records0 & zones0 & old0 & fresh0 & ix0 & Hq & _ & Bp & _ & Gp & StrongP & _).
assert(Ehq:hq=hu)by(unfold heap_ptr_at in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(reusable_bound_rows_agree s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->instance_ready s hp ix ->
(forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\
(forall b len,extra b len ->segment_apart b len buf 64) /\apart_from extra r /\apart_from extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1 & A1 & R1 & I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2 & A2 & R2 & I2).
assert(Ehp:hp=hu)by(unfold heap_ptr_at in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(reusable_address_unique s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_ & (_ & S1) & _);destruct B72 as((_ & S2) & _);change(gas_cell s bs 72=Word(table_address r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len [[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold receipt_region_size;lia]|split;[intros b len [[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold receipt_region_size;lia]|split]].
- intros b len c w [[C|C]|(-> & ->)] Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w [[C|C]|(-> & ->)] Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1 & _).
pose proof(ready_segments_above s hu ix Ready c w Sg)as Up;left;unfold receipt_region_size;lia. }
destruct(indexed_workspace_with_scope input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra (scan_live_regions s sources) D Sys (reached_trans _ _ _ _ _ _ At Here) U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W))))) Room Header Sep Cov KeyAt Both
(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[
left;left;exact C0|
right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|
right;left;exact C0])) S E ltac:(lia))as((Wt & Post) & StableT & Observed & Outer & Kept & NewGeometry & Moved & Row72 & MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(storage_iterator_rows_extend s t hp0 sources X (read_mark_regions s t X) Rows Dom Byte (fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(builder_storage_peer_subset t bs bo buf extra(storage_iterator_segments sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(storage_index_protected_start s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(block_key_address bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold contained_word,receipt_region_size;lia. }
assert(WyT:forall y:word 64,contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))y ->wlo<=w2n y ->w2n(block_key_address bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold contained_word in Gy;rewrite(GCell y ltac:(lia) ltac:(lia));exact(Wy y ltac:(unfold contained_word;lia) Ly Ky). }
assert(W24T:forall off,16<=off /\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia) ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,contained_word tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow & MovedIx).
assert(KeepStart:owns_kept(start_kept bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(indexed_storage_workspace_layout t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(read_mark_regions s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)
as(origin & registry & Rr & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & NameT & SizeT & (LiveT & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _ & _).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_ & _ & ApRow & _).
assert(Bt:List.Forall2(represents_block_row t bs)block_rows os0).
{ apply(represents_list_kept s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia) block_row_offsets);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->reusable_instance_ready t hpt r).
{ intros r I;apply(rows_kept_ready s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:rows_at_base t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1 & o2 & B1' & B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(reusable_rows_unique t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(fresh_instance_is_reusable t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(reusable_address_unique t hp' hpt r' row(fresh_instance_is_reusable t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(fresh_instance_is_reusable t hpt row ReadyRow)).
destruct Br as((_ & S1) & _);destruct SlotRow as(_ & S2);change(gas_cell t bs 72=Word(table_address r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(MarkT:mark_step scan t bs tx).
{ refine(mark_step_trans scan s t bs tx Mark _).
exact(storage_mark_step input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X
(scan_live_regions s sources) D Sys (reached_trans _ _ _ _ _ _ At Here) U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W))))) Room KeyAt S E ltac:(lia)). }
assert(StT:history_stable_rows scan t bs tx sources).
{ refine(history_stable_step scan s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:message_warm_order scan msg ->scan_headers t msg).
{ intro Seed.
refine(scan_headers_moved s t bs tx msg fence first owns buf Runtime (Hdr Seed) (conj Grow MovedIx) MsgPeer _).
pose proof Runtime as(hh0 & oss & fss & wss & PtrR & _ & _ & _ & _ & _ & MFR & FHR & _).
apply(scan_message_words s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:linked_block_index bentry bs ->linked_block_index t bs).
{ intro InitialIndex.
pose proof(storage_sites_linked input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X (scan_live_regions s sources) D Sys (reached_trans _ _ _ _ _ _ At Here) U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W))))) Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _ (read_mark_regions s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj (conj StT MarkT)(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(scan_observations_trans baseline s t tx wanted Obs Observed)(storage_outer_snapshot_step scan s t _ _ tx Snap E Outer))).
Qed.
End QMY.

Module QOY.
Import QLy Qiz Qh5 Qar.
Import QuF.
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

Import Qaw QCR QaP3 Qd4 Qas QuI Qid QT Qah Qbl Qap QBU Qak Qgo Qep Qrt Qto QQ Qa7 QkA Qai Qaf QJ QaYr QLU QMY QAk Qaa QN Qam QG Qt5 Qlf Qaz Qp0 QajD QqW Qpp Qsu Qfl QdJ.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Theorem storage_loop_watched (cut:word 64) input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys storage_outer_tail scan ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let wanted:=system_early_catalog_cells pl bo in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\(history_stable_rows scan u bs tx sources /\mark_step scan u bs tx) /\(message_warm_order scan msg ->scan_headers u msg) /\prior_scan_state cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched /\(linked_block_index bentry bs ->linked_block_index u bs) /\(builder_rows_carry bentry bs bo arr tx buf wlo u /\(forall a,contained_word tx 72 a ->memory u a=memory bentry a))) /\index_message_separation u msg) /\index_scan_observations baseline u tx wanted /\storage_outer_snapshot scan u tx in
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
storage_iterator_directory scan tx hp0 outer sources ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(block_key_address bs) ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
message_warm_order scan msg ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(storage_outer_tail,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey
Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut.
refine(initialized_cut_tail cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv lower hp0 outer sources wlo watched D Sys At U Pair Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _ Run Cut).
intros u X Hit Live Ts Work ((L & ws & item & W & Data & (Band & FromMid) & High & Watch) & Inc & Past) KB ScanIx.
destruct Live as(((Y & _ & _ & _ & Peers & _ & Hdr & _ & _ & ((Prot & _) & _)) & _) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as ToMid.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
destruct(storage_index_caller start scan u (proj1 M) ToMid Hit)as(call0 & addr & slot & _ & _ & _ & Addr & _).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) storage_outer_tail scan _ _
(path_code _ _ (proj1 M) _ _ ToMid)ltac:(vm_compute;reflexivity) Hit));exact W. }
split.
- refine(beacon_scan_sites start scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources
(proj1 M) ToMid Hit ltac:(lia) Ts Prot _).
exact(scan_inputs_at_cut cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
D Sys Site Time U Pair Nib SP PL Before ltac:(lia) ArrBuf BufTx Floor Above Below Room Size Al Work KB
(ex_intro _ addr(conj Addr(ScanIx addr Addr))) Prot Peers Ts (Hdr Warm) Data World Band Ord KeyBound High).
- intros t v RunIdx Post _ _.
destruct(prior_scan_step_at cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched
D Sys Site Time U Pair Nib SP PL Before ltac:(lia) ArrBuf BufTx Floor Above Below Room Size Al Work KB
(ex_intro _ addr(conj Addr(ScanIx addr Addr))) Prot Peers Ts (Hdr Warm) Data World Band RunIdx High Post scan W FromMid Watch)as(Kept & New).
split;[exact New|split].
+ intros p k0 J;left;exact(Inc p k0 J).
+ intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.


Theorem storage_loop_at_cut (cut:word 64) input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys storage_outer_tail scan ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let wanted:=system_early_catalog_cells pl bo in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\(history_stable_rows scan u bs tx sources /\mark_step scan u bs tx) /\(message_warm_order scan msg ->scan_headers u msg) /\scan_payload_at cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources /\(linked_block_index bentry bs ->linked_block_index u bs) /\(builder_rows_carry bentry bs bo arr tx buf wlo u /\(forall a,contained_word tx 72 a ->memory u a=memory bentry a))) /\index_message_separation u msg) /\index_scan_observations baseline u tx wanted /\storage_outer_snapshot scan u tx in
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
storage_iterator_directory scan tx hp0 outer sources ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(block_key_address bs) ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
message_warm_order scan msg ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(storage_outer_tail,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey
Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut.
pose proof(storage_loop_watched cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo
(fun _ _=>False) D Sys At U Pair Key)as Step.
assert(Start:Inv scan)by exact Entry.
destruct Start as(((X & Ts & Work & Rows & Peers & Marks & Hdr & (L & w & item & W & Data & Band & High) & Rest) & Sep) & Obs).
specialize(Step ltac:(split;[split;[exists X|exact Sep]|exact Obs];
refine(conj Ts(conj Work(conj Rows(conj Peers(conj Marks(conj Hdr(conj _ Rest)))))));
split;[|split;[intros p k0 J;contradiction|intros p k0 a J;contradiction]];
split;[exact L|exists w,item];refine(conj W(conj Data(conj Band(conj High _))));
split;[|split;[intros flag h r P N R b l c m J;contradiction|split;[intros b l c m J;contradiction|intros b l J;contradiction]]];
destruct High as(_ & Rt & _ & hp & parts & records & zones & old & fresh & ix &
H & B & C & D0 & E & F1 & G & I & J & K & L0 & M & N1 & O & P & Q & R & (Heat & _) & IX);
split;[exact(runtime_subset scan bs tx msg fence first _ _ Rt(fun _ _ A=>False_rect _ A))|exists hp,parts,records,zones,old,fresh,ix];
do 17(split;[assumption|]);split;[split;[exact Heat|intros p l A;contradiction]|exact IX])
Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey
Nib SP PL Above Below Room Size Ord KeyBound Warm Time Run Cut).
destruct Step as(((Y & Ty & Wy & Ry & Py & My & Hy & ((Ly & wy & next & World & Dy & By & HighY & _) & _) & RestY) & SepY) & ObsY).
split;[split;[exists Y|exact SepY]|exact ObsY].
refine(conj Ty(conj Wy(conj Ry(conj Py(conj My(conj Hy(conj _ RestY))))))).
split;[exact Ly|exists wy,next;exact(conj World(conj Dy(conj By HighY)))].
Qed.
End QOY.

Module QQ8.
Import QuF.
Import Qac.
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

Import Qaw QCR QaP3 Qd4 Qas QuI Qid QT Qah Qbl Qap QBU Qak Qgo Qep Qrt Qto QQ Qa7 QkA Qai Qaf QJ QaYr QMY QAk Qaa QN Qam QG Qt5 Qlf Qaz Qp0 QajD QqW Qpp Qsu Qfl QdJ.
Import QOY Qzj Q6o Qmb QaIN Q8F.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Theorem history_storage_loop input ctxt s0 k sys scan last final ws baseline(bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys storage_outer_tail scan ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let cut:=history_cut arr in
let wanted:=system_early_catalog_cells pl bo in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\(history_stable_rows scan u bs tx sources /\mark_step scan u bs tx) /\(message_warm_order scan msg ->scan_headers u msg) /\scan_payload_at cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources /\(linked_block_index bentry bs ->linked_block_index u bs) /\(builder_rows_carry bentry bs bo arr tx buf wlo u /\(forall a,contained_word tx 72 a ->memory u a=memory bentry a))) /\index_message_separation u msg) /\index_scan_observations baseline u tx wanted /\storage_outer_snapshot scan u tx in
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->Inv scan ->
w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
storage_iterator_directory scan tx hp0 outer sources ->
storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n bo ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
message_warm_order scan msg ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(storage_outer_tail,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->
FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->state_frame final=state_frame last ->
Inv last /\exists next,scan_cache_data final ws bs (n2w 88) cut
(fun p k=>segment_apart p k packet 96) next.
Proof.
intros D start Sys At U Pair cut wanted owns Tables Inv Key Entry Floor BoArr ArrBuf BufTx Al Selected Directory Ord KeyBo Nib SP PL Room Size Warm Time Run Cut W Exit.
pose proof Ord as(BsKey & _).
assert(Min:sourceBase<=w2n bs /\88<=w2n pl).
{ unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in SP;lia. }
assert(End:w2n cut+176=w2n arr+128)by(apply history_cut_end;lia).
pose proof(storage_loop_at_cut cut input ctxt s0 k sys scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo D Sys At U Pair Key Entry
ltac:(lia) Floor (proj1 Min) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(pose proof(w2n_lt arr);lia)
ltac:(lia) BufTx Al Selected Directory ltac:(lia) KeyBo BoArr ArrBuf BsKey Nib SP PL ltac:(lia) ltac:(lia) Room Size Ord ltac:(lia) Warm Time Run Cut)as Done.
split;[exact Done|].
destruct Done as(((X & Ts & _ & _ & _ & _ & _ & (Low & w & item & W0 & Data & (Band & _) & _) & _) & _) & _).
rewrite W in W0;injection W0 as <-.
pose proof(proj1(proj1 Ts))as(h & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
pose proof(scan_data_frame last final ws bs pl cut X item Low Exit Data)as Post.
exists item;refine(scan_band_exit final ws bs (n2w 88) cut item buf tx packet ltac:(lia) _).
destruct Post as(Start & Place & Slot & Width & Header & Ready & Loc & _).
split;[change(w2n(n2w 88:word 64))with 88;lia|].
refine(conj Place(conj Slot(conj Width(conj Header(conj Ready(conj _ Band)))))).
intros p len J;specialize(Loc p len J);change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QQ8.

Module QPG.
Import QuF.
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

Import Qaw Qmb QMq QCR Qd4 Qas QQS QuI Qid QT Qbl Qap QBU Qgo Qep Qrt QvJ Qto Qa7 QkA Qai QJ Qac Qzj Qt5 QQ8 QAk QaQ QN Qam QG Qaz Qp0 QqW Qpp Qsu Qfl QdJ.
Import QK9 QE0 QF1 Qa3 Qbe QbK Qar QY QaJ QaH QU Qad.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Lemma history_source_peers {F}(s:state 64 F)bs tx msg fence first bo buf dir(owns X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/ X b n) ->
named_storage_index_span s dir tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
(forall p k,X p k ->w2n fence<=w2n p) ->
builder_storage_peer_facts s bs bo buf X.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Span Before Hi Above hp r ix Ptr (_ & (_ & Slot) & _ & _ & _ & Ready & _) Name Width Live.
assert(h=hp)by(unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
destruct(row_binding_member s bs _ os account_index_table Block ltac:(apply List.in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _).
assert(I:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q I)as(Rq & Apart).
change(gas_cell s bs 72=Word(table_address q))in Field.
assert(r=q)by(apply(reusable_address_unique s hp hp r q Ready Rq);congruence);subst r.
split;[|split;[|split]].
- intros b m S;specialize(Above b m S);pose proof(Bounds b m(or_intror S));lia.
- intros b m S;specialize(Above b m S);unfold segment_apart;lia.
- intros b m c k S P;exact(Apart b m c k(or_intror S)P).
- intros b m c k S P;specialize(Above b m S);pose proof(Span hp ix Ptr Name Live c k P);unfold segment_apart;lia.
Qed.

 
Theorem history_storage_from_accounts input ctxt s0 k sys scan last final ws (bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys storage_outer_tail scan ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let cut:=history_cut arr in
let wanted:=system_early_catalog_cells pl bo in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\(history_stable_rows scan u bs tx sources /\mark_step scan u bs tx) /\(message_warm_order scan msg ->scan_headers u msg) /\scan_payload_at cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources /\(linked_block_index bentry bs ->linked_block_index u bs) /\(builder_rows_carry bentry bs bo arr tx buf wlo u /\(forall a,contained_word tx 72 a ->memory u a=memory bentry a))) /\index_message_separation u msg) /\index_scan_observations scan u tx wanted /\storage_outer_snapshot scan u tx in
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
forall reserve X,
window_scan_state reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
account_scan_workspace scan bs tx buf arr msg owns X ->
storage_iterator_rows scan hp0 sources X ->
runtime_tables_owning scan bs tx msg fence first(fun b n=>owns b n \/storage_iterator_segments sources b n) ->
(forall p k,storage_iterator_segments sources p k ->w2n fence<=w2n p) ->
scan_payload_at cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
(linked_block_index bentry bs ->linked_block_index scan bs) ->
builder_rows_carry bentry bs bo arr tx buf wlo scan ->
(forall a,contained_word tx 72 a ->memory scan a=memory bentry a) ->
index_message_separation scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->
w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
storage_iterator_directory scan tx hp0 outer sources ->
storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n bo ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
message_warm_order scan msg ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(storage_outer_tail,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->
FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->state_frame final=state_frame last ->
Inv last /\exists next,scan_cache_data final ws bs (n2w 88) cut
(fun p k=>segment_apart p k packet 96) next.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X (Reg & Window & Sep & Read & Cover) Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before
Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit.
pose proof(storage_window_span scan dir buf tx reserve Window)as Span.
assert(HeadFloor:storage_index_header_floor scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd (table_address ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(history_source_peers scan bs tx msg fence first bo buf dir owns (storage_iterator_segments sources) Rt Span Before Hi Above)as Peers.
pose proof(history_stable_seed scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:message_warm_order scan msg ->scan_headers scan msg).
{ destruct Rt as(h & os & fs & ws0 & _ & _ & _ & _ & Bound & FM & _).
exact(scan_headers_at_mid scan msg dir tx Span ltac:(lia)). }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj (conj St(mark_step_frame scan scan bs tx eq_refl))(conj Hdr(conj Payload(conj Link(conj Carry Tx))))))))).
- exact(conj(scan_observations_same_frame scan scan tx wanted eq_refl)(storage_outer_snapshot_start scan tx)). }
exact(history_storage_loop input ctxt s0 k sys scan last final ws scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources wlo
D Sys Path U P Key Initial Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Time Run Cut Name Exit).
Qed.
End QPG.

Module QJu.
Import QgM.
Import QuF.
Import QwI.
Import Qq9.
Import QY QZ Qam.
Import QFY.
Import HostMemory.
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
Import Qaw Qiq QcA Qmb Qq9 QbF Qd4 Qas Qid QT Qah QU Qbl Qoa Qap QBU Qgo Qep Qrt QE0 Qdi Qa7 QkA Qcb Qai Qaf QJ Qde Qac QoZ QkB Qxs QpM Qua Qzj QqC Qus Qt5 QPG QvN Qaa QN Qam Qar QG Qaz Qp0 Qth QqW Qpp Qfl QoA QbY Qbz Qad QdJ QBS.
Import Qw4 Qto QuI.
Import Qsu QAk.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Theorem history_builder_storage input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state (scan_high_arrays (history_cut arr) item) u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock final ->
storage_index_protected b bs tx buf arr ->rows_at_base b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->witness_cache_after_workspaces start ws ->message_warm_order b msg ->
state_frame b=state_frame en ->
receipt_cache_owner en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q) ->
builder_cache_layout en dir ->live_cache en ws item ->
history_source_publication tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_scan_limits en dir tx ->96<=w2n stop-w2n packet ->
iterator_publication tailfin en tx packet ->
history_seed_rows item seed (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first ->
has_word out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(builder_incorporation_call,b)=(None,final) ->
let High:=scan_high_arrays (history_cut arr) item in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_call en ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bs<=w2n dir ->
(forall a,system_early_catalog_cells pl bo a ->index_scan_word owns lo bs arr buf a) ->
exists mid,reached builder_incorporation_call b storage_outer_tail mid /\
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first /\
gas_cell mid bs 32=gas_cell b bs 32 /\account_snapshot b mid bs tx /\
scan_cache_data mid ws bs pl (history_cut arr) (scan_high_arrays (history_cut arr) item) item /\
exists X,(forall p k,seed p k ->X p k) /\Reg mid X /\account_scan_workspace mid bs tx buf arr msg owns X /\
exists hp0 outer sources hp old fresh warm,
heap_ptr_at tailfin hp0 /\storage_iterator_directory tailfin tx hp0 outer sources /\
storage_iterator_rows tailfin hp0 sources(storage_iterator_segments sources) /\
(forall w q,live_cache en w q ->apart_from(storage_iterator_segments sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) /\
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) /\
runtime_lookup_layout tailfin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm /\
(forall row,List.In row sources ->table_bytes row=32 ->
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)((old++fresh)++warm))row) /\
storage_iterator_directory mid tx hp0 outer sources /\
((forall row,List.In row sources ->table_bytes row=32 ->w2n packet+96<=w2n(table_address row)) /\
exists last rv,evaluate(storage_outer_tail,mid)=(Some(panSem.Return rv),last) /\
state_frame final=state_frame last /\clock final=clock last /\
(linked_block_index b bs ->linked_block_index last bs) /\
builder_rows_carry b bs bo arr tx buf lo last /\
(forall a,contained_word tx 72 a ->memory last a=memory b a) /\
(history_stable_rows mid last bs tx sources /\mark_step mid last bs tx) /\
storage_outer_snapshot mid last tx /\
(exists Z,indexed_storage_loop_state last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
account_scan_workspace last bs tx buf arr msg owns Z /\storage_iterator_rows last hp0 sources Z /\
builder_storage_peer_facts last bs bo buf(storage_iterator_segments sources) /\
scan_payload_at (history_cut arr) mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources) /\

exists next,scan_cache_data final ws bs (n2w 88) (history_cut arr)
(fun p k=>segment_apart p k packet 96) next).
Proof.
intros owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run High.
intros RootSys ToEn Key Time Input Sponge DirFloor Words.
assert(HighSeed:forall p k,High p k ->seed p k).
{ destruct Iterator as(_ & _ & chosen & _ & _ & _ & _ & Parts & _).
intros p k H;exact(proj2(Parts p k)(or_introl H)). }
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(builder_account_and_storage_stages b final CodeB Run)as(first_head & mid & _ & _ & _ & Site & _).
exists mid;split;[exact Site|].
destruct(history_account_scan input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin seed
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run Site)
as(Transport & StableB & _ & SepMid & _ & Link & Carry & Tx & (last & rv & Eval & Exit & Clock) & KeepBlock & _ & _ & _ &
X & Ext & RegX & WorkX & h0 & outer & sources & hp & old & fresh & warm & Ptr & Dir & Rows & Peer & Floor & Pair & Look & Sep & Directory & Use & MidData & _ & _ & Payload).
split;[exact Transport|].
split.
{ unfold gas_cell;apply KeepBlock;right;unfold contained_word.
rewrite frame_slot_offset by (pose proof(w2n_lt buf);lia);lia. }
split;[exact StableB|split;[exact MidData|]].
exists X;refine(conj Ext(conj RegX(conj WorkX _))).
exists h0,outer,sources,hp,old,fresh,warm.
refine(conj Ptr(conj Dir(conj Rows(conj Peer(conj Floor(conj Pair(conj Look(conj Sep(conj Directory _))))))))).
destruct Use as(Above & Use);split;[exact Above|].
destruct Use as((_ & Rt & _) & WarmMid & _ & RowX).
assert(InFence:forall p k,storage_iterator_segments sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & FM & _).
intros p k (r & J & W & Part);pose proof(reusable_table_start tailfin h0 r p k (proj1(Rows r J W)) Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & Bind & _).
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ (reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) builder_incorporation_call b _ _ (path_code _ _ C _ _ Build) eq_refl Site)).
change(FLOOKUP(globals(state_frame b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
destruct(history_storage_from_accounts input ctxt s0 fuel sys mid last final ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower h0 outer sources lo
D RootSys (reached_trans _ _ _ _ _ _ ToEn(reached_trans _ _ _ _ _ _ Build Site)) U P Key (scan_high_arrays (history_cut arr) item) X RegX WorkX RowX Rt InFence
(Payload PlLow HighSeed) Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align Words Directory Ord BO Input Sponge PL FitPacket ltac:(lia)
WarmMid Time Eval ltac:(lia) Name Exit)
as((((Z & Post & WorkZ & RowsZ & Geo & St & _ & PayloadZ & LinkZ & CarryZ & TxZ) & _) & _ & Snap) & Data).
exists last,rv;do 8(split;[assumption|]).
split;[exists Z;exact(conj Post(conj WorkZ(conj RowsZ(conj Geo PayloadZ))))|exact Data].
Qed.
End QJu.

Module QQf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qaw Qas Qbl Qoa QgX Qdi QkA QuA QaX7 Qyu Qac Qua Qbiq QaQ Qar Qpp QE2 Qad QaqF QBS.
Open Scope N_scope.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qus QFY QpM Qzj QnI QcA Qam QbW.

Lemma history_seed_span (t en b:S) bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws:
history_seed_rows item seed (w2n packet+96) t en bs pl rows n bo arr tx log buf msg fence first ->
state_frame b=state_frame en ->live_cache en ws item ->
history_source_publication t en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_bands bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->
w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
forall p len,seed p len ->
88<=w2n p /\24<=len /\(forall hp,heap_ptr_at b hp ->w2n p+len<=w2n hp) /\
w2n arr+128<=w2n p /\segment_apart p len packet 96 /\
(w2n p+len<=w2n tx \/ w2n packet+96<=w2n p).
Proof.
intros(h & outer & src & hp & old & fresh & warm & Parts & Ptr & _ & Rows & _ & _ & _ & _ & Both)
Frame Live (_ & _ & _ & _ & Keys) Bands Arr Bs Tx Order p len Part.
assert(Top:forall q,heap_ptr_at b q ->q=h).
{ intros q H;change(heap_ptr_at(state_frame b)q)in H;rewrite Frame in H.
unfold heap_ptr_at in H,Ptr;rewrite Keys in H by(cbn;tauto);rewrite Ptr in H;now injection H. }
destruct(proj1(Parts p len) Part)as[(Seg & Low)|Source].
- pose proof(history_cut_end arr Arr)as Cut.
destruct Live as(q & H & _ & _ & _ & _ & _ & _ & _ & Ready).
pose proof(inner_segment_span en q item p len (fresh_instance_is_reusable en q item Ready) Seg)as(_ & Wide & Fit).
assert(E:q=h)by(apply Top;change(heap_ptr_at(state_frame b)q);now rewrite Frame).
pose proof(Bands p len Seg)as Range.
split;[lia|split;[exact Wide|split]].
+ intros top At;rewrite(Top top At),<-E;exact Fit.
+ unfold segment_apart;lia.
- pose proof(storage_segments_in_heap t h src _ Rows Ptr p len Source)as(Start & Wide & Fit).
destruct Source as(r & I & W & J).
pose proof(inner_segment_span t h r p len (proj1(Rows r I W)) J).
pose proof(proj1(Both r I W)).
refine(conj Start(conj Wide(conj _ _))).
+ intros top At;rewrite(Top top At);exact(Fit h Ptr).
+ unfold segment_apart;lia.
Qed.
End QQf.

Module QO7.
Import Qam Ql2 Qp0.
Import Qq6.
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
Import QFY QlV Qua QcA QnI Qrf Qio Qdf QlH QHx Qwh QnG QvD Qar Qad QJ Qac.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma history_seed_directory (t en b:S) bs pl rows n bo arr tx log buf msg fence first (packet:word 64) dir seed item ws:
history_seed_rows item seed (w2n packet+96) t en bs pl rows n bo arr tx log buf msg fence first ->
state_frame b=state_frame en ->live_cache en ws item ->
cache_read_layout en dir ->history_scan_limits en dir tx ->w2n tx<=w2n packet ->
forall hp parts c k,directory_table_piece b hp dir 20 24 parts c k ->
forall p len,seed p len ->segment_apart c k p len.
Proof.
intros(h & outer & src & top0 & old & fresh & warm & Parts & _ & _ & Rows & _ & _ & _ & _ & Both)
Frame Live (top & ps & rs & zs & ix & Dir & _ & _ & Gap)
((bound & other & recs & zones & Catalog & Limit & _) & _) Low hp pieces c k Piece p len InSeed.
pose proof(f_equal (@memory 64 _) Frame:memory b=memory en)as Same.
destruct(proj1(Parts p len)InSeed)as[(Seg & _)|(r & I & W & J)].
- refine(Gap ws item Live c k (or_introl _) p len Seg).
refine(directory_read_piece_origin en b top hp dir ps pieces rs zs Dir _ c k (or_introl Piece)).
intros;now rewrite Same.
- assert(Read:directory_read_piece en bound dir other recs zones c k).
{ refine(directory_read_piece_origin en b bound hp dir other pieces recs zones Catalog _ c k (or_introl Piece)).
intros;now rewrite Same. }
pose proof(Limit c k Read);pose proof(proj1(Both r I W)).
pose proof(inner_segment_span t h r p len (proj1(Rows r I W)) J).
left;lia.
Qed.

Lemma history_seed_accounts (s:S) hp dir registry R X (seed:word 64->N->Prop):
accounts_inv s hp dir registry R X ->
(forall parts c k,directory_table_piece s hp dir 20 24 parts c k ->
forall p len,seed p len ->segment_apart c k p len) ->
accounts_inv s hp dir registry R (fun p len=>X p len \/seed p len).
Proof.
intros(Name & Low & A) Clear.
destruct(accounts_at_intro _ _ _ _ _ A)as(ks & ns & ord & half & AT).
refine(conj Name(conj Low (accounts_at_elim _ _ _ _ _ ks ns ord half _))).
refine(accounts_at_frame s s hp hp dir _ _ _ _ ks ns ord half AT (N.le_refl _) eq_refl eq_refl
(fun _ _ _ _ _=>eq_refl) _ (fun _ V=>V)).
apply separated_from_parts;intros p len Own c k Seg.
pose proof(accounts_at_table_piece s hp dir _ _ ks ns ord half c k AT Seg)as Piece.
destruct Own as[Private|[[Old|New]|Member]].
- exact(account_table_piece_apart _ _ _ _ _ _ _ _ _ _ A Piece (or_introl Private)).
- exact(account_table_piece_apart _ _ _ _ _ _ _ _ _ _ A Piece (or_intror(or_introl Old))).
- exact(Clear _ c k Piece p len New).
- exact(account_table_piece_apart _ _ _ _ _ _ _ _ _ _ A Piece (or_intror(or_intror Member))).
Qed.

Lemma history_seed_group (s origin:S) hp registry R packet X seed:
xgroup_inv X origin s hp registry R packet ->
x_separated seed hp registry R ->
xgroup_inv (fun p len=>X p len \/seed p len) s s hp registry R packet.
Proof.
intros((Group & Old & _) & Regions) New.
refine(conj (conj Group(conj _ (fun _ _ _ _ _=>eq_refl))) Regions).
intros p len [O|Nw];[exact(Old p len O)|exact(New p len Nw)].
Qed.

Lemma history_seed_workspace (s:S) bs tx buf arr msg owns X (seed:word 64->N->Prop):
account_scan_workspace s bs tx buf arr msg owns X ->
account_scan_workspace s bs tx buf arr msg owns (fun p len=>X p len \/seed p len).
Proof.
intros((K & Mark) & B & L & I & Look).
refine(conj (conj (or_introl K) _) (conj (or_introl B)(conj (or_introl L)(conj _ _)))).
- intros h r H R A p len P;left;exact(Mark h r H R A p len P).
- intros h r H R A p len P;left;exact(I h r H R A p len P).
- intros h old fresh warm H Bl Tx Msg G a C.
destruct(Look h old fresh warm H Bl Tx Msg G a C)as(p & len & Part & At).
exists p,len;exact(conj (or_introl Part) At).
Qed.
End QO7.

Module QRf.
Import Qam Ql2 Qp0.
Import Qq6.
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
Import QFY QlV Qua QcA QnI Qrf Qio Qdf QlH QHx Qwh QnG QvD Qar Qad QJ Qac.
Import QQf QO7 Qus QpM Qvh Qhy QyK Qse Qby QHF QvJ QbE.
Import QK9 QE0 Qzj Qq9 QPw Qgz.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem history_seed_ready (t en b:S) bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws:
history_seed_rows item seed (w2n packet+96) t en bs pl rows n bo arr tx log buf msg fence first ->
state_frame b=state_frame en ->live_cache en ws item ->
history_source_publication t en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_bands bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->
w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
cache_read_layout en dir ->history_scan_limits en dir tx ->
named_storage_window b dir buf tx (scan_high_arrays (history_cut arr) item) ->scan_index_separation b bs ->
transaction_fields_after_record b tx ->named_storage_index_covered b X ->
account_scan_workspace b bs tx buf arr msg owns X ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
xgroup_inv X origin b hp registry regions packet /\accounts_inv b hp dir registry regions X /\
private_storage_apart registry regions records zones /\
forall p len,seed p len ->
(forall c k,regions c k ->segment_apart p len c k) /\
forall ad r,registry ad r ->
(forall c k,instance_segments r c k ->segment_apart p len c k) /\segment_apart p len ad 24) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) ->
exists Y,(forall p k,seed p k ->Y p k) /\
window_scan_state (scan_high_arrays (history_cut arr) item) b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns Y /\
account_scan_workspace b bs tx buf arr msg owns Y.
Proof.
intros Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Span Sep Name Index Work
(Runtime & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q &
(Heat & (origin & registry & regions & Group & Accounts & Private & Away) & Named) & IX).
pose proof(ordered_transaction_read_pointer b bs tx msg fence first owns tx Runtime Name (N.le_refl _))as ReadBound.
exists (fun p len=>X p len \/seed p len).
refine(conj (fun _ _ H0=>or_intror H0) (conj _ (history_seed_workspace b bs tx buf arr msg owns X seed Work))).
refine(conj _ (conj Span(conj Sep(conj ReadBound _)))).
2:{ intros h r H0 Key R p len Part;left;exact(Index h r H0 Key R p len Part). }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj (conj Heat(conj _ Named)) IX).
exists b,registry,regions;refine(conj (history_seed_group b origin hp registry regions packet X seed Group _) (conj _ Private)).
- intros p len Part.
destruct(history_seed_span t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(Low & Width & Bound & _).
exact(conj Low(conj Width(conj (Bound hp A)(Away p len Part)))).
- exact(history_seed_accounts b hp dir registry regions X seed Accounts
(history_seed_directory t en b bs pl rows n bo arr tx log buf msg fence first packet dir seed item ws
Seed Frame Live Cache Limits Order hp)).
Qed.
End QRf.

Module QRg.
Import Base.
Import words.
Import panSem.
Import QF1 Qa1M QbE QaQ QY Qar Qbe QbK QbW Qbd QaJ QaR Qaz Qa2 Qam Qad QaD Qa3 Qgz QvJ Qvh Qa8A QV2 Qyl Qhy.
Open Scope N_scope.

Import finite_map.
Import QaH QK9 Qth QHF Qby Qtx QaX QHA QbrR.

 
Lemma history_index_peers {F}(s:state 64 F)bs tx msg fence first owns buf arr:
runtime_tables_owning s bs tx msg fence first owns ->
storage_index_protected s bs tx buf arr ->named_builder_indices_apart s ->
scan_index_separation s bs /\
forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b len,instance_segments ix b len ->segment_apart b len buf 64.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _) Prot Pair.
assert(R:forall r,List.In r(old++fresh) ->reusable_instance_ready s top r).
{ intros r J;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl J)))). }
split.
- split;[exact Pair|].
intros hp ix row P Name Si Ready Eq.
unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
destruct(row_binding_member s bs _ _ account_index_table Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & ListEq & (_ & Field) & _).
change(gas_cell s bs 72=Word(table_address q))in Field.
change(table_address row=theWord(gas_cell s bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(Member:List.In q(old++fresh))by(apply in_or_app;left;rewrite ListEq;apply in_elt).
assert(row=q)by(exact(reusable_address_unique s top top row q (fresh_instance_is_reusable s top row Ready)(R q Member) Eq)).
subst row;intros b len c k B C.
exact(proj1(proj2(Prot top old fresh ix Ptr Bl Tr R Name Si)) b len c k
(or_intror(or_intror(ex_intro _ q(conj Member B)))) C).
- intros hp ix P Name Si b len Seg.
unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
destruct(proj2(proj2(Prot top old fresh ix Ptr Bl Tr R Name Si)) buf 64 b len (conj eq_refl eq_refl) Seg);[now right|now left].
Qed.

 
Theorem history_index_from_prior {F}(prior s:state 64 F)bs tx msg fence first owns buf arr dir (keep:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->
storage_index_protected s bs tx buf arr ->named_builder_indices_apart s ->
storage_index_origin prior s ->
(forall h,heap_ptr_at prior h ->w2n h<=w2n tx) ->
(forall h ix,heap_ptr_at prior h ->FLOOKUP(globals prior)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready prior h ix ->w2n dir<=w2n(table_address ix) /\
apart_from(fun p k=>keep p k /\w2n p<w2n h)ix) ->
named_storage_window s dir buf tx keep /\scan_index_separation s bs.
Proof.
intros Rt Prot Pair Origin Limit Old.
destruct(history_index_peers s bs tx msg fence first owns buf arr Rt Prot Pair)as(Sep & Buf).
split;[|exact Sep].
intros hp ix H N I b len Seg.
destruct(Origin hp ix H N I)as(h & P & G & R).
destruct(Old h ix P G R)as(Low & Away).
pose proof(reusable_segment_above_address prior h ix b len (fresh_instance_is_reusable prior h ix R) Seg).
destruct R as(Base & Width & Wide & Live).
pose proof(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
specialize(Limit h P).
unfold storage_window;split;[lia|split;[lia|split;[exact(Buf hp ix H N I b len Seg)|]]].
intros p k K;destruct(N.lt_ge_cases (w2n p)(w2n h))as[Earlier|Later];[|left;lia].
destruct(Away p k b len (conj K Earlier) Seg);[now right|now left].
Qed.
End QRg.

Module QIi.
Import Qam Ql2 Qp0.
Import Qq6.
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
Import QFY QlV Qua QcA QnI Qrf Qio Qdf QlH QHx Qwh QnG QvD Qar Qad QJ Qac.
Import QQf QO7 Qus QpM Qvh Qhy QyK Qse Qby QHF QvJ QbE.
Import QK9 QE0 Qzj Qq9 QPw Qgz.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QRf QRg Qth Qtx QaX Qyl Qpp QbW.

 
Definition earlier_region (tx:word 64) prev (p:word 64) len :=
88<=w2n p /\16<=len /\w2n p+len<=w2n tx /\
forall c k,instance_segments prev c k ->segment_apart p len c k.

Lemma seed_earlier_region (t en:S) bs pl rows n bo arr tx log buf msg fence first (packet:word 64) seed item prev:
history_seed_rows item seed (w2n packet+96) t en bs pl rows n bo arr tx log buf msg fence first ->
cache_separation_step tx prev item ->
forall p len,seed p len ->forall c k,earlier_region tx prev c k ->segment_apart p len c k.
Proof.
intros(h & outer & src & hp & old & fresh & warm & Parts & Ptr & _ & Rows & _ & Floor & _)
Step p len Part c k (L & W & End & Clear).
destruct(proj1(Parts p len) Part)as[(Seg & _)|(r & I & Width & Seg)].
- destruct(Step c k L W End Clear p len Seg);[now right|now left].
- pose proof(inner_segment_span t h r p len (proj1(Rows r I Width)) Seg).
specialize(Floor r I);right;lia.
Qed.

Theorem history_seed_from_prior (sys t en b:S) prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws:
history_seed_rows item seed (w2n packet+96) t en bs pl rows n bo arr tx log buf msg fence first ->
state_frame b=state_frame en ->live_cache en ws item ->
history_source_publication t en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_bands bs arr tx packet item ->48<=w2n arr ->w2n bs<=w2n arr ->
w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
cache_read_layout en dir ->history_scan_limits en dir tx ->
live_cache sys v prev ->
(forall w0 i w q,live_cache sys w0 i ->live_cache en w q ->cache_separation_step tx i q) ->
storage_index_protected b bs tx buf arr ->named_builder_indices_apart b ->
storage_index_origin sys b ->(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->
(forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix) /\apart_from(instance_segments ix)prev) ->
transaction_fields_after_record b tx ->named_storage_index_covered b X ->
account_scan_workspace b bs tx buf arr msg owns X ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
xgroup_inv X origin b hp registry regions packet /\accounts_inv b hp dir registry regions X /\
private_storage_apart registry regions records zones /\
(forall c k,regions c k ->(c=packet /\ k=96) \/ earlier_region tx prev c k) /\
forall ad r,registry ad r ->
(forall c k,instance_segments r c k ->earlier_region tx prev c k) /\earlier_region tx prev ad 24) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) ->
exists Y,(forall p k,seed p k ->Y p k) /\
window_scan_state (scan_high_arrays (history_cut arr) item) b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns Y /\
account_scan_workspace b bs tx buf arr msg owns Y.
Proof.
intros Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits OldCache Reloc Prot Pair Origin Limit Old Name Index Work Input.
pose proof(Reloc v prev ws item OldCache Live)as Move.
destruct(history_index_from_prior sys b bs tx msg fence first owns buf arr dir
(scan_high_arrays (history_cut arr) item) (proj1 Input) Prot Pair Origin Limit)as(Window & Sep).
{ intros h ix H N R.
destruct(Old h ix H N R)as(Dir & Away).
split;[exact Dir|].
intros p k c len ((Seg & _) & _) Part.
destruct R as(Base & W & Wide & Content).
destruct(table_contents_segments _ _ _ _ _ _ Content Base Wide c len Part)as(L & Size & End).
specialize(Limit h H).
destruct(Move c len L ltac:(lia) ltac:(lia) (fun q l J=>Away c len q l Part J) p k Seg);[now right|now left]. }
refine(history_seed_ready t en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns X seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order Cache Limits Window Sep Name Index Work _).
destruct Input as(Runtime & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q &
(Heat & (origin & registry & regions & Group & Accounts & Private & Earlier & Slots) & Named) & IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj (conj Heat(conj _ Named)) IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
intros p len Part.
pose proof(seed_earlier_region t en bs pl rows n bo arr tx log buf msg fence first packet seed item prev Seed Move p len Part)as Clear.
split.
- intros c k Z;destruct(Earlier c k Z)as[(-> & ->)|Pre];[|exact(Clear c k Pre)].
destruct(history_seed_span t en b bs pl rows n bo arr tx log buf msg fence first packet stop seed item ws
Seed Frame Live Pub Bands Arr Bs Tx Order p len Part)as(_ & _ & _ & _ & Apart & _).
exact Apart.
- intros ad r Member;destruct(Slots ad r Member)as(Segs & RecordRange).
split;[intros c k Z;exact(Clear c k(Segs c k Z))|exact(Clear ad 24 RecordRange)].
Qed.
End QIi.

Module QJs.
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
Import Qmb Ql2 QIi QnI Qam Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

 
Theorem previous_private_regions (s origin:S) hp registry regions out X ws bs pl msg prev (tx arr:word 64):
xgroup_inv X origin s hp registry regions out ->
scan_cache_data s ws bs pl msg X prev ->
X (n2w 88)(w2n arr+128-88) ->w2n bs<=w2n arr ->w2n hp<=w2n tx ->
(forall c k,regions c k ->earlier_region tx prev c k) /\
forall ad r,registry ad r ->
(forall c k,instance_segments r c k ->earlier_region tx prev c k) /\earlier_region tx prev ad 24.
Proof.
intros(((Group & _) & Sep & _) & Bound & _) (_ & _ & _ & _ & _ & _ & Loc & High) Front Ord Hp.
assert(Clear:forall c k,88<=w2n c ->24<=k ->w2n c+k<=w2n hp ->
(forall p len,X p len ->segment_apart p len c k) ->earlier_region tx prev c k).
{ intros c k L Wide End Apart.
unfold earlier_region;split;[exact L|split;[lia|split;[lia|]]].
intros p len Part;destruct(Loc p len Part)as[(_ & E)|After].
- specialize(Apart _ _ Front);unfold segment_apart in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart;right;lia.
- destruct(Apart p len(High p len(conj Part After)));[now right|now left]. }
split.
- intros c k Z;destruct(Bound c k Z)as(L & W & End).
refine(Clear c k L W End _);intros p len Part.
destruct(Sep p len Part)as(_ & _ & _ & A & _);exact(A c k Z).
- intros ad r Member.
destruct(Group ad r Member)as(_ & _ & (_ & (Live & _) & _) & _ & Low & Limit).
split.
+ intros c k Seg.
destruct(inner_segment_span s hp r c k Live Seg)as(Start & Width & End).
pose proof(proj1 Live)as Base.
refine(Clear c k ltac:(unfold sourceBase in Base;lia) Width End _).
intros p len Part;destruct(Sep p len Part)as(_ & _ & _ & _ & Rows).
exact(proj1(Rows ad r Member)c k Seg).
+ refine(Clear ad 24 Low (N.le_refl _) Limit _).
intros p len Part;destruct(Sep p len Part)as(_ & _ & _ & _ & Rows).
exact(proj2(Rows ad r Member)).
Qed.
End QJs.

Module Q0e.
Import Qxs.
Import QgM.
Import QuF.
Import QwI.
Import Qq9.
Import QY QZ Qam.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Open Scope N_scope.

 
Local Opaque guest_table guestAst evaluate.
Theorem history_builder_from_publication input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state (scan_high_arrays (history_cut arr) item) u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock final ->
storage_index_protected b bs tx buf arr ->rows_at_base b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->witness_cache_after_workspaces start ws ->message_warm_order b msg ->
state_frame b=state_frame en ->
receipt_cache_owner en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q) ->
builder_cache_layout en dir ->live_cache en ws item ->
history_source_publication tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_scan_limits en dir tx ->96<=w2n stop-w2n packet ->
iterator_publication tailfin en tx packet ->
history_iterator_at (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first ->
live_cache sys v prev ->
(forall w0 i w q,live_cache sys w0 i ->live_cache en w q ->cache_separation_step tx i q) ->
named_builder_indices_apart b ->
storage_index_origin sys b ->(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->
(forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix) /\apart_from(instance_segments ix)prev) ->
transaction_fields_after_record b tx ->named_storage_index_covered b initialX ->
account_scan_workspace b bs tx buf arr msg owns initialX ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
xgroup_inv initialX origin b hp registry regions packet /\accounts_inv b hp dir registry regions initialX /\
private_storage_apart registry regions records zones /\
exists (last:state 64 HostMemory.HostMemory) prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,
xgroup_inv oldX prior last hp0 registry oldRegions oldPacket /\
scan_cache_data last oldWS bs oldPl oldMsg oldX prev /\
oldX (n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n tx /\
forall c k,regions c k ->(c=packet /\k=96) \/oldRegions c k) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) ->
has_word out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(builder_incorporation_call,b)=(None,final) ->
let High:=scan_high_arrays (history_cut arr) item in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_call en ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bs<=w2n dir ->
(forall a,system_early_catalog_cells pl bo a ->index_scan_word owns lo bs arr buf a) ->
exists seed,history_seed_rows item seed (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first /\
exists mid,reached builder_incorporation_call b storage_outer_tail mid /\
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first /\
gas_cell mid bs 32=gas_cell b bs 32 /\account_snapshot b mid bs tx /\
scan_cache_data mid ws bs pl (history_cut arr) (scan_high_arrays (history_cut arr) item) item /\
exists X,(forall p k,seed p k ->X p k) /\Reg mid X /\account_scan_workspace mid bs tx buf arr msg owns X /\
exists hp0 outer sources hp old fresh warm,
heap_ptr_at tailfin hp0 /\storage_iterator_directory tailfin tx hp0 outer sources /\
storage_iterator_rows tailfin hp0 sources(storage_iterator_segments sources) /\
(forall w q,live_cache en w q ->apart_from(storage_iterator_segments sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) /\
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) /\
runtime_lookup_layout tailfin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm /\
(forall row,List.In row sources ->table_bytes row=32 ->
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)((old++fresh)++warm))row) /\
storage_iterator_directory mid tx hp0 outer sources /\
((forall row,List.In row sources ->table_bytes row=32 ->w2n packet+96<=w2n(table_address row)) /\
exists last rv,evaluate(storage_outer_tail,mid)=(Some(panSem.Return rv),last) /\
state_frame final=state_frame last /\clock final=clock last /\
(linked_block_index b bs ->linked_block_index last bs) /\
builder_rows_carry b bs bo arr tx buf lo last /\
(forall a,contained_word tx 72 a ->memory last a=memory b a) /\
(history_stable_rows mid last bs tx sources /\mark_step mid last bs tx) /\
storage_outer_snapshot mid last tx /\
(exists Z,indexed_storage_loop_state last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
account_scan_workspace last bs tx buf arr msg owns Z /\storage_iterator_rows last hp0 sources Z /\
builder_storage_peer_facts last bs bo buf(storage_iterator_segments sources) /\
scan_payload_at (history_cut arr) mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources) /\

exists next,scan_cache_data final ws bs (n2w 88) (history_cut arr)
(fun p k=>segment_apart p k packet 96) next).
Proof.
intros owns Reg D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words.
destruct(history_select_seed item (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
exists seed;split;[exact Seed|].
refine(history_builder_storage input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg _ KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Run RootSys ToEn Key Time InputOrder Sponge DirFloor Words).
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_ & _ & _ & _ & _ & _ & _ & _ & T & FM & _);lia. }
refine(history_seed_from_prior sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns initialX seed item ws
Seed Frame LiveEntry SourcePub (proj1(Bands ws item LiveEntry)) ltac:(lia) Order ltac:(lia) TxPacket
(proj1 Cache) Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace _).
destruct Input as(Runtime & hp & parts & records & zones & old & fresh & index & A & B & C & E & F1 & G & H & J & K & M & N1 & O & Q & R & T & V & W &
(Heat & (origin & registry & regions & Group & Accounts & Private & last & prior & hp0 & oldRegions & oldPacket & oldX & oldWS & oldMsg & oldPl & PrevGroup & Data & Front & Hp & Sub) & Named) & IX).
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]).
refine(conj (conj Heat(conj _ Named)) IX).
exists origin,registry,regions;refine(conj Group(conj Accounts(conj Private _))).
destruct(previous_private_regions last prior hp0 registry oldRegions oldPacket oldX oldWS bs oldPl oldMsg prev tx arr PrevGroup Data Front Order Hp)as(Earlier & Slots).
split;[|exact Slots].
intros c k Z;destruct(Sub c k Z)as[Packet|OldRegion];[now left|right;exact(Earlier c k OldRegion)].
Qed.
End Q0e.

Module QUU.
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
Import asm.
Import Parameters.
Import Qaw Qiz Qa3 Qas QuI QY QT QHA Qbl Qyh QoH QabA Qac2 QIr QqH Qa2 QbK Qt5 Qvh QdI Qhy QaH QaQ QN QKm Qar Qaz Qp0 Qth Qpp QaeZ QoA Qad Qgz QbW.
Open Scope N_scope.
Import QMi QazE QaTe QMX QIr QaJ Qam QY Qar QaeZ QqH QaH Qpp QaL7 QoH QbW QbK Qh5 Qzj Qq9 Qac2 QQ QG QJ QqW Qgz Qac QaX QN QT.
Import QaT1 Qarl.

Import HostMemory.
Import QTg Qto Qsu Qag7 QE2 QZ QAk Qayj Qmb QBU Q6o.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem history_scan_merge (initial b mid last final:S) ws bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X lo:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n tx<=w2n packet ->
transaction_fields_after_record b tx ->
FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->
state_frame final=state_frame last ->
builder_rows_carry b bs bo arr tx buf lo last ->
(forall a,contained_word tx 72 a ->memory last a=memory b a) ->
storage_iterator_directory mid tx hp0 outer sources ->
storage_outer_snapshot mid last tx ->
history_stable_rows mid last bs tx sources ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
indexed_storage_loop_state last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
account_scan_workspace last bs tx buf arr msg owns X ->
storage_iterator_rows last hp0 sources X ->
builder_storage_peer_facts last bs bo buf(storage_iterator_segments sources) ->
scan_payload_at (history_cut arr) mid last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
exists next,scan_cache_data final ws bs (n2w 88) (history_cut arr)
(fun p k=>segment_apart p k packet 96) next /\
scan_array_origin mid ws bs pl (history_cut arr) tx next /\
forall (s z prev:S) ret h0 previous prior oldTx oldOwn,
state_frame s=state_frame final ->
reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
top_state prev h0 oldOwn bs oldTx arr previous prior ->
oldOwn (n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->
prior_block_inners prev h0 bs tx previous prior ->
gas_cell s bs 32=gas_cell prev bs 32 ->
memaddrs s=memaddrs prev ->be s=be prev ->
(forall br,List.In br previous ->gas_cell prev bs 32=panSem.Word(table_address br) ->
owns_kept(instance_segments br)prev s) ->
(forall q,List.In q prior ->table_bytes q=32 ->instance_ready prev h0 q ->
block_target prev bs (table_address q) ->
owns_kept(instance_segments q)prev s) ->
(forall q,List.In q prior ->instance_ready prev h0 q ->
apart_from(scan_high_arrays (history_cut arr) next)q) ->
(forall h old,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready s h r) ->forall r,List.In r old ->
forall b k,instance_segments r b k ->old_or_fresh h0 previous oldOwn b k) ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h finalRows peers R,
R (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (history_cut arr) next c k ->R c k) /\
owns_kept R s z /\state_frame w=state_frame z /\top_state w h R bs tx arr finalRows peers.
Proof.
intros owns M Order Front Small Before Fit K L T Packet Fields Name Exit (_ & Rows & _) Tx Directory Snap St Floor Pair Loop Work R Peers
(Min & w & item & W & Data & (Band & FromMid) & High).
rewrite Name in W;injection W as <-.
exists item;split.
- pose proof(scan_data_frame last final ws bs pl (history_cut arr) X item Min Exit Data)as Post.
refine(scan_band_exit final ws bs (n2w 88) (history_cut arr) item buf tx packet Packet _).
destruct Post as(Start & Place & Slot & Width & Header & Ready & Loc & _).
split;[change(w2n(n2w 88:word 64))with 88;lia|].
refine(conj Place(conj Slot(conj Width(conj Header(conj Ready(conj _ Band)))))).
intros p len J;specialize(Loc p len J);change(w2n(n2w 88:word 64))with 88;lia.
- split;[exact FromMid|].
intros s z prev ret h0 previous prior oldTx oldOwn En At Prev Prefix Limit Registry Field Dom Byte Outer Targets Cache Blocks Run.
pose proof(eq_trans En Exit)as E.
pose proof(indexed_storage_loop_frame last s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as Post.
pose proof(proj1(proj1 Post))as(hp & os & fs & warm & _ & _ & _ & _ & TF & _ & _ & _ & _ & Ts & _).
assert(FieldsE:transaction_fields_after_record s tx).
{ apply(transaction_field_floor_frame b s tx Fields).
intros spec I;pose proof(tx_record_offsets spec I).
transitivity(gas_cell last tx(record_offset spec));[exact(f_equal(fun x=>gas_cell x tx(record_offset spec))E)|].
unfold gas_cell;apply Tx;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
destruct High as(Apart & Runtime & _).
refine(history_registered_return initial mid s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X item prev h0 previous prior oldTx oldOwn
M At Prev Prefix Limit Registry Field Dom Byte Outer Targets Cache Blocks
(storage_iterator_directory_snapshot mid s tx hp0 outer sources Directory (storage_outer_snapshot_frame mid last s tx E Snap) Ts)
(proj1 Post)(account_workspace_frame last s bs tx buf arr msg owns X E Work)
(history_stable_frame mid last s bs tx sources E St)(builder_storage_peer_frame last s bs bo buf _ E Peers)
Order Front Small Before Fit OB OT K L T (represented_rows_frame last s bs _ E Rows) FieldsE
(storage_iterator_rows_frame last s hp0 sources X E R) Floor Pair
(runtime_tables_frame last s bs tx msg fence first _ E Runtime) _ Run).
intros r I Width p k c len Hi Seg.
destruct(proj1(Apart p k Hi)c len(or_introl(ex_intro _ r(conj I(conj Width Seg)))))as[A|B];[now right|now left].
Qed.
End QUU.

Module Q0s.
Import Qxs.
Import QuF.
Import QwI.
Import Qt5 Qid.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QMi QMX QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QqH Qh5 QaJ Qa3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Theorem history_published_merge input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock final ->
storage_index_protected b bs tx buf arr ->rows_at_base b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->witness_cache_after_workspaces start ws ->message_warm_order b msg ->
state_frame b=state_frame en ->
receipt_cache_owner en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q) ->
builder_cache_layout en dir ->live_cache en ws item ->
history_source_publication tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_scan_limits en dir tx ->96<=w2n stop-w2n packet ->
iterator_publication tailfin en tx packet ->
history_iterator_at (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first ->
live_cache sys v prev ->
(forall w0 i w q,live_cache sys w0 i ->live_cache en w q ->cache_separation_step tx i q) ->
named_builder_indices_apart b ->
storage_index_origin sys b ->(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->
(forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix) /\apart_from(instance_segments ix)prev) ->
transaction_fields_after_record b tx ->named_storage_index_covered b initialX ->
account_scan_workspace b bs tx buf arr msg owns initialX ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
xgroup_inv initialX origin b hp registry regions packet /\accounts_inv b hp dir registry regions initialX /\
private_storage_apart registry regions records zones /\
exists (last:state 64 HostMemory.HostMemory) prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,
xgroup_inv oldX prior last hp0 registry oldRegions oldPacket /\
scan_cache_data last oldWS bs oldPl oldMsg oldX prev /\
oldX (n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n tx /\
forall c k,regions c k ->(c=packet /\k=96) \/oldRegions c k) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) ->
has_word out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(builder_incorporation_call,b)=(None,final) ->
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_call en ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bs<=w2n dir ->
(forall a,system_early_catalog_cells pl bo a ->index_scan_word owns lo bs arr buf a) ->
exists next,scan_cache_data final ws bs (n2w 88) (history_cut arr)
(fun p k=>segment_apart p k packet 96) next /\
(forall p k,scan_high_arrays (history_cut arr) next p k ->w2n p<w2n tx ->
instance_segments item p k) /\
(exists mid sources,reached builder_incorporation_call b storage_outer_tail mid /\
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first /\
gas_cell mid bs 32=gas_cell b bs 32 /\block_scan_snapshot b mid bs /\
history_stable_rows mid final bs tx sources /\mark_step b final bs tx) /\
forall (s z priorState:state 64 HostMemory.HostMemory) ret h0 previous prior oldTx oldOwn,
state_frame s=state_frame final ->
reached system_incorporate_call en(function_body guestFn_merge_tx_into_block)s ->
top_state priorState h0 oldOwn bs oldTx arr previous prior ->
oldOwn (n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->
prior_block_inners priorState h0 bs tx previous prior ->
gas_cell s bs 32=gas_cell priorState bs 32 ->
memaddrs s=memaddrs priorState ->be s=be priorState ->
(forall br,List.In br previous ->gas_cell priorState bs 32=panSem.Word(table_address br) ->
owns_kept(instance_segments br)priorState s) ->
(forall q,List.In q prior ->table_bytes q=32 ->instance_ready priorState h0 q ->
block_target priorState bs (table_address q) ->
owns_kept(instance_segments q)priorState s) ->
(forall q,List.In q prior ->instance_ready priorState h0 q ->
apart_from(scan_high_arrays (history_cut arr) next)q) ->
(forall h old,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready s h r) ->forall r,List.In r old ->
forall b k,instance_segments r b k ->old_or_fresh h0 previous oldOwn b k) ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h finalRows peers R,
R (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (history_cut arr) next c k ->R c k) /\
owns_kept R s z /\state_frame w=state_frame z /\top_state w h R bs tx arr finalRows peers.
Proof.
intros owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run.
intros RootSys ToEn Key Time InputOrder Sponge DirFloor Words.
destruct(history_builder_from_publication input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run
RootSys ToEn Key Time InputOrder Sponge DirFloor Words)
as(seed & _ & mid & Site & Transport & SlotMid & StableB & MidData & X & _ & _ & _ & hp0 & outer & sources & hp & old & fresh & warm & _ & _ & _ & _ & Floor & Apart & _ & _ &
Directory & _ & last & rv & _ & Exit & _ & _ & Carry & Tx & (St & MarkStep) & Snap & (Z & Loop & WorkZ & RowZ & Peers & Payload) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ RootSys ToEn)as At.
assert(W:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & Bind & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) builder_incorporation_call b _ _
(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ At Build)) eq_refl Site)).
change(FLOOKUP(globals(state_frame b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
pose proof(proj1 Input)as(_ & _ & _ & _ & _ & _ & _ & _ & T & FM & _).
pose proof(proj1 Ord)as BsKey.
change(w2n sponge_frontier)with 2701132496 in Sponge.
destruct(history_scan_merge start b mid last final ws bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources Z lo
M ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) BOend ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
Name W Exit Carry Tx Directory Snap St Floor Apart Loop WorkZ RowZ Peers Payload)as(next & Data & FromMid & Finish).
exists next;split;[exact Data|split].
{ intros p k High Early;exact(proj1(FromMid item MidData p k High Early)). }
split.
{ exists mid,sources;split;[exact Site|split;[exact Transport|split;[exact SlotMid|split;[exact(proj1 StableB)|]]]];split.
- exact(history_stable_frame mid last final bs tx sources Exit St).
- exact(mark_step_trans b mid final bs tx(proj2 StableB)(mark_step_trans mid last final bs tx MarkStep(mark_step_frame last final bs tx Exit))). }
intros s z priorState ret h0 previous prior oldTx oldOwn E Path.
exact(Finish s z priorState ret h0 previous prior oldTx oldOwn E (reached_trans _ _ _ _ _ _ At Path)).
Qed.
End Q0s.

Module QFQ.
Import Qis QuA.
Import Qxs.
Import QYD.
Import QoO.
Import Qbj QIr.
Import QID QgM QZ.
Import QPF.
Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.
Import Qt5 Qid.
Import Qrx QBS QaQ.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QMi QMX QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QqH Qh5 QaJ Qa3.
Import Q0s QxE QeD.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition history_cache_origin (sys:S) (tx arr:word 64) next :=
forall w prev,live_cache sys w prev ->
exists item,cache_separation_step tx prev item /\
forall b k,scan_high_arrays (history_cut arr) next b k ->w2n b<w2n tx ->
instance_segments item b k.

Definition history_prior_at_merge (s:S) bs tx arr next:=
exists (priorState:S) h0 previous prior oldTx oldOwn,
top_state priorState h0 oldOwn bs oldTx arr previous prior /\
oldOwn (n2w 88:word 64)(w2n bs+80-88) /\w2n h0<=w2n tx /\
prior_block_inners priorState h0 bs tx previous prior /\
gas_cell s bs 32=gas_cell priorState bs 32 /\
memaddrs s=memaddrs priorState /\be s=be priorState /\
(forall br,List.In br previous ->gas_cell priorState bs 32=panSem.Word(table_address br) ->
owns_kept(instance_segments br)priorState s) /\
(forall q,List.In q prior ->table_bytes q=32 ->instance_ready priorState h0 q ->
block_target priorState bs (table_address q) ->
owns_kept(instance_segments q)priorState s) /\
(forall q,List.In q prior ->instance_ready priorState h0 q ->
apart_from(scan_high_arrays (history_cut arr) next)q) /\
(forall h old,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready s h r) ->forall r,List.In r old ->
forall b k,instance_segments r b k ->old_or_fresh h0 previous oldOwn b k).

Definition history_builder_at_ceiling (sys b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first prev (ceiling:word 64):=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
exists initialX,storage_index_protected b bs tx buf arr /\
message_warm_order b msg /\named_builder_indices_apart b /\
storage_index_origin sys b /\
named_storage_index_covered b initialX /\
account_scan_workspace b bs tx buf arr msg owns initialX /\
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
xgroup_inv initialX origin b hp registry regions packet /\accounts_inv b hp dir registry regions initialX /\
private_storage_apart registry regions records zones /\
exists (last:state 64 HostMemory.HostMemory) prior hp0 oldRegions oldPacket oldX oldWS oldMsg oldPl,
xgroup_inv oldX prior last hp0 registry oldRegions oldPacket /\
scan_cache_data last oldWS bs oldPl oldMsg oldX prev /\
oldX (n2w 88)(w2n arr+128-88) /\w2n hp0<=w2n ceiling /\
forall c k,regions c k ->(c=packet /\k=96) \/oldRegions c k) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix).

Definition history_builder_at_entry (sys b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first prev:=
history_builder_at_ceiling sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev tx.







Import Qsf QcBO Qh6 Qbs QHM.

 
Definition prior_targets_via (sys:S) bs (tx arr:word 64) (Post:table_instance -> Prop) :=
forall z h0 previous prior oldTx oldOwn,
top_state z h0 oldOwn bs oldTx arr previous prior ->
w2n h0<=w2n tx ->(merge_target_floor z bs arr /\prior_boundary z sys bs h0 /\prior_block_inners z h0 bs tx previous prior) ->
gas_cell sys bs 32=gas_cell z bs 32 ->memaddrs sys=memaddrs z ->be sys=be z ->
(forall q,List.In q (previous++prior) ->instance_ready z h0 q ->owns_kept(instance_segments q)z sys) ->
(forall q,List.In q prior ->table_bytes q=32 ->instance_ready z h0 q ->
block_target z bs (table_address q) ->target_clear sys bs tx arr q ->Post q).
End QFQ.

Module Qaa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnY BBCopy QH4 QlL QsK QnJ QgR QAK QA7 QiE QaU Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QaS QiO QaO QeI QwH QJ QrA QNv QN Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.


Import Qaa Qol Qm0 Qdo Qaq QG.
Definition history_dispatch_edge {F}(Live:state 64 F->Prop)(s a b:state 64 F) lower:=
exists pre pc,let y:=leave_dispatch(dec_clock pre)b pc in
Qb4.driver_prefix s pre /\live_history Live s pre /\
enters_loop frame_guard pre=true /\evaluate(frame_iteration,dec_clock pre)=(None,y) /\
enters_loop frame_guard y=true /\lower<clock y /\
a=frame_call_state(before_selection(dec_clock pre))pc /\
eval(dec_clock pre)(gas_load(strlit "ev")0)=Some pc /\
forall j,~cleanup_step(dec_clock pre)y j.

Lemma history_dispatch_ready (start head a b:state 64 HostMemory.HostMemory) Live lower (op:word 8) byte precondition:
reached QG.entry_call start driver head ->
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
End Qaa3.

Module Q76.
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
Import Qm0 QgM.

 
Definition continuing_accounts {F}(Live:state 64 F->Prop)head bs tx lower :=
forall x y,live_history Live head x ->Qb4.driver_prefix head x ->
enters_loop frame_guard x=true ->Live x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<clock y ->Live y ->
account_snapshot x y bs tx.

Lemma account_prefix {F}(Live:state 64 F->Prop)head bs tx lower:
continuing_accounts Live head bs tx lower ->
forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<clock x ->
account_snapshot head x bs tx.
Proof.
intros Step x Hist;induction Hist as[|a b P IH Past On Run A B];intros Next Cut.
- exact(account_snapshot_frame head head (initial_frames head) bs tx eq_refl (account_snapshot_start head bs tx)).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
exact(account_snapshot_trans head a b bs tx (IH On ltac:(lia))
(Step a b P Past On A Run Next Cut (B Next))).
Qed.
End Q76.

Module Q7p.
Import Qaa3 QazF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiF QU QaU Qbf QQ QaS Qab QeI QJ QwX QdB Qhi QN Qad Qbk Qdq Qlj.
Import Qau8 Qb4 QdL QbB QbM Qmk Qc5 QiO QaB Qcu Qaa Qaf Qac Qae Qaq QaF QaO.
Import Qm0.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Quf Q76 QgM Qajm QeE Qar QaH Qbi QZ Qam QY.

Import Qfs.

Definition cleanup_accounts {F}(Live:state 64 F->Prop)head bs tx lower :=
forall x y,live_history Live head x ->Qb4.driver_prefix head x ->
enters_loop frame_guard x=true ->Live x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<clock y ->Live y ->
forall cost,cleanup_step(dec_clock x)y cost ->account_snapshot x y bs tx.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition account_writer_sites (s:state 64 F) lower :=
(cleanup_accounts L s bs tx lower) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
history_dispatch_edge L s a b (lower-1) ->payment_origin L s a lower ->L a ->L b ->account_snapshot a b bs tx).

Lemma account_writers_continue(s:state 64 F)lower:
mapped s ->account_writer_sites s lower ->continuing_accounts L s bs tx lower.
Proof.
intros M (Finish & Other).
assert(Gf:forall x y,state_frame y=state_frame x ->G x ->G y).
{ intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y E W). }
assert(Lf:forall x y,state_frame y=state_frame x ->L x ->L y).
{ intros x y E (R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y)ev rec);now rewrite E]]]]. }
intros pre y History Prefix On0 Before Iter Enabled Cut After.
destruct(frame_loop_enter pre On0)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached s pre Prefix)
(while_body_run _ _ _ w Guard NZ Cl))as At.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1<=clock pre)by lia.
destruct(history_iteration_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)
as[(mid & fin & Site & Select & Done & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
- destruct(source_work_total statement_steps frame_finish_select mid)as(j & Cost).
refine(Finish pre (leave_local (dec_clock pre) fin (strlit "done"))
History Prefix On0 Before Iter Enabled Cut After (12+j) _).
exists mid,fin,j;exact(conj Select(conj Done(conj Frame(conj End(conj Cost(conj eq_refl(or_introl eq_refl))))))).
- set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf pre a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Origin:payment_origin L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj eq_refl History))))).
refine(account_snapshot_frame pre out (leave_dispatch (dec_clock pre) out pc) bs tx eq_refl
(account_snapshot_trans pre a out bs tx
(account_snapshot_frame pre pre a bs tx eq_refl(account_snapshot_start pre bs tx)) _)).
destruct(classic(priced_stack_at a op))as[Test|No].
2:{ assert(Edge:history_dispatch_edge L s a out (lower-1)).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj Enabled(conj (N.le_lt_trans _ _ _ (N.le_sub_l lower 1) Cut)(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Site Fetch No Body Cut Edge Origin La (Lf (leave_dispatch (dec_clock pre) out pc) out eq_refl After)). }
destruct La as(Ga & ev & rec & Fr & Low & Gap & St).
pose proof(proj1(proj1 Ga))as(hp & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _ & _ & Bl & _ & _ & Gr & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(priced_dispatch_footprint a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(kept_account_snapshot a out bs tx hp os Dom Byte Bl _ _).
+ intros i Bound;unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros q I.
pose proof(proj1(proj1 Gr q (in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))as Q.
split;[exact Q|];intros b k addr Seg Cell;apply W.
destruct Q as(Lo & _ & Wide & Live).
pose proof(reusable_table_contents_segments a hp _ _ _ _ Live Lo Wide b k Seg).
unfold contained_word in Cell;lia.
Qed.
End Driver.
End Q7p.

Module QcYs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import Qdd Qas QE3 Qav QiN QaU Qbf QbM Qc5 Qdm Qct Qak QeE Qb4 QQ QaS QcW Qte Qai Qdy QJ QkB Qps QTK Qum QzG QaHx QqY Qqu Qaga Qsq QgM Qhl Qaa QaQ QN QG Qax.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma launch_account_pin input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop) x pc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=frame_call_state(before_selection(dec_clock x))pc in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->
reached QG.entry_call start frame_dispatch_call a ->lower<=clock x ->Live x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
exists ev rec root stack tail l ws kb X stamp,
current_chain x ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
xinv ev rec tail l a /\placed_frame_buffer x ev /\guest_arenas a /\
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) /\
pinned_bundle stamp a bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start a U P At Past Site Time Lx Head Store.
pose proof(proj1(proj1 Head))as Bank.
destruct(proj1(proj2 Head))as(Full & Floor & Own & Order).
destruct(proj2(proj2(proj2 Head)) Past Lx a eq_refl)as(_ & _ & Before & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own))as Res.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Buf & _).
pose proof(proj1 Exec)as(E & Cur & _).
assert(C:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l & X) & _).
assert(Xa:xinv ev rec tail l a)by exact(xinv_data x a root stack ev rec tail l Nest eq_refl eq_refl X).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Ca:current_chain a ev rec tail)by exact(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))).
assert(Chain:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns & Rt & Ch).
exists owns;exact(conj(preserve_reservations_frame x a bs tx msg fence first eq_refl owns Rt)Ch). }
destruct(initialized_dispatch_key_bounds input ctxt s0 k a D Site)as(block & kb & Low & Al & B & Key & Hb).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl (Store ev rec tail C))as Entry.
destruct(receipt_cache_at_dispatch input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Entry) Key)
as(_ & ws & old & _ & _ & _ & _ & _ & Cache & _).
assert(Init:store_bundle a bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions a ((ev,rec)::tail))).
{ refine(store_bundle_entry a bs pl rows n bo arr tx log buf msg fence first _ ws old kb Entry _ Chain ltac:(lia) Cache).
destruct(packet_owner_frame x a bs tx msg fence first eq_refl Own)as(owns & Rt & All).
exists owns;split;[exact Rt|].
intros p r J b len Item;exact(conj(All ev rec tail Ca p r J b len Item)
(packet_stack_frame x a msg eq_refl Floor ev rec tail Ca p r J b len Item)).
}
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb _ a Init)as(stamp & Pin).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(consumer_arenas start x frame_loop lower M (declaration_base _ _ _ D) U P eq_refl Visit Time)as Arena.
exists ev,rec,root,stack,tail,l,ws,kb,(chain_regions a ((ev,rec)::tail)),stamp.
exact(conj C(conj Nest(conj Xa(conj Buf(conj Arena(conj Key Pin)))))).
Qed.

Lemma quiet_account_snapshot input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop) x pc u op owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=frame_call_state(before_selection(dec_clock x))pc in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->
reached QG.entry_call start frame_dispatch_call a ->lower<=clock x ->Live x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->runtime_tables_owning u bs tx msg fence first owns ->
QgM.account_snapshot a u bs tx.
Proof.
intros D start a U P At Past Site Time Lx Head Store Fetch Call Low Kind Rt.
destruct(launch_account_pin input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live x pc
D U P At Past Site Time Lx Head Store)as(ev & rec & root & stack & tail & l & ws & kb & X & stamp & C & N & Inv & Buf & Arena & Key & Pin).
exact(proj2(quiet_dispatch_storage stamp input ctxt s0 k lower x u u pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns
D U P Site Fetch Call Low Kind eq_refl Rt (proj2(proj2(proj2 Head)) Past Lx (dec_clock x) eq_refl)
Store C N Inv Buf Arena Key Pin)).
Qed.
End QcYs.

Module Qdxf.
Import Qaa QaHy Qs8 QaxF Qum QzV Qdd QTK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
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
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import QnJ Qjm QaU Qfs Qbf QbM Qc5 Qaj Qb4 QbB QaS QcW QiO Qai QaO QeI QJ QcYs Qps Qol QaHz QPP QqY Qqm QrU QgM QaQ QN Qun QG QaF QgK.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma paid_account_snapshot input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop) x pc u (op:word 8) owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=frame_call_state(before_selection(dec_clock x))pc in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->
reached QG.entry_call start frame_dispatch_call a ->lower<=clock x ->Live x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
selected_transfer_targets start lower ->all_creation103 start lower ->bb_aw_head start lower ->receipt_root_query head msg owns ->
runtime_tables_owning x bs tx msg fence first owns ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let y:=leave_dispatch(dec_clock x)u pc in
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<=clock y ->(forall j,~cleanup_step(dec_clock x)y j) ->
((w2n op=241 \/w2n op=242) \/ (w2n op=240 \/w2n op=245)) ->runtime_tables_owning u bs tx msg fence first owns ->
QgM.account_snapshot a u bs tx.
Proof.
intros D start a U P At Past Site Time Lx Head Store Fetch Call Low Selected Cr WarmHead Query Tx No Writer Pc y On Run Next Cut NC Kind Rt.
destruct(launch_account_pin input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live x pc
D U P At Past Site Time Lx Head Store)as(ev & rec & root & stack & tail & l & ws & kb & X & stamp & C & N & Inv & Buf & Arena & Key & Pin).
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & W).
pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail C (proj2(proj1 Head)) Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Tx
(target_from_stack head bs msg x ev rec tail (proj1 (proj1(proj2(proj2 Head)))) C Missing)). }
destruct Kind as[IsPaid|CreateByte].
2:{ pose proof(creation_handler_facts input ctxt s0 k lower D U P WarmHead Cr head x y j At Past On Run Next Cut
(proj1(proj1 Head)) W pc u op AS (NC j) N1 N2 (fun B=>Skip (proj1 B)) NK Pc Site Call eq_refl Fetch CreateByte Arena ev rec
(proj1 Inv) Fr Gap (buffer_data_transfer x a ev eq_refl Buf))as Ready.
destruct(proj1(proj2 Head))as(Full & Floor & Own & Order).
pose proof(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own))as Res.
destruct(proj2 Res ev rec tail C)as(extra & Rextra & Ch).
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj2(creation_dispatch_storage stamp input ctxt s0 k lower x u pc (w2n op) ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call Low CreateByte Tx (proj2(proj2(proj2 Head)) Past Lx a eq_refl)
Store C N Inv Buf Arena Key (readable_target_frame bs tx msg fence first x a ev eq_refl Target)
(ex_intro _ extra(conj(preserve_reservations_frame x a bs tx msg fence first eq_refl extra Rextra)Ch)) _ Pin)).
intros d e Kd Hit Eq;exact(proj1(proj2(Ready d e Kd Hit (reached_trans _ _ _ _ _ _ Site Hit) Eq))). }
destruct(Selected head x y j At Past On Run Next Cut (proj1(proj1 Head)) W pc u op AS (NC j) N1 N2
(fun B=>Skip (proj1 B)) NK Pc Site Call eq_refl Fetch IsPaid ev rec (proj1 Inv) Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & _ & _ & _ & Carry).
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj2(paid_dispatch_storage stamp input ctxt s0 k lower x u u pc (w2n op) ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call ltac:(lia) IsPaid eq_refl Rt
(proj2(proj2(proj2 Head)) Past Lx (dec_clock x) eq_refl)
Store C N Inv Buf Arena Key (readable_target_frame bs tx msg fence first x a ev eq_refl Target) _ Pin)).
intros h AtH En pre Prefix Tpre.
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry (buffer_data_transfer x a ev eq_refl Buf) Arena h pre AtH En Prefix Tpre))).
Qed.
End Qdxf.

Module Q6X.
Import Qfs QaO QaF.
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
Import QMf QaRR QbmC QaZr Qaeb QaZq QFm QtH Qas QjL Qg1 Qah QU QnM QaU Qbf QbM Qc5 Qaso Qts QSZ QaE Qb4 Qdi QbB QQ QaS Qab QeI QJ Qac Qacf Qm0 Qalt QaUA Qaa QN Qkd QG Qaz Qbv Qek Qad Q9S.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Simple.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Lemma history_floor_blockhash (start s t:S):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 64)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
driver_stack_placed s ->P s ->P t.
Proof.
intros Before After M0 Site Fetch Call (ev & rec & Fr & Lo & Gap & Stack) LiveS.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct LiveS as(prior & (rn & L & Facts) & Bound).
pose proof Facts as(_ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _).
change(runtime_lookup_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & _ & _ & _ & _ & Group & _).
change(w2n hp<=scratchStart)in Max.
destruct(ancestor_sparse_dispatch start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia) Call)
as(St & G & Mem).
pose proof(dispatch_counter_frame s t _ M Fetch ancestor_counter Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B C;apply Mem;[exact B|lia]).
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H).
pose proof(ancestor_lookup_layout s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm
Lay Pt A (conj(N.le_refl _)Max) ltac:(apply G;cbn;tauto) ltac:(apply G;cbn;tauto) Dom Byte W)as Post.
destruct(ancestor_rows s t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L hp old fresh warm
Before After G J Dom Byte W Lay Post (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))
as(next & (count & Result) & Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.

Lemma history_floor_arithmetic input ctxt s0 k (s t:S) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n pl<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached QG.entry_call start frame_dispatch_call s ->read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
digit_workspace_before start pl ->driver_stack_placed s ->P s ->P t.
Proof.
intros D start PL Before After M Site Test Fetch Run Digit Stack (prior & (rn & L & Facts) & Bound).
destruct(arithmetic_interval input ctxt s0 k s t op pl D M Site Test Fetch Run Digit Stack)as(_ & G & _ & J & W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof Facts as(_ & _ & _ & _ & (hp & _ & _ & _ & H & _ & Max & _) & _).
change(w2n hp<=scratchStart)in Max.
assert(Keep:forall h a,heap_ptr_at s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros h a Ptr Low High;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;apply W;lia. }
destruct(beacon_interval_rows s t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L
Before After G J Dom Byte (fun h a Ptr Low High _=>Keep h a Ptr Low High) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))
as(next & (count & Result) & Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.

Lemma history_floor_tload input ctxt s0 k (s t:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 92)) ->driver_stack_placed s ->
evaluate(frame_dispatch_call,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->P s ->P t.
Proof.
intros D start M0 Site Fetch (ev & rec & Fr & Lo & Gap & Stack) Call Before After (prior & (rn & L & Facts) & Bound).
pose proof Facts as(_ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key & _).

pose proof Facts as(_ & _ & (h0 & o & rr & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Name & _) & _) & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M0 Site Bs Ts Name BT)as KeyGap.
change(w2n hp<=scratchStart)in Max.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)frame_dispatch_call s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs) D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia) ltac:(lia) Call)as(_ & G & Mem).
pose proof(dispatch_counter_frame s t _ M Fetch ltac:(vm_compute;reflexivity) Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->sk_safe bs log a ->memory t a=memory s a).
{ intros a Low End Safe;specialize(Safe Key KeyGap);apply Mem;[unfold tload_keep;lia|lia]. }
destruct(beacon_interval_rows s t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L
Before After G J Dom Byte ltac:(intros top x Ptr;pose proof(heap_fold s hp top H Ptr)as Eq;subst top;exact(W x))
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next & (count & Result) & Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.

Definition history_floor_pending (op:word 8):Prop:=read_case(w2n op).

 
Context (head:S)(lower:N)(Live:S->Prop).
Definition history_floor_handlers (pending:word 8->Prop) :=
forall x y,live_history Live head x ->Qb4.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,cleanup_step(dec_clock x)y j ->P y) /\
(forall pc u,let a:=frame_call_state(before_selection(dec_clock x))pc in
reached driver head frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,u) ->
state_frame y=state_frame u ->lower<clock u ->history_dispatch_result x y u pc ->P a -> ~rollback_priced_dispatch a ->
forall op:word 8,eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
driver_stack_placed a -> ~priced_stack_at a op ->pending op ->P u).

Theorem history_floor_reduce input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
digit_workspace_before start pl ->w2n pl<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
history_floor_handlers history_floor_pending ->
history_floor_edges head lower bs pl rows n bo arr tx log buf address msg fence first lo Live.
Proof.
intros D start M Visit Digit PL Before After Steps x y Past Site On Run Enabled Time Lx Ly Px.
destruct(Steps x y Past Site On Run Enabled Time Lx Ly Px)as(Child & Dispatch).
split;[exact Child|].
intros pc u a At Call Frame CutEnd Actual Pa Miss op Fetch Stack Rest.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Path.
destruct(classic(read_arithmetic op))as[Test|Other].
- exact(history_floor_arithmetic input ctxt s0 k a u op D PL Before After M Path Test Fetch Call Digit Stack Pa).
- destruct(N.eq_dec (w2n op) 64)as[Hash|NotHash].
+ unfold w2w in Fetch;rewrite Hash in Fetch.
exact(history_floor_blockhash start a u Before After M Path Fetch Call Stack Pa).
+ destruct(N.eq_dec (w2n op) 92)as[Load92|Not92].
* unfold w2w in Fetch;rewrite Load92 in Fetch.
exact(history_floor_tload input ctxt s0 k a u D M Path Fetch Stack Call Before After Pa).
* exact(Dispatch pc u At Call Frame CutEnd Actual Pa Miss op Fetch Stack Rest
(pending_read_byte a op Other NotHash Not92 Rest)).
Qed.
End Simple.
End Q6X.

Module Q9d.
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
Import Qaeb QbCA QaZq QFm QsK QnJ Qas Qap QbM QaE QbB QQ QaS Qab Qai QJ Qac Q6X QDd Qps Qm0 Qbp2 Qaa QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Simple.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Definition history_floor_writer (op:word 8):Prop:=List.In(w2n op)packet_writers.

 
Theorem history_floor_memory input ctxt s0 k head lower (Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
payment_meter_origin head lower Live ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,Live x ->Base x) ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Base history_floor_writer ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Live history_floor_pending.
Proof.
intros D start M U Prior Root Front Before After Fuel Heads Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E (Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time (Forget _ Lx) (Forget _ Ly) Px)as(Child & Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(history_floor_writer op))as[Writer|Reader].
{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest Writer). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Eq:state_frame a=state_frame pre)by reflexivity.
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:read_memory_code a(w2n op)).
{ unfold read_memory_code.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- exact(False_rect _ (Reader Bad)).
- destruct(payment_dispatch_ranges start a pre (proj1 M) (reached_trans _ _ _ _ _ _ Root At) Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_introl Ranges)))as(Copy & Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
destruct Pa as(prior & (rn & L & Facts) & Bound).
pose proof Facts as(_ & _ & _ & _ & (hp & _ & _ & _ & Ptr & _ & Max & _) & _).
destruct(payment_memory_interval input ctxt s0 k head pre a b lower (w2n op) hp D M U Prior Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)
as(_ & G & W).
pose proof(dispatch_counter_frame a b (n2w(w2n op)) (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))
Fetch (memory_route_counter a _ Kind) E)as J.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
destruct(beacon_interval_rows a b bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L
Before After G J Dom Byte ltac:(intros top x H Low High _;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;apply W;lia)
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next & (count & Result) & Floor).
exists next;split;[exists count,L;exact Result|exact Floor].
Qed.
End Simple.
End Q9d.

Module QagQ.
Import Qajm QgM QZ QY Qam Qh5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QnY BBCopy Qaeb QFm Qarw QSs QaGW QawQ Qdd QgR Qas Qav QiN Qap QyY QdT QaU QbM Qdm Qct QeE QaE QbB QQ QaS Qab Qte Qai Qdy QJ Qac Qag QbMP Q9d Q6X QDd Qps Qm0 QOg Qum QY7 QqY Qqu Qhl QiZ Qaa QN Qar QG Qax.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Simple.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Definition history_floor_nonlog (op:word 8):Prop:=
history_floor_writer op /\ ~List.In(w2n op)log_bytes.

 
Lemma history_floor_log_step (start x a u:S)(op:word 8):
mapped start ->reached QG.entry_call start frame_dispatch_call a ->
List.In(w2n op)log_bytes ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
state_frame a=state_frame x ->
banked_buffer_head start x ->payment_packet start bs tx msg fence first x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
guest_arenas x ->copy_ready a ->w2n log+journal_bytes<=w2n tx ->
evaluate(frame_dispatch_call,a)=(None,u) ->P a ->P u /\QgM.account_snapshot a u bs tx.
Proof.
intros M Site Hit Fetch Begin
(ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _ & Buf & _)
(Full & Floor & Own & Order) Store Arena Ready After Call Pa.
pose proof(proj1 Exec)as(E & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X) & _).
pose proof(xinv_data x a root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
assert(C:current_chain a ev rec tail).
{ destruct Chain as(E1 & R1 & Ch).
rewrite <-(f_equal (@globals 64 _) Begin:globals a=globals x)in E1,R1.
exact(conj E1(conj R1(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Begin) Ch))). }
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

pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Begin (Store ev rec tail Chain))as Old.
destruct(history_floor_meet a bs pl rows n bo arr tx log buf msg fence first _ lo Old (ex_intro _ address Pa))
as(addr & high & prior & Low & High & Second & Bound & Gap).
destruct Pa as(other & Live & _).
assert(addr=address).
{ pose proof Live as(_ & _ & _ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _).
pose proof Second as(_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.

destruct(gap_rows a bs pl rows n bo arr tx log buf address msg fence first lo prior Second
(fun p J=>N.le_trans _ _ _ High (Bound p J)))as(items & Rows & Reg).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
destruct(Ext hp old fresh warm Lay)as(Group & _).
assert(Clear:forall q,List.In q items ->apart_from(packet_allocations a ev)q).
{ intros q I b len c k0 Part Seg.
refine(Gap hp q (proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)
b len c k0 (or_introl(conj R _)) Seg).
exists ev,rec;exact(conj(or_introl eq_refl)Part). }
pose proof(reserved_log_transfer x a bs tx msg fence first ev Begin (Logs ev rec tail Chain ev rec (or_introl eq_refl)))as ReservedLog.
pose proof Xa as(_ & (Act & _) & _ & L88).
pose proof(log_rows_storage a ev rec l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm items
Act L88 ReservedLog Lay After Ext Clear)as Storage.
destruct(copy_cells a ev Ba Aa (Ready ev(proj1(proj1(proj1 Xa)))))as(H32 & H64 & Gas & Align & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(log_protected_dispatch start a u root stack ev rec tail l (w2n op) _ _ hp _ Storage
M Site Range Fetch Ma Nest Xa Ba Aa (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)as Foot.
pose proof(dispatch_counter_frame a u _ Ma Fetch (log_counters _ Range) Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split.
2:{ destruct Foot as(_ & _ & _ & Keep & _).
pose proof Lay as(_ & _ & _ & BT & _ & _ & _ & _ & _ & _ & Bl & _).
refine(kept_account_snapshot a u bs tx hp old Dom Byte Bl _ _).
- intros i OffBound;unfold gas_cell;apply Keep;left;left;unfold contained_word.
rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
- intros q InOld.
assert(InAll:List.In q(items++(old++fresh)++warm)).
{ apply in_or_app;right;apply in_or_app;left;apply in_or_app;now left. }
split;[exact(proj1(proj1 Group q InAll))|].
intros bb len0 p Seg Cell;apply Keep;left;right;right;right;exists q,bb,len0;auto. }
destruct(log_rows_post a u ev rec bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo hp old fresh warm items
Rows Lay After Dom Byte J Foot)as(next & (count & Result) & FloorNext).
exists next;split;[exists count,items;exact Result|exact FloorNext].
Qed.
Theorem history_floor_log input ctxt s0 k head lower (Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
payment_meter_origin head lower Live ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Base history_floor_nonlog ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Live history_floor_writer.
Proof.
intros D start M U Prior Root Front Before After Fuel Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E (Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time (Forget _ Lx) (Forget _ Ly) Px)as(Child & Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(List.In(w2n op)log_bytes))as[InLog|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest (conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Eq:state_frame a=state_frame pre)by reflexivity.
assert(Cut:lower+1<=clock pre)by lia.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as((Bank & _) & Packet & _).
pose proof(proj1(payment_dispatch_ranges start a pre (proj1 M) Site Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_intror(or_intror InLog)))))as Copy.
pose proof(consumer_arenas start pre frame_loop lower M (declaration_base guestAst _ s0 D) U Prior eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Prefix)) ltac:(lia))as Arena.
exact(proj1(history_floor_log_step start pre a b op M Site InLog Fetch Eq Bank Packet
(Chains pre History On ltac:(lia)) Arena Copy After E Pa)).
Qed.
End Simple.
End QagQ.

Module QagR.
Import QgM.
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
Import QiF QFm Qjm Qas QE3 Qdo Qap QaU QbM Qdm QaE QbB QaS QcW Qai QJ Qac QkB QagQ Q6X Qps Qm0 QLc QPP QcYb QqY Qqu Qqm QrU Qaa QaQ QN QG Qdq.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QaHw QQ.
Section Self.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Lemma history_floor_self_step input ctxt s0 k lower (head x s t:S) owns (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->
caller_table_links x ->payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
P s ->P t /\QgM.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Eq Sponge Before After Query Rt Cx
(((ev & rec & tail & root & stack & X & Nest & Spill & _) & Keys) & _ & Targets & _) Store Time Fetch Run
(prior & (rn & items & Facts) & Bound).
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof(caller_table_links_frame x s Eq Cx)as Links.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Eq (Store ev rec tail Chain))as Old.
assert(Entry:executing_stack_state s ev rec)by(change(executing_stack_state(state_frame s)ev rec);now rewrite Eq).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as((_ & Top) & ws & item & _ & Work & _ & _ & Place & Cache & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first R Links ltac:(lia))as Ix.
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg x ev rec tail (proj1 Targets) Chain Missing)). }
pose proof(readable_target_frame bs tx msg fence first x s ev Eq Target)as T.

destruct(self_dispatch_with_snapshot input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws item kb first (n2w 0) address lo items
D U Prior Site Fetch Run Time Entry Fr Gap Ix T Sponge Before After Work
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)) Place Cache)as(((next & (count & Result) & Floor) & _) & Snap).
split;[|exact Snap].
exists next;split;[exists count,items;exact Result|exact Floor].
Qed.

Definition history_floor_other (op:word 8):Prop:=history_floor_nonlog op /\w2n op<>71 /\w2n op<>93.

Theorem history_floor_self input ctxt s0 k head lower owns (Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->receipt_root_query head msg owns ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns /\caller_table_links x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Base history_floor_other ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Live history_floor_nonlog.
Proof.
intros D start U Prior Root Front Before After M Query Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E (Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time (Forget _ Lx) (Forget _ Ly) Px)as(Child & Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec (w2n op) 71)as[SelfOp|Other].
2:{ destruct(N.eq_dec (w2n op) 93)as[Transient|Remain].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest (conj Cases(conj Other Remain))). }
unfold w2w in Fetch;rewrite Transient in Fetch.
destruct Stack as(ev & rec & Fr & Small & Gap & St).
destruct Pa as(prior & (rn & items & Facts) & Bound).
destruct(proj1(receipt_tstore_rows input ctxt s0 k a b ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf)
msg fence first first (n2w 0) address lo items D M (reached_trans _ _ _ _ _ _ Root At) After Fr Gap Small St
(caller_table_links_frame pre a eq_refl (proj2(Tables pre Lx)))
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)) Fetch E))as(next & (count & Result) & Floor).
exists next;split;[exists count,items;exact Result|exact Floor]. }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
destruct(Tables pre Lx)as(Rt & Links).
unfold w2w in Fetch;rewrite SelfOp in Fetch.
exact(proj1(history_floor_self_step input ctxt s0 k lower head pre a b owns Live D U Prior
(reached_trans _ _ _ _ _ _ Root At) eq_refl Front Before After Query Rt Links
(Heads pre History On ltac:(lia))(Chains pre History On ltac:(lia)) ltac:(lia) Fetch E Pa)).
Qed.
End Self.
End QagR.

Module Q9e.
Import QgM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import BBCopy QFm Qdd Qas QE3 QiN Qap QaU QbM Qdm QaK Qct Qak QaE Qb4 QbB QQ QaS QzU Qai QJ Qac Qag QcX8 QkB QagR Q6X QDd Qps Qm0 Qum QqY Qqu Qalt Qhl QiZ Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Simple.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Definition account_read (op:N):Prop:=((op=49 \/op=63 \/op=59) \/op=60).

Lemma history_floor_account_step input ctxt s0 k lower (head x a t:S) op (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->state_frame a=state_frame x ->
account_read op ->(op=60 ->copy_ready a) ->w2n sponge_frontier<=w2n bs ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Qb4.driver_prefix head x ->Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,t) ->
P a ->P t /\(QgM.account_snapshot a t bs tx).
Proof.
intros D start U Prior Site Begin Kind Ready Sponge
(((ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _ & Buf & _) & _) &
(Full & Floor & Own & Order0) & _ & JournalAt) Visit Lx Store Time Fetch Run
(prior & (rn & items & Facts) & Bound).
destruct(JournalAt Visit Lx a Begin)as(_ & _ & _ & After & (e & rr0 & aa & ak & _ & _ & _ & L) & Core & _ & Journal & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X) & _).
pose proof(xinv_data x a root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
destruct(packet_owner_reserved start x bs tx msg fence first Full Floor Own)as(Res & Logs).
assert(R:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & Rt & All).
exists owns;split;[exact(preserve_reservations_frame x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(relocated_segment (state_frame x)p b len);rewrite <-Begin;exact Item. }
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Begin;exact Buf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Begin (Store ev rec tail Chain))as Old.

destruct(initialized_dispatch_key_bounds input ctxt s0 k a D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(receipt_cache_at_dispatch input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(Order & ws & item & _ & Work & _ & _ & Place & Cache & _).
pose proof L as((E & _) & T & _).
pose proof(proj1(proj1(proj1 Xa)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof T as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(dispatch_key_gap input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as GapKey.

destruct(account_dispatch_with_snapshot input ctxt s0 k a t op lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak ws item kb first (n2w 0) address lo items
D Kind Ready Ba Site U Prior Sponge Order Nest Xa R Handles (proj2 L) Fetch Run Time GapKey After Work
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)) (conj Place Cache))as(((next & (count & Result) & FloorNext) & _) & Snap).
split;[|exact Snap].
exists next;split;[exists count,items;exact Result|exact FloorNext].
Qed.

Definition history_floor_post_accounts (op:word 8):Prop:=history_floor_other op /\ ~account_read(w2n op).

Theorem history_floor_accounts input ctxt s0 k head lower (Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
payment_meter_origin head lower Live ->
mapped start ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Base history_floor_post_accounts ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Live history_floor_other.
Proof.
intros D start U Prior Root Front Before After Fuel M Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E (Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time (Forget _ Lx) (Forget _ Ly) Px)as(Child & Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(classic(account_read(w2n op)))as[Kind|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest (conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
assert(Copy:w2n op=60 ->copy_ready a).
{ intro Need;exact(proj1(payment_dispatch_ranges start a pre (proj1 M) Site eq_refl
(Fuel pre Prefix On ltac:(lia) History a op eq_refl At Fetch (or_intror(or_introl Need))))). }
exact(proj1(history_floor_account_step input ctxt s0 k lower head pre a b (w2n op) Live D U Prior Site eq_refl Kind Copy Front
(Heads pre History On ltac:(lia)) Prefix Lx (Chains pre History On ltac:(lia)) ltac:(lia) Fetch E Pa)).
Qed.
End Simple.
End Q9e.

Module QagS.
Import QaJ QaZI QgM QakZ Qaw Qajm Qw3.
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
Import QFm Qh6 Qjm Qas QE3 QiN QvM Qap QaU QbM Qdm QaK Qct Qak QaE Qb4 QbB QQ QaS QcW Qai QJ Qac Qag QkB Q9e QbMP Q6X Qps Qm0 QcYa QY7 QPP QqY QnI Qqu Qqm QrU Qalt Qaa QaQ QN Qar QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Section LoadRows.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Lemma history_floor_load_step input ctxt s0 k lower (head x s t:S) owns (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->

payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Qb4.driver_prefix head x ->Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
P s ->P t /\QgM.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt
(((ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _) & Keys) &
(Full & _) & Targets & JournalAt) Visit Lx Store Time Fetch Run Pa.
destruct(JournalAt Visit Lx s Begin)as(_ & _ & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & _ & Links & Journal & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(Order & ws & item & WS & Work & Floor & _ & Place & Cache & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg x ev rec tail (proj1 Targets) Chain Missing)). }
pose proof(readable_target_frame bs tx msg fence first x s ev Begin Target)as T.
destruct(history_floor_meet s bs pl rows n bo arr tx log buf msg fence first _ lo Old (ex_intro _ address Pa))
as(addr & high & prior & Low0 & High & Second & Bound & Apart).
destruct Pa as(other & Was & _).
assert(addr=address).
{ pose proof Was as(_ & _ & _ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _).
pose proof Second as(_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.

destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first high prior Second Bound)as(inner & Prev & Reg).
pose proof Old as((w & i & Gaps & _ & OldCache & _) & Loc & _).
pose proof(proj1 Cache)as Curr.
destruct(live_cache_unique s ws item w i Curr OldCache)as(-> & ->).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (h & os & fs & hot & Lay) & _ & Ext & _) & _).
assert(Inner:forall r,List.In r inner ->apart_from(instance_segments item)r).
{ intros r I b len c size Part Seg.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first inner r Ext I h os fs hot Lay))as Rq.
destruct(N.lt_ge_cases high (w2n b+len))as[Large|Small].
- exact(Apart h r (proj1 Lay) Rq (Reg r I) b len c size
(or_intror(conj Large(ex_intro _ ws(ex_intro _ item(conj Curr Part))))) Seg).
- left;pose proof(Bound _ (Reg r I))as Min.
pose proof(proj1(inner_segment_span s h r c size Rq Seg));lia. }
destruct(load_dispatch_rows input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first tail l aa ak
ws item kb first (n2w 0) address high inner D Site Fetch Run X Fr Gap (proj2 L) U Prior Time Buf (proj1 Old) Links T Key Work WS Floor Before GapKey After
(conj Place Cache) Prev Gaps (Loc ws item Curr) Inner)as(Snap & (next & (rn & Data) & Fl) & _).
split;[|exact Snap].
exists next;split;[exists rn,inner;exact Data|intros q J;exact(N.le_trans _ _ _ High (Fl q J))].
Qed.

Definition history_floor_post_load (op:word 8):Prop:=history_floor_post_accounts op /\w2n op<>84.

Theorem history_floor_load input ctxt s0 k head lower owns (Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Base history_floor_post_load ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Live history_floor_post_accounts.
Proof.
intros D start U Prior Root Front Before After Query Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E (Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time (Forget _ Lx) (Forget _ Ly) Px)as(Child & Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec (w2n op) 84)as[LoadOp|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest (conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
unfold w2w in Fetch;rewrite LoadOp in Fetch.
exact(proj1(history_floor_load_step input ctxt s0 k lower head pre a b owns Live D U Prior
(reached_trans _ _ _ _ _ _ Root At) eq_refl Front Before After Query (Tables pre Lx)
(Heads pre History On ltac:(lia)) Prefix Lx (Chains pre History On ltac:(lia)) ltac:(lia) Fetch E Pa)).
Qed.
End LoadRows.
End QagS.

Module QcYt.
Import Qa4.
Import QbO Qpo QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QeI QdB QW4 QaU Qbf Qaq QQ Qcu Qlj Q2l Q2m QG7 Qql Q2z Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import QaZe Qaln QG QJ Qab QaQ Qhi QaH Qby.
Open Scope N_scope.
Import Qa8s Qw3 Qea Qel QdV QZ QbC Qag.
Import RegisteredStackPhrase QaF QaO Qvw Qee QXE Qej QaU Qe6 Qp8.
Import Qah.
Import Ast.
Import QN QT.
Import Qfd.
Local Opaque evaluate guest_table dispatcher guestAst.
Import QF5 QZo QaE QiL Qel Qir Qas QeP.
Import QPA Qhp QaW Qbt Qe6 Qec QY QU Qaf.
Import QaL0 QbjD QPY ProtectedGlobal.
Import Qbvn QbK7 QbrQ Qr1 Qbyy Qa8t QjL Qg1 QaSS Qb4 QbM QbB Qc5 QaS Qbf QhS.
Import panLang.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qab Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import Qcu Qlj Q2l Q2m Qae Qad Qel.
Import QG7 Qql Q2z QxP.
Import QJ3 Qaj QNI Qt4 Q5M Q5v.
Import Qsx.
Import QbGx Qbvm QCx QpI Quq Qbhf QbD.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import asm.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ QEj QY.
Import Q0w Qbn Qao.
Import Qc2 Qaj.
Import Qay.
Import Qe6 QeX Qbf Qc5 Qec QbM QmT Qbc Qaa.
Import QaO QLm Q9G Qac QaU QaF QeQ Qag.
Import QF8.
Import QbH Qne QjL Qj4 QaP Qcn Qah Qau.
Import QpT Qa0 QbQ Qba Qg1 QaB QDI.
Import QaUA QbPV Qu4 QDJ QeI QC8.
Import QbGB Q9l Qa8t.
Import Qa9 Qae QU.
Import panSem.
Import Qay Qce Qcx Qjr QbR Qgg QgU Qan QaN QJ Qaf QN QT QcU.
Import lemmas.
Import Qap0 QaCH Qci6 Qau7 QbF5 Qdv Qdb Qnc QamK QcP QjT Qab QlC QQ.
Import QcX QbR Qjl QG.
Import Qjs QcB Qbo.
Import QaP Qcl QcK Qce Ql4 Qan QhL Qay Qax.
Import Qcx QbP Qae.
Import QN QT QJ Qaf.
Import list.
Import QN QJ QbH Qaf Qbo ProtectedGlobal.
Import Qah QcB.
Import Qjr Qay Qcx QaCH Qx4.

 
Definition set_storage_site(p:prog 64):bool:=Qx4.invokes_name(strlit "set_storage")p.

Local Example driver_storage_heap_checks:
check_marks [] driver=true /\writes_other_heap driver=true /\
excludes_site mem_init_mark after_memory_init driver=true /\
List.forallb(excluded_entry set_storage_site writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Theorem driver_storage_heap_floor {F}(en s:state 64 F) floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached driver en p s ->set_storage_site p=true ->
allocated_through floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct driver_storage_heap_checks as(Marks & Pure & NoInit & Table).
assert(NoReset:forall q y args,reached driver en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(runtime_heap_floor driver en floor Code NoReset set_storage_site
Table Marks Pure Alloc p s Site Observer).
Qed.
End QcYt.

Module Q9n.
Import QgM QakZ Qaw.
Import QagS Q6X Qaa3 Qm0 Qsc Qol QbB QbM Qac Qacf QiO.
Import Qan Qa9 Qad QcYt Qaa.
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
Import QFm Qjm Qdd Qas QcYt Qdo QiN Qap QyY QaU Qaq Qdm QaK Qct Qak QaE Qb4 QQ QaS QcW Qai QGx QJ Qac Qag Qps Qum QPP QqY Qqu Qa3u Qqm QrU Qalt QaN QaH QaQ QN QG QvH.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Section StoreRows.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Lemma history_floor_store_step input ctxt s0 k lower (head x s t:S) owns (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->

payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Qb4.driver_prefix head x ->Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
code head=guest_table ->allocated_through lo(globals head) ->
reached driver head frame_dispatch_call s ->
(forall p r,executing_stack_state s p r ->frame_record p ->w2n r+104<=w2n p ->store_memory lower s p r) ->
runtime_message_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
P s ->P t /\QgM.account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt
(((ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _) & Keys) &
(Full & Stack & Owned & _) & Targets & JournalAt) Visit Lx Store Time Fetch Run Code Alloc At Cells EndTables Pa.
destruct(JournalAt Visit Lx s Begin)as(_ & _ & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & _ & Links & Journal & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg x ev rec tail (proj1 Targets) Chain Missing)). }
pose proof(readable_target_frame bs tx msg fence first x s ev Begin Target)as T.

pose proof(proj1(packet_owner_reserved start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(reserved_chain_mg x s bs tx msg fence first _ (f_equal(@memory 64 _)Begin)
(f_equal(@globals 64 _)Begin)(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
refine(proj1(store_dispatch_floor input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak address lo
D Site Fetch Run X Fr Gap (proj2 L) U Prior Links T Time (Cells ev rec (proj1 X) Fr Gap) Buf Before GapKey After
Old _ Res Sponge EndTables _ Pa)).
- destruct Owned as(regions & Owner & All).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros h site u args Handler Lex Here q Ptr.
assert(Mark:set_storage_site site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(driver_storage_heap_floor head u lo site Code Alloc
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Handler (lreach_reached _ _ _ _ Lex))) Mark)
as(top & Pt & Enough & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in Pt;now injection Pt as <-.
Qed.

Definition history_floor_post_store (op:word 8):Prop:=history_floor_post_load op /\w2n op<>85.

Theorem history_floor_store input ctxt s0 k head high owns (Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
code head=guest_table ->allocated_through lo(globals head) ->
receipt_root_query head msg owns ->payment_light_sites start lower ->
(forall x,Live x ->runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first) ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Base history_floor_post_store ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Live history_floor_post_load.
Proof.
intros D start lower U Prior Root Front Before After Code Alloc Query Light Runtime Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E (Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time (Forget _ Lx) (Forget _ Ly) Px)as(Child & Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec (w2n op) 85)as[StoreOp|Other].
2:{ exact(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest (conj Cases Other)). }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Edge:history_dispatch_edge Live head a b high).
{ destruct Actual as(-> & Pc & NC).
exists pre,pc;refine(conj Prefix(conj History(conj On(conj Run(conj Enabled(conj _(conj eq_refl(conj Pc NC)))))))).
unfold lower in Time;lia. }
destruct Light as(_ & _ & _ & _ & _ & Ready & _).
pose proof(history_dispatch_ready start head a b Live high op 85 _ Root
(fun z Past0 O T=>proj1(proj1(Heads z Past0 O T))) Ready Edge At Fetch Rest (proj1(proj1(proj1(proj1 Cases)))) E StoreOp)as Cells.
unfold w2w in Fetch;rewrite StoreOp in Fetch.
exact(proj1(history_floor_store_step input ctxt s0 k lower head pre a b owns Live D U Prior
(reached_trans _ _ _ _ _ _ Root At) eq_refl Front Before After Query (Tables pre Lx)
(Heads pre History On ltac:(lia)) Prefix Lx (Chains pre History On ltac:(lia)) ltac:(lia) Fetch E
Code Alloc At Cells (rt_same y b _ _ _ _ _ _ _ _ _ _ _ _ (Runtime y Ly)
(f_equal (@memory 64 _) (eq_sym F))(f_equal (@globals 64 _) (eq_sym F))
(f_equal (@memaddrs 64 _) (eq_sym F))(f_equal (@be 64 _) (eq_sym F))) Pa)).
Qed.
End StoreRows.
End Q9n.

Module Qags.
Import Qazn QgM.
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
Import QnY QFm QSs QnJ Qjm Qdd Qas QE3 Qij Qdo QiN Qap QyY QaU QbM Qaq Qdm QaK Qct Qak QaE QvX Qb4 QbB QQ QaS QcW Qab Qte QzU Qai QGx QJ Qac Qag QkB QaCr Qai9 Qaa3 Q9e Q9d Q6X Q9n QaYo Qps Qm0 Qol Qum QPP QqY Qqu Qsq Qqm QrU Qaa QaQ QN QG QUa.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Section DestroyRows.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Lemma history_floor_destruct_step input ctxt s0 k lower (head x s t:S) owns (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->

payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Qb4.driver_prefix head x ->Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall p r,executing_stack_state s p r ->frame_record p ->w2n r+104<=w2n p ->destruct_fields s p r) ->
P s ->P t /\account_snapshot s t bs tx.
Proof.
intros D start U Prior Site Begin Sponge Before After Query Rt
(((ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _) & Keys) &
(Full & Stack & Owned & _) & Targets & JournalAt) Visit Lx Store Time Fetch Run Cells Pa.
destruct(JournalAt Visit Lx s Begin)as(_ & _ & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & Core & Links & Journal & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg x ev rec tail (proj1 Targets) Chain Missing)). }
pose proof(readable_target_frame bs tx msg fence first x s ev Begin Target)as T.

pose proof(proj1(packet_owner_reserved start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(reserved_chain_mg x s bs tx msg fence first _ (f_equal(@memory 64 _)Begin)
(f_equal(@globals 64 _)Begin)(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.

pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
pose proof(proj2(packet_owner_reserved start x bs tx msg fence first Full Stack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hb).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(Ca:current_chain s ev rec tail).
{ destruct Chain as(Ev0 & Cur0 & Sp).
pose proof(f_equal(@globals 64 _)Begin)as G;change(globals s=globals x)in G.
unfold current_chain;rewrite G;exact(conj Ev0(conj Cur0(spill_chain_memory x s ev rec _ (f_equal(@memory 64 _)Begin) Sp))). }
assert(OwnerS:exists own,runtime_tables_owning s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons (ev,rec) tail) ->forall b len,packet_allocations s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia) Cache)
as(_ & item & addr & inner & Place & Gaps & Loc & High & Rows & Sep).
assert(addr=address).
{ pose proof Rows as(_ & (_ & _ & _ & (top & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _) & _).
pose proof Pa as(_ & (_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(history_bundle_subset s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo inner Rows Pa)
as(keep & Start & Sub).
assert(Writers:tracked_writers s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item keep frame_dispatch_call s lower).
{ refine(destruction_all_at input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address keep lo
D U Prior Site Fetch Run Time Layout (proj2(proj2(proj2 L))) T Journal (Cells ev rec (proj1 X) Fr Gap) Before After Ca Nest X Ptr Buf Res
(reserved_log_transfer x s bs tx msg fence first ev Begin Log) Work Loc _ _).
- intros q I d size b len [Pkt|Part] Seg.
+ apply(Sep q (Sub q I) d size b len);[left;exists ev,rec;split;[now left|exact Pkt]|exact Seg].
+ exact(Sep q (Sub q I) d size b len (or_intror Part) Seg).
- intros b len Pkt;apply(High b len);exists ev,rec;split;[now left|exact Pkt]. }
destruct(tracked_return s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item keep Before After
frame_dispatch_call s t lower ev rec (path_mapped _ _ _ _ M Site) (proj1(proj1 X)) (reached_root _ _) Fetch Fr Gap
(executing_stack_floor s ev rec (proj1 X)) ltac:(rewrite Run;exact Time) (conj Start Place) Writers Run)
as(((reg & (count & Result) & Floor) & _) & Snap).
split;[|exact Snap].
exists reg;split;[exists count,keep;exact Result|exact Floor].
Qed.

Definition history_floor_launches (op:word 8):Prop:=List.In(w2n op)launch_bytes.

Theorem history_floor_destruct input ctxt s0 k head high owns (Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->payment_light_sites start lower ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Base history_floor_launches ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Live history_floor_post_store.
Proof.
intros D start lower U Prior Root Front Before After Query Light Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E (Forget a A)(fun T=>Forget b(B T))). }
destruct(Steps pre y Past Prefix On Run Enabled Time (Forget _ Lx) (Forget _ Ly) Px)as(Child & Dispatch).
split;[exact Child|].
intros pc b a At E F CutEnd Actual Pa Miss op Fetch Stack Rest Cases.
destruct(N.eq_dec (w2n op) 255)as[DestroyOp|Other].
2:{ refine(Dispatch pc b At E F CutEnd Actual Pa Miss op Fetch Stack Rest _).
destruct Cases as(((((Writer & NotLog) & N71 & N93) & NoAccount) & N84) & N85).
unfold history_floor_writer,packet_writers in Writer;unfold log_bytes in NotLog.
unfold history_floor_launches,launch_bytes;unfold account_read in NoAccount.
cbn[List.In]in Writer,NotLog|-*.
clear - Writer NotLog N71 N93 NoAccount N84 N85 Other.
repeat (destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|exfalso;apply NoAccount;rewrite <-W;solve[auto 6]|tauto]|]);contradiction. }
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
assert(Edge:history_dispatch_edge Live head a b high).
{ destruct Actual as(-> & Pc & NC).
exists pre,pc;refine(conj Prefix(conj History(conj On(conj Run(conj Enabled(conj _(conj eq_refl(conj Pc NC)))))))).
unfold lower in Time;lia. }
destruct Light as(_ & _ & Ready & _).
pose proof(history_dispatch_ready start head a b Live high op 255 _ Root
(fun z Past0 O T=>proj1(proj1(Heads z Past0 O T))) Ready Edge At Fetch Rest (proj1(proj1(proj1(proj1(proj1 Cases))))) E DestroyOp)as Cells.
unfold w2w in Fetch;rewrite DestroyOp in Fetch.
exact(proj1(history_floor_destruct_step input ctxt s0 k lower head pre a b owns Live D U Prior
(reached_trans _ _ _ _ _ _ Root At) eq_refl Front Before After Query (Tables pre Lx)
(Heads pre History On ltac:(lia)) Prefix Lx (Chains pre History On ltac:(lia)) ltac:(lia) Fetch E Cells Pa)).
Qed.
End DestroyRows.
End Qags.

Module Qag8.
Import Qaa3 QazF.
Import Qfs QaO QaF.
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
Import QMf QaRR QbmC QaZr Qaeb QaZq QFm QtH Qas QjL Qg1 Qah QU QnM QaU Qbf QbM Qc5 Qaso Qts QSZ QaE Qb4 Qdi QbB QQ QaS Qab QeI QJ Qac Qacf Qm0 Qalt QaUA Qaa QN Qkd QG Qaz Qbv Qek Qad Q9S.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QiF QU QaU Qbf QQ QaS Qab QeI QJ QwX QdB Qhi QN Qad Qbk Qdq Qlj.
Import Qau8 Qb4 QdL QbB QbM Qmk Qc5 QiO QaB Qcu Qaa Qaf Qac Qae Qaq QaF QaO.
Import Qm0.
Open Scope N_scope.

Import Quf Q76 QgM Qajm QeE Qar QaH Qbi QZ Qam QY.

Import Qaw Q7p QakZ QaZq.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition account_remaining_sites (s:S) lower :=
(cleanup_accounts L s bs tx lower) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->read_case(w2n op) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
history_dispatch_edge L s a b (lower-1) ->payment_origin L s a lower ->L a ->L b ->account_snapshot a b bs tx).

Lemma account_reader_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
digit_workspace_before start pl ->w2n pl<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log<=w2n tx ->
(forall b k,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b k ->owns b k) ->
account_remaining_sites head lower ->
account_writer_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M0 Visit Digit PL Key KeyGap LogEnd Sub (Finish & Other);split;[exact Finish|].
intros s t op At Fetch Miss Call Cut Edge Origin Seed Done.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(proj1(proj1(proj1 Seed)))as Tables.
pose proof Tables as(hp & os & fs & wm & Ptr & A & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
destruct(classic(read_arithmetic op))as[Test|No].
- destruct(arithmetic_interval input ctxt s0 k s t op pl D M0 Site Test Fetch Call Digit (proj2 Seed))as(_ & _ & _ & _ & W).
refine(interval_accounts s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Tables Sub Dom Byte _).
intros x Low End _ _;apply W;lia.
- pose proof(proj2 Seed)as(ev & rec & Fr & Lo & Gap & Stack).
destruct(N.eq_dec (w2n op)64)as[Hash|NotHash].
+ unfold w2w in Fetch;rewrite Hash in Fetch.
destruct(ancestor_sparse_dispatch start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia) Call)
as(_ & _ & Mem).
refine(interval_accounts s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Tables Sub Dom Byte _).
intros x _ End Away _;apply Mem;[exact Away|lia].
+ destruct(N.eq_dec (w2n op)92)as[Load92|Not92].
2:{ exact(Other s t op At Fetch Miss No NotHash Not92 (pending_read_byte s op No NotHash Not92 Miss) Call Cut Edge Origin Seed Done). }
unfold w2w in Fetch;rewrite Load92 in Fetch.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)frame_dispatch_call s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs) D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia) ltac:(lia) Call)as(_ & GlobalsKept & Mem).
refine(interval_accounts s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Tables Sub Dom Byte _).
intros x Low End _ Safe;specialize(Safe Key KeyGap);apply Mem;[unfold tload_keep;lia|lia].
Qed.
End Readers.
End Qag8.

Module Q8q.
Import Q7p.
Import Qaa3 QazF.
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
Import Qaeb QbCA QaZq QFm QsK QnJ Qas Qap QbM QaE QbB QQ QaS Qab Qai QJ Qac Q6X QDd Qps Qm0 Qbp2 Qaa QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qag8 Quf QgM QakZ QdB Qdq QiF QeI QtH QaU Qbf Qaf Qaw QY Qhi QU.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition account_mutating_sites (s:S) lower :=
(cleanup_accounts L s bs tx lower) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
history_dispatch_edge L s a b (lower-1) ->payment_origin L s a lower ->L a ->L b ->account_snapshot a b bs tx).

Lemma account_memory_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
(forall p k,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first p k ->owns p k) ->
payment_meter_origin head lower L ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
account_mutating_sites head lower ->
account_remaining_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M U Prior Root Front Sub Fuel Heads (Finish & Other);split;[exact Finish|].
intros a b op At Fetch Miss Ar Hash Load92 Cases E Time Edge Origin Seed Done.
destruct(classic(List.In(w2n op)packet_writers))as[Writer|Reader].
{ exact(Other a b op At Fetch Miss Ar Hash Load92 Writer E Time Edge Origin Seed Done). }
destruct Origin as(pre & Prefix & On & Cut & Eq & History).
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:read_memory_code a(w2n op)).
{ unfold read_memory_code.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- exact(False_rect _ (Reader Bad)).
- destruct(payment_dispatch_ranges start a pre (proj1 M) (reached_trans _ _ _ _ _ _ Root At) Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_introl Ranges)))as(Copy & Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof(proj1(proj1(proj1 Seed)))as Tables.
pose proof Tables as(hp & os & fs & wm & Ptr & A & Max & _).
destruct(payment_memory_interval input ctxt s0 k head pre a b lower (w2n op) hp D M U Prior Root At Prefix Cut Eq Bank Ptr Max (proj2 Seed) Kind Fetch E)
as(_ & _ & W).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
refine(heap_interval_accounts a b bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Tables Sub Dom Byte _).
intros top addr H Lo End _ _;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;apply W;lia.
Qed.
End Readers.
End Q8q.

Module Q8J.
Import Q7p.
Import Qdxf QQK.
Import QcYs Qc5 Qfs.
Import Qags.
Import Q9n Qaa3 Qol QaN QaH Qas.
Import QagS.
Import Q9e Qcu BBCopy.
Import QagR Qqm.
Import Qcon QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QnY BBCopy Qarw QSs QaGW QawQ Qdd QgR Qav QiN QyY QdT Qdm Qct QeE Qte Qdy Qag QbMP Q9d QOg Qum QY7 QqY Qqu Qhl QiZ Qar Qax.
Import Qaeb QbCA QaZq QFm QsK QnJ Qas Qap QbM QaE QbB QQ QaS Qab Qai QJ Qac Q6X QDd Qps Qm0 Qbp2 Qaa QN QG Qad.
Import Qag8 Quf QgM QakZ QdB Qdq QiF QeI QtH QaU Qbf Qaf Qaw QY Qhi QU.
Import Q8q QagQ Qq6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section Readers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition account_finish_sites (s:S) lower :=
(cleanup_accounts L s bs tx lower).

Lemma account_log_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->receipt_root_query head msg owns ->
payment_meter_origin head lower L ->
1<=lower ->payment_light_sites start lower ->launch_storage_ready start lower ->code head=guest_table ->allocated_through 0(globals head) ->
(forall x,L x ->runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
account_finish_sites head lower ->
account_mutating_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start M U Prior Root After Sponge Before Query Fuel Pos Light LaunchReady Code Alloc Runtime Heads Chains Finish;split;[exact Finish|].
intros a b op At Fetch Miss Ar Hash Load92 Writer E Time Edge Origin Seed Done.
destruct(classic(List.In(w2n op)log_bytes))as[InLog|Nonlog].
2:{ destruct(N.eq_dec (w2n op)93)as[Tstore|Not93].
2:{ destruct(N.eq_dec (w2n op)71)as[SelfOp|Not71].
2:{ destruct(classic(account_read(w2n op) \/w2n op=84 \/w2n op=85 \/w2n op=255))as[Read|Rest].
2:{ assert(Launch:List.In(w2n op)launch_bytes).
{
clear - Writer Nonlog Not71 Not93 Rest.
unfold packet_writers in Writer;unfold log_bytes in Nonlog.
unfold account_read in Rest;unfold launch_bytes.
cbn[List.In]in Writer,Nonlog|-*.
repeat (destruct Writer as[W|Writer];[first[congruence|exfalso;apply Nonlog;tauto|exfalso;apply Rest;rewrite <-W;solve[auto 9]|tauto]|]);contradiction. }
assert(CallKind:(w2n op=244 \/w2n op=250) \/ ((w2n op=241 \/w2n op=242) \/ (w2n op=240 \/w2n op=245))).
{ clear -Launch;unfold launch_bytes in Launch;cbn[List.In]in Launch;intuition congruence. }
destruct Edge as(pre & pc & Prefix & History & On & Iter & Again & Bound & Eq & Pc & NC).
pose proof(evaluate_clock _ _ _ _ E)as Le.
assert(Frame:state_frame a=state_frame pre)by(rewrite Eq;reflexivity).
assert(Cut:lower<=clock pre)by(rewrite Eq in Le;change(clock b<=clock pre-1)in Le;lia).
assert(AtPre:L pre).
{ destruct Seed as((Heap & Links) & e & r & Fr & Small & Gap & Stack).
split;[split|].
- exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Frame) Heap).
- exact(caller_table_links_frame a pre (eq_sym Frame) Links).
- exists e,r;split;[exact Fr|split;[exact Small|split;[exact Gap|]]].
change(startup_stack(state_frame pre)e r);now rewrite <-Frame. }
subst a.
destruct CallKind as[Kind|Kind].
2:{ destruct(LaunchReady head bs pl rows n bo arr tx log buf msg fence first L Root
(fun z Hz=>ex_intro _ owns (conj(proj1(proj1(proj1 Hz))) Query)))as(Selected & Cr & WarmHead & _).
exact(paid_account_snapshot input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first L pre pc b op owns
D U Prior Root Prefix (reached_trans _ _ _ _ _ _ Root At) Cut AtPre (Heads pre History On Cut)
(Chains pre History On Cut) Fetch E ltac:(lia) Selected Cr WarmHead Query (proj1(proj1(proj1 AtPre)))
Miss Writer Pc On Iter Again ltac:(lia) NC Kind (proj1(proj1(proj1 Done)))). }
exact(quiet_account_snapshot input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first L pre pc b (w2n op) owns
D U Prior Root Prefix (reached_trans _ _ _ _ _ _ Root At) Cut AtPre (Heads pre History On Cut)
(Chains pre History On Cut) Fetch E ltac:(lia) Kind (proj1(proj1(proj1 Done)))). }
destruct Origin as(pre & Prefix & On & Cut & Eq & History).
pose proof(Heads pre History On ltac:(lia))as Active.
pose proof Active as(((ev & rec & tail & root & stack & Exec & Nest & Spill & _) & _) & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq
(Store ev rec tail (conj Ev(conj Cur Spill))))as Current.
destruct Current as(_ & _ & _ & address & lo & prior & _ & Live & Floor & _).
assert(AtPre:L pre).
{ destruct Seed as((Heap & Links) & e & r & Fr & Small & Gap & Stack).
split;[split|].
- exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) Heap).
- exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- exists e,r;split;[exact Fr|split;[exact Small|split;[exact Gap|]]].
change(startup_stack(state_frame pre)e r);now rewrite <-Eq. }
destruct Read as[Read|[LoadOp|[StoreOp|DestroyOp]]].
4:{ destruct Light as(_ & _ & Ready & _).
replace lower with (lower-1+1) in Ready by lia.
pose proof(history_dispatch_ready start head a b L (lower-1) op 255 _ Root
(fun z Past0 O T=>proj1(proj1(Heads z Past0 O ltac:(lia)))) Ready Edge At Fetch Miss Writer E DestroyOp)as Cells.
replace (lower-1+1) with lower in Cells by lia.
unfold w2w in Fetch;rewrite DestroyOp in Fetch.
exact(proj2(history_floor_destruct_step bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b owns L D U Prior (reached_trans _ _ _ _ _ _ Root At) Eq Sponge Before After Query
(proj1(proj1(proj1 AtPre))) Active Prefix AtPre Store ltac:(lia) Fetch E
Cells (ex_intro _ prior(conj Live Floor)))). }
3:{ destruct Light as(_ & _ & _ & _ & _ & Ready & _).
replace lower with (lower-1+1) in Ready by lia.
pose proof(history_dispatch_ready start head a b L (lower-1) op 85 _ Root
(fun z Past0 O T=>proj1(proj1(Heads z Past0 O ltac:(lia)))) Ready Edge At Fetch Miss Writer E StoreOp)as Cells.
replace (lower-1+1) with lower in Cells by lia.
unfold w2w in Fetch;rewrite StoreOp in Fetch.
exact(proj2(history_floor_store_step bs pl rows n bo arr tx log buf address msg fence first 0 input ctxt s0 k lower
head pre a b owns L D U Prior (reached_trans _ _ _ _ _ _ Root At) Eq Sponge Before After Query
(proj1(proj1(proj1 AtPre))) Active Prefix AtPre Store ltac:(lia) Fetch E
Code Alloc At Cells (Runtime b Done) (ex_intro _ prior(conj Live(fun _ _=>N.le_0_l _))))). }
2:{ unfold w2w in Fetch;rewrite LoadOp in Fetch.
exact(proj2(history_floor_load_step bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b owns L D U Prior (reached_trans _ _ _ _ _ _ Root At) Eq Sponge Before After Query
(proj1(proj1(proj1 AtPre))) Active Prefix AtPre Store ltac:(lia) Fetch E
(ex_intro _ prior(conj Live Floor)))). }
assert(Copy:w2n op=60 ->copy_ready a).
{ intro Need;exact(proj1(payment_dispatch_ranges start a pre (proj1 M)
(reached_trans _ _ _ _ _ _ Root At) Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_intror(or_introl Need))))). }
exact(proj2(history_floor_account_step bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b (w2n op) L D U Prior (reached_trans _ _ _ _ _ _ Root At) Eq Read Copy Sponge
Active Prefix AtPre Store ltac:(lia) Fetch E (ex_intro _ prior(conj Live Floor)))). }
unfold w2w in Fetch;rewrite SelfOp in Fetch.
destruct Origin as(pre & Prefix & On & Cut & Eq & History).
pose proof(Heads pre History On ltac:(lia))as Active.
pose proof Active as(((ev & rec & tail & root & stack & Exec & Nest & Spill & _) & _) & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq
(Store ev rec tail (conj Ev(conj Cur Spill))))as Current.
destruct Current as(_ & _ & _ & address & lo & prior & _ & Live & Floor & _).
destruct Seed as((Heap & Links) & _).
pose proof(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) Heap)as Reg.
exact(proj2(history_floor_self_step bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower
head pre a b owns L D U Prior (reached_trans _ _ _ _ _ _ Root At) Eq Sponge Before After Query
(proj1 Reg) (caller_table_links_frame a pre (eq_sym Eq) Links) Active Store ltac:(lia) Fetch E
(ex_intro _ prior(conj Live Floor)))). }
unfold w2w in Fetch;rewrite Tstore in Fetch.
destruct Origin as(pre & Prefix & On & Cut & Eq & History).
destruct(Heads pre History On ltac:(lia))as(((ev & rec & tail & root & stack & Exec & Nest & Spill & _) & _) & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq
(Store ev rec tail (conj Ev(conj Cur Spill))))as Current.
destruct Current as(_ & _ & _ & address & lo & prior & _ & Live & Floor & _).
destruct(gap_rows a bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(items & Rows & _).
destruct Seed as((_ & Links) & e & r & Fr & Small & Gap & Stack).
exact(tstore_dispatch_snapshot input ctxt s0 k a b e r bs pl rows n bo arr tx log buf msg fence first first
(n2w 0) address lo items D M (reached_trans _ _ _ _ _ _ Root At) After Fr Gap Small Stack Links Rows Fetch E). }
destruct Origin as(pre & Prefix & On & Cut & Eq & History).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On ltac:(lia))as((Bank & _) & Packet & _).
pose proof(proj1(payment_dispatch_ranges start a pre (proj1 M) Site Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_intror(or_intror InLog)))))as Copy.
pose proof(consumer_arenas start pre frame_loop lower M (declaration_base guestAst _ s0 D) U Prior eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Prefix)) ltac:(lia))as Arena.
pose proof(Chains pre History On ltac:(lia))as Store.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq
(Store ev rec tail (conj Ev(conj Cur Spill))))as Current.
destruct Current as(_ & _ & _ & address & lo & prior & _ & Live & Floor & _).
exact(proj2(history_floor_log_step bs pl rows n bo arr tx log buf address msg fence first lo start pre a b op
M Site InLog Fetch Eq Bank Packet Store Arena Copy After E (ex_intro _ prior(conj Live Floor)))).
Qed.
End Readers.
End Q8J.

Module Qa9i.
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
Import QzG Qsq QaYo QFm Qar Qas.
Open Scope N_scope.

Section Pin.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=F)).

Lemma history_pin s ws kb X:
w2n tx<=lo ->store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->P s ->
exists item,pinned_bundle (item,(lo,address)) s bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Low (RT & item & addr & inner & Cache & Gaps & Disjoint & High & Rows & Away) Prior.
assert(addr=address).
{ pose proof Rows as(_ & (_ & _ & _ & (hp & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _) & _).
pose proof Prior as(_ & (_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(history_bundle_subset s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo inner Rows Prior)
as(keep & Start & Sub).
exists item;split;[exact RT|].
exists item,address,keep;refine(conj Cache(conj Gaps(conj Disjoint(conj High(conj _(conj _ (conj eq_refl eq_refl))))))).
- unfold pin_floor;cbn[fst snd];now rewrite N.max_r.
- intros q I;exact(Away q(Sub q I)).
Qed.

Lemma history_unpin t ws kb X item:
pinned_bundle (item,(lo,address)) t bs pl rows n bo arr tx log buf msg fence first ws kb X ->P t.
Proof.
intros(_ & it & addr & keep & _ & _ & _ & _ & (reg & (count & Result) & Floor) & _ & _ & Eq).
change(addr=address)in Eq;subst addr.
exists reg;split;[exists count,keep;exact Result|].
intros ptr Registered;exact(N.le_trans _ _ _ (N.le_max_r _ _) (Floor ptr Registered)).
Qed.
End Pin.
End Qa9i.

Module Qag9.
Import Qfs QaO QaF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import QnY Qss BBCopy BBPc QlL QnJ Qas Qd8 Qav QiN Qap QaU Qfs Qbf QbM Qc5 Qaj Qdm Qct Qak QeE Qb4 QbB QQ QaS QcW QdL Qab Qai Qdy QaO QeI QGx QJ Qac Qag QaId Qps Qm0 Qol QaFb QasL QKX Qum QaIe QqY Qqu QauK QaxG QSL QaFc QaFd Qqm QaHw Qaub Qaa QaH QaQ QN QG QaF Qaz Qdq.
Import QaEF QTK QF7 QSs QWg QzU QUa Qte QmG QLx QPP Qjm QrA QQx.
Import Qaz6 QQK Qaiy Qsq QaBQ QrU QyY Qpf.
Import Qhl QaHx.
Import QaxF QaHy QaHz Qun QgK.

Import QzG QVm.
Import QUL Qa9i Q6X Qags Qacf QFm Qaa3.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Section Launch.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).
Definition history_floor_cleanup (head:S)(lower:N)(Live:S->Prop):=
forall x y,live_history Live head x ->Qb4.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,cleanup_step(dec_clock x)y j ->P y).

Theorem history_floor_calls input ctxt s0 k head high owns (Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->w2n tx<=lo ->
receipt_root_query head msg owns ->launch_storage_ready start lower ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns /\
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall x,Live x ->Base x) ->history_floor_cleanup head lower Base ->
history_floor_handlers bs pl rows n bo arr tx log buf address msg fence first lo head lower Live history_floor_launches.
Proof.
intros D start lower U Prior Root Floor Query LaunchReady Tables Heads Chains Forget Steps pre y History Prefix On Run Enabled Time Lx Ly Px.
assert(Past:live_history Base head pre).
{ clear - History Forget;induction History as[|a b P0 IH Past O E A B];[constructor|].
exact(history_next Base head a b IH Past O E (Forget a A)(fun T=>Forget b(B T))). }
split;[exact(Steps pre y Past Prefix On Run Enabled Time (Forget _ Lx) (Forget _ Ly) Px)|].
intros pc b a At E F CutEnd (End & Pc & NC) Pa Miss op Fetch Stack Rest Cases.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock pre-1)in Le.
pose proof(Heads pre History On ltac:(lia))as Head.
assert(Old:protected_driver start bs pl rows n bo arr tx log buf msg fence first pre).
{ destruct(proj1(proj2 Head))as(Full & St & Own & Order).
exact(conj Full(conj St(conj Own(conj Order(Chains pre History On ltac:(lia)))))). }
assert(Writer:List.In(w2n op)packet_writers).
{ clear - Cases;unfold history_floor_launches,launch_bytes in Cases;unfold packet_writers.
cbn[List.In]in Cases|-*;tauto. }
destruct(source_work_total statement_steps frame_iteration(dec_clock pre))as(j & W).
destruct(dispatch_launch_motion input ctxt s0 k head high bs pl rows n bo arr tx log buf msg fence first owns Live
D Root U Prior Query Tables LaunchReady pre y j Prefix On Run Enabled (N.lt_le_incl _ _ Time) W Lx Ly Old Head
pc b op (NC j) Pc (reached_trans _ _ _ _ _ _ Root At) Fetch E End Rest Writer Cases)
as(_ & _ & ws & kb & X & Bundle & Preserve).
destruct(history_pin bs pl rows n bo arr tx log buf address msg fence first lo a ws kb X Floor Bundle Pa)as(item & Pin).
exact(history_unpin bs pl rows n bo arr tx log buf address msg fence first lo b ws kb X item (Preserve _ Pin)).
Qed.
End Launch.
End Qag9.

Module Qahr.
Import Q7p QgM.
Import Qaf.
Import Qfs QaO QaF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import QnY BBCopy BBPc QlL QnJ Qas Qd8 Qav QiN Qap QaU Qfs Qbf QbM Qc5 Qaj Qdm Qct Qak QeE Qb4 QbB QQ QaS QcW QdL Qab Qai Qdy QaO QeI QGx QJ Qac Qag QaId Qps Qm0 Qol QaFb QasL QKX Qum QaIe QqY Qqu QauK QaxG QSL QaFc QaFd Qqm QaHw Qaub Qaa QaH QaQ QN QG QaF Qaz Qdq.
Import QaEF QTK QF7 QSs QWg QzU QUa Qte QmG QLx QPP Qjm QrA QQx.
Import Qaz6 QQK Qaiy Qsq QaBQ QrU QyY Qpf.
Import Qhl QaHx.
Import QaxF QaHy QaHz Qun QgK.

Import QzG QVm.
Import QUL Qa9i Q6X Qags Qacf QFm Qaa3.
Import Qag9 QcYi Qb41 Qq6 QiO Qss.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Section Launch.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).
Theorem history_floor_pop head lower (Live:S->Prop) start:
mapped head ->w2n tx<=lo ->
pinned_storage_actions start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
history_floor_cleanup bs pl rows n bo arr tx log buf address msg fence first lo head lower Live.
Proof.
intros M Floor Actions Heads Chains x y History Prefix On Run Enabled Time Lx Ly Px j Clean.
destruct(classic(state_frame y=state_frame x))as[Same|Diff].
{ exact(floored_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Px). }
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(cost & Work).
pose proof(path_code _ _ (proj1 M) _ _ (buffer_prefix_reached head x Prefix))as Code.
pose proof(cleanup_actual_cost (dec_clock x)y cost j Code Run Work Clean)as Actual.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x History On ltac:(lia))as Head.
assert(Old:protected_driver start bs pl rows n bo arr tx log buf msg fence first x).
{ destruct(proj1(proj2 Head))as(Full & St & Own & Order).
exact(conj Full(conj St(conj Own(conj Order(Chains x History On ltac:(lia)))))). }
destruct(Actions x y cost Prefix On Run Enabled (N.lt_le_incl _ _ Time) Work Lx History Ly Old Head Diff Actual)
as(_ & _ & _ & ws & kb & X & Bundle & Preserve).
destruct(history_pin bs pl rows n bo arr tx log buf address msg fence first lo x ws kb X Floor Bundle Px)as(item & Pin).
destruct(Preserve _ Pin)as(w & k & Y & Post).
exact(history_unpin bs pl rows n bo arr tx log buf address msg fence first lo y w k Y item Post).
Qed.
Theorem history_account_pop head lower (Live:S->Prop) start:
mapped head ->
pinned_storage_actions start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
cleanup_accounts Live head bs tx lower.
Proof.
intros M Actions Heads Chains x y History Prefix On Lx Run Enabled Time Ly j Clean.
destruct(classic(state_frame y=state_frame x))as[Same|Diff].
{ exact(account_snapshot_frame x x y bs tx Same(account_snapshot_start x bs tx)). }
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(cost & Work).
pose proof(path_code _ _ (proj1 M) _ _ (buffer_prefix_reached head x Prefix))as Code.
pose proof(cleanup_actual_cost (dec_clock x)y cost j Code Run Work Clean)as Actual.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x History On ltac:(lia))as Head.
assert(Old:protected_driver start bs pl rows n bo arr tx log buf msg fence first x).
{ destruct(proj1(proj2 Head))as(Full & St & Own & Order).
exact(conj Full(conj St(conj Own(conj Order(Chains x History On ltac:(lia)))))). }
destruct(Actions x y cost Prefix On Run Enabled (N.lt_le_incl _ _ Time) Work Lx History Ly Old Head Diff Actual)
as(_ & _ & Snap & _).
exact Snap.
Qed.

End Launch.
End Qahr.

Module Qahs.
Import QeI.
Import QqC.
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
Import Qaw QcA Q19 QbF Qas QT QU QbZ Qqi QbM QaK QaE Qb4 QbB QaS QdL Qai QfC QJ QaY Qac QUE QkB QeD Qadz Qm0 QKX QqY QaZM Qco QeC QeS Qaa QN Q3I QG Qaz Qdq.
Import Qdd.
Import Qacf QSe QUw QFm QQ Qag Qcm.
Import Qak Qab Qaf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Theorem history_floor_iterator input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first x (packet:word 64) (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
has_word after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
active_message_tables launch bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
reached process_launch_tail launch driver head ->
w2n cell+8<=w2n bs ->
sourceBase<=w2n bs ->w2n bs+80<=w2n log ->
live_history Live head x ->enters_loop frame_guard x=true ->lower<clock x ->
(forall a,Live a ->driver_stack_placed a) ->
(forall address,launch_rollback_seed head tx log address ->
history_floor_edges head lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Live) ->
forall t before,history_iterator x t before bs pl rows n bo arr tx log buf msg fence first ->
history_iterator_at (w2n packet+96) t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Base Before Hist On Time Placed Edges t before Get.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
assert(Seed:exists address,launch_rollback_seed head tx log address).
{ refine(system_seed_at_launch input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log
D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _).
intros m te key lo top _ _ _ Tables _ _ _ _.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
intros depth dispatch ended v.
exact(history_header_at_open input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after tx depth dispatch ended v
D Out To U P Cut Run Prior Cell Tail Tx). }
destruct Seed as(address & Seed).
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Tm:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Site)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x0 f args b ls sh C0 S B E L;exact(U p x0 f args b ls sh C0 S B E ltac:(lia))).
assert(P1:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x0 sp fp S B;exact(P tag x0 sp fp S ltac:(lia))).
destruct(launch_driver_table_path input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U1 P1 Entry Tm Active Group Call)as(en & mid & rv & h & last & result & _ & _ & _ & Visit & _ & _ & _ & Tables).
pose proof(unique_system_driver sys h head (path_code _ _ (proj1 M) _ _ Sys)
(reached_trans _ _ _ _ _ _ Site Visit)(reached_trans _ _ _ _ _ _ Site Head))as Eq;subst h.
pose proof(beacon_live_init bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) head
(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)
(Tables Quiet) (fun _ _ H=>H) Base Seed)as Init.
apply Get;exists address.
exact(history_floor_prefix head lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Live
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Entry Head)) Base Before (proj1(proj2(proj2 Seed))) (proj1(proj2 Seed))
Init Placed (Edges address Seed) x Hist On Time).
Qed.
End Qahs.

Module Q0U.
Import QTI.
Import QPF.
Import Qsf.
Import QUg.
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
Import Qcw QcA Qby Qdf Qio QbK Qac QiB QN Qam Qar Qad QbW.
Open Scope N_scope.
Import QoZ Qd4 Qdn.
Definition history_entry_reservations (u:state 64 HostMemory.HostMemory) bs arr :=
history_handoff u bs arr /\exists dir,builder_cache_layout u dir /\
((forall buf tab,FLOOKUP(globals u)builder_key=Some(ValWord buf) ->
FLOOKUP(globals u)(builder_index_name true)=Some(ValWord tab) ->w2n tab+88<=w2n buf) ->
archived_header u u bs arr) /\
(forall buf,FLOOKUP(globals u)builder_key=Some(ValWord buf) ->
forall hp w q,heap_ptr_at u hp ->witness_storage_cache u hp w q ->cache_buffer_order bs buf q).


Lemma history_entry_same (u v:state 64 HostMemory.HostMemory) bs arr:
state_frame v=state_frame u ->history_entry_reservations u bs arr ->history_entry_reservations v bs arr.
Proof.
intros Frame (Saved & dir & Layout & Header & Order).
split;[exact(history_handoff_same u v bs arr Frame Saved)|].
exists dir;split;[exact(builder_layout_same u v dir Frame Layout)|split].
{ intros Bound;refine(archived_header_frame u v u v bs arr Frame _ _).
- now rewrite(f_equal (@globals 64 HostMemory.HostMemory)Frame:globals v=globals u).
- apply Header.
intros buf tab;specialize(Bound buf tab).
rewrite(f_equal (@globals 64 HostMemory.HostMemory)Frame:globals v=globals u)in Bound;exact Bound. }
intros key Name hp w q.
rewrite(f_equal (@globals 64 HostMemory.HostMemory)Frame:globals v=globals u)in Name.
change(heap_ptr_at(state_frame v)hp ->witness_storage_cache(state_frame v)hp w q ->cache_buffer_order bs key q).
rewrite Frame;exact(Order key Name hp w q).
Qed.
End Q0U.

Module QXO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiF QU QaU Qbf QQ QaS Qab QeI QJ QwX QdB Qhi QN Qad Qbk Qdq Qlj.
Import Qau8 Qb4 QdL QbB QbM Qmk Qc5 QiO QaB Qcu Qaa Qaf Qac Qae Qaq QaF QaO.
Import Qm0.
Import Quf QeE.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

 
Theorem payment_driver_history (s:state 64 F) lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
L s ->payment_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
forall x,Qb4.driver_prefix s x ->enters_loop frame_guard x=true ->lower<=clock x ->
live_history L s x /\L x.
Proof.
intros M Owned Room Init (Finish & Other) iterState Past.
assert(Gf:forall x y,state_frame y=state_frame x ->G x ->G y).
{ intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y E W). }
assert(Lf:forall x y,state_frame y=state_frame x ->L x ->L y).
{ intros x y E (R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y)ev rec);now rewrite E]]]]. }
induction Past as[|pre y Prefix IH On0 Iter];intros On Cut.
- split;[exact(history_entry L s)|exact(Lf s (initial_frames s) eq_refl Init)].
- destruct(frame_loop_enter _ On0)as(w0 & Guard0 & NZ & Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1<=clock pre)by lia.
destruct(IH On0 ltac:(lia))as(History & Old).
pose proof(Lf pre (dec_clock pre) eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
enough(NextLive:L y)by exact(conj(history_next L s pre y History Prefix On0 Iter Old (fun _=>NextLive))NextLive).
destruct(iteration_launch_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
+ assert(Origin:payment_origin L s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj Frame History))))).
destruct(Finish _ _ Site Done End Cut Origin (Lf _ _ Frame Before))as(Z & [Stop|Next]).
* exfalso;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word (dec_clock pre) fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
* eapply(Lf fin);[reflexivity|exact Next].
+ set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Origin:payment_origin L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj eq_refl History))))).
assert(Next:L out).
{ destruct(classic(priced_stack_at a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Cut Origin La)].
destruct La as(Ga & ev & rec & Fr & Low & Gap & St).
pose proof(proj1(proj1 Ga))as(hp & os & fs & ws0 & Ptr & _ & Max & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(priced_dispatch_footprint a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
split;[exact(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a out hp Ma Owned Room Dom Byte Ptr K W Ga)|exists ev,rec;auto]. }
eapply(Lf out);[reflexivity|exact Next].
Qed.
End Driver.
End QXO.

Module QXj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiF QjL Qg1 QC8 QU QaHW QpT QaU Qbf QQ Qcv QaS Qab QeI Qcom Quf QcDz QqS QdB Qhi QaAr Qaa QN Qdq.
Import QHU QHq Q9l.
Import QmN.
Import QahL.
Import Qqu QaBR Qd8.
Import Qac.
Import QgX.
Import QaQj Qbl Qaw Qas.
Import QaTh.
Import Qis QaBp Qayi Qq6 QagI.
Import Qbep QVz QBt QJ Qan.
Import QaK QagP.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

 
Definition history_finish_sites (s:state 64 F) lower:=
forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<=clock b ->payment_origin L s a lower ->L a ->
forall ep,evaluate(Qg1.epilogue_call,a)=(None,ep) ->lower<=clock ep ->
forall frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
history_read_limit a dir (w2n tx).

Theorem history_driver_sites s lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
history_finish_sites s lower ->
(forall a,reached driver s frame_finish_select a ->creation_journal_names a log ->
payment_publications a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns frame_finish_select) ->
payment_child_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
payment_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M Owned Room Cover Bounds Storage Sites Publish (Child & Dispatch).
split;[|exact Dispatch].
intros a b At Done E Cut Origin (Ga & Sa).
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(finish_branches_root a b Done E)as(ep & _ & Epi & Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_ & Run)|(_ & _ & Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct(Storage a Origin)as(frames & Head).
pose proof(Sites a b At Done E Cut Origin (conj Ga Sa) ep Epi Time frames Head)as Keep.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds (proj2 Ga) Head Epi)
as(Links & Protected & Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_ & _ & _ & address & lo & prior & Low & State & Floor & Gap).
assert(Active:floored_live a bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)).
{ exists prior;split;[exact State|intros p R;exact(N.le_trans _ _ _ Low (Floor p R))]. }
exact(history_epilogue_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room Ma (proj2 Ga) Bounds Head Epi
(history_replays_from_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep
(fun b len K=>Cover b len(or_introl K))
(frozen_replay_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address Ma (proj2 Ga) Bounds Active (proj2(proj1 Ga)) Keep)) (proj1 Ga)). }
destruct Exit as[(_ & Run)|(Kind & Path & Arm)].
- split;[|left;exact(root_finish_clears_go ep b Run)].
exact(payment_root_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep b
(mapped_preserved _ _ _ _ Epi Ma) Owned Room Run Ge).
- assert(Restore:history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm).
{ intros q args site ls rt rv z Hit Here Enter call Ev TimeZ Reg Lnk Different.
pose proof(history_epilogue_start bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma (proj2 Ga) Bounds Head (proj2(proj1 Ga)) Keep Epi)as Seed.
destruct Sa as(ev & rec & Fr & _ & _ & Act & _).
assert(Ae:active_child ep ev).
{ unfold active_child;rewrite (proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(history_start_operand bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(mapped_preserved _ _ _ _ Epi Ma) Bounds Seed
(operand_heap_frame ep site call eq_refl (@child_restore_prefix F ep ev q site args (mapped_preserved _ _ _ _ Epi Ma) Ae Fr Hit Here))). }
assert(Names:creation_journal_names a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(payment_publications_reach a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
frame_finish_select child_arm ep Path (Publish a At Names))as All.
exact(Child a b At Done E Cut Origin (conj Ga Sa) ep Epi Kind Arm Ge Protected Path
(history_child_restores ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm (mapped_preserved _ _ _ _ Epi Ma) Cover Room Bounds Restore) All).
Qed.
End Driver.
End QXj.

Module Qa3x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiF QT QU Qbl Qhv Qap QQ Qcv Qab QYC QJ QaY QU4 Qq7 QdB Qhi QaAr Qhu QbXb Qaa QDH QG Qad Qdq Qae.
Import QcQ.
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
reached QG.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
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
End Qa3x.

Module QYf.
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
Import Qaw QiF Qas QT QAf Qzt QU Qd8 Qbl QQ Qab QcQ QJ QaY QwX QVO QdB Qhi QSK QEN Qad Qbk QaR Qw8 Qdq.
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
End QYf.

Module QX6.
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
Import Qaw QfB QiF Qik Qas QY QT QMw Qd8 Qbl QcP QZ QQ QS8 Qab QaY Qac QwX QXU Qq7 QX5 QdB QXM Qhi QS2 Qam Qaz QaJ Qad Qbk QaR Qw8 Qdq.
Open Scope N_scope.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).

Local Abbreviation mark:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem payment_destroy_storage {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
let key:=block_key_address bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->reg t /\caller_table_links t.
Proof.
intros base reg key Map Base Room (J & Cap) Geo Buf End Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QfB.active_key_region).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).
set(P:=fun s:state 64 F=>reg s /\caller_table_links s /\gas_cell s tx 32=gas_cell en tx 32).
enough(Result:P t)by exact(conj(proj1 Result)(proj1(proj2 Result))).
refine(observed_destroy_return en t P ret Map Run _ _ _ (conj Init(conj Links eq_refl))).
- intros s z E (R & W & Cell);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(caller_table_links_frame s z E W)|change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte (R & W & Cell).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(payment_runtime_frame s z bs tx msg fence first owns h h (proj1 R) Fr W)|unfold gas_cell;rewrite Mem;exact Cell].
- intros b u v value Kind At Eval (R & W & Cell).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(transfer_table_bindings_at_reached en u clear_storage b (or_intror(or_introl eq_refl)) Code At)as Bind.
destruct Kind as[->|[->| ->]].
+ destruct(registered_storage_mark en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt & Cells).
split;[exact Rt|split;[exact(payment_storage_mark en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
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
unfold gas_cell;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold contained_word;lia|lia].
Qed.
End QX6.

Module Qba2.
Import QrR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QiF Qas QT QU Qd8 Qbl Qhv Qap Qak QQ Qcv Qab Qai QaHX QcQ QJ QaY QQJ QRw Qa3x QwX QVO QaCU QdB Qhi QaAr QgL Qao3 Qaa QDH QG Qad QaR QdJ Qdq Qae.
Import QwU QYf QX6 Qaz.
Import Qk9.
Open Scope N_scope.

Import alignment.
Import QZ QY.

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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->under_output start root entry ->
reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->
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
End Qba2.

Module QRx.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaw Qas QQm Qd8 Qav Qbl Qap Qak QQ Qai QcQ QJ QHq Qba2 Qa3x QrR Qhu QN QG Qaz QdJ.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.

Theorem payment_code_publications input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->protected b size) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->
journal_code root ->under_output start root en ->
reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->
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
(w2n stop-w2n packet) wide start M (Qav.declaration_base _ _ _ D) Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) Hashed
x fin hp len v Path (ex_intro _ key(conj Address Query)) Code Len Small Range Exec Cut (conj(conj Tables Catalog)Prev))as((Rt & Ct) & Lt).
exact(conj(conj(runtime_table_restriction fin bs tx msg fence first wide protected Sub Rt)Ct)Lt).
Qed.
End QRx.

Module QaeP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiF QU QaU Qbf QQ QaS Qab QeI QJ QwX QdB Qhi QN Qad Qbk Qdq Qlj.
Import Qau8 Qb4 QdL QbB QbM Qmk Qc5 QiO QaB Qcu Qaa Qaf Qac Qae Qaq QaF QaO.
Import Qm0.
Import Quf QeE.
Import Qis Qrx Qdf QjX Qam QaX QgX QiB Qcw Qdu Qar Qby.
Import Qsj.
Import Qaa3 QazF.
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
forall x y,Qb4.driver_prefix s x ->live_history L s x ->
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
End QaeP.

Module QafP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiF QU QaU Qbf QQ QaS Qab QeI QJ QwX QdB Qhi QN Qad Qbk Qdq Qlj.
Import Qau8 Qb4 QdL QbB QbM Qmk Qc5 QiO QaB Qcu Qaa Qaf Qac Qae Qaq QaF QaO.
Import Qm0.
Import Quf QeE.
Import Qis Qrx Qdf QjX Qam QaX QgX QiB Qcw Qdu Qar Qby.
Import SourceSemantics.
Import HostMemory.
Import QaeP Qbj Qds Qd8 QMf QaRR QaZr QtH QG Qkd.
Import QfB Qik Qah Qbb Qaso QSZ Qaz Qbv Q9S Qek.
Import Qsj.
Import Qaa3 QazF.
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
mapped start ->reached QG.entry_call start driver s ->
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
End QafP.

Module Qaew.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiF QU QaU Qbf QQ QaS Qab QeI QJ QwX QdB Qhi QN Qad Qbk Qdq Qlj.
Import Qau8 Qb4 QdL QbB QbM Qmk Qc5 QiO QaB Qcu Qaa Qaf Qac Qae Qaq QaF QaO.
Import Qm0.
Import Quf QeE.
Import Qis Qrx Qdf QjX Qam QaX QgX QiB Qcw Qdu Qar Qby.
Import SourceSemantics.
Import HostMemory.
Import QaeP Qbj Qds Qd8 QMf QaRR QaZr QtH QG Qkd.
Import QafP Qbp2 QsK QnJ QgR QDd BBCopy QuL Qps Qai Qap QaK Qak Qro.
Import QnY QaCn QaHt QaAo QY Qas0 QZ Qdm Quc QOg QH2 Qdo Qav QcW Qct Qax Qdy QiN Qarw.
Import Qsj.
Import Qaa3 QazF.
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



 
Theorem history_memory_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->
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
End Qaew.

Module Qaex.
Import QaQ.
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
Import QnY QiF QnJ QtH Qas QU Qd8 Qdf Qdo QaU Qbf QbM QaE QbB QaS QcW QeI Qcu QJ Qac Qis Qaew QSt Quf Qps Qm0 QarT Qaub QdB Qhi Qaa QN Qam Qar QG Qaz Qad Qdq Qae.
Import Qsj.
Import Qiz.
Import Qaa3 QazF.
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
(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->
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
End Qaex.

Module QaHB.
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
Import Qk6 Qaw QR5 Qdd QSj QT QU Qap Qja QcZ Qye Qai QJ Qg6 QaHu Qpr Qaa Qbi QaH QaQ QN QG Qbk QsX.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem history_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
forall X,runtime_tables_owning s bs tx msg fence first X ->frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O bs s t).
{ destruct Query as[Separated|(TxKey & BlockKey)].
- assert(L:lookup_key s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(key_facts_of_lookup s bs tx key (proj2(proj2 Ix)) L)as(Tx & Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _) RM Tables BsR TxR MsgR Sponge key Tx Bl Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O bs s t).
{ refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)
D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl))) _ _ _ _ Run).
- intros u v E (R & A & Fz);split;[exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(preserve_reservations_frame u v bs tx msg fence first E O A)(frozen_frame O bs s u v E Fz)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next (R & A & Fz) Fr;split.
+ exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+ split;[exact(owning_heap_frame u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad (R & A & Fz) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia) Sponge key (table_resident_key_frame s en tx 8 20 key Fr TxKey)
(table_resident_key_frame s en bs 72 20 key Fr BlockKey) (Ad key Ka) R O A BsR TxR MsgR P88)
as(Post & Own & Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a (Lo & b & len & R & C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R) C)].
Qed.
End QaHB.

Module QaQl.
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
Import Qjm QaVC QaEA Qij Qdo Qap QaU Qaq Q3M QKO Qak Qja QlI QPq QQ QcZ QbO Qab Qakz Qaf9 Qawt Qai QJ Qag QaHB Q7N QafA Qaa QaQ QN Qam Qqc QaG2 QG Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_selfbalance_cell input ctxt s0 k lower (a u:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End QaQl.

Module Qac6.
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
Import QnY QiF QnJ QtH Qjm Qas QY QU Qd8 Qdf Qdo Qap QaU Qbf QbM Qdm QaK QCx QbB QaS QcW Qai QeI Qcu QJ Qac Qag Qis Qsj Qaex QaQl Quf Qps Qm0 QLc QPP Qqm QrU QdB Qhi Qaa QN Qam Qar QG QbD Qaz Qad Qdq Qae.
Import Qaa3 QazF.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->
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
End Qac6.

Module Qa4X.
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
Import Qpy Qaw QaA QpU QaAm QbHb QaN5 Qas QY QT QQm QU QOE QdT QZ Qaq QaK QQ QcW QJn QbA Qac QbE Qhu Qbx QB1 QaQ QN Qam Qar Qc0 QhG Qad Qb0 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Lemma history_address_keeps {F}(s t:state 64 F) ev r hp addr ret bs tx msg fence first (owns:word 64->N->Prop):
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
runtime_tables_owning s bs tx msg fence first owns ->
forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit BsR TxR MsgR Init.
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
intros p len x Own Cell.
refine(eq_trans(f_equal(fun z=>memory z x)(eq_trans EndFrame Inner))_).
exact(proj1(proj2(warm_set_owned en fin bs tx msg fence first r hp addr (n2w 1) rv owns BsR TxR MsgR Men
(owning_state_frame s en bs tx msg fence first owns eq_refl Init) (or_introl S152)
(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row) Hp (or_intror(conj High Fit)) eq_refl eq_refl eq_refl SetCall))p len x Own Cell).
Qed.

Lemma history_after_keeps {F}(s t:state 64 F) ev r hp addr c ret bs tx msg fence first (owns:word 64->N->Prop):
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
runtime_tables_owning s bs tx msg fence first owns ->
forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
intros p len x Own Cell;refine(eq_trans(f_equal(fun z=>memory z x)EndFrame)_).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
refine(eq_trans(f_equal(fun z=>memory z x)Inner)_).
exact(history_address_keeps en fin ev r hp addr rv bs tx msg fence first owns Fr M Ev S168 (truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR (owning_state_frame s en bs tx msg fence first owns eq_refl Init) p len x Own Cell).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;reflexivity.
Qed.

Lemma history_warm_keeps {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
forall owns,runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns /\
forall p len x,owns p len ->contained_word p len x ->memory t x=memory s x.
Proof.
intros M Original Name C0 E owns Rt.
pose proof Original as(N & Ix & LF & LH);pose proof Name as Addr;pose proof C0 as C.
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
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
split.
{ destruct(QbHb.bal_warm_regions s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c ck M Original Name C0 E owns Rt)as(more & Final & Sub).
exact(runtime_table_restriction t bs tx msg fence first more owns Sub Final). }
intros p len x Own Cell;refine(eq_trans(f_equal(fun z=>memory z x)Ft)_).
exact(history_after_keeps en z ev a hp(ev+n2w 240)%w c rv bs tx msg fence first O Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)
BsR TxR MsgR (owning_state_frame s en bs tx msg fence first O eq_refl RO) p len x (or_introl Own) Cell).
Qed.
End Qa4X.

Module Qamf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 QdV QpU QlL Qano Q0a QazX QVz QaAm Qas Qel QU Qnp QpB Qav Qap QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QqJ QgV QQ QcZ QcW Qea Qab Qai Qcu QJ QhW Qac QaHB Qa4X Qaa QaQ QN Qqc QG Qw3 QsX Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

 
Section Prefix.
Context {F:Type}(origin:state 64 F)(bs tx msg fence first addr:word 64).
Definition read_watch (s:state 64 F):=
memory s addr=memory origin addr /\
exists owns,runtime_tables_owning s bs tx msg fence first owns /\QsX.tracked owns bs addr.

Lemma watch_forward s t:
preserves_regions s t bs tx msg fence first ->memory t addr=memory s addr ->
read_watch s ->read_watch t.
Proof.
intros Pass Eq (Prev & owns & R & Low & p & len & O & Cell).
destruct(Pass owns R)as(more & T & Incl);split;[exact(eq_trans Eq Prev)|].
exists more;split;[exact T|split;[exact Low|exists p,len;exact(conj(Incl p len O)Cell)]].
Qed.
Lemma watch_frame x y:state_frame y=state_frame x ->read_watch x ->read_watch y.
Proof.
intros E;apply watch_forward;[exact(regions_frame x x y bs tx msg fence first E ltac:(intros O R;exists O;auto))|].
exact(f_equal(fun z=>memory z addr)E).
Qed.
Lemma watch_operand x y:w2n addr+8<=scratchStart ->operand_heap x y ->read_watch x ->read_watch y.
Proof.
intros Lim Op;apply watch_forward.
- exact(regions_operand x x y bs tx msg fence first Op ltac:(intros O R;exists O;auto)).
- exact(proj2(proj2(proj2 Op))addr Lim).
Qed.
Lemma watch_stack stmt s t ev rec fuel r:
w2n addr+8<=scratchStart ->checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->read_watch s ->read_watch t.
Proof.
intros Lim Static M Fr St Run Flow;apply watch_forward.
- exact(regions_stack stmt s s t ev rec fuel r bs tx msg fence first Static M Fr St Run Flow ltac:(intros O R;exists O;auto)).
- exact(proj2(proj2(stack_phrase_catalog_footprint stmt s t ev rec fuel r Static M Fr St Run Flow))addr Lim).
Qed.
End Prefix.

Theorem history_account_tail input ctxt s0 k fb T chg (ext:bool) h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start fb h ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
let Rows:=read_watch h bs tx msg fence first addr in
(ext=true ->forall en z v aa ak,
reached QG.entry_call start (account_lookup_body ext) en ->lower<=clock z ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
Rows en ->startup_stack z ev rec /\Rows z) ->
Rows t.
Proof.
intros D start Shape Ct Ch Root Lim Init Bh Sponge U P Run Good Low Rows Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_ & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(watch_operand h bs tx msg fence first addr h t Lim Done Init)|apply(watch_frame h bs tx msg fence first addr l1 t F1)].
pose proof(watch_operand h bs tx msg fence first addr h u1 Lim Keep1 Init)as Rows1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(watch_frame h bs tx msg fence first addr l2 l1 F2).
pose proof(watch_operand h bs tx msg fence first addr u1 u2 Lim Keep2 Rows1)as Rows2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_ & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(watch_operand h bs tx msg fence first addr u2 l2 Lim Done Rows2)|apply(watch_frame h bs tx msg fence first addr l3 l2 F3)].
pose proof(watch_operand h bs tx msg fence first addr u2 u3 Lim Keep3 Rows2)as Rows3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(watch_stack h bs tx msg fence first addr chg u3 l3 ev rec 2 _ Lim Cc M3 Fr (proj1 LF3) E Lf Rows3). }
pose proof(watch_stack h bs tx msg fence first addr chg u3 u4 ev rec 2 _ Lim Cc M3 Fr (proj1 LF3) E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
assert(Rows5:Rows u5).
{ destruct Rows4 as(K & owns & R & Tr).
destruct(history_warm_keeps u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 owns R)as(New & Keep).
split;[|exists owns;auto].
destruct Tr as(_ & ptr & len & O & Cell);exact(eq_trans(Keep ptr len addr O Cell) K). }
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
apply(watch_frame h bs tx msg fence first addr last l3 Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Root In)as Site.
assert(RowsE:Rows en)by exact(watch_frame h bs tx msg fence first addr u5 en eq_refl Rows5).
assert(HZ:startup_stack z ev rec /\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site ltac:(lia) Ben Kaddr Body RowsE).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
refine(watch_forward h bs tx msg fence first addr en z _ _ RowsE).
exact(proj1(account_region_frame input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) (proj1(proj1 Ien))
(proj1(proj2(proj1(proj2(proj2 Ben))))) Sponge _ Kp Kb Kaddr)).
destruct RowsE as(_ & owns & R & Tr).
exact(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Body ltac:(lia) Sponge _ (or_introl(or_intror(conj Hi Fit))) Kaddr (proj1(proj2(proj2(proj2 Ben)))) owns R addr Tr). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(watch_stack h bs tx msg fence first addr T u6 last ev rec 3 r Lim Ct (path_mapped _ _ _ _ Ms Next) Fr
(startup_stack_data z u6 ev rec eq_refl (proj1 HZ)) Tail Lf
(watch_frame h bs tx msg fence first addr z u6 eq_refl (proj2 HZ))).
Qed.
End Qamf.

Module QbIn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qdp Qaw QfB Qbp QaA QFJ QT QQm QU Qba QauS QcP Qbg QFp Qsi QQ Qcv Qat QJn Qab Qbn Qag QSR Qhu QOO QaH QaQ QN Qam Qaz QaJ Qao QaR Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate guest_table guestAst.

Theorem history_code_word {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
forall owns,runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns /\
forall ptr len a,owns ptr len ->w2n buf+64<=w2n a ->contained_word ptr len a ->memory t a=memory s a.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt Prefix).

assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact(owning_data_same s t _ _ _ _ _ _ Rt Data D B)|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(owning_data_same s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(owning_storage_key_frame entry z bs tx msg fence first O
(owning_state_frame en entry _ _ _ _ _ _ eq_refl Pre) BufR Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Ck.
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h & item & P & Slot & Row & Size & Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(owning_linked_transaction_read_mark u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h (owning_state_frame z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia) Mu Key Write)as(Imid & _ & Keep).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split.
+ exact(runtime_table_restriction t bs tx msg fence first O owns(fun b len I=>or_introl I)
(owning_data_same mid t _ _ _ _ _ _ Imid All D B)).
+ intros ptr len a Part High Cell.
rewrite(f_equal fst All:memory t=memory mid),(Keep ptr len a (or_introl Part) Cell).
change(memory z a=memory s a).
rewrite(Around a);[exact(f_equal(fun m=>m a)(f_equal fst Before:memory en=memory s))|].
right;unfold contained_word in Cell;lia.
Qed.
End QbIn.

Module QbIo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 Qzg QpU Qa69 Qa7h Qdd Qas QT QU QaFL Qap Qak QLu QLE Qja Qsi QQ QcZ Qa7 Qab Qai QJ QhW Qg6 Qac Qamf QbIn QaHB Qaa QaH QN QG Qaz Qao Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem history_ext_watch input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
(Qaa.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front & owns & R & Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_getter_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) Sponge target (or_introl(or_intror(conj Hi Fit))) Kaddr
(conj RMen(conj(linked_cache_state_frame ex en _ _ eq_refl C)Idxen)) owns R addr Tr)as Kept.
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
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
End QbIo.

Module Qcd9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdV QpU QazX QZA QbWe QaAm Qna Qas Qel QY QU Qav Qcj Qct Qak Qmd Qa4 QbC QqJ QgV QQ QcZ QcW Qea Qab Qai QJ Qac Qamf Qa4X Qbx Qaa QN QG Qax.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem history_copy_charge input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
2:{ exact(Qamf.watch_frame h bs tx msg fence first addr l3 t F3
(Qamf.watch_stack h bs tx msg fence first addr copy_charge u3 l3 ev rec 2 _ Lim Cc M3 Fr (proj1 LF3) E Lf W3)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(Qamf.watch_stack h bs tx msg fence first addr copy_charge u3 u4 ev rec 2 _ Lim Cc M3 Fr (proj1 LF3) E Logic.I W3)as W4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start copy_warm u4).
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
End Qcd9.

Module Qcea.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdV QpU QZA Q1g QbfH Qpz Qna Qel QY QT Qyx Qic Qa6Z QZ Qct QEH Qa4 QlI QbC QqJ QQ QcW Qea Qrp Qye Qab Qan QJ Qbt Qag Qamf Q7N QN Qqc QeP QG QgK Qad Qao Qax.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Lemma history_copy_expand {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv addr:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached QG.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
w2n addr+8<=scratchStart ->read_watch o bs tx msg fence first addr x ->
read_watch o bs tx msg fence first addr t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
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
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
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
End Qcea.
