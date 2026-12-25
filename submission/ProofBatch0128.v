From Candidate Require Import ProofBatch0107 ProofBatch0097 ProofBatch0108 ProofBatch0099 ProofBatch0071 ProofBatch0000 ProofBatch0083 ProofBatch0120 ProofBatch0034 ProofBatch0076 ProofBatch0058 ProofBatch0013 ProofBatch0006 ProofBatch0044 ProofBatch0001 ProofBatch0082 ProofBatch0032 ProofBatch0007 ProofBatch0021 ProofBatch0038 ProofBatch0004 ProofBatch0002 ProofBatch0127 ProofBatch0125 ProofBatch0029 ProofBatch0030 ProofBatch0065 ProofBatch0091 ProofBatch0096 ProofBatch0106 ProofBatch0089 ProofBatch0072 ProofBatch0036 ProofBatch0063 ProofBatch0024 ProofBatch0080 ProofBatch0100 ProofBatch0057 ProofBatch0014 ProofBatch0035 ProofBatch0121 ProofBatch0090 ProofBatch0003 ProofBatch0098 ProofBatch0075 ProofBatch0023 ProofBatch0119 ProofBatch0084 ProofBatch0101 ProofBatch0064 ProofBatch0056 ProofBatch0087 ProofBatch0081 ProofBatch0051 ProofBatch0010 ProofBatch0011 ProofBatch0050 ProofBatch0053 ProofBatch0022 ProofBatch0055 ProofBatch0054 ProofBatch0092 ProofBatch0070 ProofBatch0123 ProofBatch0126 ProofBatch0122 ProofBatch0094 ProofBatch0025 ProofBatch0027 ProofBatch0077 ProofBatch0043 ProofBatch0041 ProofBatch0115 ProofBatch0104 ProofBatch0088 ProofBatch0124 ProofBatch0086 ProofBatch0039 ProofBatch0059 ProofBatch0040 ProofBatch0012 ProofBatch0085 ProofBatch0073 ProofBatch0062 ProofBatch0069 ProofBatch0052 ProofBatch0078 ProofBatch0067 ProofBatch0031 ProofBatch0068 ProofBatch0009 ProofBatch0045 ProofBatch0008 ProofBatch0042 ProofBatch0028 ProofBatch0061 ProofBatch0048 ProofBatch0005 ProofBatch0060 ProofBatch0049 ProofBatch0016 ProofBatch0026 ProofBatch0037 ProofBatch0066 ProofBatch0102 ProofBatch0046 ProofBatch0109 ProofBatch0110 ProofBatch0095 ProofBatch0074 ProofBatch0117 ProofBatch0111 ProofBatch0103 ProofBatch0093 ProofBatch0105.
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
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith Relations List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qz3280.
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
Import Qz2824 Qz2375 Qz2376 Qz287b Qz2892 Qz242a Qz2898 Qz2869 Qz1649 Qz3 Qz1c22 Qz2e81 Qz1c1f Qz2e8a Qz450 Qz1893 Qz188a Qz44f Qzfb0 Qz1a9 Qzde Qz8b1 Qz23 Qz1be1 Qz41a Qz1c1d Qze0 Qz18 Qz2ac Qz5d5 Qz81 Qz54 Qz327d Qz327f Qz3166 Qz3ab Qze3 Qz5 Qz1e Qz3c3.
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
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid t r ->
observed_equal s pre ev rec ->len_aligned pre ev ->spendable pre ev+2<=spendable s ev ->
value_exit s t ev rec r.

Theorem light_creation_outcome input ctxt s0 k lower (s d result h t:S) second r ev rec bs pl rows n bo arr tx log msg fence first builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (creation_body second)h ->state_frame d=state_frame s ->state_frame h=state_frame s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz3280.

Module Qz3281.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz207d Qz2ef1 Qz207e BBCopy Qz2375 Qz229a Qz242a Qz27e2 Qz27e1 Qz22eb Qz2869 Qz1f4d Qz3 Qz1 Qz1c1f Qz2ee9 Qz188a Qz16fc Qz44f Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz480 Qz127b Qz23 Qz31b Qz189a Qz1aac Qz1be2 Qz24eb Qz1bee Qzf46 Qzf Qz18 Qz1da Qz46f Qz2ac Qz5d5 Qz10 Qz81 Qz54 Qz55 Qz3280 Qz2f56 Qz2f3b Qz3ab Qz5 Qz1fc6 Qz1e Qzc Qz2eb5 Qz2ed4 Qz63.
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start (lower+1) ->all_creation103 start (lower+1) ->
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->(lower+1)<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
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
End Qz3281.

Module Qz3282.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz238d Qz22eb Qz182f Qzd4 Qz3 Qz1 Qz1c1f Qz2ee9 Qz2eb9 Qz2ec Qz1893 Qz188b Qz188a Qz1a9 Qz4a Qz24eb Qz186f Qz2e7a Qz2e7e Qz24f9 Qz2e79 Qz5d5 Qz81 Qze3 Qz5 Qz1cf9 Qz1e Qz3b9 Qz3c3 Qz68.
Import Qz1c2b Qz1bef Qz127b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Theorem light_creation_getter_credit input ctxt s0 k lower (a u h x:S) ev rec bs tx msg fence first ls z val addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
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
End Qz3282.

Module Qz3283.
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
Import Qz238f Qz238a Qz238d Qz2382 Qz229a Qz2884 Qz242a Qz288e Qz27e2 Qz27e1 Qz252a Qz22eb Qz2869 Qzd4 Qz3 Qz1 Qz1c1f Qz2ee9 Qz1893 Qz188a Qz16fc Qzfb0 Qz1a9 Qz23 Qze0 Qz18 Qz2ac Qz5d5 Qz81 Qz54 Qz3281 Qz3282 Qze3 Qz5 Qz1e Qz3c3.
Import Qz288d Qz23f4 Qz127b Qz1bef.
Import Qz1c2b Qz2ee7 Qz2e6e.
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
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
End Qz3283.

Module Qz3284.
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
Import Qz24fe Qz4f5 Qz3 Qz1 Qzde Qz1c23 Qz23 Qz1c2d Qz1bef Qz1c2b Qz18 Qz186f Qz2c Qz2ac Qz24f9 Qz5d5 Qz81 Qze3 Qz128a Qze97 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem alive_readable_keep input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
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
End Qz3284.

Module Qz3285.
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
Import Qz1e46 Qz23f9 Qz2884 Qz242a Qz27e2 Qz27e1 Qzd4 Qz2ee7 Qz2ee1 Qz2e6d Qz2e6e Qzfb0 Qz1a9 Qz4a Qz1c2d Qz1b26 Qz1bef Qz1c2b Qz1f22 Qz18 Qze89 Qz3d2 Qz81 Qz54 Qz3283 Qzeff Qz5 Qz1cf9 Qzc08 Qz3b9 Qz3c3 Qz159 Qz4f.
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
qbb a ev rec w ->evaluate(Qz23f9.warm_call,w)=(None,t) ->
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
unfold Qz23f9.warm_call in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(evm_free_sound(Qz23f9.warm_call,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(creation_warm_credit a u w ev rec Mu Gap Row Index Q Warm)as(Deploy & Banks & Size & Debit).
rewrite warm_shape in At.
destruct(Next w last o (reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Warm))
(mapped_preserved _ _ _ _ Warm Mu)Deploy Banks (len_aligned_keep u w ev Len Size)
ltac:(rewrite Debit;exact Credit) Flow Tail)as[((Stack & Obs) & L & Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size) _)).
- intros q I;rewrite (Obs q I),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End Qz3285.

Module Qz3286.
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
Import Qz2ef Qz23fa Qz23f9 Qz229a Qz2884 Qz242a Qz27e2 Qz27e1 Qzd4 Qz3 Qz2ee2 Qz2ee1 Qzfb0 Qz1a9 Qz4a Qzde Qz1bef Qz1c2b Qz24eb Qz18 Qz186f Qz24f9 Qz5d5 Qz81 Qz54 Qz3284 Qz3285 Qze3 Qz5 Qz1cf9 Qz1e Qz3b9 Qz3c3.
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->after_alive_debits a ev rec ->after_warming_debits a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last o At M Index Q Len Credit Flow Run.
rewrite alive_shape in At,Run.
destruct(quiet_binding_run t last (strlit "alive") One (strlit "is_account_alive") Qz23f9.warm_args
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
cbn[Qz23f9.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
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
End Qz3286.

Module Qz3287.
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
Import Qz1e46 Qz23f9 Qz2884 Qz242a Qz27e2 Qz27e1 Qzd4 Qz2ee7 Qz2ee1 Qz2e6d Qz2e6e Qzfb0 Qz1a9 Qz4a Qz1c2d Qz1b26 Qz1bef Qz1c2b Qz1f22 Qz18 Qze89 Qz3d2 Qz81 Qz54 Qz3283 Qzeff Qz5 Qz1cf9 Qzc08 Qz3b9 Qz3c3 Qz159 Qz4f.
Import Qz3284 Qz3285 Qz2ee2 Qz23fa Qz2ef Qz229a Qz24f9 Qz24eb Qz186f Qz1e Qz5d5 Qze3 Qz3 Qzde Qz173 Qz2c Qz1.
Import Qz3286 Qz287e Qz2406 Qz2ac Qz2407 Qz1b44 Qz1bee Qz12c1 Qz68 Qz1893.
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
End Qz3287.

Module Qz3288.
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
Import Qz240c Qz2415 Qz241b Qz185d Qz1c55 Qz3 Qz1 Qz2e6a Qz2e69 Qz2e67 Qzde Qz23 Qz1bef Qz1c2b Qz18 Qz186f Qz2ac Qz24f9 Qz5d5 Qze1 Qz81 Qzf19 Qz54 Qzbfc Qz203d Qze3 Qze97 Qz5 Qz1cf9 Qzf79 Qz1e Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Theorem deploy_storage_high input ctxt s0 k (s t o:S) ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deploy_checks s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
reached Qz1e.entry_call start(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz3288.

Module Qz3289.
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
Import Qz2ef Qz23f9 Qz229a Qz2884 Qz2437 Qz242a Qz2407 Qz27e2 Qz27e1 Qz182f Qzd54 Qzd4 Qz3 Qz1 Qz1c1f Qz2e6a Qz2ee1 Qz2ed9 Qz2eee Qzfb0 Qz1a9 Qz4a Qzde Qz1bef Qz1c2b Qz24eb Qz18 Qz186f Qz5d5 Qz81 Qz54 Qz3287 Qz3288 Qze3 Qz5 Qz1e Qz3b9 Qz3c3.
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->collision_debits a ev rec ->deploy_debits a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last gas o At M Index Q Len Arg Credit Flow Run.
unfold deploy_site in At,Run.
destruct(quiet_binding_run t last (strlit "deployable") One (strlit "account_deployable") Qz23f9.warm_args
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
cbn[Qz23f9.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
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
End Qz3289.

Module Qz328a.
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
Import Qz2426 Qz229a Qz2881 Qz2884 Qz2437 Qz242a Qz2882 Qz24c5 Qz27e2 Qz27e1 Qz2421 Qz22eb Qz182f Qzd54 Qzd4 Qz1 Qz2ed9 Qz24fa Qz250d Qz2502 Qz2eda Qzfb0 Qz1a9 Qz4a Qzde Qz8b1 Qz1c2d Qz1bef Qz1c2b Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qz54 Qz3289 Qz3287 Qze3 Qz5 Qz1cf9 Qz1e Qz3b9 Qz3c3.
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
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
End Qz328a.

Module Qz328b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz229a Qz243d Qz2886 Qz27e2 Qz27e1 Qz2421 Qz22eb Qzd4 Qz2c5 Qz3 Qz1 Qz44f Qzfb0 Qz1a9 Qz1bef Qz2ac Qz81 Qz54 Qz328a Qze3 Qz5 Qz1cf9 Qz12ab Qz3c3.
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
End Qz328b.

Module Qz328c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz238f Qz2889 Qz2437 Qz2450 Qz242a Qz2883 Qz2451 Qz288a Qz2452 Qz244f Qz24c5 Qz27e2 Qz27e1 Qz288b Qz284b Qz2534 Qz2520 Qz22eb Qz1f39 Qzd54 Qz8b7 Qzd4 Qz1893 Qz44f Qzfb0 Qz1a9 Qz4a Qz2c2 Qzde Qze50 Qz23 Qzd52 Qz3de Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qz55 Qze3 Qz5 Qz1e Qz3c3 Qz1c7 Qz63.
Import Qz327c Qz328b Qz182f Qz229a Qz2421 Qz1bef Qz12ab.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Theorem history_child_start input ctxt s0 k d u lower ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz328c.

Module Qz328d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1af9 BBPc Qz2098 Qz27e0 Qz27e1 Qz20a1 Qz208f Qz3 Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b0 Qz8c Qz8b1 Qz189a Qz18 Qz1da Qz1374 Qz2e5 Qz2c Qz2ac Qz5d5 Qz10 Qz15af Qz81 Qz54 Qz3265 Qz3270 Qz3061 Qz2466 Qz2f7a Qz31b3 Qz2faa Qz327a Qze3 Qz3d0 Qzf0d Qz5 Qz15ac Qz1e Qzc.
Import Qz328c Qz328b Qz328a Qz3289 Qz3287 Qz3285 Qz3286 Qz3283 Qz3281 Qz188a Qzde Qz127b Qz63.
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
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz328d.

Module Qz328e.
Import Qz24b3 Qz2f76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206a Qz1f4d Qzd4 Qz1893 Qz1b9 Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qzf46 Qzf Qz1da Qz5d5 Qz81 Qz5 Qz1e Qz3b9.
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
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1e.entry_call start(cut+1) ->
saved_pair_words Qz1e.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->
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
End Qz328e.

Module Qz328f.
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

Import Qz22e9 Qz2093 Qz328e Qz27ea Qz27eb Qzde Qz4f Qz4a Qz8b1 Qz3d1 Qze93 Qz2512 Qz2092 Qz184b Qz21f7 Qz1f4d Qzd4 Qz46c Qz46d Qz1e6f Qz325 Qz464 Qz1b9 Qz1b3 Qz1b4 Qzf Qz18 Qz186f Qz15af Qz81 Qz54 Qz306f Qz306b Qz3068 Qze3 Qz3c3 Qz22e7.
Import Qz31c4 Qz31c1 Qz3060 Qz2fb9 Qz8b7 Qz378 Qz1596 Qzf0c Qz1959 Qz86b Qz71b Qz2548 Qz2540 Qz31c2 Qz3b9.
Import Qz31c7 Qz234b Qz2544 Qz467 Qz5 Qz1.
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
reached child_arm ep Qz325.finish_body en ->mapped en ->caller_table_links en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->cut<=clock z ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(kind=n2w 2 ->forall sn t,reached Qz325.finish_body en creation_finish_prefix sn ->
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
assert(Debit:forall result,evaluate(Qz325.finish_body,en)=(Some result,z) ->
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
End Qz328f.

Module Qz3290.
Import Qz31da.
Import Qz3076 Qz31d5 Qz2c04 Qz31db Qz3068 Qz31de.
Import BBCopy Qz31b.
Import Qze3 Qz54 Qz2f01.
Import Qz31ef.
Import Qz31ee.
Import Qz31e5.
Import Qz31f2.
Import Qz26ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1f3e Qz208f Qz2090 Qz1f4d Qz8b7 Qzf0c Qz46c Qz46d Qz1 Qz1e6f Qz464 Qz44f Qz1a9 Qz1b3 Qz1b4 Qz8b1 Qz15aa Qzf Qz18 Qz1da Qz2e5 Qz5d5 Qz15af Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz55 Qz2fba Qz305f Qz305d Qz2f9d Qz234e Qz3059 Qz3061 Qz234d Qz2467 Qz2f9a Qz303c Qz30e4 Qz30ea Qz30e9 Qz2faa Qz2fac Qz2e2c Qz15bf Qz1dc1 Qz60b Qzf0d Qz5 Qzd2a Qz1e Qz3b9 Qz8f2 Qz22e7.
Import Qz3193 Qz2f7a Qz316a.
Import Qz206a Qz31b2.
Import Qz31b3 Qz306b Qz3060.
Import Qz31f3 Qz31d9 Qz31f0 Qz4f Qz23 Qz2097 Qz2092 Qz20f8 Qzf46 Qz2ac.
Import Qz3 Qze97 Qz3264 Qz3265 Qz3266 Qz3268 Qz3269 Qz326b Qz3270 Qz328d Qzd52.
Import Qz328e Qz328f Qz189a.
Import Qz234c.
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
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->live_history Live head x ->Live x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
history_finish_credit bs tx msg fence first x cut.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Local Abbreviation S := (state 64 HostMemory.HostMemory).
(* The smaller set selects just the directory and index reads which
   must be disjoint from the live witness cache. *)
Definition writer_reads (x:S):=
covered_reads dir (w2n arr+128) (w2n tx) owns x /\
exists sel,covered_reads dir (w2n arr+128) (w2n tx) sel x /\cache_clear_of sel x /\
forall b len,sel b len ->owns b len.

Definition writer_input (start head a:S)(op:word 8) lower:=
exists pre,Qzf46.driver_prefix head pre /\enters_loop frame_guard pre=true /\
lower+1<=clock pre /\state_frame a=state_frame pre /\live_history L head pre /\
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L pre /\
storage_chains bs pl rows n bo arr tx log buf msg fence first pre /\
((w2n op=60 \/List.In(w2n op)log_bytes) ->copy_ready a) /\
writer_reads pre.

(* Only the loop entry cutoff varies in the induction. In particular a
   call on this route can run all the way down to the original limit. *)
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
code start=guest_table ->reached Qz1e.entry_call start driver s ->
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
payment_seeds start lower ->code start=guest_table ->reached Qz1e.entry_call start driver s ->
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
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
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
assert(Uc:unpaired_releases_from Qz1e.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:saved_pair_words Qz1e.entry_call start cut)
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
assert(Uc1:unpaired_releases_from Qz1e.entry_call start (cut+1))
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc1:saved_pair_words Qz1e.entry_call start (cut+1))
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
End Qz3290.

Module Qz3291.
Import Qzf46 Qz3061 Qz21f7 Qz184b Qz31c7 Qz2544 Qz46d.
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
Import Qz182f Qzd4 Qz1e6f Qz325 Qz4a Qz8b1 Qz189a Qz18 Qz1da Qz2e5 Qz2ac Qz15af Qz81 Qz8b8 Qz54 Qz31ce Qz31d2 Qz3290 Qz2339 Qz248c Qz15bf Qz15c3 Qz1377 Qze3 Qz5 Qz8f2 Qz22e7 Qz4f.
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
(forall en,reached driver head Qz325.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)) ->
forall x a ep en z result child rec parent prev pm tail,
Qzf46.driver_prefix head x ->L x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x ->
state_frame a=state_frame x ->evaluate(Qz46d.epilogue_call,a)=(None,ep) ->
state_frame en=state_frame ep ->mapped en ->epilogue_protected x en ->
reached driver head Qz325.finish_body en ->
return_parent x en child rec parent prev (n2w 2) pm tail ->
evaluate(Qz325.finish_body,en)=(result,z) ->lower<=clock z ->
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
(forall en,reached driver head Qz325.finish_body en ->creation_journal_names en log ->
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
destruct(Qz2e5.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Inside Hit)
(reached_trans _ _ _ _ _ _ Path Here))as At.
subst kind.
exact(history_creation_setter start head lower M Owned Room Bound Geo Setter x a ep en z (Some result)
child rec parent prev pm tail Prefix Lx Active Same Epi Entry Me High At Parent Run ltac:(lia) mid Ret).
Qed.
End Driver.
End Qz3291.

Module Qz3292.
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
Import Qz1e9e Qz1b6b Qz1e9f Qz1ea0 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz2b4 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd4 Qzd2 Qzde Qz8b1 Qz31e Qze6f Qze6b Qz18 Qze93 Qz2c2 Qz159 Qz5 Qz3 Qz81 Qz2dd Qz1 Qz2ac Qze3 Qz1c5 Qz6f5 Qz12c1.
Open Scope N_scope.
Import Qz1ea1 Qzef6 Qz1336 Qz131a Qzf4e Qz1338 Qz486 Qz8f Qzc Qz10 Qzebc Qzc08 Qze9a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1ea2 Qzf2.
Lemma creation_prefix_bindings {F}(en sn:state 64 F) rec child parent prev kind message:
lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->
frame_link en rec parent prev kind message ->
has_word sn(strlit "child")child /\has_word sn(strlit "kind")kind /\has_word sn(strlit "msg")message.
Proof.
intros R Cur Act (_ & _ & Tag & Msg).
pose proof(Qz1010.lr0(function_body guestFn_finish_child)en)as P.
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
End Qz3292.

Module Qz3293.
Import Qz18d Qz1c6 Qzf11 Qzd7b Qz8b1 Qz3d2 Qz6f5 Qz679 Qzeff Qz1cfb Qzc08 Qz149 Qzd3 Qz159 Qzebc.
Import Qz1c5b Qz1efe Qz1bf8 Qz1d03 Qze68 Qz1c1f Qze05 Qzc14 Qz23 Qz1305 Qz12bc Qz477 Qz1b51 Qze6a Qz129a Qzf19 Qz1cf9 Qz4f.
Import Qz1eff Qz20cd Qz127e Qz1280 Qz8f2 Qzdf7.
Import Qz1af8 Qz20ce Qz1bf7 Qz20a6 Qz20c7 Qzed Qz189e Qz44f Qzfb0 Qz1a9 Qz1582 Qz186f Qz1374 Qz2c Qz5d5 Qze3 Qz1e Qz3c3 Qz1595.
Import Qz1d05 Qz1aac.
Import Qz20c3 BBCopy Qz127b Qz12c1 Qz1da.
Import Qze6b Qz4f5 Qz1a8 Qz1cfc Qz8b7 Qz3 Qz1 Qzde Qz473 Qz1bef Qz1c2b Qzf6c Qzf26 Qz1b27 Qz1300 Qz18 Qzf72 Qz701 Qz12fe Qz2ac Qz18e Qz185 Qz81 Qz54 Qz55 Qz491 Qz5 Qz173.
Import Qz1cfd Qzd4 Qz4a.
Import Parameters.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qze6b Qz1cfc Qz12d2 Qz8b7 Qze68 Qzd4 Qz3 Qz1 Qze05 Qzd7b Qz4a Qzde Qzc14 Qz23 Qz1305 Qz12bc Qz473 Qz477 Qz2f04 Qz2f05 Qz1bef Qz1c2b Qz1bee Qz1f22 Qzf26 Qz18 Qz186f Qze6a Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz679 Qze3 Qze97 Qz1cfb Qz5 Qz1cf9 Qzc08 Qz1e Qzebc Qz4f.
Import Qz54 Qz1d03 Qz1d07 Qz1aff Qz1c5b Qz1899.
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
Import Qz133c Qz1cfc Qz188a Qz1a9 Qzde Qz8b1 Qz127b Qz23 Qz1bef Qzf26 Qz18 Qz186f Qz2c Qz12fe Qz2ac Qz248f Qz5d5 Qz81 Qze3 Qz5 Qz1d12 Qz1c5c Qz1e.
Import Qz1d03 Qz20ce Qz20cf Qz1cfd Qz2f04 Qz2f06 Qz2f07.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma meter_untouched ev i:frame_record ev ->i=32 \/i=64 \/i=192 \/i=112 ->operand_untouched ev (ev+n2w i)%w.
Proof.
intros(_ & Hi & _)I;change scratchEnd with 2965299200 in Hi.
assert(Off:forall j,j<=240 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia|rewrite Off by lia;lia].
Qed.

Lemma light_pop_meter {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->finish_or_error r ->
(qbb o ev rec t /\(forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell t ev i=gas_cell s ev i)) \/
exists u last,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell u ev i=gas_cell s ev i) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
destruct(dec_step body start s t key sh _ [] q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell z ev i=gas_cell s ev i).
{ intros i I; pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
apply(proj2(operand_words s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)).
exact(meter_untouched ev i Fr I). }
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(stack_inv_q body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(qbb_frame o z t ev rec Ft Iz)|intros i I;unfold gas_cell;rewrite(f_equal memory Ft:memory t=memory z);exact(Slot i I)]].
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(qbb_frame o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma light_mask_meter {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->finish_or_error r ->
exists u last,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell u ev i=gas_cell s ev i) /\
has_word u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(evm_safe_callee_sound 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(masked_actual_key(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell z ev i=gas_cell s ev i).
{ intros i I; apply Mem;left;pose proof(proj2(meter_untouched ev i Fr I));lia. }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
assert(Iz:qbb o ev rec z).
{ apply(qbb_write s z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "to_address_masked")es).
{ exists vs,(function_body guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact Slot|split;[exact(has_word_set_same s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(qbb_frame o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma light_access_meter {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->finish_or_error r ->
(qbb o ev rec t /\(forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell t ev i=gas_cell s ev i)) \/
exists u last w,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell u ev i=gas_cell s ev i) /\
locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(light_bal_inv_data o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell z ev i=gas_cell s ev i).
{ intros i I; refine(reader_invocation body start (fun u=>gas_cell u ev i=gas_cell s ev i)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold gas_cell;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(proj1(proj2(light_bal_inv_frame o z t ev rec bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))|intros i I;unfold gas_cell;rewrite(f_equal memory Ft:memory t=memory z);exact(Slot i I)]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "access_gas_cost")=Some([(strlit "addr",One)],(function_body guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(access_cost_alternatives _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(light_bal_inv_frame o z u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|exact(conj Slot(conj eq_refl(conj Tail Ft)))] ]].
Qed.

Lemma light_warm_above {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b c:
mapped s ->light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s(strlit "c")c ->evaluate(bal_warm,s)=(None,t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M(N & Ix & LF & LH)Addr C E.
destruct N as(Fr & _).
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
intros cell HiCell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z).
exact(warm_after_above en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.

Theorem light_tail_metered input ctxt s0 k fb T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq bal_charge(panLang.Seq bal_warm(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function metered_call 3)T=true ->
reached Qz1e.entry_call start fb h ->
light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
len_aligned h ev ->metered_stack h t ev rec.
Proof.
intros D start Shape Ct Root Bh U P Run Good Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:metered_stack h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(light_pop_meter _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & K)|(u1 & l1 & S1 & M1 & B1 & K1 & R1 & F1)].
{ exact(metered_fields h h t ev rec Mh (proj1(proj1 Done)) (fun i I=>K i ltac:(tauto))). }
apply(metered_data h l1 t ev rec (f_equal (@memory_globals _) F1)).
pose proof(metered_fields h h u1 ev rec Mh (proj1(proj1(proj1(proj2 B1)))) (fun i I=>K1 i ltac:(tauto)))as G1.
destruct(light_mask_meter _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & K2 & A2 & _ & R2 & F2).
apply(metered_data h l2 l1 ev rec (f_equal (@memory_globals _) F2)).
pose proof(metered_fields h u1 u2 ev rec G1 (proj1(proj1(proj1(proj2 B2)))) (fun i I=>K2 i ltac:(tauto)))as G2.
destruct(light_access_meter _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done & K)|(u3 & l3 & c & S3 & M3 & B3 & K3 & Loc3 & R3 & F3)].
{ exact(metered_fields h u2 l2 ev rec G2 (proj1(proj1 Done)) (fun i I=>K i ltac:(tauto))). }
apply(metered_data h l3 l2 ev rec (f_equal (@memory_globals _) F3)).
pose proof(metered_fields h u2 u3 ev rec G2 (proj1(proj1(proj1(proj2 B3)))) (fun i I=>K3 i ltac:(tauto)))as G3.
pose proof(eq_trans(K3 112 ltac:(tauto))(eq_trans(K2 112 ltac:(tauto))(K1 112 ltac:(tauto))))as Slot3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
assert(Fee:checked_effects(effect_function metered_call 2)bal_charge=true)by(vm_compute;reflexivity).
assert(Ch:checked_effects(effect_function stack_effect 2)bal_charge=true /\
keeps_local(strlit "addr")bal_charge=true /\keeps_local(strlit "c")bal_charge=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(metered_chain h u3 l3 ev rec G3 (metered_phrase bal_charge u3 l3 ev rec 2 _ Fee M3 Fr Gap (proj1 G3) E Lf)). }
destruct(stack_target_qbb u3 u4 h ev rec bal_charge 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4 & _).
pose proof(metered_chain h u3 u4 ev rec G3 (metered_phrase bal_charge u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1 G3) E Logic.I))as G4.
pose proof(indexed_stack_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(light_bal_warm_step u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5 & _).
pose proof(light_warm_above u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:metered_stack h u5 ev rec).
{ apply(metered_fields h u4 u5 ev rec G4 (proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;pose proof(proj1 Fr)as Pf0;change(w2n heap_limit)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(metered_data h last l3 ev rec (f_equal (@memory_globals _)Ft)).
pose proof(qbb_frame h u5 en ev rec eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(get_account_light input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:metered_stack h z ev rec).
{ apply(metered_fields h en z ev rec (metered_data h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold gas_cell.
exact(get_account_high_k input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ Root In)(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(rewrite Slot by exact I;lia) ltac:(rewrite Slot by exact I;lia) U P Body ltac:(lia)). }
pose proof(metered_data h z u6 ev rec eq_refl Z)as G6.
exact(metered_chain h u6 last ev rec G6 (metered_phrase T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.

Theorem light_account_metered (op:account_operation) input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->(op=ReadBalance \/op=ReadHash) ->
eval s frame_opcode_fetch=Some(ValWord(account_opcode op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->frame_record ev ->w2n rec+104<=w2n ev ->
account_head s ev rec ->len_aligned s ev ->
bank_words s t ev rec /\len_aligned t ev /\spendable t ev<=spendable s ev.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap Head Al.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
split.
{ destruct Which as[->| ->].
- exact(proj1(light_account_dispatch input ctxt s0 k lower s t ev rec 49 D U P Root(or_introl eq_refl)Fetch Run Low St Pb Fr Gap Head)).
- exact(proj1(light_account_dispatch input ctxt s0 k lower s t ev rec 63 D U P Root(or_intror eq_refl)Fetch Run Low St Pb Fr Gap Head)). }
destruct Head as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & LF & LH).
assert(Route:exists cost,dispatch_route (account_opcode op) dispatcher=Some(cost,Some(nullary_leaf(account_name op))))by(destruct op;vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP guest_table(account_name op)=Some([],(function_body(account_handler op),One)))by(destruct op;vm_compute;reflexivity).
pose proof(local_nullary_body _ _ s t _ _ _ Route Fn (reached_root _ _) Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(account_opcode op))))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
assert(Bh:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(light_bal_inv_frame h s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj LF LH)))).
intros q _;reflexivity. }
assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(account_opcode op))=(r,z) ->finish_or_error r ->metered_stack s z ev rec).
{ intros z r Step Good.
refine(nullary_catalog_dispatch (dispatch_entry s(account_opcode op)) z _ _ _
(fun x=>metered_stack s x ev rec) r Route
(nullary_lookup _ _ Fn) eq_refl Ms _ _ Step Good).
- intros x y Eq C;exact(metered_data s x y ev rec Eq C).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Body)).
destruct Which as[->| ->].
+ exact(light_tail_metered input ctxt s0 k _ bal_tail h y o lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape (proj1 account_tail_meter_checks) Site Bh U P Body Flow Time Al).
+ exact(light_tail_metered input ctxt s0 k _ Qz1cfc.hash_tail h y o lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape (proj2 account_tail_meter_checks) Site Bh U P Body Flow Time Al). }
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap Action Run)as((_ & A) & B).
exact(conj A B).
Qed.
End Qz3293.

Module Qz3294.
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
Import Qz1e Qz5 Qz18 Qz1da Qz81 Qz1b4.
Import Qz1b3.
Import Parameters.
Import SourceSemantics.
Import Qz2c.

Import Qz1b4.
Import Qz1b11 Qz127b Qz63 Qz5f7 Qz189a Qze3.
Import Qz2064 Qz20b0 Qz133c Qz1303 Qzf21 Qz8b1 Qz188a Qz1895 Qz3c9 Qzd4 Qz1a9 Qz4a Qz54 Qz2ac.
Import Qz1b1e Qz1ac2 Qz1b1c Qz1bb6 Qz4b7 Qz1aff Qze93 Qzdde.
Import Qz1b25 Qz1bbe Qz159 Qz1c74 Qzf1e Qze99.
Import Qz2065 Qz1be4 Qz44f Qz1efc.
Import Qz20c4 Qz2090 Qz208f Qz3b9 Qz130e Qz12fe Qz1742 Qz15af Qz205f Qzf46 Qz2e5 Qz1b9 Qzc Qz10 Qzf Qz1b0 Qz8c Qz15ac Qzfb0 Qz6f6.
Import Qz27dc Qzc0d Qz11c8.
Import Qz8f3 Qz876 Qz6ad Qz1c6 Qz152b Qzc85 Qz8ec Qz32a Qz1d10 Qz6a3 Qz308f Qz23 Qz450 Qz18 Qz5d5 Qz1f4e Qz1f4d BBCopy.
Import Qz2097 Qz20cb Qz2093 Qz2092 Qz20f8.
Import SourceSemantics Parameters.
Import Qz2f1c.
Import Qz208f Qz20cb Qz3091.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The debit obligation restricted to one kind of iteration. *)
Definition range_debit_on (start:state 64 HostMemory.HostMemory) lower
(Kind:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->N->Prop):=
forall head x y,reached Qz1e.entry_call start driver head ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->past_meter head (clock y) ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->
Kind(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.

Definition range_writer v (s t:state 64 HostMemory.HostMemory) j:=
~cleanup_step s t j /\exists pc(b:word 8),w2n b=v /\
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\~short_stack_at s b.

Theorem range_debits_by_case start lower:
range_debit_on start lower(fun s t j=>cleanup_step s t j) ->
(forall v,List.In v packet_writers ->range_debit_on start lower(range_writer v)) ->
range_debits start lower.
Proof.
intros Clean Writers head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work Pending.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In)].
- exact(Clean head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work Done).
- apply(Writers(w2n b)In head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work).
split;[exact NC|exists pc,b;auto 8].
Qed.
End Qz3294.

Module Qz3295.
Import Qz18d Qz1f46 Qz1279 Qz136a Qz1365 Qz6c0 Qz1273 Qz1366 Qz2b2 Qz1376 Qz1305 Qz1323 Qz136b Qz135a Qz1350 Qz136c Qz136f Qz1364 Qz1353 Qz1b3e Qz1981 Qz489 Qz2038 Qz3b9 Qz3c3 Qz486 Qz1c7.
Import Qz123e Qz1454 Qz64f Qz64e Qz1238 Qz1231 Qz3e4 Qz314.
Import Qz1024 Qz1022.
Import Qzea0 Qz16f2 Qz60c.
Import Qz1483 Qz1715.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz1681 Qz1576 Qzd52 Qz1ba Qz8b7 Qz184.
Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz14a Qzd87 Qzdb0 Qz6f5 Qz1717 Qz1722 Qz1723 Qz1336 Qz1719.
Import Qz1c5 Qze0 Qz1b39 Qz1218.
Import Qz1b3c Qz1b3a Qz148 Qz467 Qz42 Qz1b3b Qz1263.
Import Qz8b0 Qz8b5.
Import Qzd66 ProtectedGlobal.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7.
Import Qze68 Qzdf7.
Import Qz2ee Qze65.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2b5 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz100d Qz17b Qz101e Qz97d.
Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz3de Qz171e Qz201a Qz1713 Qz1711 Qz2c8 Qz17a Qze67 Qze7a Qz101f Qz150a Qz16f3 Qz15c4 Qz1712 Qz1710 Qz170f Qz2ac Qz31e Qz479 Qz477 Qz171a Qze50.

Import Qz1719 Qz18c4 Qz2026 Qz2027 Qz1718 Qz1336 Qz123e.
Import Qz18c5 Qz18c9.
Import Qz1716 Qz188f Qz16f3 Qz1483.
Import Qz1231 Qz188b.

Import Qz2029 Qz1ea0 Qz2028 Qz1711 Qz314 Qz1b3d.


Import Qz1e9e Qz1ea1 Qz1bcd Qz1bcc Qz148 Qz467 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd2 Qze93 Qz2dd Qz1c5 Qz12c1.
Import Qz89 Qz56 Qz76.
Import Qz1e9f Qz2017 Qz1b6b.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1214 Qz1213 Qz4 Qz120f.
Import Qz204 Qz8 Qz38c Qz41b.
Import Qz121b.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qzdca Qz86 Qz16a Qz11fd.

Import Qz41a Qz41b.
Import Qz1386.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz382 Qz1384 Qz6ac Qzd52.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzf83 Qzf13 Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1270 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz1540 Qz1524.
Import Qz1382.
Import Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz143c Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb.
Import Qz1668 Qze9f Qzeb3 Qze9a.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1568 Qz1ba.
Import Qz167d Qz16f1 Qz1680 Qz167f Qz16f4 Qz479.
Import Qz150a Qz60c Qzea0.
Import Qzddd.
Import Qze67 Qze6d Qze6e Qz4c0.
Import Qz100c.
Import Qze66 Qz4c4 Qz16f5.
Import Qz4b7.
Import Qz2c8 Qz899 Qz8b0 Qz8b5.


Import Qz156 Qz1d0 Qz2b5 Qz51.
Import Qz11 Qz131c Qz712 Qz155 Qz2b Qz166.
Import Qz131d Qz167 Qz18f Qz1325.
Import Qz5d9 Qzf0 Qz1c5.
Import Qz1bcd.
Import Qz1bca.
Import Qz1326 Qz1bcf Qz202c Qz165e.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qzfc9 Qzfca Qze89 Qz63 Qz67 Qz4f9 Qzfb5 Qzfb4 Qzea Qzfab Qz190 Qz120 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz100d Qz101e Qz97d Qz101f Qz1020 Qz1021 Qze79 Qz1022 Qz1024 Qz1211 Qz11f1 Qz120d Qz1212.
Import Qz122d Qz122e Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz389 Qzc8d Qz122f.
Import Qz202b Qz1230.
Import Qz1e9e Qz1714 Qz2b4 Qzd2 Qz1010 Qz2013 ProtectedGlobal.
Import Qz378.
Import Qz2014 Qz1349.
Import Qz202f Qz2030 Qz2031 Qz2032.
Import Qz2018 Qz2033 Qz2034 Qz1b3d Qz1b6b.
Import Qz2035 Qz2036 Qz48b Qz48c.
Import Qz2ef Qz2037 Qz2039 Qz2b2 Qz1350 Qz135a.
Import Qz203a Qz2028 Qz202a Qz1ea2.
Import Qzf3b Qzf21 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330.
Import Qzf47.
Import Qz318 Qzf48 Qz326.
Import Qzf4b Qzef6 Qzef5.

Import Qzf4e Qz64f Qz64e Qz629.

Import Qz6f8 Qz8ad Qz45a Qz450.



Import Qz203b Qz1884 Qze50 Qz1e84.
Import Qz1e85 Qz1e87 Qz1e89 Qz1ecb Qz1e26 Qz203c.
Import Qz187d Qz203f Qz8b8.
Import Qz2040 Qz2042 Qz2017.
Import Qz187e Qzf4f Qz3b7 Qz4ff Qzf49 Qz187f Qz17c Qz3e4 Qzf51.
Import Qz3cb Qz89d Qz86a Qz3be.

Import Qzf50.

Import Qz2da.

Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35.
Import Qzd0 Qz3e5.
Import Qz3e6 Qz2c5.
Import Qz3e7 Qz461 Qz2c2.

Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463.
Import Qz466 Qz468 Qz462.
Import Qzf3c Qz465 Qz3de.
Import Qz8f Qz1af Qz40 Qz64 Qz2ee Qz46d Qz469 Qz1bd Qz472 Qz489.
Import Qzf3d.
Import Qz46b Qz1c Qz3b8 Qzf4a Qz471 Qz1bc Qz464 Qz46c Qz46e.
Import Qz48d Qz49.
Import Qz48e.
Import Qz48f Qz499.
Import Qze1 Qz715 Qz494.
Import Qz2043 Qz1e83 Qz716 Qz3d1 Qz1c7 Qz3b9 Qz42 Qz50 Qz1a Qz492 Qz467.
Import Qz1218 Qz1383 Qz325 Qz2044 Qz6ff Qz1262 Qz7.
Import Qz2047 Qz1880 Qz60f Qz2048 Qz2045 Qz2046 Qz189a Qz2e5 Qz2e2 Qz202d.
Import Qz2f01 Qz1b72 Qz21bc Qz20c4 Qz208f Qz1f4d Qz2499 Qz21e5 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz24e7 Qzf46 Qzf Qz46f Qz10 Qz15af Qz1afe Qz234c Qz2f78 Qz1fc6 Qzc Qz2332 Qz2f03 Qz2f0b Qz2f1c.
Import Qz2f79.
Import Qz2f7a Qz234d Qz188a.
Import Qz18d Qz1c6 Qzf11 Qzd7b Qz8b1 Qz3d2 Qz6f5 Qz679 Qzeff Qz1cfb Qzc08 Qz149 Qzd3 Qz159 Qzebc.
Import Qz1c5b Qz1efe Qz1bf8 Qz1d03 Qze68 Qz1c1f Qze05 Qzc14 Qz23 Qz1305 Qz12bc Qz477 Qz1b51 Qze6a Qz129a Qzf19 Qz1cf9 Qz4f.
Import Qz1eff Qz20cd Qz127e Qz1280 Qz8f2 Qzdf7.
Import Qz1af8 Qz20ce Qz1bf7 Qz20a6 Qz20c7 Qzed Qz189e Qz44f Qzfb0 Qz1a9 Qz1582 Qz186f Qz1374 Qz2c Qz5d5 Qze3 Qz1e Qz3c3 Qz1595.
Import Qz1d05 Qz1aac.
Import Qz20c3 BBCopy Qz127b Qz12c1 Qz1da.
Import Qze6b Qz4f5 Qz1a8 Qz1cfc Qz8b7 Qz3 Qz1 Qzde Qz473 Qz1bef Qz1c2b Qzf6c Qzf26 Qz1b27 Qz1300 Qz18 Qzf72 Qz701 Qz12fe Qz2ac Qz18e Qz185 Qz81 Qz54 Qz55 Qz491 Qz5 Qz173.
Import Qz1cfd Qzd4 Qz4a.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qze6b Qz1cfc Qz12d2 Qz8b7 Qze68 Qzd4 Qz3 Qz1 Qze05 Qzd7b Qz4a Qzde Qzc14 Qz23 Qz1305 Qz12bc Qz473 Qz477 Qz2f04 Qz2f05 Qz1bef Qz1c2b Qz1bee Qz1f22 Qzf26 Qz18 Qz186f Qze6a Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz679 Qze3 Qze97 Qz1cfb Qz5 Qz1cf9 Qzc08 Qz1e Qzebc Qz4f.
Import Qz54 Qz1d03 Qz1d07 Qz1aff Qz1c5b Qz1899.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qz133c Qz1cfc Qz188a Qz1a9 Qzde Qz8b1 Qz127b Qz23 Qz1bef Qzf26 Qz18 Qz186f Qz2c Qz12fe Qz2ac Qz248f Qz5d5 Qz81 Qze3 Qz5 Qz1d12 Qz1c5c Qz1e.
Import Qz1d03 Qz20ce Qz20cf Qz1cfd Qz2f04 Qz2f06 Qz2f07.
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
Import Qz1e Qz5 Qz18 Qz1da Qz81 Qz1b4.
Import Qz1b3.
Import Parameters.
Import SourceSemantics.
Import Qz2c.

Import Qz1b4.
Import Qz1b11 Qz127b Qz63 Qz5f7 Qz189a Qze3.
Import Qz2064 Qz20b0 Qz133c Qz1303 Qzf21 Qz8b1 Qz188a Qz1895 Qz3c9 Qzd4 Qz1a9 Qz4a Qz54 Qz2ac.
Import Qz1b1e Qz1ac2 Qz1b1c Qz1bb6 Qz4b7 Qz1aff Qze93 Qzdde.
Import Qz1b25 Qz1bbe Qz159 Qz1c74 Qzf1e Qze99.
Import Qz2065 Qz1be4 Qz44f Qz1efc.
Import Qz20c4 Qz2090 Qz208f Qz3b9 Qz130e Qz12fe Qz1742 Qz15af Qz205f Qzf46 Qz2e5 Qz1b9 Qzc Qz10 Qzf Qz1b0 Qz8c Qz15ac Qzfb0 Qz6f6.
Import Qz27dc Qzc0d Qz11c8.
Import Qz8f3 Qz876 Qz6ad Qz1c6 Qz152b Qzc85 Qz8ec Qz32a Qz1d10 Qz6a3 Qz308f Qz23 Qz450 Qz18 Qz5d5 Qz1f4e Qz1f4d BBCopy.
Import Qz2097 Qz20cb Qz2093 Qz2092 Qz20f8.
Import SourceSemantics Parameters.
Import Qz2f1c.
Import Qz208f Qz20cb.
Import Qz1af9 BBPc Qz27f7 Qz326a Qz326b Qz1afa Qz1ff1 Qz1ba8 Qz2466 Qz1afe Qz15af Qz2f03 Qz2f0a Qz2f0b Qz2f7a Qz20cc Qz207e Qz2f07 Qz2f04 Qz20cf Qz3293.
Import Qz2806.
Import Qz3294 Qz3091.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The package watches the returning parent through incorp_watch, which has no
   gas word. This is the same union site read at the parent's paid slots. *)



(* The merge log lies below the parent record, hence below its gas words. *)
Lemma paid_log {F}(s:state 64 F) parent P:
frame_record parent ->owned_merge_log s parent P ->owned_merge_log s parent(paid_slots parent).
Proof.
intros(_ & Roof & _)(l & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Below & _).
change(w2n parent+280<=2965299200)in Roof.
exists l,data,count,cap;repeat(split;[assumption|]).
intros a A Cell.
assert(High:w2n parent<=w2n a)
by(destruct A as[->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct Cell as[(i & I & ->)|Span];[|lia].
rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
Qed.

Lemma returned_merge_debit {F}(s t:state 64 F) parent child hp P:
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->active_child s parent ->has_word s(strlit "child")child ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->owned_merge_log s parent P ->repayment_union_sites s(paid_slots parent) ->
evaluate(incorporate_success_call,s)=(None,t) ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros M Fr Gap Ev Ch Hp Hi Log Union Run.
pose proof Fr as(Low & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Where:forall a,paid_slots parent a ->w2n parent<=w2n a /\w2n a<>w2n parent+96).
{ intros a [->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(paid_scratch_merge s t parent child hp M Fr Gap Ev Ch Hp Hi _ (or_introl eq_refl) _ (paid_log s parent P Fr Log) Union Run).
- intros a A;right;specialize(Where a A);lia.
- intros a A Eq;specialize(Where a A);subst a.
rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz3295.

Module Qz3296.
Import Qz1340 Qz71a Qz134d Qz1326 Qz716 Qz133b.
Import Qz713 Qz131f Qz1327.
Import Qz1e9e Qz1b6b Qz1e9f Qz1ea0 Qz1bcd Qz1bcc Qz2b4 Qz48c Qz494 Qz492 Qz131b Qzd2 Qze93 Qz2dd Qz12c1.
Import Qz1ea1 Qzef6 Qz131a Qzf4e Qz1338 Qzebc Qzc08 Qze9a.
Import Qz10ff Qzf34.
Import Qz18d Qz1f46 Qz1279 Qz136a Qz1365 Qz6c0 Qz1273 Qz1366 Qz2b2 Qz1376 Qz1305 Qz1323 Qz136b Qz135a Qz1350 Qz136c Qz136f Qz1364 Qz1353 Qz1b3e Qz1981 Qz489 Qz2038 Qz3b9 Qz3c3 Qz486 Qz1c7.
Import Qz123e Qz1454 Qz64f Qz64e Qz1238 Qz1231 Qz3e4 Qz314.
Import Qz1024 Qz1022.
Import Qzea0 Qz16f2 Qz60c.
Import Qz1483 Qz1715.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz1681 Qz1576 Qzd52 Qz1ba Qz8b7 Qz184.
Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz14a Qzd87 Qzdb0 Qz6f5 Qz1717 Qz1722 Qz1723 Qz1336 Qz1719.
Import Qz1c5 Qze0 Qz1b39 Qz1218.
Import Qz1b3c Qz1b3a Qz148 Qz467 Qz42 Qz1b3b Qz1263.
Import Qz8b0 Qz8b5.
Import Qzd66 ProtectedGlobal.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7.
Import Qze68 Qzdf7.
Import Qz2ee Qze65.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2b5 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz100d Qz17b Qz101e Qz97d.
Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz3de Qz171e Qz201a Qz1713 Qz1711 Qz2c8 Qz17a Qze67 Qze7a Qz101f Qz150a Qz16f3 Qz15c4 Qz1712 Qz1710 Qz170f Qz2ac Qz31e Qz479 Qz477 Qz171a Qze50.

Import Qz1719 Qz18c4 Qz2026 Qz2027 Qz1718 Qz1336 Qz123e.
Import Qz18c5 Qz18c9.
Import Qz1716 Qz188f Qz16f3 Qz1483.
Import Qz1231 Qz188b.

Import Qz2029 Qz1ea0 Qz2028 Qz1711 Qz314 Qz1b3d.


Import Qz1e9e Qz1ea1 Qz1bcd Qz1bcc Qz148 Qz467 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd2 Qze93 Qz2dd Qz1c5 Qz12c1.
Import Qz89 Qz56 Qz76.
Import Qz1e9f Qz2017 Qz1b6b.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1214 Qz1213 Qz4 Qz120f.
Import Qz204 Qz8 Qz38c Qz41b.
Import Qz121b.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qzdca Qz86 Qz16a Qz11fd.

Import Qz41a Qz41b.
Import Qz1386.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz382 Qz1384 Qz6ac Qzd52.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzf83 Qzf13 Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1270 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz1540 Qz1524.
Import Qz1382.
Import Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz143c Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb.
Import Qz1668 Qze9f Qzeb3 Qze9a.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1568 Qz1ba.
Import Qz167d Qz16f1 Qz1680 Qz167f Qz16f4 Qz479.
Import Qz150a Qz60c Qzea0.
Import Qzddd.
Import Qze67 Qze6d Qze6e Qz4c0.
Import Qz100c.
Import Qze66 Qz4c4 Qz16f5.
Import Qz4b7.
Import Qz2c8 Qz899 Qz8b0 Qz8b5.


Import Qz156 Qz1d0 Qz2b5 Qz51.
Import Qz11 Qz131c Qz712 Qz155 Qz2b Qz166.
Import Qz131d Qz167 Qz18f Qz1325.
Import Qz5d9 Qzf0 Qz1c5.
Import Qz1bcd.
Import Qz1bca.
Import Qz1326 Qz1bcf Qz202c Qz165e.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qzfc9 Qzfca Qze89 Qz63 Qz67 Qz4f9 Qzfb5 Qzfb4 Qzea Qzfab Qz190 Qz120 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz100d Qz101e Qz97d Qz101f Qz1020 Qz1021 Qze79 Qz1022 Qz1024 Qz1211 Qz11f1 Qz120d Qz1212.
Import Qz122d Qz122e Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz389 Qzc8d Qz122f.
Import Qz202b Qz1230.
Import Qz1e9e Qz1714 Qz2b4 Qzd2 Qz1010 Qz2013 ProtectedGlobal.
Import Qz378.
Import Qz2014 Qz1349.
Import Qz202f Qz2030 Qz2031 Qz2032.
Import Qz2018 Qz2033 Qz2034 Qz1b3d Qz1b6b.
Import Qz2035 Qz2036 Qz48b Qz48c.
Import Qz2ef Qz2037 Qz2039 Qz2b2 Qz1350 Qz135a.
Import Qz203a Qz2028 Qz202a Qz1ea2.
Import Qzf3b Qzf21 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330.
Import Qzf47.
Import Qz318 Qzf48 Qz326.
Import Qzf4b Qzef6 Qzef5.

Import Qzf4e Qz64f Qz64e Qz629.

Import Qz6f8 Qz8ad Qz45a Qz450.



Import Qz203b Qz1884 Qze50 Qz1e84.
Import Qz1e85 Qz1e87 Qz1e89 Qz1ecb Qz1e26 Qz203c.
Import Qz187d Qz203f Qz8b8.
Import Qz2040 Qz2042 Qz2017.
Import Qz187e Qzf4f Qz3b7 Qz4ff Qzf49 Qz187f Qz17c Qz3e4 Qzf51.
Import Qz3cb Qz89d Qz86a Qz3be.

Import Qzf50.

Import Qz2da.

Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35.
Import Qzd0 Qz3e5.
Import Qz3e6 Qz2c5.
Import Qz3e7 Qz461 Qz2c2.

Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463.
Import Qz466 Qz468 Qz462.
Import Qzf3c Qz465 Qz3de.
Import Qz8f Qz1af Qz40 Qz64 Qz2ee Qz46d Qz469 Qz1bd Qz472 Qz489.
Import Qzf3d.
Import Qz46b Qz1c Qz3b8 Qzf4a Qz471 Qz1bc Qz464 Qz46c Qz46e.
Import Qz48d Qz49.
Import Qz48e.
Import Qz48f Qz499.
Import Qze1 Qz715 Qz494.
Import Qz2043 Qz1e83 Qz716 Qz3d1 Qz1c7 Qz3b9 Qz42 Qz50 Qz1a Qz492 Qz467.
Import Qz1218 Qz1383 Qz325 Qz2044 Qz6ff Qz1262 Qz7.
Import Qz2047 Qz1880 Qz60f Qz2048 Qz2045 Qz2046 Qz189a Qz2e5 Qz2e2 Qz202d.
Import Qz2f01 Qz1b72 Qz21bc Qz20c4 Qz208f Qz1f4d Qz2499 Qz21e5 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz24e7 Qzf46 Qzf Qz46f Qz10 Qz15af Qz1afe Qz234c Qz2f78 Qz1fc6 Qzc Qz2332 Qz2f03 Qz2f0b Qz2f1c.
Import Qz2f79.
Import Qz2f7a Qz234d Qz188a.
Import Qz18d Qz1c6 Qzf11 Qzd7b Qz8b1 Qz3d2 Qz6f5 Qz679 Qzeff Qz1cfb Qzc08 Qz149 Qzd3 Qz159 Qzebc.
Import Qz1c5b Qz1efe Qz1bf8 Qz1d03 Qze68 Qz1c1f Qze05 Qzc14 Qz23 Qz1305 Qz12bc Qz477 Qz1b51 Qze6a Qz129a Qzf19 Qz1cf9 Qz4f.
Import Qz1eff Qz20cd Qz127e Qz1280 Qz8f2 Qzdf7.
Import Qz1af8 Qz20ce Qz1bf7 Qz20a6 Qz20c7 Qzed Qz189e Qz44f Qzfb0 Qz1a9 Qz1582 Qz186f Qz1374 Qz2c Qz5d5 Qze3 Qz1e Qz3c3 Qz1595.
Import Qz1d05 Qz1aac.
Import Qz20c3 BBCopy Qz127b Qz12c1 Qz1da.
Import Qze6b Qz4f5 Qz1a8 Qz1cfc Qz8b7 Qz3 Qz1 Qzde Qz473 Qz1bef Qz1c2b Qzf6c Qzf26 Qz1b27 Qz1300 Qz18 Qzf72 Qz701 Qz12fe Qz2ac Qz18e Qz185 Qz81 Qz54 Qz55 Qz491 Qz5 Qz173.
Import Qz1cfd Qzd4 Qz4a.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qze6b Qz1cfc Qz12d2 Qz8b7 Qze68 Qzd4 Qz3 Qz1 Qze05 Qzd7b Qz4a Qzde Qzc14 Qz23 Qz1305 Qz12bc Qz473 Qz477 Qz2f04 Qz2f05 Qz1bef Qz1c2b Qz1bee Qz1f22 Qzf26 Qz18 Qz186f Qze6a Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz679 Qze3 Qze97 Qz1cfb Qz5 Qz1cf9 Qzc08 Qz1e Qzebc Qz4f.
Import Qz54 Qz1d03 Qz1d07 Qz1aff Qz1c5b Qz1899.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qz133c Qz1cfc Qz188a Qz1a9 Qzde Qz8b1 Qz127b Qz23 Qz1bef Qzf26 Qz18 Qz186f Qz2c Qz12fe Qz2ac Qz248f Qz5d5 Qz81 Qze3 Qz5 Qz1d12 Qz1c5c Qz1e.
Import Qz1d03 Qz20ce Qz20cf Qz1cfd Qz2f04 Qz2f06 Qz2f07.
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
Import Qz1e Qz5 Qz18 Qz1da Qz81 Qz1b4.
Import Qz1b3.
Import Parameters.
Import SourceSemantics.
Import Qz2c.

Import Qz1b4.
Import Qz1b11 Qz127b Qz63 Qz5f7 Qz189a Qze3.
Import Qz2064 Qz20b0 Qz133c Qz1303 Qzf21 Qz8b1 Qz188a Qz1895 Qz3c9 Qzd4 Qz1a9 Qz4a Qz54 Qz2ac.
Import Qz1b1e Qz1ac2 Qz1b1c Qz1bb6 Qz4b7 Qz1aff Qze93 Qzdde.
Import Qz1b25 Qz1bbe Qz159 Qz1c74 Qzf1e Qze99.
Import Qz2065 Qz1be4 Qz44f Qz1efc.
Import Qz20c4 Qz2090 Qz208f Qz3b9 Qz130e Qz12fe Qz1742 Qz15af Qz205f Qzf46 Qz2e5 Qz1b9 Qzc Qz10 Qzf Qz1b0 Qz8c Qz15ac Qzfb0 Qz6f6.
Import Qz27dc Qzc0d Qz11c8.
Import Qz8f3 Qz876 Qz6ad Qz1c6 Qz152b Qzc85 Qz8ec Qz32a Qz1d10 Qz6a3 Qz308f Qz23 Qz450 Qz18 Qz5d5 Qz1f4e Qz1f4d BBCopy.
Import Qz2097 Qz20cb Qz2093 Qz2092 Qz20f8.
Import SourceSemantics Parameters.
Import Qz2f1c.
Import Qz208f Qz20cb.
Import Qz1af9 BBPc Qz27f7 Qz326a Qz326b Qz1afa Qz1ff1 Qz1ba8 Qz2466 Qz1afe Qz15af Qz2f03 Qz2f0a Qz2f0b Qz2f7a Qz20cc Qz207e Qz2f07 Qz2f04 Qz20cf Qz3293.
Import Qz2806.
Import Qz3294 Qz3091.
Import Qz3295.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* Rolling a child back writes only journalled table rows, all of them below
   the child. Its own record and every record above it are kept. *)
Lemma rollback_ready_cells {F}(s t:state 64 F) child p:
mapped s ->has_word s(strlit "child")child ->frame_record child ->frame_record p ->w2n child<=w2n p ->
rollback_ready s child ->evaluate(rollback_child_call,s)=(None,t) ->
forall i,i<=280 ->gas_cell t p i=gas_cell s p i.
Proof.
intros M Ch Fc Fp Le Ready E i Small.
destruct(source_work_total statement_steps rollback_child_call s)as(k & W).
destruct Ready as[(A & B)|(hp & a & b & (Ac & St & A20 & S52 & AR & SR & Away & _) & Floor)].
- destruct(unchanged_child_rollback_call s t child k M Ch A B E W)as(_ & Mem & _).
unfold gas_cell;apply Mem.
- pose proof Fc as(_ & RoofC & _);change(w2n child+280<=2965299200)in RoofC.
destruct(changed_rollback_call s t child hp a b k M Ch Floor ltac:(change(dimword 64)with 18446744073709551616;lia)
Ac St A20 S52 AR SR Away E W)as(_ & _ & _ & Write).
unfold gas_cell;apply Write;intros[In|In];
[apply(truncate_cells_below s hp a AR)in In|apply(truncate_cells_below s hp b SR)in In];
rewrite(frame_offset p i Fp Small)in In;lia.
Qed.

(* A suspended parent holds no return data, so the new data is either empty or
   freshly allocated below the record. *)
Lemma returned_data_cells {F}(s t:state 64 F) parent hp ew:
mapped s ->active_child s parent ->frame_record parent ->gas_cell s parent 216=panSem.Word(n2w 0) ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(message_set_retdata,s)=(None,t) ->
forall i,i<=280 ->~List.In i [144;152;216] ->gas_cell t parent i=gas_cell s parent i.
Proof.
intros M Ev Fr R216 Hp Hpl Emp E i Small Out.
assert(Away:forall j,List.In j [144;152;216] ->(parent+n2w i)%w<>(parent+n2w j)%w).
{ intros j J;apply field_apart;[exact Fr|exact Small|cbn in J;lia|intro Eq;subst j;exact(Out J)]. }
unfold gas_cell.
destruct(returned_message_retdata_length s t M E)as(nv & N & Bound).
destruct(decide(nv=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t parent ew(proj1 M) N Ev Emp E)as(_ & Keep);exact(Keep _ Away).
- pose proof Fr as(Low & Roof & _);change(w2n parent+280<=2965299200)in Roof.
pose proof(retdata_parent_read s parent 216(n2w 0) M Fr Ev ltac:(cbn;auto) R216)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n nv).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n nv)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n nv),Z;reflexivity|lia]. }
assert(Fit:w2n nv+32<dimword 64)by(change(w2n nv<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(fresh_message_retdata s t parent hp nv(n2w 0)(proj1 M) Ev Hp ltac:(change(w2n heap_limit)with scratchStart;lia)
ltac:(change(w2n heap_limit)with scratchStart;lia) ltac:(change(dimword 64)with 18446744073709551616;lia) N Cap Pos Fit E)
as(_ & Span & _ & _ & _ & Keep).
apply Keep;[right;rewrite(frame_offset parent i Fr Small);change(w2n heap_limit)with scratchStart in Span;lia|exact Away].
Qed.
End Qz3296.

Module Qz3297.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz17c Qz3e4 Qz479 Qz60c Qz1068 Qz318 Qz473 Qz477 Qz55 Qz54 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz31e Qz150a Qz173 Qz2c Qz1 Qz2ac Qz1a9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1875 Qze76 Qz325 Qz46c Qz1b3.
Import Qz1876 Qzf4d Qzf4c Qz467 Qz3b8 Qz1238 Qz148 Qz330 Qzd4 Qz40 Qz1c7 Qz2dd Qz1a9 Qz1b0 Qz8c.
Import asm.
Import lemmas.
Import Qz6fb Qz176d Qz1e84 Qzde Qz88c.
Local Definition size_checked_tail:=match function_body guestFn_create_finish with
|Dec _ _ _ (Dec _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.
Local Definition install_mark(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "stored_code") &&bool_decide(f=strlit "alloc")
|_=>false end.
Local Definition install_edges:=[seq_second;binding_tail;seq_second;seq_second].
Local Example size_route:unique_route install_edges install_mark size_checked_tail creation_install_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem deposit_install_size {F}(start c:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start creation_install_tail c ->
exists n,has_word c(strlit "n")n /\w2n n<=65536.
Proof.
intros C At;destruct(recover_route _ _ _ _ start c size_route C At)
as(x & Hit & q1 & a & [= <-] & E1 & q2 & b & [= <-] & E2 & q3 & d & [= <-] & E3 & q4 & e & [= <-] & E4 & _ & ->).
destruct(seq_child_cases _ _ _ _ _ E1)as[(Bad & _)|(_ & Gate)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E3)as[(Bad & _)|(_ & Reg)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad & _)|(_ & Bank)];[discriminate Bad|].
rewrite evaluate_eqn in Gate;cbn [evaluate_body eval]in Gate.
destruct(FLOOKUP(locals x)(strlit "n"))as[[[n]| |]|]eqn:Nx;try discriminate Gate.
cbn [ValWord word_cmp]in Gate;rewrite word_lo_w2n in Gate;change(w2n(n2w 65536:word 64))with 65536 in Gate.
destruct(N.ltb_spec 65536(w2n n))as[Large|Small].
{ cbn iota in Gate;rewrite(evaluate_eqn(Raise _ _))in Gate;cbn[evaluate_body eval]in Gate;destruct(FLOOKUP _ _)in Gate;try destruct(_ && _)%bool in Gate;discriminate Gate. }
cbn iota in Gate;rewrite(evaluate_eqn panLang.Skip)in Gate;injection Gate as <-.
exists n;split;[|exact Small].
unfold has_word;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Bank I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Reg I)end.
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ Hit).
destruct(binding_child_cases _ _ _ _ _ _ _ _ E2)as[(ls & rt & Entry & _)|(body & ls & rt & value & returned & Entry & Exec & _ & ->)].
- exfalso;pose proof(entry_body_differs _ _ _ _ _ _ Cx Entry)as Wrong;vm_compute in Wrong;discriminate.
- cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx.
Qed.
End Qz3297.

Module Qz3298.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8b1 Qz4a Qzde Qz4f Qzddd Qz159 Qz81 Qz18 Qz1e Qz5 Qz3 Qz17b Qzcf7 Qzaa2 Qz1d34.
Import Qz201f Qz2022 Qz1e84 Qz1c6c Qz479 Qz55 Qz4f5 Qz473 Qz2023 Qz2ac Qze3 Qz2c8 Qz477 Qz496 ProtectedGlobal Qz36e Qz2b5 Qz150a.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Local Definition deposit_leaf (p:prog 64):=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc") &&bool_decide(p=creation_install_tail)|_=>false end
|| arithmetic_read_only (arithmetic_reader 5) p.
Local Definition deposit_fn f:=fee_entry f || arithmetic_reader 5 f.
Local Example deposit_checked:Qz60c.invariant_check deposit_leaf deposit_fn body=true.
Proof. vm_compute;match goal with |-context[?d (?l = ?r)]=>destruct(d(l=r));[reflexivity|congruence]end. Qed.
Local Example install_keeps_ev:call_global_check(strlit "ev")(enabled deposit_ev_names)creation_install_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
End Qz3298.

Module Qz3299.
Import Qz1340 Qz71a Qz134d Qz1326 Qz716 Qz133b.
Import Qz713 Qz131f Qz1327.
Import Qz1e9e Qz1b6b Qz1e9f Qz1ea0 Qz1bcd Qz1bcc Qz2b4 Qz48c Qz494 Qz492 Qz131b Qzd2 Qze93 Qz2dd Qz12c1.
Import Qz1ea1 Qzef6 Qz131a Qzf4e Qz1338 Qzebc Qzc08 Qze9a.
Import Qz10ff Qzf34.
Import Qz18d Qz1f46 Qz1279 Qz136a Qz1365 Qz6c0 Qz1273 Qz1366 Qz2b2 Qz1376 Qz1305 Qz1323 Qz136b Qz135a Qz1350 Qz136c Qz136f Qz1364 Qz1353 Qz1b3e Qz1981 Qz489 Qz2038 Qz3b9 Qz3c3 Qz486 Qz1c7.
Import Qz123e Qz1454 Qz64f Qz64e Qz1238 Qz1231 Qz3e4 Qz314.
Import Qz1024 Qz1022.
Import Qzea0 Qz16f2 Qz60c.
Import Qz1483 Qz1715.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz1681 Qz1576 Qzd52 Qz1ba Qz8b7 Qz184.
Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz14a Qzd87 Qzdb0 Qz6f5 Qz1717 Qz1722 Qz1723 Qz1336 Qz1719.
Import Qz1c5 Qze0 Qz1b39 Qz1218.
Import Qz1b3c Qz1b3a Qz148 Qz467 Qz42 Qz1b3b Qz1263.
Import Qz8b0 Qz8b5.
Import Qzd66 ProtectedGlobal.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7.
Import Qze68 Qzdf7.
Import Qz2ee Qze65.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2b5 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz100d Qz17b Qz101e Qz97d.
Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz3de Qz171e Qz201a Qz1713 Qz1711 Qz2c8 Qz17a Qze67 Qze7a Qz101f Qz150a Qz16f3 Qz15c4 Qz1712 Qz1710 Qz170f Qz2ac Qz31e Qz479 Qz477 Qz171a Qze50.

Import Qz1719 Qz18c4 Qz2026 Qz2027 Qz1718 Qz1336 Qz123e.
Import Qz18c5 Qz18c9.
Import Qz1716 Qz188f Qz16f3 Qz1483.
Import Qz1231 Qz188b.

Import Qz2029 Qz1ea0 Qz2028 Qz1711 Qz314 Qz1b3d.


Import Qz1e9e Qz1ea1 Qz1bcd Qz1bcc Qz148 Qz467 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd2 Qze93 Qz2dd Qz1c5 Qz12c1.
Import Qz89 Qz56 Qz76.
Import Qz1e9f Qz2017 Qz1b6b.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1214 Qz1213 Qz4 Qz120f.
Import Qz204 Qz8 Qz38c Qz41b.
Import Qz121b.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qzdca Qz86 Qz16a Qz11fd.

Import Qz41a Qz41b.
Import Qz1386.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz382 Qz1384 Qz6ac Qzd52.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzf83 Qzf13 Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1270 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz1540 Qz1524.
Import Qz1382.
Import Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz143c Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb.
Import Qz1668 Qze9f Qzeb3 Qze9a.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1568 Qz1ba.
Import Qz167d Qz16f1 Qz1680 Qz167f Qz16f4 Qz479.
Import Qz150a Qz60c Qzea0.
Import Qzddd.
Import Qze67 Qze6d Qze6e Qz4c0.
Import Qz100c.
Import Qze66 Qz4c4 Qz16f5.
Import Qz4b7.
Import Qz2c8 Qz899 Qz8b0 Qz8b5.


Import Qz156 Qz1d0 Qz2b5 Qz51.
Import Qz11 Qz131c Qz712 Qz155 Qz2b Qz166.
Import Qz131d Qz167 Qz18f Qz1325.
Import Qz5d9 Qzf0 Qz1c5.
Import Qz1bcd.
Import Qz1bca.
Import Qz1326 Qz1bcf Qz202c Qz165e.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qzfc9 Qzfca Qze89 Qz63 Qz67 Qz4f9 Qzfb5 Qzfb4 Qzea Qzfab Qz190 Qz120 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz100d Qz101e Qz97d Qz101f Qz1020 Qz1021 Qze79 Qz1022 Qz1024 Qz1211 Qz11f1 Qz120d Qz1212.
Import Qz122d Qz122e Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz389 Qzc8d Qz122f.
Import Qz202b Qz1230.
Import Qz1e9e Qz1714 Qz2b4 Qzd2 Qz1010 Qz2013 ProtectedGlobal.
Import Qz378.
Import Qz2014 Qz1349.
Import Qz202f Qz2030 Qz2031 Qz2032.
Import Qz2018 Qz2033 Qz2034 Qz1b3d Qz1b6b.
Import Qz2035 Qz2036 Qz48b Qz48c.
Import Qz2ef Qz2037 Qz2039 Qz2b2 Qz1350 Qz135a.
Import Qz203a Qz2028 Qz202a Qz1ea2.
Import Qzf3b Qzf21 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330.
Import Qzf47.
Import Qz318 Qzf48 Qz326.
Import Qzf4b Qzef6 Qzef5.

Import Qzf4e Qz64f Qz64e Qz629.

Import Qz6f8 Qz8ad Qz45a Qz450.



Import Qz203b Qz1884 Qze50 Qz1e84.
Import Qz1e85 Qz1e87 Qz1e89 Qz1ecb Qz1e26 Qz203c.
Import Qz187d Qz203f Qz8b8.
Import Qz2040 Qz2042 Qz2017.
Import Qz187e Qzf4f Qz3b7 Qz4ff Qzf49 Qz187f Qz17c Qz3e4 Qzf51.
Import Qz3cb Qz89d Qz86a Qz3be.

Import Qzf50.

Import Qz2da.

Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35.
Import Qzd0 Qz3e5.
Import Qz3e6 Qz2c5.
Import Qz3e7 Qz461 Qz2c2.

Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463.
Import Qz466 Qz468 Qz462.
Import Qzf3c Qz465 Qz3de.
Import Qz8f Qz1af Qz40 Qz64 Qz2ee Qz46d Qz469 Qz1bd Qz472 Qz489.
Import Qzf3d.
Import Qz46b Qz1c Qz3b8 Qzf4a Qz471 Qz1bc Qz464 Qz46c Qz46e.
Import Qz48d Qz49.
Import Qz48e.
Import Qz48f Qz499.
Import Qze1 Qz715 Qz494.
Import Qz2043 Qz1e83 Qz716 Qz3d1 Qz1c7 Qz3b9 Qz42 Qz50 Qz1a Qz492 Qz467.
Import Qz1218 Qz1383 Qz325 Qz2044 Qz6ff Qz1262 Qz7.
Import Qz2047 Qz1880 Qz60f Qz2048 Qz2045 Qz2046 Qz189a Qz2e5 Qz2e2 Qz202d.
Import Qz2f01 Qz1b72 Qz21bc Qz20c4 Qz208f Qz1f4d Qz2499 Qz21e5 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz24e7 Qzf46 Qzf Qz46f Qz10 Qz15af Qz1afe Qz234c Qz2f78 Qz1fc6 Qzc Qz2332 Qz2f03 Qz2f0b Qz2f1c.
Import Qz2f79.
Import Qz2f7a Qz234d Qz188a.
Import Qz18d Qz1c6 Qzf11 Qzd7b Qz8b1 Qz3d2 Qz6f5 Qz679 Qzeff Qz1cfb Qzc08 Qz149 Qzd3 Qz159 Qzebc.
Import Qz1c5b Qz1efe Qz1bf8 Qz1d03 Qze68 Qz1c1f Qze05 Qzc14 Qz23 Qz1305 Qz12bc Qz477 Qz1b51 Qze6a Qz129a Qzf19 Qz1cf9 Qz4f.
Import Qz1eff Qz20cd Qz127e Qz1280 Qz8f2 Qzdf7.
Import Qz1af8 Qz20ce Qz1bf7 Qz20a6 Qz20c7 Qzed Qz189e Qz44f Qzfb0 Qz1a9 Qz1582 Qz186f Qz1374 Qz2c Qz5d5 Qze3 Qz1e Qz3c3 Qz1595.
Import Qz1d05 Qz1aac.
Import Qz20c3 BBCopy Qz127b Qz12c1 Qz1da.
Import Qze6b Qz4f5 Qz1a8 Qz1cfc Qz8b7 Qz3 Qz1 Qzde Qz473 Qz1bef Qz1c2b Qzf6c Qzf26 Qz1b27 Qz1300 Qz18 Qzf72 Qz701 Qz12fe Qz2ac Qz18e Qz185 Qz81 Qz54 Qz55 Qz491 Qz5 Qz173.
Import Qz1cfd Qzd4 Qz4a.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qze6b Qz12d2 Qze68 Qze05 Qzd7b Qzc14 Qz1305 Qz12bc Qz473 Qz477 Qz2f05 Qz1c2b Qz1bee Qz1f22 Qze6a Qz129a Qzf19 Qz679 Qze97 Qz1cfb Qz1cf9 Qzc08 Qzebc Qz4f.
Import Qz1d07 Qz1c5b Qz1899.
Import Qz1cfc Qzde Qz1bef Qzf26 Qz186f Qz248f Qz1d12 Qz1c5c.
Import Qz1d03 Qz20ce Qz1cfd Qz2f06.
Import Qz31b Qz8f2 Qz20c8.
Import Qz27d3.
Import Qz20d5 Qz20d4 Qzd52.
Import Qz20b7 Qz27d5 Qz20af Qz20b2 Qz20d1 Qz3 Qz20d0.

Import Qz209f.

Import Qz1.
Import Qz8b7.
Import Qz1e Qz5 Qz1da Qz81.
Import Qz1b3.
Import Qz2c.

Import Qz1b4.
Import Qz1b11 Qz127b Qz63 Qz5f7 Qz189a Qze3.
Import Qz2064 Qz20b0 Qz133c Qz1303 Qzf21 Qz8b1 Qz188a Qz1895 Qz3c9 Qzd4 Qz1a9 Qz4a Qz54 Qz2ac.
Import Qz1b1e Qz1ac2 Qz1b1c Qz1bb6 Qz4b7 Qz1aff Qze93 Qzdde.
Import Qz1b25 Qz1bbe Qz159 Qz1c74 Qzf1e Qze99.
Import Qz2065 Qz1be4 Qz44f Qz1efc.
Import Qz20c4 Qz2090 Qz3b9 Qz130e Qz12fe Qz1742 Qz205f Qzf46 Qz2e5 Qz1b9 Qzc Qz10 Qzf Qz1b0 Qz8c Qz15ac Qzfb0 Qz6f6.
Import Qz27dc Qzc0d Qz11c8.
Import Qz8f3 Qz876 Qz6ad Qz1c6 Qz152b Qzc85 Qz8ec Qz32a Qz1d10 Qz6a3 Qz308f Qz23 Qz450 Qz18 Qz5d5 Qz1f4e Qz1f4d BBCopy.
Import Qz2097 Qz2093 Qz2092 Qz20f8.
Import Qz2f1c.
Import Qz208f Qz20cb.
Import Qz1af9 BBPc Qz27f7 Qz326a Qz326b Qz1afa Qz1ff1 Qz1ba8 Qz2466 Qz1afe Qz15af Qz2f03 Qz2f0a Qz2f0b Qz2f7a Qz20cc Qz207e Qz2f07 Qz2f04 Qz20cf Qz3293.
Import Qz2806.
Import Qz3294 Qz3091.
Import Qz3295.
Import Parameters.
Import SourceSemantics.
Import Qze6b Qz4c4 Qz2b4 Qz473 Qz7 Qz716 Qz494 Qz4b7 Qze6f Qz81 Qz71b Qz1b6a Qze66.
Import Qz238c Qz182c Qz2806 Qz1f45 Qz1f46 Qz495 Qz2b2 Qz1376 Qz1364 Qze93 Qz1981 Qz134d Qz238b.
Import Qz27f9 Qz27fa Qz253f Qz25ab Qz2548 Qz25a9 Qz8b7 Qzf0c Qz48b Qzd4 Qz3 Qz492 Qz1333 Qz1 Qz131b Qz4a Qzde Qz8b1 Qz127b Qz1305 Qz133e Qz18 Qz48c Qz10 Qz5 Qzc Qz3b9 Qz3c3 Qz486 Qz1347 Qz1331.
Import Qzebc Qz1343 Qz1323 Qzef6 Qz54.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz2806 Qz27fa Qz2548 Qz25a9 Qz1f46 Qz8b7 Qzd4 Qz492 Qz1 Qz131b Qz2b4 Qz2b2 Qzde Qz1376 Qz1305 Qz1323 Qz18 Qz494 Qz135c Qz1364 Qz1981 Qz5 Qz3c3 Qz134d.
Import Qz2809 Qz238b Qz495 Qz3b9.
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
Import asm.
Import alignment.
Import Qz3295 Qz3296.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* What a parent offers its returning child, with no table layout attached. *)
Definition return_ready (s:S) parent prev:=
startup_stack s parent prev /\return_bank s parent prev /\gas_cell s parent 216=panSem.Word(n2w 0) /\
exists hp,heap_ptr_at s hp /\w2n hp<=scratchStart.

Lemma return_ready_move (s t:S) parent prev:
keys_kept s t ->(forall i,List.In i [8;16;216;232] ->gas_cell t parent i=gas_cell s parent i) ->
(exists hp,heap_ptr_at t hp /\w2n hp<=scratchStart) ->return_ready s parent prev ->return_ready t parent prev.
Proof.
intros K Cells Heap((Ev & Cur & (ew & Emp) & (base & sp & cap & fp & top & B & H & C & Size & Lim & Low & Gap & T & Fp & Rest)) & Bank & Zero & _).
split;[split;[exact(kept_active s t parent K Ev)|split;[|split]]|split;[|split;[rewrite Cells by(cbn;tauto);exact Zero|exact Heap]]].
- rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur.
- exists ew;exact(kept_empty s t ew K Emp).
- exists base,sp,cap,fp,top;rewrite !Cells by(cbn;tauto).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto)).
exact(conj B(conj H(conj C(conj Size(conj Lim(conj Low(conj Gap(conj T(conj Fp Rest))))))))).
- refine(return_bank_frame s t parent prev _ Bank).
intros i I;apply Cells;cbn in I|-*;tauto.
Qed.

Lemma push_cells (s t:S) ev rec r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->return_bank s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall i,i<=280 ->i<>16 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr Ev (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Rest)
(Fit & Side) Width Run Flow i Small Other.
unfold parent_push_fits,cell_nat in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- unfold gas_cell;apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia) Width Run).
+ unfold outside_interval;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;apply(f_equal w2n)in Eq.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq).
unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.

Lemma discard_push_cells (s t:S)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->return_bank s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,i<=280 ->i<>16 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:Qz81.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(push_cells en z ev rec _ M Fr Ev Stack Bank Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(push_cells en z ev rec _ M Fr Ev Stack Bank Width Body eq_refl).
Qed.

Theorem result_cells (s t:S) p parent prev r:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record parent ->return_ready s parent prev ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,i<=280 ->~List.In i [16;144;152;216] ->gas_cell t parent i=gas_cell s parent i.
Proof.
intros Q M Fr Ready Run Flow i Small Out.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & Data & Push).
pose proof Ready as((Ev & Cur & (ew & Emp) & Stack) & Bank & Zero & (hp & Hp & Hi)).
pose proof(returned_data_cells s u parent hp ew M Ev Fr Zero Hp Hi Emp Data)as Keep.
pose proof(pre_keys message_set_retdata s u None(proj1 M)ltac:(cbn;tauto)Data)as K.
assert(Su:startup_stack u parent prev /\return_bank u parent prev).
{ split.
- split;[exact(kept_active s u parent K Ev)|split;[rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur|split;[exists ew;exact(kept_empty s u ew K Emp)|]]].
destruct Stack as(base & sp & cap & fp & top & Rest);exists base,sp,cap,fp,top.
rewrite !Keep by(first[lia|cbn;lia]).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto));exact Rest.
- refine(return_bank_frame s u parent prev _ Bank).
intros j J;apply Keep;cbn in J|-*;lia. }
transitivity(gas_cell u parent i);[|apply Keep;[exact Small|cbn in Out|-*;tauto]].
pose proof(mapped_preserved _ _ _ _ Data M)as Mu.
destruct Q as[->| ->];
[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
exact(discard_push_cells u t _ parent prev r Mu Fr (proj1 Su)(proj2 Su) Push Flow i Small (fun Eq=>Out(or_introl(eq_sym Eq)))).
Qed.

Lemma spendable_cells {F}(s t:state 64 F) p:
(forall i,List.In i [64;192] ->gas_cell t p i=gas_cell s p i) ->spendable t p=spendable s p.
Proof. intro H;unfold spendable,cell_nat;rewrite !H by(cbn;tauto);reflexivity. Qed.

Theorem failed_arm_debit (s t:S) child parent prev r:
mapped s ->has_word s(strlit "child")child ->frame_record child ->frame_record parent ->w2n child+280<=w2n parent ->
return_ready s parent prev ->rollback_ready s child ->
evaluate(failed_message_arm,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
spendable t parent<=spendable s parent+spendable s child /\
forall i,List.In i [24;32;40] ->gas_cell t parent i=gas_cell s parent i.
Proof.
intros M Ch Fc Fr Gap Ready Roll Run Flow;rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Back & After).
pose proof(mapped_preserved _ _ _ _ Back M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(mapped_preserved _ _ _ _ Account Ma)as Mc.
pose proof(rollback_ready_cells s a child parent M Ch Fc Fr ltac:(lia) Roll Back)as KeepP.
pose proof(rollback_ready_cells s a child child M Ch Fc Fc ltac:(lia) Roll Back)as KeepC.
pose proof(pre_keys rollback_child_call s a None(proj1 M)ltac:(cbn;tauto)Back)as Ka.
pose proof(pre_keys failed_accounting a c None(proj1 Ma)ltac:(cbn;tauto)Account)as Kc.
pose proof(proj1(proj1 Ready))as Act.
pose proof(kept_active s a parent Ka Act)as Aa.
assert(KeepA:forall i,i<=280 ->~List.In i accounting_slots ->gas_cell c parent i=gas_cell a parent i).
{ intros i Small Out;unfold gas_cell;apply(failed_accounting_frame a c parent None(proj1 Ma)Aa Account).
intros j J;apply field_apart;[exact Fr|exact Small|cbn in J;lia|intro Eq;subst j;exact(Out J)]. }
assert(Rc:return_ready c parent prev).
{ refine(return_ready_move s c parent prev(keys_trans s a c Ka Kc)_ _ Ready).
- intros i I;rewrite KeepA,KeepP by(cbn in I|-*;lia);reflexivity.
- destruct Ready as(_ & _ & _ & (hp & Hp & Hi));exists hp;split;[|exact Hi].
unfold heap_ptr_at in *;rewrite(fail_heap failed_accounting a c None(proj1 Ma)(or_intror eq_refl)Account),
(fail_heap rollback_child_call s a None(proj1 M)(or_introl eq_refl)Back);exact Hp. }
pose proof(result_cells c t failed_message_result parent prev r (or_introl eq_refl) Mc Fr Rc End Flow)as KeepT.
assert(Na:has_word a(strlit "child")child).
{ assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s a _ _ (Var Local(strlit "child")) child _ Fn Ch Back)as(ret & last & Body & ->);exact Ch. }
split.
- pose proof(failed_repayment_meter a b c parent child Ma Fr Aa Na Gap Merge Refund)as H.
rewrite(spendable_cells s a parent)in H by(intros i I;apply KeepP;cbn in I;lia).
rewrite(spendable_cells s a child)in H by(intros i I;apply KeepC;cbn in I;lia).
rewrite(spendable_cells c t parent)by(intros i I;apply KeepT;cbn in I|-*;lia);exact H.
- intros i I;rewrite KeepT,KeepA,KeepP by(cbn in I|-*;lia);reflexivity.
Qed.

(* The merge facts are exactly those the package gives at the call, plus the
   union site read at the paid slots. *)
Definition merge_ready (s:S) parent P:=
owned_merge_log s parent P /\repayment_union_sites s(paid_slots parent) /\
forall a,evaluate(incorporate_success_call,s)=(None,a) ->
parent_fields s a parent /\exists hp,heap_ptr_at a hp /\w2n hp<=scratchStart.

Lemma merged_parent (s c:S) child parent prev P:
mapped s ->has_word s(strlit "child")child ->frame_record parent ->w2n child+280<=w2n parent ->
return_ready s parent prev ->merge_ready s parent P ->evaluate(incorporate_success_call,s)=(None,c) ->
mapped c /\return_ready c parent prev /\spendable c parent<=spendable s parent+spendable s child /\
forall i,List.In i [24;32;40] ->gas_cell c parent i=gas_cell s parent i.
Proof.
intros M Ch Fr Gap Ready(Log & Union & Fields)Run.
destruct(Fields c Run)as(Keep & Heap).
pose proof Ready as((Act & _) & _ & _ & (hp & Hp & Hi)).
split;[exact(mapped_preserved _ _ _ _ Run M)|split;[|split]].
- refine(return_ready_move s c parent prev(pre_keys incorporate_success_call s c None(proj1 M)ltac:(cbn;tauto)Run)_ Heap Ready).
intros i I;apply Keep;unfold success_parent_fields;cbn in I|-*;tauto.
- exact(returned_merge_debit s c parent child hp P M Fr Gap Act Ch Hp Hi Log Union Run).
- intros i I;apply Keep;unfold success_parent_fields;cbn in I|-*;tauto.
Qed.

Theorem returned_arm_debit (s t:S) child parent prev P r:
mapped s ->has_word s(strlit "child")child ->frame_record parent ->w2n child+280<=w2n parent ->
return_ready s parent prev ->merge_ready s parent P ->
evaluate(returned_message_arm,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
spendable t parent<=spendable s parent+spendable s child /\
forall i,List.In i [24;32;40] ->gas_cell t parent i=gas_cell s parent i.
Proof.
intros M Ch Fr Gap Ready Site Run Flow;unfold returned_message_arm in Run.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(c & Merge & Tail).
destruct(merged_parent s c child parent prev P M Ch Fr Gap Ready Site Merge)as(Mc & Rc & Pay & Buf).
pose proof(result_cells c t cleanup_result parent prev r (or_intror eq_refl) Mc Fr Rc Tail Flow)as Keep.
split.
- rewrite(spendable_cells c t parent)by(intros i I;apply Keep;cbn in I|-*;lia);exact Pay.
- intros i I;rewrite Keep by(cbn in I|-*;lia);exact(Buf i I).
Qed.
End Qz3299.

Module Qz329a.
Import Qz18d Qz1f46 Qz1279 Qz136a Qz1365 Qz6c0 Qz1273 Qz1366 Qz2b2 Qz1376 Qz1305 Qz1323 Qz136b Qz135a Qz1350 Qz136c Qz136f Qz1364 Qz1353 Qz1b3e Qz1981 Qz489 Qz2038 Qz3b9 Qz3c3 Qz486 Qz1c7.
Import Qz123e Qz1454 Qz64f Qz64e Qz1238 Qz1231 Qz3e4 Qz314.
Import Qz1024 Qz1022.
Import Qzea0 Qz16f2 Qz60c Qz1e.
Import Qz1483 Qz1715.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz1681 Qz1576 Qzd52 Qz1ba Qz8b7 Qz184.
Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz14a Qzd87 Qzdb0 Qz6f5 Qz1717 Qz1722 Qz1723 Qz1336 Qz1719.
Import Qz1c5 Qze0 Qz1b39 Qz1218.
Import Qz1b3c Qz1b3a Qz148 Qz467 Qz42 Qz1b3b Qz1263.
Import Qz3 Qz5 Qz1 Qz2c Qz899 Qz8b0 Qzde Qz8b1 Qz8b5 Qz1da Qz1b3 Qz81 Qz54.
Import Qzd65 Qzd66 Qz18 ProtectedGlobal.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze6a Qze68 Qzdf7 Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz1c6 Qz100d Qz17b Qz101e Qz97d.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz3de Qz171e Qz201a Qz1713 Qz1711 Qz2c8 Qz17a Qze67 Qze7a Qz101f Qz150a Qz16f3 Qz15c4 Qz1712 Qz1710 Qz170f Qz2ac Qz31e Qz479 Qz477 Qz171a Qze50.

Import Qz1719 Qz18c4 Qz2026 Qz2027 Qz1718 Qz1336 Qz123e.
Import Qz18c5 Qz18c9.
Import Qz1716 Qz188f Qz16f3 Qz1483.
Import Qz1231 Qz188b.

Import Qz2029 Qz1ea0 Qz2028 Qz1711 Qz314 Qz1b3d.


Import Qz1e9e Qz1ea1 Qz1bcd Qz1bcc Qz148 Qz467 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd2 Qze93 Qz2dd Qz1c5 Qz12c1.
Import Qz89 Qz56 Qz76.
Import Qz1e9f Qz2017 Qz1b6b.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1214 Qz1213 Qz4 Qz120f.
Import Qz204 Qz8 Qz38c Qz41b.
Import Qz121b.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qzdca Qz86 Qz16a Qz11fd.

Import Qz41a Qz41b.
Import Qz1386.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz382 Qz1384 Qz6ac Qzd52.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzef6 Qzf83 Qzf13 Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1270 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz1540 Qz1524.
Import Qz1382.
Import Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz143c Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb.
Import Qz1668 Qze9f Qzeb3 Qze9a.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1568 Qz1ba.
Import Qz167d Qz16f1 Qz1680 Qz167f Qz16f4 Qz479.
Import Qz150a Qz60c Qzea0.
Import Qzddd.
Import Qze67 Qze6d Qze6e Qz4c0.
Import Qz100c.
Import Qze66 Qz4c4 Qz16f5.
Import Qz4b7.
Import Qz2c8 Qz899 Qz8b0 Qz8b5.


Import Qz156 Qz1d0 Qz2b5 Qz51.
Import Qz11 Qz131c Qz712 Qz155 Qz2b Qz166.
Import Qz131d Qz167 Qz18f Qz1325.
Import Qz5d9 Qzf0 Qz1c5.
Import Qz1bcd.
Import Qz1bca.
Import Qz1326 Qz1bcf Qz202c Qz165e.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qzfc9 Qzfca Qze89 Qz63 Qz67 Qz4f9 Qzfb5 Qzfb4 Qzea Qzfab Qz190 Qz120 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz100d Qz101e Qz97d Qz101f Qz1020 Qz1021 Qze79 Qz1022 Qz1024 Qz1211 Qz11f1 Qz120d Qz1212.
Import Qz122d Qz122e Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz389 Qzc8d Qz122f.
Import Qz202b Qz1230.
Import Qz1e9e Qz1714 Qz2b4 Qzd2 Qz1010 Qz2013 ProtectedGlobal.
Import Qz378.
Import Qz2014 Qz1349.
Import Qz202f Qz2030 Qz2031 Qz2032.
Import Qz2018 Qz2033 Qz2034 Qz1b3d Qz1b6b.
Import Qz2035 Qz2036 Qz48b Qz48c.
Import Qz2ef Qz2037 Qz2039 Qz2b2 Qz1350 Qz135a.
Import Qz203a Qz2028 Qz202a Qz1ea2.
Import Qz2040 Qz2042 Qz2017.
Import Qz187e Qzf4f Qz3b7 Qz4ff Qzf49 Qz187f Qz17c Qz3e4 Qzf51.
Import Qz3cb Qz89d Qz86a Qz3be.

Import Qzf50.

Import Qz2da.

Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35.
Import Qzd0 Qz3e5.
Import Qz3e6 Qz2c5.
Import Qz3e7 Qz461 Qz2c2.

Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463.
Import Qz466 Qz468 Qz462.
Import Qzf3c Qz465 Qz3de.
Import Qz8f Qz1af Qz40 Qz64 Qz2ee Qz46d Qz469 Qz1bd Qz472 Qz489.
Import Qzf3d.
Import Qz46b Qz1c Qz3b8 Qzf4a Qz471 Qz1bc Qz464 Qz46c Qz46e.
Import Qz48d Qz49.
Import Qz48e.
Import Qz48f Qz499.
Import Qze1 Qz715 Qz494.
Import Qz2043 Qz1e83 Qz716 Qz3d1 Qz1c7 Qz3b9 Qz42 Qz50 Qz1a Qz492 Qz467.
Import Qz1218 Qz1383 Qz325 Qz2044 Qz6ff Qz1262 Qz7.
Import Qz2047 Qz1880 Qz60f Qz2048 Qz2045 Qz2046 Qz189a Qz2e5 Qz2e2 Qz202d.
Import Qz2f01 Qz1b72 Qz21bc Qz20c4 Qz208f Qz1f4d Qz2499 Qz21e5 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz24e7 Qzf46 Qzf Qz46f Qz10 Qz15af Qz1afe Qz234c Qz2f78 Qz1fc6 Qzc Qz2332 Qz2f03 Qz2f0b Qz2f1c.
Import Qz2f79.
Import Qz2f7a Qz234d Qz188a.
Import Qz18d Qz1c6 Qzf11 Qzd7b Qz8b1 Qz3d2 Qz6f5 Qz679 Qzeff Qz1cfb Qzc08 Qz149 Qzd3 Qz159 Qzebc.
Import Qz1c5b Qz1efe Qz1bf8 Qz1d03 Qze68 Qz1c1f Qze05 Qzc14 Qz23 Qz1305 Qz12bc Qz477 Qz1b51 Qze6a Qz129a Qzf19 Qz1cf9 Qz4f.
Import Qz1eff Qz20cd Qz127e Qz1280 Qz8f2 Qzdf7.
Import Qz1af8 Qz20ce Qz1bf7 Qz20a6 Qz20c7 Qzed Qz189e Qz44f Qzfb0 Qz1a9 Qz1582 Qz186f Qz1374 Qz2c Qz5d5 Qze3 Qz1e Qz3c3 Qz1595.
Import Qz1d05 Qz1aac.
Import Qz20c3 BBCopy Qz127b Qz12c1 Qz1da.
Import Qze6b Qz4f5 Qz1a8 Qz1cfc Qz8b7 Qz3 Qz1 Qzde Qz473 Qz1bef Qz1c2b Qzf6c Qzf26 Qz1b27 Qz1300 Qz18 Qzf72 Qz701 Qz12fe Qz2ac Qz18e Qz185 Qz81 Qz54 Qz55 Qz491 Qz5 Qz173.
Import Qz1cfd Qzd4 Qz4a.
Import Base.
Import panSem.
Import Ast HostMemory.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qze6b Qz12d2 Qze68 Qze05 Qzd7b Qzc14 Qz1305 Qz12bc Qz473 Qz477 Qz2f05 Qz1c2b Qz1bee Qz1f22 Qze6a Qz129a Qzf19 Qz679 Qze97 Qz1cfb Qz1cf9 Qzc08 Qzebc Qz4f.
Import Qz1d07 Qz1c5b Qz1899.
Import Qz1cfc Qz1bef Qzf26 Qz186f Qz248f Qz1d12 Qz1c5c.
Import Qz1d03 Qz20ce Qz1cfd Qz2f06.
Import Qz31b Qz8f2 Qz20c8.
Import Qz27d3.
Import Qz20d5 Qz20d4 Qzd52.
Import Qz20b7 Qz27d5 Qz20af Qz20b2 Qz20d1 Qz20d0.

Import Qz209f.


Import Qz8b7.
Import Qz1e Qz1da.
Import Qz1b3.
Import Qz2c.

Import Qz1b4.
Import Qz1b11 Qz127b Qz63 Qz5f7 Qz189a Qze3.
Import Qz2064 Qz20b0 Qz133c Qz1303 Qzf21 Qz188a Qz1895 Qz3c9 Qz1a9 Qz4a Qz54.
Import Qz1b1e Qz1ac2 Qz1b1c Qz1bb6 Qz4b7 Qz1aff Qze93 Qzdde.
Import Qz1b25 Qz1bbe Qz159 Qz1c74 Qzf1e Qze99.
Import Qz2065 Qz1be4 Qz44f Qz1efc.
Import Qz20c4 Qz2090 Qz130e Qz12fe Qz1742 Qz205f Qzf46 Qz2e5 Qz1b9 Qzc Qz10 Qzf Qz1b0 Qz8c Qz15ac Qzfb0 Qz6f6.
Import Qz27dc Qzc0d Qz11c8.
Import Qz8f3 Qz876 Qz6ad Qz1c6 Qz152b Qzc85 Qz8ec Qz32a Qz1d10 Qz6a3 Qz308f Qz23 Qz450 Qz5d5 Qz1f4e Qz1f4d BBCopy.
Import Qz2097 Qz2093 Qz2092 Qz20f8.
Import Qz2f1c.
Import Qz208f Qz20cb.
Import Qz1af9 BBPc Qz27f7 Qz326a Qz326b Qz1afa Qz1ff1 Qz1ba8 Qz2466 Qz1afe Qz15af Qz2f03 Qz2f0a Qz2f0b Qz2f7a Qz20cc Qz207e Qz2f07 Qz2f04 Qz20cf Qz3293.
Import Qz2806.
Import Qz3294 Qz3091.
Import Qz4b0 Qz233b Qz1aed Qz48b Qzd4 Qz3 Qz1 Qz88c Qz201e Qzde Qz49b Qze50 Qz8b1 Qz2dd Qz18 Qz2ac Qz1e84 Qz27fe Qz81 Qz6e3 Qz55 Qz497 Qz5 Qz3b9 Qz3c3 Qz8f.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz233b Qz27ff Qz2ec Qz3d1 Qz3be.
Import Qz2341 Qz48b Qzd4 Qz3 Qz1 Qz2340 Qz1ae Qz3c4 Qz493 Qzde Qz51 Qz50 Qz8c Qz8b1 Qz2dd Qz18 Qz3d2 Qz5 Qz3b9 Qz3c3 Qz3c7 Qz149 Qz8f.
Import SourceSemantics Parameters.
Import Qzd4 Qzd2 Qz3 Qz1 Qz1e83 Qz495 Qz499 Qz467 Qz40 Qze1 Qz81 Qz54 Qz5.
Import words alignment.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz875 Qze3 Qz890.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz3b4.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0a Qz184 Qz158 Qz18e Qz4f5 Qz8c Qz55.

Import Qz515 Qze0b Qz6a5 Qz676 Qz5b2 Qz5b0 Qz1c6 Qzd3.
Import Qzd66 Qzdf2 Qzd65 Qz5ad Qzc06 Qz8c5 Qz662 Qz670.
Import Qzddc Qze0c.
Import Qz8f Qzebc Qzef6 Qzf12 Qzeed Qze99 Qz6f5 Qzde Qz8b1 Qzf51 Qzf4e Qz3c9 Qz3d2 Qz149 Qz48b Qz499.
Import Qz51 Qz2dd Qz2340 Qz1e83 Qz493 Qz17c Qz3e4 Qz64f Qz64e Qz629 Qz2c2 Qz1884 Qz50.

Import Qz3297 Qz201b Qz3298 Qz1e84 Qz201c Qz201d Qz1d2 Qz1018 Qz477 Qz1e86.
Import Qz1e8d Qz1e85 Qz1e8e Qz44f Qzddd Qz159.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.


Import Qz3de Qz8c Qz4f.
Import Qz203b Qz1884 Qze50 Qz477 Qz1e84.
Import Qz1e85 Qz159 Qz1e87 Qz1e89 Qz1ecb Qz1e26 Qz203c.
Import Qz187d Qz203f Qz60f Qz8b8.
Import Qz2543 Qz280b Qz2800 Qz2801 Qz3df.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation root:=Qz1e.entry_call.

(* The install step writes the code below the heap limit and the account rows
   below that, so any word above is kept, the child's own record included. *)



(* Restoring the snapshot after a failed deposit is likewise below the limit. *)
End Qz329a.

Module Qz329b.
Import Qz378 Qz1c Qze78 Qz17c Qz1340 Qz71a Qz1326 Qz101f Qzfd4 Qzfc8 Qz133b.
Import Qz713 Qz131f Qz1327.
Import Qz1e9e Qz1b6b Qz1e9f Qz1ea0 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qzd2 Qz31e Qz2c2 Qz2dd Qz1c5.
Import Qz1ea1 Qz1336 Qz131a Qzf4e Qz1338 Qz8f Qze9a.
Import Qz10ff Qzf34.

Import Qz4c4 Qz7 Qz716 Qz4b7 Qze6f Qz71b Qz1b6a Qze66.
Import Qz238c Qz182c Qz1f45 Qze93.
Import Qz27f9 Qz253f Qz25ab Qzf0c Qz1333 Qz133e Qz1347 Qz1331.
Import Qz1343 Qzef6.
Import Qz2806 Qz27fa Qz2548 Qz25a9 Qz492 Qz131b Qz2b4 Qz494 Qz135c Qz134d.
Import Qz2809 Qz238b Qz495.
Import Qz48b Qz48c Qz3c7 Qz68.
Import Qz3295 Qz3296.
Import Qz1f46 Qz1279 Qz136a Qz1365 Qz6c0 Qz1273 Qz1366 Qz2b2 Qz1376 Qz1323 Qz136b Qz135a Qz1350 Qz136c Qz136f Qz1364 Qz1353 Qz1b3e Qz1981 Qz489 Qz2038 Qz3b9 Qz486 Qz1c7.
Import Qz2f01 Qz1b72 Qz21bc Qz20c4 Qz208f Qz1f4d Qz2499 Qz21e5 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz24e7 Qzf46 Qzf Qz46f Qz10 Qz15af Qz1afe Qz234c Qz2f78 Qz1fc6 Qzc Qz2332 Qz2f03 Qz2f0b Qz2f1c.
Import Qz2f79.
Import Qz2f7a Qz234d Qz188a.
Import Qz18d Qz1c6 Qzf11 Qzd7b Qz8b1 Qz3d2 Qz6f5 Qz679 Qzeff Qz1cfb Qzc08 Qz149 Qzd3 Qz159 Qzebc.
Import Qz1c5b Qz1efe Qz1bf8 Qz1d03 Qze68 Qz1c1f Qze05 Qzc14 Qz23 Qz1305 Qz12bc Qz477 Qz1b51 Qze6a Qz129a Qzf19 Qz1cf9 Qz4f.
Import Qz1eff Qz20cd Qz127e Qz1280 Qz8f2 Qzdf7.
Import Qz1af8 Qz20ce Qz1bf7 Qz20a6 Qz20c7 Qzed Qz189e Qz44f Qzfb0 Qz1a9 Qz1582 Qz186f Qz1374 Qz2c Qz5d5 Qze3 Qz1e Qz3c3 Qz1595.
Import Qz1d05 Qz1aac.
Import Qz20c3 BBCopy Qz127b Qz12c1 Qz1da.
Import Qze6b Qz4f5 Qz1a8 Qz1cfc Qz8b7 Qz3 Qz1 Qzde Qz473 Qz1bef Qz1c2b Qzf6c Qzf26 Qz1b27 Qz1300 Qz18 Qzf72 Qz701 Qz12fe Qz2ac Qz18e Qz185 Qz81 Qz54 Qz55 Qz491 Qz5 Qz173.
Import Qz1cfd Qzd4 Qz4a.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.

Import Qze6b Qz12d2 Qze68 Qze05 Qzd7b Qzc14 Qz1305 Qz12bc Qz473 Qz477 Qz2f05 Qz1c2b Qz1bee Qz1f22 Qze6a Qz129a Qzf19 Qze97 Qz1cfb Qz1cf9 Qzc08 Qzebc.
Import Qz1d07 Qz1c5b Qz1899.
Import Qz1cfc Qz1bef Qzf26 Qz186f Qz248f Qz1d12 Qz1c5c.
Import Qz1d03 Qz20ce Qz1cfd Qz2f06.
Import Qz31b Qz8f2 Qz20c8.
Import Qz27d3.
Import Qz20d5 Qz20d4 Qzd52.
Import Qz20b7 Qz27d5 Qz20af Qz20b2 Qz20d1 Qz20d0.

Import Qz209f.


Import Qz8b7.


Import Qz2c.

Import Qz1b4.
Import Qz1b11 Qz127b Qz5f7 Qz189a.
Import Qz2064 Qz20b0 Qz133c Qz1303 Qzf21 Qz188a Qz1895 Qz3c9 Qz1a9.
Import Qz1b1e Qz1ac2 Qz1b1c Qz1bb6 Qz4b7 Qz1aff Qze93 Qzdde.
Import Qz1b25 Qz1bbe Qz1c74 Qzf1e Qze99.
Import Qz2065 Qz1be4 Qz44f Qz1efc.
Import Qz20c4 Qz2090 Qz130e Qz12fe Qz1742 Qz205f Qzf46 Qz2e5 Qz1b9 Qzc Qz10 Qzf Qz1b0 Qz15ac Qzfb0 Qz6f6.
Import Qz27dc Qzc0d Qz11c8.
Import Qz8f3 Qz876 Qz6ad Qz1c6 Qz152b Qzc85 Qz8ec Qz32a Qz1d10 Qz6a3 Qz308f Qz1f4e Qz1f4d BBCopy.
Import Qz2097 Qz2093 Qz2092 Qz20f8.
Import Qz2f1c.
Import Qz208f Qz20cb.
Import Qz1af9 BBPc Qz27f7 Qz326a Qz326b Qz1afa Qz1ff1 Qz1ba8 Qz2466 Qz1afe Qz15af Qz2f03 Qz2f0a Qz2f0b Qz2f7a Qz20cc Qz207e Qz2f07 Qz2f04 Qz20cf Qz3293.
Import Qz2806.
Import Qz3294 Qz3091.
Import Qz4b0 Qz1aed Qz88c Qz201e Qz49b Qze50 Qz1e84 Qz27fe Qz6e3 Qz497.
Import Qz233b Qz27ff Qz2ec Qz3d1 Qz3be.
Import Qz2341 Qz48b Qz2340 Qz1ae Qz3c4 Qz493 Qz51 Qz50 Qz2dd Qz3b9 Qz3c3 Qz3c7 Qz8f.
Import Qzd2 Qz1e83 Qz495 Qz499 Qz467 Qz40.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz875 Qze3 Qz890.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qz8b2 Qz4a2 Qz3b4.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz8b1 Qzdc1 Qz321 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz3de Qzaa2.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz63 Qz8c9 Qzdc3 Qz4a.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0a Qz184 Qz158 Qz18e Qz4f5 Qz8c Qz55.

Import Qz515 Qze0b Qz6a5 Qz676 Qz5b2 Qz5b0 Qz1c6 Qzd3.
Import Qzd66 Qzdf2 Qzd65 Qz5ad Qzc06 Qz8c5 Qz662 Qz670.
Import Qzddc Qze0c.
Import Qz8f Qzebc Qzef6 Qzf12 Qzeed Qze99 Qz6f5 Qzf51 Qzf4e Qz3c9 Qz3d2 Qz149 Qz48b Qz499.
Import Qz51 Qz2dd Qz2340 Qz1e83 Qz493 Qz64f Qz64e Qz629 Qz2c2 Qz1884 Qz50.

Import Qz3297 Qz201b Qz3298 Qz1e84 Qz201c Qz201d Qz1d2 Qz1018 Qz477 Qz1e86.
Import Qz1e8d Qz1e85 Qz1e8e Qz44f Qzddd Qz159.
Import Qz2543 Qz280b Qz2800 Qz2801 Qz3df.

Import Qz27fc Qzd4 Qzd2 Qz17c Qz1 Qz495 Qz3e4 Qz148 Qz2b4 Qzde Qz8b1 Qz48a Qz18 Qz48c Qz54 Qz5 Qzf0.
Import Qz12fe.
Import SourceAllocation.
Import Qz27fb Qz27fc Qz2540 Qz2548 Qz25a9 Qz21f7 Qz1f46 Qz107e Qz8b7 Qzd4 Qz325 Qz1376 Qz127b Qz1305 Qz18 Qz1311 Qz204f Qz487 Qz135c Qz1364 Qz54 Qz3063 Qz3064 Qz1576 Qz1981 Qzdde Qz3b9 Qz3c3 Qz12c1.
Import Qz3062 Qz31c1.
Import Qz2b2 Qz2b4.
Import Qz48c Qz494 Qzde Qz148 Qz1 Qz6f5 Qz1314 Qz133e Qze93 Qz378 Qz1596 Qz495 Qz238b Qz280a Qz27fd.
Import Qz31c2 Qz2541 Qz467 Qz2feb Qz186f Qz2ac.
Import Qz200d Qz2344 Qz2343 Qz182f Qz1f47 Qz184b Qzf0c Qz4a Qzd65 Qzf2 Qz31bf Qz2fc4 Qz1377.
Import Qz31c3 Qz2fdf Qz2fe2 Qz236a Qz2fc5 Qz2341.
Import Qz8f2 Qz22e7 Qz12fe Qz2fd9 Qz248f Qz6a5.
Import Qz2c8 Qz31e Qz5 Qz3 Qz81 Qze1 Qz318 Qz1adb Qz61c Qz1010 Qz8b1.
Import Qz1adc Qz1f07 Qz1f04 Qze3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import Qz2ef Qz8b1 Qz81 Qze1 Qz5 Qz3 Qz1710 Qz170f Qzde Qz4a Qz2c8 Qz18 ProtectedGlobal Qz17c Qze89 Qz123e Qz150a Qz4f5 Qz55 Qz1454 Qz64f Qz64e Qz1024 Qz1238 Qze7a Qz1231 Qze78 Qz3e4 Qz1010 Qz31e Qze3 Qz479 Qz17a Qz101f Qz473 Qzd4 Qz314.
Import panSem.
Import Qz1024 Qz1022 Qzc14.
Import Qze68 Qzea0 Qz16f2 Qz60c Qz1e.
Import Qz1483 Qz1715 Qze50.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz16f3 Qz1711 Qz1681 Qz479 Qz477 Qz473 Qz8b1 Qz2c2 Qz1 Qz5 Qz3 Qze1 Qz2ac Qz18 Qz1576 Qzdde Qzd52 Qz1ba Qzd4 Qz1a9 ProtectedGlobal Qz1710 Qz170f Qz31e Qzd65 Qz8b7 Qz2c8 Qze67 Qze7a Qz101f Qz3de Qz4f5 Qz159 Qz4f Qz184 Qz54 Qzde.
Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz378 Qz14a Qzd87 Qzdb0 Qz6f5 Qz1717 Qz1722 Qz1723 Qz1336 Qz1719 Qz8c.
Import Qz1c5 Qze0 Qz55 Qz1b39 Qze89 Qz318 Qz17c Qze78 Qz1218 Qz46c Qz150a Qz1713 Qz81.
Import Qz1010 Qz1b3c Qze3 Qz1b3a Qz148 Qz467 Qz42 Qz1b3b Qz1263.
Import lemmas.
Import Qz3 Qz5 Qz1 Qz2c Qz899 Qz8b0 Qzde Qz8b1 Qz8b5 Qz1bd Qz1da Qz1b3 Qz81 Qz54.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d.
Import alignment.
Import alist.
Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz3de Qz171e Qz201a Qz1713 Qz1711 Qz2c8 Qz17a Qze67 Qze7a Qz101f Qz150a Qz16f3 Qz15c4 Qz1712 Qz1710 Qz170f Qz2ac Qz31e Qz479 Qz477 Qz171a Qze50.

Import Qz1719 Qz18c4 Qz2026 Qz2027 Qz1718 Qz1336 Qz123e.
Import extra.
Import Qz18c5 Qz18c9.
Import Qz1716 Qze7a Qz188f Qz16f3 Qz1483.
Import Qz1231 Qz188b Qze7d Qz2ec.

Import Qz2029 Qz1ea0 Qz2028 Qz1711 Qz314 Qz1b3d.


Import Qz1e9e Qz1ea1 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd4 Qzd2 Qzde Qz8b1 Qz31e Qze6f Qze6b Qz18 Qze93 Qz2c2 Qz159 Qz5 Qz3 Qz81 Qz2dd Qz1 Qz2ac Qze3 Qz1c5 Qz6f5 Qz12c1 Qz54 Qz55 Qze78 Qz17c Qz8f Qz101f Qzfc8.
Import Qz89 Qz56 Qz76.
Import Qz1e9f Qz2017 Qz1b6b Qzfd4.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qzdca Qz86 Qz16a Qz11fd Qz49.

Import Qz41a Qz41b Qz44f.
Import Qz1386.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz382 Qz1384 Qzdf7 Qz6ac Qzd52.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzf83 Qzf13 Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz1540 Qz1524.
Import Qz1382.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz143c Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb.
Import Qz1668 Qze9f Qzeb3 Qze9a.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz167d Qz16f1 Qz1680 Qz167f Qz16f4 Qz479.
Import Qz150a Qz60c Qze68 Qzea0.
Import Qz1262 Qzddd.
Import Qze67 Qze6d Qze6e Qz4c0.
Import Qz100c.
Import Qze66 Qz4c4 Qze6b Qz16f5.
Import Qz4b7.
Import Qz2c8 Qz2c Qz899 Qz8b0 Qz8b5.


Import Qz50 Qz156 Qz1d0 Qz2b5 Qz51.
Import Qz11 Qz131c Qz712 Qz155 Qz2b Qz166.
Import Qz131d Qz167 Qz18f Qz1325 Qz492 Qz18d.
Import Qz5d9 Qzf0 Qz1c5.
Import Qz1bcd.
Import Qz1bca.
Import Qz1326 Qz1bcf Qz202c Qz491 Qz165e.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz63 Qz67 Qz4f9 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz101e Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211 Qz11f1 Qz120d Qz1212.
Import Qz122d Qz122e Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz389 Qzc8d Qz122f.
Import Qz202b Qz1230.
Import Qz1e9e Qz1714 Qz2b4 Qzd2 Qz1010 Qz2013 Qz6f5 Qzd7b Qz149 Qz494 ProtectedGlobal.
Import Qz378.
Import Qz2014 Qz1349 Qz127b.
Import Qz202f Qz2030 Qz2031 Qz2032.
Import Qz2018 Qz2033 Qz2034 Qz1b3d Qz1b6b.
Import Qz2035 Qz2036 Qz48b Qz48c.
Import Qz2ef Qz2037 Qz2039 Qz2b2 Qz1350 Qz135a.
Import Qz203a Qz2028 Qz202a Qz1ea2.
Import Qzf3b Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330.
Import Qzf47.
Import Qz318 Qzf48 Qz326.
Import Qzf4b Qzef6 Qzef5.

Import Qzf4e Qz64f Qz64e Qz629.
Import Qz499 Qz1c7.
Import Qz6f8 Qz8ad Qz45a Qz450.



Import Qz203b Qz1884 Qze50 Qz477 Qz1e84.
Import Qz1e85 Qz159 Qz1e87 Qz1e89 Qz1ecb Qz1e26 Qz203c.
Import Qz187d Qz203f Qz60f Qz8b8.
Import Qz2040 Qz2042 Qz2017 Qz202d.
Import Qz187e Qzf4f Qz2ac Qz4f Qz1a9 Qz4a Qz3b7 Qz4ff Qzf46 Qz2e5 Qzf Qz23 Qzf49 Qz187f Qz17c Qz3e4 Qzf51 Qze3 Qz1da.
Import Qz1374 Qz3d1 Qz3cb Qz89d Qz3b9 Qz86a Qz3be Qz8b1 Qz3d2.
Import Qz5d5.
Import Qzf50.
Import Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55.
Import Qz18 Qz3e7 Qz461 Qz2c2.

Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463.
Import Qz466 Qz468 Qz467 Qz462.
Import Qzf3c Qz473 Qz465 Qz3de.
Import Qz1b3 Qz1b4 Qz8f Qzd4 Qz1af Qz54 Qz8c Qz325 Qz40 Qz64 Qz2ee Qz46d Qz469 Qz46f Qz1b9 Qz2e2 Qz1bd Qz81 Qz5 Qz1e Qz472 Qz489 Qz1b0 Qzc Qz10 Qz3 Qze1.
Import Qzf3d.
Import Qz46b Qz1c Qz3b8 Qzf4a Qz471 Qz1bc Qz464 Qz46c Qz46e.
Import ffi.
Import Qz3 Qz5 Qze3 Qz48d Qz49.
Import Qz48e.
Import Qz48f Qz491 Qz499.
Import Qze1 Qz715 Qz494.
Import Qz2043 Qz1e83 Qz716 Qz18 Qzde Qz3d1 Qz1c7 Qz3b9 Qz42 Qz8c Qz50 Qz1a Qzd4 Qz492 Qz467.
Import Qz1218 Qz1383 Qz325 Qz2044 Qz6ff Qz1262 Qz7.
Import Qz2047 Qz1880 Qz60f Qz2048 Qz4a Qz6f5 Qz2045 Qz2046 Qz189a Qz2e5 Qz2e2 Qz202d.
Import Qz2049 Qz1b6c.
Import Qz81 Qz1e57 Qz61c Qz1884.
Import Qz3295 Qz3296 Qz3299 Qz329a.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=Qz1e.entry_call.

(* The footprint of the clean-return residual, enlarged by the two gas words
   and the log word that a merge pays into. *)



Lemma repayment_union_mono {F}(s:state 64 F)(P Q:word 64->Prop):
(forall a,Q a ->P a) ->repayment_union_sites s P ->repayment_union_sites s Q.
Proof.
intros Sub Sites en dst src R D Src;destruct(Sites en dst src R D Src)as[Z|[Upd|[(c & Fc & Sm & Low)|(ok & on & oo & oc & sz & st & Rd & Hi)]]].
- left;exact Z.
- right;left;intros u key val Ru T K V;destruct(Upd u key val Ru T K V)as[(ks & stride & nodes & rt & live & tag & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8)|Free].
+ left;exists ks,stride,nodes,rt,live,tag.
refine(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7 _))))))).
intros leaf Lf Pth;destruct(A8 leaf Lf Pth)as(NZ & Same & Acc).
exact(conj NZ(conj Same(fun a A=>Acc a(Sub a A)))).
+ right;intros z rv Run;destruct(Free z rv Run)as(W & Dis & Wr);exists W;split;[intros a A B;exact(Dis a(Sub a A)B)|exact Wr].
- right;right;left;exists c;split;[exact Fc|split;[exact Sm|intros a A;exact(Low a(Sub a A))]].
- right;right;right;exists ok,on,oo,oc,sz,st;split;[exact Rd|intros a A;exact(Hi a(Sub a A))].
Qed.





(* Only finish_child calls these two helpers, so its merge and deposit sites
   lie in its own body. *)
Definition return_call (p:prog 64):bool:=match p with
| Call _ f _=>member_name [strlit "incorporate_child_on_success";strlit "create_finish"] f
| DecCall _ _ f _ _=>member_name [strlit "incorporate_child_on_success";strlit "create_finish"] f
| _=>false end.
Definition return_mark (p:prog 64):bool:=existsb return_call(subs p).
Definition finish_members:=Eval vm_compute in grow_preparation 24(source_callees (function_body guestFn_finish_child)).
Example finish_lexical_scope:
forallb(excluded_entry return_mark (member_name finish_members))(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)(member_name finish_members))(functions guestAst)=true /\
excludes_site(fun _=>false)(member_name finish_members)(function_body guestFn_finish_child)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma finish_lexical {F}(en u:state 64 F)q:code en=guest_table ->reached Qz325.finish_body en q u ->
return_mark q=true ->lreach(function_body guestFn_finish_child)en q u.
Proof. destruct finish_lexical_scope as(M & C & B);exact(reached_mark_is_lexical _ _ _ _ _ _ M C B). Qed.
Example return_marks:return_mark incorporate_success_call=true /\return_mark finish_dispatch=true /\
return_mark creation_finish_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma merge_entry {F}(s t:state 64 F):evaluate(incorporate_success_call,s)=(None,t) ->
exists args body ls rt,Qz81.entry_call s(strlit "incorporate_child_on_success")args body ls rt.
Proof.
intro Run;unfold incorporate_success_call in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Clock in Run;[discriminate Run|].
exists [Var Local(strlit "child")],p,ls,sh,vs;split;[exact A|split;[exact L|now apply N.eqb_neq]].
Qed.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context (KeepGood:forall s t, (forall i,List.In i [32;64;192] ->gas_cell t parent i=gas_cell s parent i) -> Good s -> Good t).
Local Lemma good_frame(s t:S):state_frame t=state_frame s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold gas_cell;now rewrite(f_equal (@memory _ _)Eq:memory t=memory s). Qed.

Lemma created_choice (s t:S) child empty o:
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160=panSem.Word(n2w 0) ->
(forall u,eval (set_var(strlit "empty")(ValWord empty)s)(Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
evaluate(successful_create_result,(set_var(strlit "empty")(ValWord empty)s))=(o,u) ->Good u) ->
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
change(gas_cell s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as <-.
assert(T:eval x test=Some(ValWord(n2w 0))) by(unfold test;cbn [eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(successful_create_result,x)=(r,v)) in Choice.
assert(Ex:has_word x(strlit "empty")empty)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
eapply good_frame with (s:=v);[reflexivity|exact(Arm v T Choice)].
Qed.

Theorem meter_created (s t:S) child empty r:
mapped s ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160=panSem.Word(n2w 0) ->
frame_record parent ->active_child s parent ->
(forall u o,eval (set_var(strlit "empty")(ValWord empty)s)(Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
evaluate(successful_create_result,(set_var(strlit "empty")(ValWord empty)s))=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(dispatch_before_release,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(created_choice s u child empty o K Ch Empty Flag
(fun z T R=>Arms z o T R F) B F). }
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

Lemma created_merge_site {F} p0(start u:state 64 F) empty:
reached p0 start finish_dispatch u ->has_word u(strlit "kind")(n2w 2) ->
FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty) ->
eval(set_var(strlit "empty")(ValWord empty)u)(Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
reached p0 start incorporate_success_call(set_var(strlit "empty")(ValWord empty)u).
Proof.
intros At K E T.
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval u create_dispatch_guard=Some(ValWord(n2w 1)))by(unfold create_dispatch_guard;cbn [eval];rewrite K;reflexivity).
pose proof(reached_child _ _ _ _ _ _ A0(branch_run create_dispatch_guard _ _ u _ G))as A1.
change(reached p0 start create_dispatch u)in A1;rewrite(proj1 create_choice_shape)in A1.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run _ _ (Var Global(strlit "evm_empty")) _ u (ValWord empty) E eq_refl))as A2.
rewrite(proj2 create_choice_shape)in A2.
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ T))as A3.
change(reached p0 start successful_create_result(set_var(strlit "empty")(ValWord empty)u))in A3.
rewrite create_success_structure in A3;exact(reached_child _ _ _ _ _ _ A3(seq_left_run _ _ _)).
Qed.

(* The creation arm needs no heap bound after the merge. *)
Lemma created_arm_pay (s t:St) child parent prev hp P r:
mapped s ->has_word s(strlit "child")child ->frame_record parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
startup_stack s parent prev ->return_bank s parent prev ->heap_ptr_at s hp ->w2n hp<=scratchStart ->
owned_merge_log s parent P ->repayment_union_sites s(paid_slots parent) ->
(forall a,evaluate(incorporate_success_call,s)=(None,a) ->parent_fields s a parent) ->
evaluate(successful_create_result,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
spendable t parent<=spendable s parent+spendable s child.
Proof.
intros M Ch Fr Gap Low Room Stack Bank Hp Hi Log Union Fields Run Flow;rewrite create_success_structure in Run.
destruct(cleanup_step_then incorporate_success_call create_success_tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(c & Merge & Tail).
pose proof(Fields c Merge)as Keep;pose proof(mapped_preserved _ _ _ _ Merge M)as Mc.
pose proof(pre_keys incorporate_success_call s c None(proj1 M)ltac:(cbn;tauto)Merge)as K.
pose proof(returned_merge_debit s c parent child hp P M Fr Gap (proj1 Stack) Ch Hp Hi Log Union Merge)as Pay.
destruct Stack as(Act & Cur & (ew & Emp) & (base & sp & cap & fp & top & Rest)).
assert(Stc:startup_stack c parent prev).
{ split;[exact(kept_active s c parent K Act)|split;[rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur|split;[exists ew;exact(kept_empty s c ew K Emp)|]]].
exists base,sp,cap,fp,top;rewrite !Keep by(unfold success_parent_fields;cbn;tauto).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto));exact Rest. }
assert(Bc:return_bank c parent prev).
{ refine(return_bank_frame s c parent prev _ Bank);intros i I;apply Keep;unfold success_parent_fields;cbn in I|-*;tauto. }
pose proof(creation_result_slots c t parent prev r Mc Fr Stc Low Room Bc Tail Flow)as Slots.
rewrite(spendable_cells c t parent)by(intros i I;apply Slots;cbn in I|-*;tauto);exact Pay.
Qed.

Lemma scratch_order_up a b gs:a<=b ->scratch_order a gs ->scratch_order b gs.
Proof. intros Le(fp & sp & F & T & A & B);exists fp,sp;split;[exact F|split;[exact T|lia]]. Qed.
End Qz329b.

Module Qz329c.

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
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.

Import Qz1372 Qz2541 Qz27fd Qz27fc Qz2806 Qz2548 Qz25a9 Qz1279 Qz1ea2 Qzd4 Qzd2 Qz3 Qz2049 Qz2045 Qz492 Qz17c Qz60f Qz1 Qz1884 Qz11f8 Qz1369 Qz1367 Qz135f Qz1273 Qz1366 Qz1591 Qz131b Qz467 Qz3e4 Qz325 Qz2048 Qz148 Qz2044 Qz2b4 Qz2b2 Qzf2 Qz4a Qzde Qz8c Qz3d1 Qz8b1 Qz2dd Qz23 Qz378 Qz2039 Qz15a3 Qz473 Qzf46 Qz18 Qz186f Qz204f Qz487 Qz2e5 Qze6f Qz329b Qz3299 Qz24b3 Qz2f70 Qz135a Qz1350 Qz136c Qz2ac Qz135e Qz1b6b Qz3d2 Qz1353 Qze93 Qz1351 Qz81 Qz54 Qz2feb Qz6f5 Qz1b3e Qz71b Qz1b6c Qz1d0 Qz1681 Qz5 Qz6ba Qz1368 Qz105 Qz1010 Qz1e Qz3b9 Qz3c3 Qz1b1c Qz486 Qz238b Qz159 Qz1c7 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=Qz1e.entry_call.
Lemma packet_deletion_origin {F}(start:state 64 F)parent hp:
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
(forall entry,reached incorporate_success_call start (Seq log_while log_loop_tail) entry ->
forall a,outside_refund parent a ->memory entry a=memory start a) ->
let dst:=load_table(memory start)parent 136 in
owned_merge_log start parent (deletion_log_cells start dst parent) ->
forall keys nodes ord cap size stride,deletion_ready start dst keys nodes ord cap size stride ->
scratch_table_order dst keys nodes ord parent stride cap ->
forall caller,reached incorporate_success_call start deletion_call caller ->
memory caller (parent+n2w 136)%w=memory start (parent+n2w 136)%w /\
(forall a,bounded_deletion_cell start dst a ->memory caller a=memory start a).
Proof.
intros M Fr Ev Hp Lim Pre dst Own keys nodes ord cap size stride R Order caller Call.
set(P:=deletion_log_cells start dst parent).
destruct(deletion_loop_origin start caller (proj1 M) Call)as(entry & mid & At & Loop & Store).
pose proof(Pre entry At)as Before.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as AL.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Loop))as AT.
pose proof Fr as(Parent & Roof & _);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n parent)in Parent.
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
pose proof(deletion_log_band start parent hp dst keys nodes ord cap size stride Hp R Order)as Band.
change(w2n heap_limit)with scratchStart in Lim.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Low:forall a,bounded_deletion_cell start dst a ->w2n a<w2n parent).
{ intros a B;destruct(Band a B)as[H|H];lia. }
assert(Owned:owned_merge_log entry parent P)by exact(repayment_keeps_owned_log start entry parent P Fr Before Own).
assert(Bp:forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a [->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Band a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(returned_scratch_traversal start entry mid parent hp P M Fr Ev Hp ltac:(change(w2n hp<=w2n heap_limit);exact Lim) Bp
ltac:(left;reflexivity) AL Owned Loop)as(_ & Keep).
assert(Out:forall a,P a ->outside_refund parent a).
{ intros a A i I E;cbn in I;
assert(Ei:w2n a=w2n parent+i)by(rewrite E,Off by(intuition lia);reflexivity).
destruct A as[->|[->|B]];[rewrite Off in Ei by lia;intuition lia|rewrite Off in Ei by lia;intuition lia|].
pose proof(Low a B);lia. }
destruct deletion_checks as(_ & _ & _ & _ & Check & _).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check AT)) Ev)as Emid.
pose proof(sum_store_frame _ _ _ _ _ _ (gas_address_eval mid _ parent 96 Emid) Store)as Cell.
assert(All:forall a,P a ->memory caller a=memory start a).
{ intros a A;rewrite Cell,Keep,Before;try reflexivity;try exact A;try exact(Out a A).
destruct A as[->|[->|B]].
- intro E;apply(f_equal (@w2n 64))in E;rewrite !Off in E by lia;lia.
- intro E;apply(f_equal (@w2n 64))in E;rewrite !Off in E by lia;lia.
- pose proof(Low a B);intro E;rewrite E,Off in H by lia;lia. }
split;[apply All;right;left;reflexivity|].
intros a A;apply All;now right;right.
Qed.

(* The parent's packet keeps its deletion table below the record, so the
   merge union never writes one of the paid fields. No catalog is needed. *)
Theorem packet_union_paid {F}(u:state 64 F) child parent:
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->active_child u parent ->has_word u(strlit "child")child ->
owned_packet u parent ->repayment_union_sites u(paid_slots parent).
Proof.
intros Mu Fr Above Act Ch Own0.
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
pose proof Own0 as(tab & kk & nn & oo & cc & sz & st & Htab & R0 & _).
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold gas_cell in Htab;now rewrite Htab).
destruct(ready_heap u tab kk nn oo cc sz st R0)as(hp & Ptr & Limit).
destruct(owned_packet_parts u u parent Own0 eq_refl eq_refl (fun _ A=>A))as(Own & keys & nodes & ord & cap & size & stride & R & Order).
intros en dst src At D S;right;left.
destruct(deletion_destination u en parent dst(proj1 Mu)Act At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(refund_obligation2 u parent child Mu Act Ch Above Fr)
Own keys nodes ord cap size stride R Order caller Call)as(Field & Keep).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite <-Etab;unfold load_table;now rewrite Field).
rewrite E in D |- *;rewrite Etab in R,Order,Keep.
destruct(reached_success_cursor u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop & Ptr' & Lo & Hi).
assert(Re:deletion_ready en tab keys nodes ord cap size stride).
{ refine(bounded_deletion_frame u en tab keys nodes ord cap size stride R(reached_domain _ _ _ _ At)_ _).
- intros low(h & H & B & _);unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
apply(setters_from_preservation en tab _ (fun a=>False \/w2n parent<=w2n a)).
- intros a A;right;destruct A as[->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- refine(deletion_setters_banded en tab keys nodes ord cap size stride parent(fun _=>False)(path_mapped _ _ _ _ Mu At)D Re Order _ _).
+ intros a [].
+ intros x key val _ _ _ _ a [].
Qed.

Theorem packet_finish_debit_heads input ctxt s0 k lower(en z:St) rv child rec parent prev tail:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->
lower<=clock z ->reached root start Qz325.finish_body en ->
finish_entry_facts en child rec parent prev ->
(forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell en parent 16 /\gas_cell mid parent 232=gas_cell en parent 232 /\gas_cell mid parent 8=gas_cell en parent 8) ->
(forall x,lreach(function_body guestFn_finish_child)en incorporate_success_call x ->
(exists args body ls rt,Qz81.entry_call x(strlit "incorporate_child_on_success")args body ls rt) ->
active_child x parent ->has_word x(strlit "child")child ->owned_packet x parent) ->
gas_cell en rec 8=panSem.Word prev ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
scratch_order(w2n(rec+n2w 8)%w)(globals en) ->
current_chain en child rec tail ->separated_records child rec tail ->
evaluate(Qz325.finish_body,en)=(Some(panSem.Return rv),z) ->
spendable z parent<=spendable en parent+spendable en child.
Proof.
intros D start Layout Low Reach EF Cr8 Union P8 Rlo Rch Ord Chain Geo Run.
destruct EF as(rd & cp & hp & ew & base & sp & cap & fp & H0 & M & Ev & Cur & Mr & _ & Fc & Fr & Gapc & Gap & Lowp & Placed & _ & _ & _ & Hp & Hi & Emp & B8 & B16 & B232 & Room1 & Room2 & _ & Apart & _ & Susp & (fp' & Fp' & Blo & Blen & Bend) & Fm & Fpl & _ & _ & Merge & _ & _ & MergeV & Roll & RollC & Logs).
pose proof Fr as(FrL & Roof & _);change(w2n parent+280<=2965299200)in Roof.
pose proof Fc as(FcL & RoofC & _);change(w2n child+280<=2965299200)in RoofC.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Ahead:w2n child+280<=w2n parent)by lia.
assert(Flow:(exists v,panSem.Return rv=panSem.Return v) \/exists exn,panSem.Return rv=Exception(strlit "EvmErr")exn)by(left;exists rv;reflexivity).
assert(Bank:return_bank en parent prev).
{ split.
- unfold parent_push_fits,cell_nat;rewrite B16,B232;exact(conj Room1 Room2).
- intros b c Hb Hc;rewrite B8 in Hb;injection Hb as <-;rewrite B232 in Hc;injection Hc as <-;exact Apart. }
assert(P216:gas_cell en parent 216=panSem.Word(n2w 0))by exact(proj1 Susp).
destruct(gas_cell en rec 16)as[kind]eqn:P16;destruct(gas_cell en rec 40)as[msg]eqn:P40.
assert(Link:frame_link en rec parent prev kind msg)by exact(conj Mr(conj P8(conj P16 P40))).
assert(LogOf:forall x a,lreach(function_body guestFn_finish_child)en incorporate_success_call x ->
evaluate(incorporate_success_call,x)=(None,a) ->owned_merge_log x parent(incorp_watch parent prev)).
{ intros x a L E;destruct(merge_entry x a E)as(args & body & ls & rt & Enter).
exact(proj1(Logs x args body ls rt L Enter)). }
destruct(classic(kind=n2w 2))as[->|NC].
2:{
destruct(message_parent_saved_words en z child rec parent prev kind msg (panSem.Return rv) ltac:(discriminate) Cur Ev Link NC Run)
as(u & last & At & Eu & Cu & Chu & Ku & _ & Frame & Dispatch & End & Code & Dom & _ & _ & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
pose proof(f_equal (@memory _ _)Frame)as Mem;change(memory u=memory en)in Mem.
pose proof(f_equal (@globals _ _)Frame)as Gl;change(globals u=globals(switch_parent en parent prev))in Gl.
assert(Ready:return_ready u parent prev).
{ split;[split;[exact Eu|split;[exact Cu|split]]|split;[|split]].
- exists ew;exact(pop_switched_empty en u parent prev ew Frame Emp).
- change(placed_stack(state_frame u)parent);rewrite Frame.
destruct Placed as(b1 & s1 & c1 & f1 & t1 & Rest);exists b1,s1,c1,f1,t1;exact Rest.
- refine(return_bank_frame en u parent prev _ Bank);intros i _;unfold gas_cell;rewrite Mem;reflexivity.
- unfold gas_cell;rewrite Mem;exact P216.
- exists hp;split;[unfold heap_ptr_at;rewrite Gl;exact Hp|exact Hi]. }
assert(Rollu:rollback_ready u child)by exact(rollback_ready_frame en u child Mem(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame)Roll).
assert(Lu:lreach(function_body guestFn_finish_child)en finish_dispatch u)by exact(finish_lexical en u _ (proj1 M) At (proj1(proj2 return_marks))).
assert(Pu:forall p,spendable u p=spendable en p)by(intro p;unfold spendable,cell_nat,gas_cell;rewrite Mem;reflexivity).
set(Credit:=fun y:St=>spendable y parent<=spendable en parent+spendable en child).
change(Credit(state_frame z));rewrite <-End;change(Credit last).
refine(meter_message_dispatch parent prev Gap Credit _ Qz325.finish_body en u last kind _ Mu Ku NC At Fr Eu ltac:(lia) _ Flow Dispatch).
{ intros x y Same;unfold Credit,spendable,cell_nat;rewrite !Same by(cbn;tauto);auto. }
intros p v o Which J Arm Ok.
assert(Both:spendable v parent<=spendable u parent+spendable u child /\
forall i,List.In i [24;32;40] ->gas_cell v parent i=gas_cell u parent i).
{ destruct Which as[->| ->].
- exact(failed_arm_debit u v child parent prev o Mu Chu Fc Fr Ahead Ready Rollu Arm Ok).
- assert(Ju:reached Qz325.finish_body en incorporate_success_call u)by exact(reached_child _ _ _ _ _ _ J(seq_left_run _ _ _)).
pose proof(finish_lexical en u _ (proj1 M) Ju (proj1 return_marks))as Lx.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Mc & _).
refine(returned_arm_debit u v child parent prev(incorp_watch parent prev) o Mu Chu Fr Ahead Ready _ Arm Ok).
split;[exact(LogOf u c Lx Mc)|split;[exact(packet_union_paid u child parent Mu Fr Ahead Eu Chu(Union u Lx(merge_entry u c Mc)Eu Chu))|intros a Ra;exact(Merge u a Lu Mem Ra)]]. }
destruct Both as(Pay & Buf);split;[unfold Credit;rewrite !Pu in Pay;exact Pay|].
intros ->.
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(frame_slot_sound key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Arm Mu).
assert(Av:active_child v parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(p,u)(proj1 Mu)
ltac:(destruct Which as[->| ->];vm_compute;reflexivity) _ _ Arm);exact Eu. }
rewrite Fm in Fp';injection Fp' as <-.
assert(Cells:forall i,List.In i [24;32;40] ->memory v(parent+n2w i)%w=memory en(parent+n2w i)%w)
by(intros i I;pose proof(Buf i I)as Q;unfold gas_cell in Q;rewrite Mem in Q;exact Q).
refine(arm_exit_copy_range v parent prev(load_table(memory en)rec 80)(load_table(memory en)rec 72) Mv Fr Av _ _ _ _).
- unfold Qz1b6c.buffer_below_rec,load_table;rewrite !Cells by(cbn;tauto).
exact(conj Blo(conj Blen(N.le_trans _ _ _ Bend Fpl))).
- unfold has_word;rewrite Words by auto;exact Size.
- unfold has_word;rewrite Words by auto;exact Off.
- destruct Susp as(_ & _ & [Z|Fit]);[left;exact Z|right;right].
unfold load_table in Fit|-*;rewrite Cells by(cbn;tauto);exact Fit. }
destruct(creation_cut en z child rec parent prev msg _ (proj1 M) Flow Cur Ev Link Run)
as(sn & mid & Path & Eq & K & Ch & Msg & Body & Resume).
assert(Nm:FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev"))by(unfold has_word in Ch;rewrite Ch,Ev;reflexivity).
pose proof(finish_lexical en sn _ (proj1 M) Path (proj2(proj2 return_marks)))as Lsn.
pose proof(N.le_trans _ _ _ Low (reached_subrun_clock _ _ _ _ _ _ _ _ Path Run Body))as Time.
pose proof(f_equal (@memory _ _)Eq)as MemS;change(memory sn=memory en)in MemS.
pose proof(f_equal (@globals _ _)Eq)as GlS;change(globals sn=globals en)in GlS.
assert(OrdR:w2n(rec+n2w 8)%w=w2n rec+8)by(rewrite frame_slot_offset by lia;reflexivity).
assert(Keep:forall a,w2n rec+8<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory en a).
{ intros a Up Out;rewrite<-MemS.
exact(proj1(proj2(creation_kept_from_heads input ctxt s0 k lower en sn mid child rec D Layout Reach Ev Cur Rlo Fc
Path Eq Ch K Body Time))a ltac:(lia) Out). }
assert(KeepP:forall i,i<=280 ->gas_cell mid parent i=gas_cell en parent i).
{ intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia. }
assert(Paid:spendable mid child<=spendable en child).
{ replace(spendable en child)with(spendable sn child)by(unfold spendable,cell_nat,gas_cell;rewrite MemS;reflexivity).
exact(proj2(proj2(creation_kept_from_heads input ctxt s0 k lower en sn mid child rec D Layout Reach Ev Cur Rlo Fc
Path Eq Ch K Body Time))). }
assert(PaidP:spendable mid parent=spendable en parent)by(apply spendable_cells;intros i I;apply KeepP;cbn in I;lia).
destruct(Cr8 sn mid Lsn Eq Nm Body)as(PlM & _ & (hm & Hm & Him) & _).
pose proof(RollC sn mid Lsn Eq Body)as RollM.
assert(Slot:gas_cell mid rec 8=panSem.Word prev)by(rewrite<-P8;unfold gas_cell;apply Keep;rewrite OrdR;lia).
destruct(Resume Slot)as(u & last & At & Eu & Cu & Chu & Ku & _ & Frame & Dispatch & End & _).
pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof(path_mapped _ _ _ _ M Path)as Msn.
pose proof(f_equal (@memory _ _)Frame)as Mem;change(memory u=memory mid)in Mem.
pose proof(f_equal (@globals _ _)Frame)as Gl;change(globals u=globals(switch_parent mid parent prev))in Gl.
assert(EmpM:FLOOKUP(globals mid)(strlit "evm_empty")=Some(ValWord ew)).
{ etransitivity;[exact(run_keeps_key _ _ empty_key_call_graph(creation_finish_prefix,sn)(proj1 Msn)ltac:(vm_compute;reflexivity) _ _ Body)|cbn[snd];rewrite GlS;exact Emp]. }
pose proof(pop_switched_empty mid u parent prev ew Frame EmpM)as Emu.
assert(Stacku:startup_stack u parent prev).
{ split;[exact Eu|split;[exact Cu|split;[exists ew;exact Emu|]]].
change(placed_stack(state_frame u)parent);rewrite Frame.
destruct PlM as(b1 & s1 & c1 & f1 & t1 & Rest);exists b1,s1,c1,f1,t1;exact Rest. }
assert(Banku:return_bank u parent prev).
{ refine(return_bank_frame en u parent prev _ Bank);intros i I;unfold gas_cell;rewrite Mem;apply KeepP;cbn in I;lia. }
assert(Hu:heap_ptr_at u hm)by(unfold heap_ptr_at;rewrite Gl;exact Hm).
assert(Lu:lreach(function_body guestFn_finish_child)en finish_dispatch u)by exact(finish_lexical en u _ (proj1 M) At (proj1(proj2 return_marks))).
set(Credit:=fun y:St=>spendable y parent<=spendable mid parent+spendable mid child).
assert(KeepCredit:forall x y:St,(forall i,List.In i [32;64;192] ->gas_cell y parent i=gas_cell x parent i) ->Credit x ->Credit y)
by(intros x y Same;unfold Credit,spendable,cell_nat;rewrite !Same by(cbn;tauto);auto).
enough(Fin:Credit last).
{ change(spendable(state_frame z)parent<=spendable en parent+spendable en child);rewrite<-End.
change(spendable last parent<=spendable en parent+spendable en child);unfold Credit in Fin;lia. }
assert(Pu:forall x:St,state_frame x=state_frame u ->forall p,spendable x p=spendable mid p).
{ intros x Sx p;pose proof(f_equal (@memory _ _)Sx)as Mx;change(memory x=memory u)in Mx.
unfold spendable,cell_nat,gas_cell;rewrite Mx,Mem;reflexivity. }
destruct(classic(gas_cell u child 160=panSem.Word(n2w 0)))as[Flag|Flag].
- refine(meter_created parent prev Gap Credit KeepCredit u last child ew _ Mu Ku Chu Emu Flag Fr Eu _ Flow Dispatch).
intros y o Test Arm Ok;set(x:=set_var(strlit "empty")(ValWord ew)u)in *.
pose proof(finish_lexical en x _ (proj1 M) (created_merge_site _ _ _ _ At Ku Emu Test) (proj1 return_marks))as Lx.
destruct(cleanup_step_then incorporate_success_call create_success_tail x y o ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu)
ltac:(rewrite<-create_success_structure;exact Arm) Ok)as(c & Mc & _).
assert(Cx:has_word x(strlit "child")child)by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Chu).
unfold Credit;rewrite<-!(Pu x eq_refl).
exact(created_arm_pay x y child parent prev hm(incorp_watch parent prev) o Mu Cx Fr Ahead Lowp Gap Stacku Banku Hu Him
(LogOf x c Lx Mc)(packet_union_paid x child parent Mu Fr Ahead(proj1 Stacku)Cx(Union x Lx(merge_entry x c Mc)(proj1 Stacku)Cx))(fun a Ra=>MergeV u(ValWord ew)a Lu Ra) Arm Ok).
- refine(meter_failed_creation parent prev Gap Credit KeepCredit u last child ew _ Mu Ku Chu Emu Flag Fr Eu _ Flow Dispatch).
intros x y o Same Chx Arm Ok.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Same;exact Mu).
assert(Rx:return_ready x parent prev).
{ split;[change(startup_stack(state_frame x)parent prev);rewrite Same;exact Stacku|split;[change(return_bank(state_frame x)parent prev);rewrite Same;exact Banku|split]].
- change(gas_cell(state_frame x)parent 216=panSem.Word(n2w 0));rewrite Same.
change(gas_cell u parent 216=panSem.Word(n2w 0));unfold gas_cell;rewrite Mem;transitivity(gas_cell en parent 216);[apply KeepP;lia|exact P216].
- exists hm;split;[change(heap_ptr_at(state_frame x)hm);rewrite Same;exact Hu|exact Him]. }
assert(Rol:rollback_ready x child).
{ pose proof(eq_trans Same Frame)as All.
exact(rollback_ready_frame mid x child(f_equal (@memory _ _)All)(f_equal (@memaddrs _ _)All)(f_equal (@be _ _)All)RollM). }
unfold Credit;rewrite<-!(Pu x Same).
exact(proj1(failed_arm_debit x y child parent prev o Mx Chx Fc Fr Ahead Rx Rol Arm Ok)).
Qed.
End Qz329c.

Module Qz329d.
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
Import Qz1b6b Qz135b Qz1350 Qz135a Qz18c6 Qz18c8 Qz486 Qz378 Qzde Qzd4 Qz8b1 Qz18 Qz1 Qz2b2 Qz159 Qz4f Qz6f5 Qz134d.
Open Scope N_scope.
Local Opaque evaluate.

(* A populated incorporate_child_on_success keeps the parent fields: its writers are the refund slots, the parent's
   owned log vector (below the parent) and the union setters, which miss the protected fields by repayment_union_sites. *)
Definition field_cells(parent:word 64):footprint:=fun a=>(exists i,List.In i success_parent_fields /\a=(parent+n2w i)%w) \/a=(parent+n2w 88)%w.
Lemma owned_log_weaken {F}(s:state 64 F) parent(P Q:footprint):(forall a,P a ->Q a) ->owned_merge_log s parent Q ->owned_merge_log s parent P.
Proof.
intros W(l & data & count & cap & A & B & C & D & E & G & H & Dis);exists l,data,count,cap.
refine(conj A(conj B(conj C(conj D(conj E(conj G(conj H _))))))).
intros a Pa;exact(Dis a(W a Pa)).
Qed.
Lemma field_cells_above parent a:frame_record parent ->field_cells parent a ->w2n parent<=w2n a.
Proof.
intros Fr[(i & I & ->)| ->];[rewrite(frame_offset parent i Fr(field_small i I));lia|rewrite(frame_offset parent 88 Fr ltac:(lia));lia].
Qed.
Lemma field_cells_away parent a:frame_record parent ->field_cells parent a ->outside_refund parent a /\a<>(parent+n2w 96)%w.
Proof.
intros Fr H;assert(Off:exists i,a=(parent+n2w i)%w /\List.In i(88::success_parent_fields)).
{ destruct H as[(i & I & ->)| ->];[exists i;split;[reflexivity|right;exact I]|exists 88;split;[reflexivity|left;reflexivity]]. }
destruct Off as(i & -> & I);assert(Small:i<=280)by(unfold success_parent_fields in I;cbn in I;lia).
split;[intros j J;apply field_apart;[exact Fr|exact Small|cbn in J;lia|unfold success_parent_fields in I;cbn in I,J;lia]|].
apply field_apart;[exact Fr|exact Small|lia|unfold success_parent_fields in I;cbn in I;lia].
Qed.
End Qz329d.

Module Qz329e.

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
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.

Import Qz1372 Qz2541 Qz27fd Qz27fc Qz2806 Qz2548 Qz25a9 Qz1279 Qz1ea2 Qzd4 Qzd2 Qz3 Qz2049 Qz2045 Qz492 Qz17c Qz60f Qz1 Qz1884 Qz11f8 Qz1369 Qz1367 Qz135f Qz1273 Qz1366 Qz1591 Qz131b Qz467 Qz3e4 Qz325 Qz2048 Qz148 Qz2044 Qz2b4 Qz2b2 Qzf2 Qz4a Qzde Qz8c Qz3d1 Qz8b1 Qz2dd Qz23 Qz378 Qz2039 Qz15a3 Qz473 Qzf46 Qz18 Qz186f Qz204f Qz487 Qz2e5 Qze6f Qz329b Qz3299 Qz24b3 Qz2f70 Qz135a Qz1350 Qz136c Qz2ac Qz135e Qz1b6b Qz3d2 Qz1353 Qze93 Qz1351 Qz81 Qz54 Qz2feb Qz6f5 Qz1b3e Qz71b Qz1b6c Qz1d0 Qz1681 Qz5 Qz6ba Qz1368 Qz105 Qz1010 Qz1e Qz3b9 Qz3c3 Qz1b1c Qz486 Qz238b Qz159 Qz1c7 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import Qz329c Qz1376 Qz136f Qz6c0 Qz329d Qz135b Qz134d Qz6ba Qz134e Qz1044 Qz3ab Qz188b Qz188f Qz2028.
Definition cleanup_band (parent prev a:word 64):Prop:=
scratchStart<=w2n a /\(w2n a+8<=w2n prev+104 \/w2n parent<=w2n a).

Lemma cleanup_log_band {F}(u:state 64 F) parent prev:
frame_record parent ->full_packet u parent prev ->owned_merge_log u parent(cleanup_band parent prev).
Proof.
intros(_ & Roof & _)(tab & keys & nodes & ord & cap & size & stride & Htab & R & Order & Own & Rb & Log & Clear).
destruct Own as(l & data & n & c & Pub & Words & Floor & Head & Pos & Fit & Top & Apart).
exists l,data,n,c;repeat(split;[assumption|]).
pose proof(Log l Pub)as L.
destruct Order as(O1 & O2 & O3 & O4 & O5).
change(w2n parent+280<=2965299200)in Roof.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
destruct Words as(Data & Count & Cap).
destruct(Clear l data c Pub Data Cap ltac:(lia))as(Scratch & Heap).
intros a (Hi & Space)[(i & I & ->)|(Base & End)].
- assert(i<=16)by(cbn in I;intuition lia).
rewrite frame_slot_offset in Space by lia;lia.
- destruct(N.lt_ge_cases (w2n data) scratchStart)as[H|H];[|specialize(Scratch H);lia].
destruct(Heap H (c-1) ltac:(lia))as((hp & Ptr & Bound) & _).
change(w2n heap_limit)with scratchStart in Bound;lia.
Qed.

Theorem cleanup_union_band {F}(u:state 64 F) child parent prev:
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->active_child u parent ->has_word u(strlit "child")child ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
pair_packet u parent prev ->repayment_union_sites u(cleanup_band parent prev).
Proof.
intros Mu Fr Above Act Ch Low Gap(tab & keys & nodes & ord & cap & size & stride & Htab & R & Order & Own & Rb & _).
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold gas_cell in Htab;now rewrite Htab).
destruct(ready_heap u tab keys nodes ord cap size stride R)as(hp & Ptr & Limit).
rewrite <-Etab in Own,R,Order.
intros en dst src At D S;right;right;right.
destruct(deletion_destination u en parent dst(proj1 Mu)Act At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(refund_obligation2 u parent child Mu Act Ch Above Fr)
Own keys nodes ord cap size stride R Order caller Call)as(Field & Keep).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite <-Etab;unfold load_table;now rewrite Field).
rewrite E in D |- *;rewrite Etab in R,Order,Keep.
destruct(reached_success_cursor u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop & Ptr' & Lo & Hi).
assert(Re:deletion_ready en tab keys nodes ord cap size stride).
{ refine(bounded_deletion_frame u en tab keys nodes ord cap size stride R(reached_domain _ _ _ _ At)_ _).
- intros low(h & H & B & _);unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists keys,nodes,ord,cap,size,stride;split;[exact Re|].
intros a (W1 & W2).
destruct Order as(O1 & O2 & O3 & O4 & O5).
split;[exact W1|unfold table_apart,seg_apart;repeat split;lia].
Qed.

Lemma cleanup_incorp_band parent prev a:frame_record parent ->scratchStart<=w2n prev ->
w2n prev+104<=w2n parent ->incorp_watch parent prev a ->cleanup_band parent prev a.
Proof.
intros Fr Lo Gap A.
pose proof Fr as(Pf & Hi & _);change(w2n parent+280<=2965299200)in Hi.
unfold cleanup_band;destruct A as[[([(i & Small & ->)|Up] & _)|(i & I & ->)]| ->].
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- lia.
- assert(i<=232)by(cbn in I;intuition lia);rewrite(frame_offset parent i Fr ltac:(lia));lia.
- rewrite(frame_offset parent 88 Fr ltac:(lia));lia.
Qed.

Theorem cleanup_incorporation {F}(u:state 64 F) child parent prev:
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->active_child u parent ->has_word u(strlit "child")child ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->full_packet u parent prev ->
owned_merge_log u parent(incorp_watch parent prev) /\repayment_union_sites u(incorp_watch parent prev) /\
(forall t,evaluate(incorporate_success_call,u)=(None,t) ->parent_fields u t parent).
Proof.
intros Mu Fr Above Act Ch Low Gap Pack.
pose proof(cleanup_log_band u parent prev Fr Pack)as Own.
pose proof(cleanup_union_band u child parent prev Mu Fr Above Act Ch Low Gap(full_pair u parent prev Pack))as Union.
pose proof(fun a=>cleanup_incorp_band parent prev a Fr Low Gap)as Sub.
split;[exact(owned_log_weaken u parent _ _ Sub Own)|split;[exact(repayment_union_mono u _ _ Sub Union)|]].
assert(Field:forall a,field_cells parent a ->cleanup_band parent prev a).
{ intros a A;pose proof(field_cells_above parent a Fr A);unfold cleanup_band;lia. }
destruct Pack as(tab & kk & nn & oo & cc & sz & st & _ & R & _).
destruct(ready_heap u tab kk nn oo cc sz st R)as(hp & Hp & Hi).
intros t Run i I;unfold gas_cell.
exact(success_call_owned_log_frame u t parent child hp(field_cells parent) Mu Fr Above Act Ch Hp Hi
(fun a H=>or_intror(field_cells_above parent a Fr H))(or_intror eq_refl)(fun a=>field_cells_away parent a Fr)
(owned_log_weaken u parent _ _ Field Own)(repayment_union_mono u _ _ Field Union) Run
_(or_introl(ex_intro _ i(conj I eq_refl)))).
Qed.
End Qz329e.

Module Qz329f.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e9e Qz1b6b Qz1e9f Qz1ea0 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz2b4 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd4 Qzd2 Qzde Qz8b1 Qz31e Qze6f Qze6b Qz18 Qze93 Qz2c2 Qz159 Qz5 Qz3 Qz81 Qz2dd Qz1 Qz2ac Qze3 Qz1c5 Qz6f5 Qz12c1.
Open Scope N_scope.
Import Qz1ea1 Qzef6 Qz1336 Qz131a Qzf4e Qz1338 Qz486 Qz8f Qzc Qz10 Qzebc Qzc08 Qze9a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* A dispatch follows the creation prefix and two global assignments. *)
Import SourceSemantics.
Import HostMemory.
Import Qz1ea2 Qz2926 Qz12a6 Qz2f2 Qz329e Qz2037 Qz1376 Qz136f Qz4a Qzde Qz8b1 Qz134c Qz18 Qz1e Qz23 Qz81 Qz5 Qz325 Qz4f Qz1350 Qz135a Qz2039 Qz54 Qz450 Qz31e Qze3.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma cleanup_dispatch_run {F}(e ds:state 64 F):lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
exists sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn /\state_frame sn=state_frame e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\
FLOOKUP(globals ds)(strlit "heap_ptr")=FLOOKUP(globals mid)(strlit "heap_ptr") /\memory ds=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)).
Proof.
intros R.
pose proof(Qz1010.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec);destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "parent") creation_finish_prefix eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid)=>exists sn,mid end.
split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[|split;[now rewrite Mrec,Mev|]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- repeat match goal with
| H:evaluate(Assign Global _ _,_)=(None,_)|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H
| H:context[match eval ?s ?e with _=>_ end] |- _ =>destruct(eval s e)in H;try discriminate H
| H:context[if ?b then _ else _] |- _ =>destruct b in H;try discriminate H
end.
injection SetRec as <-;injection SetEv as <-;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros rec parent Cur Word.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.
Lemma cleanup_dispatch_heap input ctxt s0 k (fin ds:T):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start Qz325.finish_body fin ->
lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
exists hp,heap_ptr_at ds hp /\aligned 3 hp /\w2n hp<=w2n heap_limit.
Proof.
intros D start Hit Site.
destruct(cleanup_dispatch_run fin ds Site)as(sn & mid & Lsn & _ & _ & Run & Key & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct creation_rest_heap_checks as(Writers & Init & First & Entry & Main & Obs).
pose proof(reached_trans _ _ _ _ _ _ Hit(lreach_reached _ _ _ _(creation_rest_reach fin sn mid Lsn Run)))as At.
destruct(source_heap_region start mid creation_rest_observer creation_rest M(declaration_base _ _ _ D) Writers Init Entry Main First Obs At)
as(hp & H & _ & Bound & Al).
exists hp;exact(conj(eq_trans Key H)(conj Al Bound)).
Qed.

Definition dispatch_full (fin:T) parent prev:=
forall ds,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->full_packet ds parent prev.

Theorem cleanup_merge_callbacks input ctxt s0 k (fin:T) child rec parent prev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start Qz325.finish_body fin ->
active_child fin child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell fin rec 0=panSem.Word parent ->frame_record parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->dispatch_full fin parent prev ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) /\
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) /\
(forall x args body ls rt,lreach(function_body guestFn_finish_child)fin incorporate_success_call x ->
Qz81.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
owned_merge_log(set_locals ls(dec_clock x))parent(incorp_watch parent prev) /\repayment_union_sites x(incorp_watch parent prev)).
Proof.
intros D start At Ev Cur Word Fr Gap Low Below Packs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mf.
assert(Sites:forall ds,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
forall u,state_frame u=state_frame ds ->has_word u(strlit "child")child ->
owned_merge_log u parent(incorp_watch parent prev) /\repayment_union_sites u(incorp_watch parent prev) /\
(forall t,evaluate(incorporate_success_call,u)=(None,t) ->parent_fields u t parent)).
{ intros ds Site u Eq Ch.
destruct(dispatch_run fin ds Site)as(_ & _ & _ & _ & _ & _ & _ & _ & Switch).
pose proof(path_mapped _ _ _ _ Mf(lreach_reached _ _ _ _ Site))as Md.
refine(cleanup_incorporation u child parent prev _ Fr Gap _ Ch Low Below _).
- change(mapped(state_frame u));now rewrite Eq.
- change(active_child(state_frame u)parent);rewrite Eq;exact(Switch rec parent Cur Word).
- change(full_packet(state_frame u)parent prev);rewrite Eq;exact(Packs ds Site). }
assert(Child:forall ds,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->has_word ds(strlit "child")child)
by(intros ds R;exact(eq_trans(dispatch_child fin ds R)Ev)).
assert(Empty:forall ds v,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
has_word(set_var(strlit "empty")v ds)(strlit "child")child).
{ intros ds v R;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Child ds R). }
split;[|split].
- intros ds a Site _ Run.
split;[exact(proj2(proj2(Sites ds Site ds eq_refl (Child ds Site)))a Run)|].
destruct(cleanup_dispatch_heap input ctxt s0 k fin ds D At Site)as(hp & Ptr & Al & Cap).
destruct(success_heap_growth ds a hp (path_mapped _ _ _ _ Mf(lreach_reached _ _ _ _ Site)) Ptr Al Cap Run)as(stop & H & _ & _ & Hi).
exists stop;exact(conj H Hi).
- intros ds v a Site Run.
exact(proj2(proj2(Sites ds Site (set_var(strlit "empty")v ds) eq_refl (Empty ds v Site)))a Run).
- intros x args body ls rt R Enter.
assert(Here:calls_here incorporate_success_call(strlit "incorporate_child_on_success")[Var Local(strlit "child")])by(split;reflexivity).
destruct(finish_incorporate_message_reach fin x _ _ R Here)as[Creation|(ds & Site & _ & _ & _ & -> & _)].
+ destruct(finish_incorporate_creation fin x _ _ R Here Creation)as(sn & mid & ds & v & _ & _ & _ & _ & Site & _ & _ & _ & -> & _).
destruct(Sites ds Site (set_var(strlit "empty")v ds) eq_refl (Empty ds v Site))as(Log & Union & _).
exact(conj Log Union).
+ destruct(Sites ds Site ds eq_refl(Child ds Site))as(Log & Union & _);exact(conj Log Union).
Qed.
End Qz329f.

Module Qz32a0.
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
Import Qz1bcd Qz1011.
Import Qz1010 Qz1bcc Qz101e Qz148 Qzd4 Qz31e Qz5 Qz3 Qz1.
Import Qz2054 Qz1b3d Qz8b1 Qz54 Qz81.
Import extra.
Import Qz182f Qz233a Qz2349.
Import Qz2339.
Import Qz1e9e Qz467 Qz2b2 Qz2dd Qzd2 Qz8c Qz5 Qz8f Qzf0 Qz46d Qz1ea2 Qz494 Qzf51 Qz136c Qz136f Qz3ab Qz184b Qz1376 Qz4f Qz4a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The successful merge is entered under a zero child error word, on the frame
   the creation prefix leaves, with only the two parent switches in between. *)
Lemma merge_flag_ne {F}(s:state 64 F) child w:
has_word s(strlit "child")child ->
eval s(Cmp asm.NotEqual(child_gas_load 160)(panLang.Const(n2w 0)))=Some(ValWord w) ->
negb(bool_decide(w=n2w 0))=false ->gas_cell s child 160=panSem.Word(n2w 0).
Proof.
intros Kid Test B;cbn[eval]in Test.
destruct(eval s(child_gas_load 160))as[[[err]| | ]|]eqn:Read;try discriminate Test.
change(Some(ValWord(if asm.word_cmp asm.NotEqual err(n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
cbn[asm.word_cmp]in Test;destruct(bool_decide(err=n2w 0))eqn:C in Test.
- apply bool_decide_spec in C;subst err.
exact(read_cell_word _ _ _ _ (Qz1.increment_eval s _ _ (n2w 160) Kid) Read).
- injection Test as <-;discriminate B.
Qed.

Lemma merge_assign {F} key e(s t:state 64 F):
evaluate(Assign Global key e,s)=(None,t) ->exists v,t=set_global key v s.
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]in Run;[|discriminate];destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-;now exists v|discriminate].
Qed.

Lemma merge_path {F}(e u:state 64 F) rec kind child:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 16=panSem.Word kind ->active_child e child ->
lreach(function_body guestFn_finish_child)e incorporate_success_call u ->
gas_cell u child 160=panSem.Word(n2w 0) /\
exists sn mid v w,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn /\state_frame sn=state_frame e /\
has_word sn(strlit "child")child /\evaluate(creation_finish_prefix,sn)=(None,mid) /\(kind<>n2w 2 ->mid=sn) /\
state_frame u=state_frame(set_global(strlit "cur_cont")w(set_global(strlit "ev")v mid)).
Proof.
intros Cur Tag Active R.
assert(Here:calls_here incorporate_success_call(strlit "incorporate_child_on_success")[Var Local(strlit "child")])by(split;reflexivity).
pose proof(Qz1010.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
remember incorporate_success_call as q eqn:Hq in R,Here;clear Hq.
do 11 adv P R Here.
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;unfold active_child in Active;rewrite Active in Ev0;injection Ev0 as <-.
lazymatch type of Ev2 with eval ?sn _=Some ?a =>
assert(T:a=ValWord kind)by(apply(record_value sn rec 16 kind a);[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2]) end.
subst v2.
lazymatch type of P with lreach _ _ _ ?s0=>set(sn:=s0)in * end.
assert(K:has_word sn(strlit "kind")kind /\has_word sn(strlit "child")child)
by(unfold sn,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct K as(K & Ch).
assert(Psn:lreach(function_body guestFn_finish_child)e creation_finish_prefix sn)by exact(lrs _ _ _ _ _ _ P(l_seql _ _ _)).
keepseq P R Here Create.
lazymatch type of Create with evaluate(_,_)=(None,?m)=>rename m into mid end.
keepseq P R Here SetEv. keepseq P R Here SetRec.
pose proof(frame_slot_sound(strlit "child") creation_finish_prefix eq_refl _ _ None Create Logic.I)as Km.
destruct(merge_assign _ _ _ _ SetEv)as(ve & ->);destruct(merge_assign _ _ _ _ SetRec)as(vr & ->).
lazymatch type of P with lreach _ _ _ ?s0=>set(ds:=s0)in * end.
assert(Kds:has_word ds(strlit "child")child)by(unfold has_word;change(FLOOKUP(locals mid)(strlit "child")=Some(ValWord child));rewrite Km;exact Ch).
assert(Main:gas_cell u child 160=panSem.Word(n2w 0) /\state_frame u=state_frame ds).
2:{ destruct Main as(Flag & Eq);split;[exact Flag|exists sn,mid,ve,vr].
split;[exact Psn|split;[reflexivity|split;[exact Ch|split;[exact Create|split;[|exact Eq]]]]].
intros Ne;refine(noncreation_finish_skip sn mid _ Create).
unfold has_word in K|-*;rewrite K;intros X;apply Ne;now injection X. }
clearbody ds;clear -P R Here Kds.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & _ & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0))).
- adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(k & Test2 & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rc|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
destruct(lreach_plain2 _ _ _ _ _ _ Rc)as(_ & ->);split;[|reflexivity].
refine(merge_flag_ne _ child k _ Test2 Br2).
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kds.
- destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & _ & _ & R3)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pc.
destruct(tif _ _ _ _ _ _ _ _ Pc Rl2)as[(-> & _)|(k & Test2 & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rc|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
destruct(lreach_plain2 _ _ _ _ _ _ Rc)as(_ & ->);split;[|reflexivity].
exact(merge_flag_ne _ child k Kds Test2 Br2).
Qed.

Lemma switch_floor {F}(mid u:state 64 F) v w low:
state_frame u=state_frame(set_global(strlit "cur_cont")w(set_global(strlit "ev")v mid)) ->
allocated_through low(globals mid) ->allocated_through low(globals u).
Proof.
intros Eq A;pose proof(f_equal(@globals 64 F)Eq)as G;change(globals u=(globals mid |+ (strlit "ev",v)) |+ (strlit "cur_cont",w))in G.
rewrite G;apply unrelated_heap_floor;[reflexivity|];apply unrelated_heap_floor;[reflexivity|exact A].
Qed.

(* A successful merge follows a clean epilogue, so the parent's packet at the
   head reaches the merge unless a creation prefix rewrites one of its cells. *)
Theorem merge_packet {F}(x mid ep en u:state 64 F) child rec kind parent prev:
code mid=guest_table ->state_frame mid=state_frame x ->evaluate(Qz46d.epilogue_call,mid)=(None,ep) ->
state_frame en=state_frame ep ->
(forall a,w2n heap_limit<=w2n a ->memory en a=memory x a) ->
(forall key,List.In key [strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals en)key=FLOOKUP(globals x)key) ->
active_child x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell x rec 16=panSem.Word kind ->w2n heap_limit<=w2n rec ->w2n rec+16<dimword 64 ->
w2n heap_limit<=w2n child ->w2n child+160<dimword 64 ->
lreach(function_body guestFn_finish_child)en incorporate_success_call u ->
(kind=n2w 2 ->state_frame en=state_frame x ->gas_cell x child 160=panSem.Word(n2w 0) ->
forall sn m,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
evaluate(creation_finish_prefix,sn)=(None,m) ->gas_cell m child 160=panSem.Word(n2w 0) ->
memaddrs m=memaddrs x /\(forall low,allocated_through low(globals x) ->allocated_through low(globals m)) /\
forall a,owned_packet_cell x parent a ->memory m a=memory x a) ->
(kind=n2w 2 ->forall sn m,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
evaluate(creation_finish_prefix,sn)=(None,m) ->gas_cell sn child 160<>panSem.Word(n2w 0) ->gas_cell m child 160<>panSem.Word(n2w 0)) ->
full_packet x parent prev ->full_packet u parent prev.
Proof.
intros C Mid Epi En Hi Keys Act Cur Tag Rl Rh Cl Chh R Create Failed Pk.
assert(CurE:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(ActE:active_child en child)by(unfold active_child;rewrite Keys by(cbn;tauto);exact Act).
assert(TagE:gas_cell en rec 16=panSem.Word kind)
by(unfold gas_cell;rewrite Hi by(rewrite frame_slot_offset by lia;lia);exact Tag).
destruct(merge_path en u rec kind child CurE TagE ActE R)as(Flag & sn & m & v & w & Psn & Fsn & Kid & Pre & Skip & Eq).
pose proof(f_equal(@memory 64 F)Eq)as Mu;change(memory u=memory m)in Mu.
pose proof(f_equal(@memaddrs 64 F)Eq)as Du;change(memaddrs u=memaddrs m)in Du.
assert(FlagM:gas_cell m child 160=panSem.Word(n2w 0))by(unfold gas_cell in Flag|-*;now rewrite<-Mu).
(* the flag can only be cleared by a creation that began clean *)
assert(FlagX:gas_cell x child 160=panSem.Word(n2w 0)).
{ assert(FlagS:gas_cell sn child 160=panSem.Word(n2w 0)).
{ destruct(classic(kind=n2w 2))as[Two|Other];[|now rewrite<-(Skip Other)].
destruct(classic(gas_cell sn child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact Z|exfalso;exact(Failed Two sn m Psn Fsn Pre NZ FlagM)]. }
unfold gas_cell in FlagS|-*;rewrite(f_equal(@memory 64 F)Fsn:memory sn=memory en),Hi in FlagS by(rewrite frame_slot_offset by lia;lia);exact FlagS. }
assert(Same:state_frame en=state_frame x).
{ rewrite En,<-Mid;apply(payment_clean_epilogue mid ep child C);[| |exact Epi].
- unfold active_child;rewrite(f_equal(@globals 64 F)Mid:globals mid=globals x);exact Act.
- unfold gas_cell;rewrite(f_equal(@memory 64 F)Mid:memory mid=memory x);exact FlagX. }
assert(Fx:state_frame sn=state_frame x)by(now rewrite Fsn).
assert(M:memaddrs m=memaddrs x /\(forall low,allocated_through low(globals x) ->allocated_through low(globals m)) /\
forall a,owned_packet_cell x parent a ->memory m a=memory x a).
{ destruct(classic(kind=n2w 2))as[Two|Other];[exact(Create Two Same FlagX sn m Psn Fsn Pre FlagM)|].
rewrite(Skip Other);split;[exact(f_equal(@memaddrs 64 F)Fx)|split].
- intros low;now rewrite(f_equal(@globals 64 F)Fx:globals sn=globals x).
- intros a _;exact(f_equal(fun z:state 64 F=>memory z a)Fx). }
destruct M as(D & G & W).
refine(full_packet_frame x u parent prev Pk(eq_trans Du D)_ _).
- intros low A;exact(switch_floor m u v w low Eq(G low A)).
- intros a A;rewrite Mu;exact(W a A).
Qed.
End Qz32a0.

Module Qz32a1.
Import Qz248e Qz167f.
Import Qz234c Qz229a Qz4a.
Import Qz2fd8.
Import Qz2fdc.
Import Qz44f.
Import Qz2ff8.
Import Qz2fdf Qz26ec.
Import Qz2fe7 Qz133c Qz8f2 Qzd65.
Import Qz2fcd Qz2488.
Import Qz1959 Qz86b Qz2fc5 Qz71b Qz29c6 Qz29c7 Qz4f Qz1b6b Qz3b9 Qz184b.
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
Import Qz1b6d Qz27f8 Qz2011 Qz292b Qz1f4d Qz8b7 Qzd4 Qz46c Qz2045 Qz46d Qz1e6f Qz1893 Qz1899 Qzf4a Qz167d Qz1af Qz2e2 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1376 Qz3d1 Qz8b1 Qz473 Qz1ba Qz3b8 Qzf Qz18 Qz1374 Qz2e5 Qz2ac Qz1b67 Qze93 Qz81 Qz54 Qz248c Qz2ff1 Qz2fc6 Qz2ff3 Qz2fe5 Qz2ff0 Qz2ffa Qz2ffb Qz2fc7 Qz1377 Qz5 Qz3b9 Qz1375 Qz22e7.
Import Qz1ea2 Qz467 Qz2b2 Qz629 Qz1bcd Qz1bcc Qz1010 Qz1ea1 Qz148 Qz1 Qz3e4 Qz2fe2 Qz136c Qz3ab Qz325 Qz2f73 Qzf4f Qz2339 Qz173 Qz3 Qzf2 Qz1369 Qz1279 Qz187f Qz32a0.
Import Ast.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).


Lemma prefix_fields {F}(e sn:state 64 F) rec kind message:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 16=panSem.Word kind ->gas_cell e rec 40=panSem.Word message ->
lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->
has_word sn(strlit "kind")kind /\has_word sn(strlit "msg")message.
Proof.
intros Cur Tag Field R.
pose proof(Qz1010.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E & _)|[Rl|(w & _ & _ & Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,creation_finish_prefix<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(lreach_self _ _ _ NW Rl)as ->.
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.
lazymatch type of Ev2 with eval ?s0 _=Some ?a =>
assert(T:a=ValWord kind)by(apply(record_value s0 rec 16 kind a);[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2]) end.
lazymatch type of Ev3 with eval ?s0 _=Some ?a =>
assert(T3:a=ValWord message)by(apply(record_value s0 rec 40 message a);[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3]) end.
subst v2 v3;unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- exfalso;refine(no_reach_sz _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.

(* At a live head whose child ended cleanly, the creation prefix keeps every
   cell of the suspended parent's packet: the deposit writes only registered
   tables, which the reserved chain keeps apart from the parent's arrays. *)
Theorem live_creation_packet (start x mid ep en z sn m:T) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor result:
mapped start ->base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->
creation_journal_names x log ->mapped x ->banked_buffer_head start x ->packet_full_head start x ->
packet_owner x bs tx msg fence first ->receipt_packet_stack x msg ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x ->
w2n(block_key_address bs)+59<=w2n tx ->caller_table_links x ->
creation_journal_bounds bs tx log bo arr floor ->
payment_key_stack bs tx msg fence first x ->
(forall count,FLOOKUP(globals x)journal_key=Some(ValWord count) ->0<w2n count ->
parked_journal x ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first) ->
publication_getters start (clock z) ->publication_clears start ->
current_chain x child rec ((parent,prev)::rest) ->
state_frame mid=state_frame x ->evaluate(Qz46d.epilogue_call,mid)=(None,ep) ->state_frame en=state_frame ep ->
gas_cell x child 160=panSem.Word(n2w 0) ->state_frame en=state_frame x ->
reached Qz1e.entry_call start Qz325.finish_body en ->
evaluate(Qz325.finish_body,en)=(result,z) ->finish_or_error result ->
gas_cell x rec 16=panSem.Word(n2w 2) ->
lreach Qz325.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
evaluate(creation_finish_prefix,sn)=(None,m) ->gas_cell m rec 8=panSem.Word prev ->
memaddrs m=memaddrs x /\(forall low,allocated_through low(globals x) ->allocated_through low(globals m)) /\
forall a,owned_packet_cell x parent a ->memory m a=memory x a.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Keys Ready Get Clear
Chain Mid Call End Clean Same HitEn BodyRun Finish Tag Psn Fsn Pre Slot.
pose proof Bank as(ev & r & fs & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
pose proof(proj1(nested_records_above _ _ _ _ _ N parent prev (or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(nested_frame_geometry _ _ _ N))))as BaseChild.
assert(Fr:frame_record parent)by exact(proj2(nested_records_above _ _ _ _ _ N parent prev (or_introl eq_refl))).
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc0 Above0 Gap0];subst.
exact(proj1(proj2(proj1(nested_frame_geometry _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _ _ _ _ Ms HitEn).
assert(Older:forall p r,List.In(p,r)rest ->frame_record p).
{ intros p r Old;exact(proj2(nested_records_above _ _ _ _ _ N p r (or_intror Old))). }
destruct(pop_epilogue_call start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia) Older Links Geo Mid Call End (fun snap count Dirty _ _ _=>False_ind _ (Dirty Clean)))as(TargetEn & LinksEn & Move & ChildEn & High & Transfer).
destruct Warm as(ev0 & rec0 & wa & wb & _ & _ & _ & (Ev0 & _) & Rt & _ & Child0).
unfold active_child in Ev0;rewrite A in Ev0;injection Ev0 as <-.
pose proof(Move (message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) Rt)as RtEn.
assert(Tail:tail_full x ((parent,prev)::rest)).
{ destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _);exact Packets. }
assert(Resources:pop_resources en parent prev rest bs tx msg fence first).
{ refine(parked_resources x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ Tail High Transfer).
intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)]. }
pose proof(proj1(epilogue_chain start x en child rec _ Bank Chain (executing_stack_floor _ _ _ Ex) High))as Ce.
destruct(proj1 Ex)as(_ & _ & (empty & Empty) & _).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
pose proof(proj1(proj1(nested_frame_geometry _ _ _ N)))as Fc.
assert(Cursor:exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child).
{ destruct(proj1 Ex)as(_ & _ & _ & b & q & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & _ & _ & _ & Le).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Top|exact Le]. }
assert(MemEn:forall p i,gas_cell en p i=gas_cell x p i).
{ intros p i;unfold gas_cell;now rewrite(f_equal(@memory 64 _)Same:memory en=memory x). }
assert(EntryKey:payment_saved_key bs tx msg fence first en child rec).
{ intros Tag0 pm Field;rewrite MemEn in Tag0,Field.
destruct(Keys child rec _ Chain child rec (or_introl eq_refl) Tag0 pm Field)as(key & Cell & AboveKey & Held).
exists key;split;[rewrite MemEn;exact Cell|exact(conj AboveKey(created_key_keep x en bs tx msg fence first key Move Held))]. }
assert(ReadyEn:forall count,FLOOKUP(globals en)journal_key=Some(ValWord count) ->0<w2n count ->
parked_journal en ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first).
{ intros count Name Pos.
refine(parked_journal_end x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ Tail Links Geo Mid Call End _).
- intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- rewrite(f_equal globals Same:globals en=globals x)in Name;exact(Ready count Name Pos). }
assert(Paths:pop_publication_sites en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ intros res pm emp Flow0 Run0 Ch0 Empty0 Link0 sn0 m0 Path0 Eq0 K Kid Msg Pre0 Kept.
split;intros until count;intros _ _ _ _ Name Lt;exact(ReadyEn count Name ltac:(lia)). }
assert(Link:exists kind message,frame_link en rec parent prev kind message).
{ inversion Ch as[|? ? a b k0 m0 fs0 Kind0 Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail & Eq);injection Eq as <- <- <-;exists k0,m0.
unfold frame_link in Saved|-*;rewrite !MemEn,(f_equal(@memory 64 _)Same:memory en=memory x);exact Saved. }
destruct Link as(kind & message & Link).
assert(Two:kind=n2w 2).
{ destruct Link as(_ & _ & K & _);rewrite MemEn,Tag in K;now injection K. }
subst kind.
assert(Kid:has_word sn(strlit "child")child).
{ unfold has_word;rewrite(prefix_child en sn Psn),(f_equal globals Same:globals en=globals x);exact A. }
destruct(prefix_fields en sn rec (n2w 2) message
ltac:(rewrite(f_equal globals Same:globals en=globals x);exact B) (proj1(proj2(proj2 Link))) (proj2(proj2(proj2 Link))) Psn)as(Kd & Msg).
assert(Shape:exists o,result=Some o /\((exists rv,o=panSem.Return rv) \/exists exn,o=Exception(strlit "EvmErr")exn)).
{ destruct result as[o|];[|contradiction Finish];exists o;split;[reflexivity|].
destruct o;cbn in Finish;try contradiction;[left;eexists;reflexivity|subst;right;eexists;reflexivity]. }
destruct Shape as(o & -> & Flow).
destruct(publication_sites_account start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Ms Base Low HitEn Cursor RtEn Get Clear Addr
ltac:(unfold creation_journal_names in Jx|-*;rewrite(f_equal globals Same:globals en=globals x);exact Jx)
Me Fc LinksEn Geo (ChildEn Fc Child0) (proj1 Resources) EntryKey Paths
o message empty Flow BodyRun Ce WordEn Link sn m Psn Fsn Kd Kid Msg Pre Slot)
as(_ & (Deposit & Pass & Park) & _).
destruct(deposit_prefix_growth en sn m Me Fsn Pre)as(Dom & Grow).
split;[exact(eq_trans Dom(f_equal(@memaddrs 64 _)Same))|split].
{ intros low;rewrite<-(f_equal globals Same:globals en=globals x);exact(Grow low). }
destruct(deposit_packet_frame en m child parent prev rest bs tx msg fence first
(deposit_entry_packets x en root stack child rec parent prev rest bs tx msg fence first N Tail High Transfer)
Deposit Dom Grow Pass Park)as((_ & (_ & _ & Cells & _) & _) & _).
intros a Cell;rewrite<-(f_equal(@memory 64 _)Same:memory en=memory x);apply Cells.
unfold owned_packet_cell,deletion_log_cells,bounded_deletion_cell,gas_cell in Cell|-*.
rewrite(f_equal(@memory 64 _)Same:memory en=memory x);exact Cell.
Qed.
End Qz32a1.

Module Qz32a2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e9e Qz1b6b Qz1e9f Qz1ea0 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz2b4 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd4 Qzd2 Qzde Qz8b1 Qz31e Qze6f Qze6b Qz18 Qze93 Qz2c2 Qz159 Qz5 Qz3 Qz81 Qz2dd Qz1 Qz2ac Qze3 Qz1c5 Qz6f5 Qz12c1.
Open Scope N_scope.
Import Qz1ea1 Qzef6 Qz1336 Qz131a Qzf4e Qz1338 Qz486 Qz8f Qzc Qz10 Qzebc Qzc08 Qze9a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* A dispatch follows the creation prefix and two global assignments. *)
Import SourceSemantics.
Import HostMemory.
Import Qz1ea2 Qz2926 Qz12a6 Qz2f2 Qz329e Qz2037 Qz1376 Qz136f Qz4a Qzde Qz8b1 Qz134c Qz18 Qz1e Qz23 Qz81 Qz5 Qz325 Qz4f Qz1350 Qz135a Qz2039 Qz54 Qz450 Qz31e Qze3.
Import ListNotations.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qz329f Qz31c3 Qz2fdf Qz2fe2 Qzf51 Qz186f Qz1c7 Qz3ab Qzd4 Qzf2 Qz32a1.

Lemma dispatch_full_from_prefix (en z:T) r child rec parent prev cut:
mapped en ->active_child en child ->frame_record child ->frame_record parent ->
w2n rec<=w2n child ->w2n child+280<=w2n prev ->
evaluate(Qz325.finish_body,en)=(r,z) ->cut<=clock z ->
full_packet en parent prev ->
(forall sn mid,lreach Qz325.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->cut<=clock mid ->
exists bs tx msg fence first,history_deposit_frame en mid child rec parent prev [] bs tx msg fence first) ->
dispatch_full en parent prev.
Proof.
intros M A Fc Fp Bound Gap Run Low Full Effect ds Site.
destruct(cleanup_dispatch_run en ds Site)as(sn & mid & Path & Eq & Ch & Body & Key & Mem & _).
assert(After:full_packet mid parent prev).
{ destruct(classic(has_word sn(strlit "kind")(n2w 2)))as[Kind|Other].
2:{ rewrite(noncreation_finish_skip sn mid Other Body);change(full_packet(state_frame sn)parent prev);now rewrite Eq. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Run Body)as Time.
destruct(Effect sn mid Path Eq Kind (eq_trans Ch A) Body ltac:(lia))
as(bs & tx & msg & fence & first & Keep & Keys & Regions & Park).
destruct(deposit_prefix_growth en sn mid M Eq Body)as(D & Mono).
assert(Packets:forall p q,List.In(p,q)[(parent,prev)] ->
frame_record p /\w2n child+280<=w2n q /\full_packet en p q).
{ intros p q [Hit|[]];injection Hit as <- <-;auto. }
destruct(deposit_packet_frame en mid child parent prev [] bs tx msg fence first Packets
(deposit_high_from_record en mid child rec Fc Bound Keep Keys) D Mono Regions Park)
as((_ & (_ & _ & K & _) & _) & _).
exact(full_packet_frame en mid parent prev Full D Mono K). }
refine(full_packet_frame mid ds parent prev After _ _ _).
- rewrite(reached_domain _ _ _ _ (lreach_reached _ _ _ _ Site)).
exact(eq_sym(proj1(deposit_prefix_growth en sn mid M Eq Body))).
- intros low(hp & H & B);exists hp;exact(conj(eq_trans Key H)B).
- intros;now rewrite Mem.
Qed.
End Qz32a2.

Module Qz32a3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.

Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import Qz8b1 Qz81 Qz3 Qzde Qz4a Qz18 Qz1010.
Import Qze3 Qz473 Qzd4 Qz2ac Qz54 Qz1e Qz2c2.
Import Qz3de Qz159 Qz4f Qz6f5 Qz148 Qz467 Qz1da.
Import Qz1b3 Qze6f Qz60f Qz1b4 Qz2e5 Qzf Qz46d.
Import Qz1bc Qz2e4 Qz325 Qz105 Qz2028 Qz1b6b Qz2b2.
Import Qz23 Qz5d5 Qz330 Qzd7b Qz3b8 Qz466 Qz3b9.
Import Qz1349 Qz127b Qz1ea2 Qz2039 Qz1350 Qz135a Qzf46.
Import Qzf4a Qz1af Qzf51 Qz1374 Qz465 Qz1b9 Qz2e2.
Import Qz2045 Qz189a Qz204a Qz6e0 Qz188a.
Import Qz1881 Qz1958 Qz1596 Qz1597 Qz19 Qz1f4d.
Import Qz2f6d Qz2441 Qz202e Qz24b3 Qz2f70 Qz2f6f.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import Qz2f74 Qz2f71 Qz2f75 Qz2049 Qz378 Qz4a Qz2f73 Qz1b4 Qzf Qz330 Qz325 Qze3 Qz1b6b.
Import Qz329f Qz206a Qz3d1.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition cleanup_chain (x:T):=forall child rec parent prev rest,
current_chain x child rec ((parent,prev)::rest) ->
holds(suspended_output parent rec)(memory x) /\w2n(load_table(memory x)rec 48)<=w2n prev.

Definition cleanup_heads (start:T) lower:=forall head x,
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->
enters_loop frame_guard x=true ->lower+1<=clock x ->banked_buffer_head start x ->
cleanup_chain x /\
(forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
forall ep en r z,
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz325.finish_body en ->
evaluate(Qz325.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->dispatch_full en parent prev).

Theorem clean_from_heads input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->cleanup_heads start(cut+1) ->clean_residuals start cut.
Proof.
intros D start Layout Heads head x y j H Pre On Run Ony Step Low Bx.
set(lower:=cut+1)in *.
pose proof Bx as Bank.
destruct Bx as(child & rec & tail & root & stack & Ex & N & Ch & L & Pk & PB & fp & Fm & Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Loop:reached Qz1e.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ H(buffer_prefix_reached head x Pre)).
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
assert(Iter:reached Qz1e.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:driver_active y)by(destruct(frame_loop_enter y Ony)as(w' & G' & Pos' & _);exists w';split;assumption).
destruct(continuing_epilogue_trace_timed(dec_clock x)y j(proj1 Mx)Run Act Step)
as(mid & ep & en & AtMid & Frame & Sel & Epi & Route & Edge & Visit & Before & _).
assert(Ven:reached Qz1e.entry_call start Qz325.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
destruct(timed_entry_transport input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi & Keys).
pose proof Ex as((Act0 & Cur0 & _ & _) & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi1 & SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold active_child in *;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(reached_finish_kind start en rec(proj1 M)Ven CurEn)as(kd & G16 & Nz).
assert(K:gas_cell x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_ & FrH & _).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)
by(apply Hi;rewrite frame_slot_offset by exact Bd;change(w2n heap_limit)with scratchStart;lia).
unfold gas_cell in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold gas_cell in Z;rewrite Z in G16;injection G16 as <-;reflexivity. }
destruct(bank_start_facts x child rec tail root stack fp Ex N Ch Pk Fm Buf K)
as(parent & prev & rest & base & sp & cap & -> & Ord & Ev & Cr & Mr & R8 & G0 & Fc & Fp & Gap & Gp & Sc & _).
destruct(Heads head x H Pre On Late Bank)as(Chain & Merge).
assert(C:current_chain x child rec ((parent,prev)::rest))by exact(conj Ev(conj Cr Ch)).
destruct(Chain child rec parent prev rest C)as(Out & Mark).
split;[|split].
- intros p r R A;rewrite Cr in R;injection R as <-;rewrite Mr in A;now injection A as <-.
- intros r p R A;rewrite Cr in R;injection R as <-;rewrite R8 in A;now injection A as <-.
- intros c0 r0 p0 b0 A B E F mid0 ep0 en0 r z I0 F0 S0 Ep0 Route0 Edge0 Ven0 Before0 Run0 Flow0 L0.
rewrite Ev in A;injection A as <-;rewrite Cr in B;injection B as <-.
rewrite Mr in E;injection E as <-;rewrite R8 in F;injection F as <-.
destruct(timed_entry_transport input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
refine(cleanup_merge_callbacks input ctxt s0 k en0 child rec parent prev D Ven0 _ _ _ Fp ltac:(lia) Sc Gp
(Merge child rec parent prev rest C ep0 en0 r z Route0 Edge0 Run0 Flow0 L0)).
+ unfold active_child;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
+ rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr.
+ unfold gas_cell;rewrite Hi0;[exact G0|].
rewrite frame_slot_offset by(pose proof(w2n_lt rec);lia);change(w2n heap_limit)with scratchStart;lia.
Qed.
End Qz32a3.

Module Qz32a4.
Import Qz22e9 Qzde.
Import Qz3291 Qz3292 Qz31c4 Qz31c3 Qz31c1 Qz306f Qz306b Qz3068 Qz234b Qz234c Qz234e Qz1b4 Qzf Qz2049 Qz234d Qz464 Qz1010 Qz467 Qz1 Qzf2 Qz378 Qz1596 Qze93 Qz8b7 Qz1f4d.
Import Qzf46 Qz3061 Qz21f7 Qz184b Qz31c7 Qz2544 Qz46d.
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
Import Qz182f Qzd4 Qz1e6f Qz325 Qz4a Qz8b1 Qz189a Qz18 Qz1da Qz2e5 Qz2ac Qz15af Qz81 Qz8b8 Qz54 Qz31ce Qz31d2 Qz3290 Qz2339 Qz248c Qz15bf Qz15c3 Qz1377 Qze3 Qz5 Qz8f2 Qz22e7 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Import Qz32a2 Qz32a3 Qz329f Qz3d1 Qz3b9 Qz1376 Qz306f.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.



Theorem history_cleanup_dispatch start head lower:
mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached driver head Qz325.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)) ->
forall x a ep en z result child rec parent prev rest,
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
live_history L head x ->L x ->state_frame a=state_frame x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
cleanup_chain x ->current_chain x child rec ((parent,prev)::rest) ->
evaluate(Qz46d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->state_frame en=state_frame ep ->
reached driver head Qz325.finish_body en ->
evaluate(Qz325.finish_body,en)=(result,z) ->lower<=clock z ->
dispatch_full en parent prev.
Proof.
intros M Owned Room Bound Geo Setter x a ep en z result child rec parent prev rest
Past On Tick Hist Lx Same Active Storage Saved Current Epi Test Entry Site Run Time.
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof Active as((Bank & Keys) & Packet & _ & Journal).
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head x Past))as Mx.
assert(Ma:mapped a)by(change(mapped(state_frame a));now rewrite Same).
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Geo (caller_table_links_frame x a Same(proj2(proj1 Lx)))
(storage_head_eq _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same (Storage child rec _ Current)) Epi)
as(EpLinks & Protected & _).
pose proof(caller_table_links_frame ep en Entry EpLinks)as Links.
pose proof(epilogue_trans x a en(epilogue_frame x a Same)
(epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as High.
destruct(selected_parent start x ep en Bank Test Entry High)
as(kid & slot & par & prev0 & kind & pm & tail & Parent).
pose proof Parent as(Chain & _ & _ & Fc & Low & Gap & Ahead & Fr & RoomP & Act & Cur & Link).
pose proof Current as(A & B & Spill);pose proof Chain as(C & D & Spill0).
rewrite C in A;injection A as <-;rewrite D in B;injection B as <-.
pose proof(chain_determined x kid slot _ Spill0 _ Spill)as Equal;injection Equal as -> -> ->.
pose proof(proj1(Saved kid slot parent prev rest Current))as Output.
destruct(history_parked start x a ep en kid slot parent prev rest kind pm bs pl rows n bo arr tx log buf msg fence first floor
Mx Bank Parent Packet (Journal Past Lx x eq_refl) Geo (Storage kid slot _ Chain) Same Epi Entry Output)as(Park & Ready).
refine(dispatch_full_from_prefix en z result kid slot parent prev lower Me Act Fc Fr ltac:(lia) Ahead Run Time _ _).
{ destruct Ready as(_ & ev & r & p & pr & k & m & (Ev & R & _) & (P0 & P8 & _) & _ & _ & _ & _ & _ & _ & _ & _ & Full & _).
unfold active_child in Act,Ev;rewrite Act in Ev;injection Ev as <-;rewrite Cur in R;injection R as <-.
rewrite(proj1 Link)in P0;injection P0 as <-;rewrite(proj1(proj2 Link))in P8;injection P8 as <-;exact Full. }
intros sn mid Path Eq Kind Ch0 Pre Cut.
destruct(creation_prefix_bindings en sn slot kid parent prev kind pm Path Cur Act Link)as(Ch & Tag & Msg).
unfold has_word in Tag,Kind;rewrite Tag in Kind;injection Kind as ->.
pose proof(payment_finish_head start x a ep en bs tx msg fence first (proj1 Ma) Same Bank
(payment_active_key bs tx msg fence first x Keys) Epi Test Entry Protected)as Frames.
assert(Effect:history_deposit_effect en bs tx msg fence first kid slot parent prev pm lower).
{ refine(deposit_effect_at_finish start x en bs pl rows n bo arr tx log buf msg fence first floor
kid slot parent prev pm rest lower Me Bank High Parent Links Geo Ready Park Frames _).
intros s t _ _ _ _ _ _ _ Ret.
exact(history_creation_setter bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head lower M Owned Room Bound Geo Setter
x a ep en z result kid slot parent prev pm rest Past Lx Active Same Epi Entry Me High Site Parent Run Time t Ret). }
destruct(Effect sn mid (lreach_reached _ _ _ _ Path) Eq Tag Ch Msg Pre Cut)as((Words & Kept & Move & Parked) & Reads & _).
exists bs,tx,msg,fence,first;exact(conj Words(conj Kept(conj Move Parked))).
Qed.
End Driver.
End Qz32a4.

Module Qz32a5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qz464.
Theorem cleanup_route_test {F}(iter site:state 64 F):
code iter=guest_table ->follows_route finish_edges frame_iteration iter finish_invocation site ->
exists mid ep,evaluate(frame_step_select,before_selection iter)=(None,mid) /\state_frame mid=state_frame iter /\evaluate(Qz46d.epilogue_call,mid)=(None,ep) /\eval ep kind_test=Some(ValWord(n2w 0)) /\state_frame site=state_frame ep.
Proof.
intros Code(q1 & s1 & [= <-] & E1 & q2 & mid & [= <-] & E2 & q3 & s3 & [= <-] & E3 & q4 & s4 & [= <-] & E4 & q5 & ep & [= <-] & E5 & q6 & s6 & [= <-] & E6 & q7 & last & [= <-] & E7 & _ & ->).
assert(S1:s1=before_selection iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as <-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad & _)|(_ & Step)];[discriminate Bad|].
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad & _)|(_ & Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,s4))in Skip;rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_child_cases _ _ _ _ _ E5)as[(Bad & _)|(_ & Epi)];[discriminate Bad|].
assert(S6:s6=ep)by(inversion E6;reflexivity);subst s6.
assert(NotZero:~has_word mid(strlit "done")(n2w 0)).
{ intro D;inversion E3;subst;match goal with Guard:eval _ _=Some(ValWord ?w), Eq:(if _ then _ else _)=_ |- _=>cbn[eval]in Guard;rewrite D in Guard;injection Guard as <-;discriminate Eq end. }
destruct(source_work_total statement_steps frame_step_select(before_selection iter))as(j & W).
destruct(frame_step_selection _ _ j Step W)as[(_ & Same & _)|(pc & u & n & _ & Call & N & Last & _)].
- exists mid,ep;split;[exact Step|split;[exact Same|split;[exact Epi|split;[|inversion E7;reflexivity]]]].
inversion E6;subst.
match goal with G:eval _ _=Some(ValWord ?w), B:(if _ then _ else _)=_ |- _ =>
destruct(negb(bool_decide(w=n2w 0)))eqn:Br in B;[discriminate B|];
apply Bool.negb_false_iff in Br;apply bool_decide_spec in Br;subst w;exact G end.
- exfalso;apply NotZero;rewrite Last.
assert(D:has_word u(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(frame_call_preserves_done (frame_call_state(before_selection iter)pc) u n Code Call N);unfold frame_call_state,before_selection;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold leave_local,has_word;cbn[set_var set_locals locals res_var];repeat match goal with |- context[match ?x with Some _=>_ | None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End Qz32a5.

Module Qz32a6.
Import Qz8b8.
Import Qz284b Qz1fe8.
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
Import Qz236f Qz2358 Qz229a Qz21b6 Qz2353 Qz236e Qz236c Qz251e Qz22eb Qz220e Qz236d Qz2352 Qz236b Qzd4 Qz3 Qz60f Qz2b5 Qz188a Qz172e Qzd7b Qzf2 Qz4a Qz2c2 Qzde Qz172f Qze50 Qz3d1 Qz8b1 Qz378 Qz12a0 Qz4e7 Qz18 Qz1374 Qzdbc Qz2c4 Qz4eb Qze91 Qz2ac Qz1b65 Qz81 Qz54 Qz55 Qz170f Qz49e Qze43 Qz5 Qz12ab Qz3b9 Qz1b62 Qz86c Qz1349 Qz159 Qzddd Qz63.
Import Qz2520 Qz26ba Qz17c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz171a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz458 Qz8d7 Qz3 Qz60f Qz2f2 Qz318 Qz459 Qz2db Qz332 Qz44a Qz45c Qz453 Qz18 Qze78 Qz67 Qz454 Qz3dc Qze1 Qz81 Qz5 Qze82 Qz12a6 Qz1e Qz44d Qz4f.

Open Scope N_scope.

Import Qz31e.
Import Qz142d Qz5f7 Qz5d5 Qz63 Qz1c70 Qze93 Qze6f Qz8b1 Qz3de Qz2c2 Qzde Qz4a Qz54 Qz8b3 Qz17c Qz3e3 Qz15af Qz1da Qz450 Qze3 Qzd4.
Import Qz18ac Qz18a4 Qz1c71 Qz1bea Qz1240 Qze5f Qzd7b Qz6f5 Qz173.
Local Opaque evaluate guest_table guestAst.
Local Example child_start_cap:
excludes_site sp_unsafe neutral (function_body guestFn_frame_start)=true /\
check_live false (function_body guestFn_frame_start)=true /\directly_safe(function_body guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma paid_start_placed input ctxt s0 k lower head last child rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_frame_start) head ->
mapped head -> startup_stack head child rec -> frame_record child -> w2n rec+104<=w2n child ->
scratchStart<=w2n rec ->gas_cell head child 112=panSem.Word msg ->readable_start_mode head child rec msg ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock last ->evaluate(function_body guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->
startup_stack last child rec.
Proof.
intros D start Init Root M (Ev & Cur & Em & Placed) Fr Gap Lo Ptr Mode U P Time Run.
destruct(paid_start_debit input ctxt s0 k lower head last child rec ret msg D Init Root Em Ev Cur Fr Gap Lo Ptr Mode U P Time Run)as(A & C & _ & Keep).
refine(conj A(conj C(conj (global_word_after _ head last _ _ Em Run) _))).
apply(placed_stack_from_fields head last child Placed).
+ intros a Field.
destruct(operand_stack_field_offset child rec a Fr Gap Field)as(Away & High).
refine(Keep a ltac:(lia) (or_intror High) _ Away).
destruct Field as(i & Off & Eq);left;right;exists i;split;[|exact Eq].
destruct Off as[<-|[<-|[<-|[]]]];auto.
+ destruct Placed as(base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Floor & Order & Hi).
destruct child_start_cap as(Ex & Live & CapSafe).
assert(CapInit:scratch_order (w2n child)(globals head))by(exists fp,top;auto).
destruct(cap_run _ head last _ _ (proj1 M) Ex Live CapSafe CapInit Run Logic.I)
as(f & sp & Fptr & Sp & Range).
pose proof Fptr as Fpost.
change(FLOOKUP(globals last)frame_ptr_key=Some(ValWord f))in Fptr.
rewrite(unchanged_frame_pointer (function_body guestFn_frame_start) head last _ (proj1 M) eq_refl Run)in Fptr.
unfold frame_ptr_key in Fptr;rewrite Fp in Fptr;injection Fptr as <-.
exists fp,sp;intuition lia.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma registered_paid_stack input ctxt s0 k lower (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start begin_generic s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(begin_generic,s))) ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->message_site_mode false s t ev rec ->
readable_launch_rows s ->
driver_stack_placed t.
Proof.
intros D start Init Root U Pairs Time Ms Ga Fr0 Gap0 ((Ev & Old & Emp0 & _) & _) Between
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
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & Placed & _).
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
assert(At:reached Qz1e.entry_call (set_clock k s0) (function_body guestFn_frame_start) entry)
by exact(reached_trans _ _ _ _ _ _ Root LocalStart).
assert(Ready:startup_stack entry child cr).
{ refine(conj Ev'(conj Cur'(conj _ _))).
- exact(installed_frame_words input ctxt s0 k _ _ entry (strlit "evm_empty") D At (or_introl eq_refl)).
- apply(placed_stack_from_fields opened entry child Placed).
+ intros a (i & I & ->);apply Above.
destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+ destruct Placed as(base & height & cap & f & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & Bot & Fits & Max).
rewrite Gentry;exists f,top;auto. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ LocalStart))as CutTime.
rewrite Body in CutTime;cbn[snd]in CutTime.
exists child,cr;refine(conj Fr(conj Bottom(conj Gap _))).
exact(startup_stack_data final t child cr Final
(paid_start_placed input ctxt s0 k lower entry final child cr out msg D Init At Men Ready Fr Gap Bottom Ptr Q U Pairs CutTime Body)).
Qed.
End Qz32a6.

Module Qz32a7.
Import Qz1.
Import Qz8b8.
Import Qz284b Qz1fe8.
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
Import Qz236f Qz2358 Qz229a Qz21b6 Qz2353 Qz236e Qz236c Qz251e Qz22eb Qz220e Qz236d Qz2352 Qz236b Qzd4 Qz3 Qz60f Qz2b5 Qz188a Qz172e Qzd7b Qzf2 Qz4a Qz2c2 Qzde Qz172f Qze50 Qz3d1 Qz8b1 Qz378 Qz12a0 Qz4e7 Qz18 Qz1374 Qzdbc Qz2c4 Qz4eb Qze91 Qz2ac Qz1b65 Qz81 Qz54 Qz55 Qz170f Qz49e Qze43 Qz5 Qz12ab Qz3b9 Qz1b62 Qz86c Qz1349 Qz159 Qzddd Qz63.
Import Qz2520 Qz26ba Qz17c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz171a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz458 Qz8d7 Qz3 Qz60f Qz2f2 Qz318 Qz459 Qz2db Qz332 Qz44a Qz45c Qz453 Qz18 Qze78 Qz67 Qz454 Qz3dc Qze1 Qz81 Qz5 Qze82 Qz12a6 Qz1e Qz44d Qz4f.

Open Scope N_scope.

Import Qz31e.
Import Qz142d Qz5f7 Qz5d5 Qz63 Qz1c70 Qze93 Qze6f Qz8b1 Qz3de Qz2c2 Qzde Qz4a Qz54 Qz8b3 Qz17c Qz3e3 Qz15af Qz1da Qz450 Qze3 Qzd4.
Import Qz18ac Qz18a4 Qz1c71 Qz1bea Qz1240 Qze5f Qzd7b Qz6f5 Qz173.
Local Opaque evaluate guest_table guestAst.
Local Example child_start_cap:
excludes_site sp_unsafe neutral (function_body guestFn_frame_start)=true /\
check_live false (function_body guestFn_frame_start)=true /\directly_safe(function_body guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qzd7b Qz18a4 Qze91 Qze86 Qzf2 Qze93 Qz32a6.
Lemma creation_stack_at_start {F}(op opened entry:state 64 F) ev rec m child cr:
mapped op ->guest_arenas op ->empty_word op ->
active_child op ev ->FLOOKUP(globals op)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->has_word op(strlit "msg")m ->has_word op(strlit "kind")(n2w 2) ->
evaluate(function_body guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->active_child entry child ->
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) ->
frame_record child ->empty_word entry ->startup_stack entry child cr.
Proof.
intros M Arena Em Ev Prev Top Room Msg Kind Run G Act Cur Other Fr Empty.
pose proof Arena as(hp & fp & top & (_ & Fe & Se) & _ & _ & _ & Low & _).
change(FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord top))in Se.
rewrite Top in Se;injection Se as <-.
pose proof(returned_frame_open_length op opened ev m fp m _ _ M Ev Msg Fe Top Low (or_intror(N.le_refl _)) Room (load_cell_word op m 120) Run)as CodeRoom.
pose proof(open_preserves_arenas op opened _ M Arena Run Logic.I)as Post.
destruct(opened_placed_stack op opened ev(n2w 2)m fp m _ _ M Em Ev (ex_intro _ rec Prev) Kind Msg Fe Top Low
(or_intror(N.le_refl _))Room(load_cell_word op m 120)CodeRoom Run Post)
as(cc & cr0 & [= <-] & _ & Cur0 & Bottom & Gap & Placed & _).
pose proof Cur as C;rewrite G,Cur0 in C;injection C as <-.
refine(conj Act(conj Cur(conj Empty _))).
apply(placed_stack_from_fields opened entry child Placed).
- intros a Field;apply Other.
destruct(operand_stack_field_offset child cr0 a Fr Gap Field)as(_ & Bound).
intros(i & L & Eq);subst a.
pose proof(w2n_lt child);rewrite frame_slot_offset in Bound by lia;lia.
- destruct Placed as(base & height & cap & f & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & Bot & Fits & Max).
rewrite G;exists f,top;auto.
Qed.
End Qz32a7.

Module ReceiptHistoryRelocationStep.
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
Import Qz220d Qz1386 Qz1c51 Qz54 Qz55 Qzf0d Qz670 Qzddd.
Import Qz220a Qzd52 Qz8f2.
Open Scope N_scope.

(* Reserved cache regions after the journal and the key workspace. *)
Definition history_relocation_step {F}(log:word 64)(x y:state 64 F)bs tx msg fence first :=
forall owns,runtime_tables_owning x bs tx msg fence first owns ->
runtime_tables_owning y bs tx msg fence first owns /\
forall b len,owns b len ->(w2n log+journal_bytes<=w2n b /\w2n(block_key_address bs)+64<=w2n b) ->
forall p,contained_word b len p ->memory y p=memory x p.

Lemma history_relocation_data {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
history_relocation_step log x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(owning_data_same x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.

Lemma history_relocation_frame {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:
state_frame y=state_frame x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intro E;exact(history_relocation_data log x y bs tx msg fence first (f_equal (@memory_globals _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)).
Qed.

Lemma history_relocation_trans {F}(log:word 64)(s x y:state 64 F)bs tx msg fence first:
history_relocation_step log s x bs tx msg fence first ->history_relocation_step log x y bs tx msg fence first ->
history_relocation_step log s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx & X);destruct(B owns Rx)as(Ry & Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.

Definition history_transfer_step {F}(log:word 64)(s t:state 64 F)bs tx msg fence first :=
covered_step s t tx msg /\history_relocation_step log s t bs tx msg fence first.

Lemma history_transfer_data {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
history_transfer_step log s t bs tx msg fence first.
Proof.
intros D A B;exact(conj(covered_data s t tx msg D A B)(history_relocation_data log s t bs tx msg fence first D A B)).
Qed.

Lemma history_transfer_trans {F}(log:word 64)(s x t:state 64 F)bs tx msg fence first:
history_transfer_step log s x bs tx msg fence first ->history_transfer_step log x t bs tx msg fence first ->
history_transfer_step log s t bs tx msg fence first.
Proof.
intros(C & R)(E & S);exact(conj(covered_trans s x t tx msg C E)(history_relocation_trans log s x t bs tx msg fence first R S)).
Qed.
End ReceiptHistoryRelocationStep.

Module Qz32a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qzd65 Qzdef Qz4f5 Qz220a Qz220c Qz1f3a Qzd4 Qz3 Qz1eaa Qz1ead Qz16e8 Qz1 Qz318 Qz16a Qz12a4 Qz18 Qzdf7 Qze78 Qze89 Qz2ac Qz123e Qz12a3 Qze1 Qz31e Qze38 Qz81 Qz1eab Qz129a Qz55 Qzed2 Qze97 Qz129c Qz5 Qz670 Qzc08 Qz8f2 Qz6ac Qz6a5 Qzf83 Qz159 Qzc06 Qz129f Qz173 Qz129d Qz8c5 Qz1e69 Qzebc.
Import Qz220e Qz182f Qz1659 Qz1d04 Qz1c4d Qzdf2.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Lemma marked_links {F}(s:state 64 F)tx:
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->remaining_links s tx.
Proof. intro L;split;apply L;cbn[tx_rows List.In];tauto. Qed.

Theorem history_clear_prefix_effects {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
covered_step en caller tx msg /\history_relocation_step log en caller bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>covered_step en s tx msg /\history_relocation_step log en s bs tx msg fence first).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Cov & Rel);split.
- exact(covered_trans en s t tx msg Cov (covered_data s t tx msg Data Dom Byte)).
- exact(history_relocation_trans log en s t bs tx msg fence first Rel (history_relocation_data log s t _ _ _ _ _ Data Dom Byte)). }
assert(Seed:P en)by exact(conj(covered_data en en tx msg eq_refl eq_refl eq_refl)(history_relocation_frame log en en _ _ _ _ _ eq_refl)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,contained_word msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte (Tables & Indexes & Ordered & Links & Cells & Scratch & Message);split.
- exact(runtime_message_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,gas_cell t tx off=gas_cell s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(transaction_field_floor_frame s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "htab_set") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Operand:has_word z(strlit "key")(block_key_address bs)).
{ exact(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->truncate_row z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h & current & H & Current & L).
change(gas_cell z tx 24=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h hp current row (proj1 L) ReadyRow (eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,heap_ptr_at z hp ->gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->has_word z(strlit "key")key ->truncate_row z hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=block_key_address bs)by(unfold has_word in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row (table_address row)Tables MemberMark Slot)as(h & actual & Hp & _ & Address & Binding & Actual & _).
unfold heap_ptr_at in Heap,Hp;rewrite Heap in Hp;injection Hp as <-.
assert(SameRow:actual=row)by(exact(reusable_address_unique z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(installed_storage_key_below_transaction_field z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov & Rel).
split;[refine(covered_trans en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(owning_supported_set z t bs pl rows n bo arr tx log builder msg fence first O
transaction_fields storage_mark_row row hp key (n2w 1) ret Group BsR TxR MsgR MemberMark Field Selected Ptr Align Hi
Query (path_mapped _ _ _ _ Map Entered) T K V Run)as(_ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 W;exact(Keep ptr len p0 (or_intror I) W). }
exact(covered_set z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key (n2w 1) ret
Tables MemberMark Field Selected Ptr Align Hi Query (path_mapped _ _ _ _ Map Entered) T K V Run (marked_links z tx Links)).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "sk_make") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(returning_indexed_storage_key z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov & Rel).
split;[refine(covered_trans en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
pose proof(owning_storage_key_frame z t bs tx msg fence first O Group (or_introl Buffer)
(proj1 Order)(proj2 Order) Names Domain Byte Words)as Post.
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I (_ & Bound) p0 W;apply Words;right;pose proof(proj2 Order);unfold contained_word in W;lia. }
apply(covered_frame z t tx msg hp hp Ptr Stop (N.le_refl _) Domain Byte (marked_links z tx Links)).
exact(record_frame_owned z t bs pl rows n bo arr tx log builder msg fence first hp (block_key_address bs) 64
Tables Next Ptr Buffer (proj2 Order) Domain Byte Writes).
Qed.
End Qz32a9.

Module Qz32aa.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qzd65 Qz220e Qz182f Qzd4 Qz3 Qz1e66 Qz1 Qz1386 Qzd52 Qzdcd Qz18 Qzdf2 Qz129e Qz1c4d Qz2ac Qzd5d Qz81 Qz129a Qzed2 Qz1659 Qz1c2f Qzdd3 Qz1eae Qze97 Qz152e Qz129c Qz670 Qzc08 Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qzebc Qz4f.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.


Lemma history_relocation_journal {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R H T Al Span Before After BG TG D B Write X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X R RX)as Tables.
assert(J:O log journal_bytes).
{ left;unfold base;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
split.
- apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
exact(reserved_tables_across_journal s t bs tx msg fence first hp stop O log Tables H T Al Span Before After J BG TG D B Write).
- intros b len I (L & _) p W.
destruct RX as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
destruct(Bounds b len I)as(_ & _ & End);unfold contained_word in W;apply Write;lia.
Qed.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Local Opaque evaluate.
Theorem history_relocation_commit_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
(forall z hp row key,has_word s(strlit "key")key ->reached jset s (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->
runtime_set_key z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Size:table_bytes row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(table_address row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
refine(history_relocation_trans log s z t bs tx msg fence first _ (history_relocation_trans log z last t bs tx msg fence first _
(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X (proj1 Layout) RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Query as[Q|Q].
+ destruct(owning_supported_set z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p (or_intror I) W).
+ destruct(owning_heap_read_set false z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_ & _ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p (or_intror I) W).
Qed.
End Qz32aa.

Module Qz32ab.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qzd65 Qz225c Qz220e Qz182f Qzd4 Qz3 Qz16e2 Qzd52 Qzdcd Qz18 Qzdf2 Qz129e Qz2ac Qzd5d Qz81 Qz129a Qzed2 Qz1659 Qz1834 Qz16de Qze97 Qz129c Qzc08 Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qzebc.
Import ReceiptHistoryRelocationStep Qz32aa.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem history_relocation_jdel {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(history_relocation_data log s t bs tx msg fence first Early Domain Byte).
- assert(Frame:journal_older_frame s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Layout Ptr Stop (proj1 Span)Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Slot:gas_cell z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Selected:truncate_row z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 32=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(history_relocation_trans log s z t bs tx msg fence first
(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)
(history_relocation_trans log z last t bs tx msg fence first _ (history_relocation_frame log last t _ _ _ _ _ Exit))).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
destruct(reserved_linked_delete z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_outer_row (table_address row) value O (fun b len I=>or_introl I)
Group Member Slot M T Eval)as(Post & Saved & _).
+ intros _ h r H Bind ReadyR.
destruct Bind as((_ & Cell) & _ & _).
change(gas_cell z tx 32=Word(table_address r))in Cell.
rewrite Slot in Cell;injection Cell as Id.
assert(Eq:r=row)by(exact(reusable_address_unique z h stop r row ReadyR Ready(eq_sym Id))).
subst r;exact(proj2 Selected).
+ split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Saved ptr len p (or_intror I) W).
Qed.
End Qz32ab.

Module ReceiptHistoryCoveredDestroy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz220f Qz225a Qz220a Qzd4 Qz3 Qz1ead Qzd52 Qz18 Qzdf7 Qz12a3 Qz129a Qz54 Qz55 Qze97 Qz8f2 Qz1eb3 Qz6ac Qz6a5 Qz129f Qz129d Qz8c5 Qz1e69.
Import Qz225b Qz220e Qz225d Qz225c Qz225e.
Import ReceiptHistoryRelocationStep Qz32a9 Qz32ab.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).

Theorem history_covered_destroy_storage {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(history_transfer_data log en t bs tx msg fence first Early Domain Byte).
- destruct(indexed_storage_clear_reached_call_with_message en caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & Message).
destruct(Same caller z (f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)
(f_equal (@be 64 F) Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:gas_cell z tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(history_transfer_trans log en caller t bs tx msg fence first _ (history_transfer_trans log caller z t bs tx msg fence first _
(history_transfer_trans log z last t bs tx msg fence first _ (history_transfer_data log last t bs tx msg fence first (f_equal (@memory_globals F) Exit)
(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit))))).
+ exact(history_clear_prefix_effects en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity) ltac:(vm_compute;reflexivity)).
+ exact(history_transfer_data log caller z bs tx msg fence first (f_equal (@memory_globals F) Entry)
(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry)).
+ exact(conj(covered_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)
(history_relocation_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)).
Qed.
End ReceiptHistoryCoveredDestroy.

Module Qz32ad.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz225f Qz2260 Qz220a Qzd4 Qz3 Qz1eaf Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz81 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qz1eb4 Qze97 Qz152e Qz5 Qzc08 Qz8f2 Qz6ac Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qz1e69.
Import Qz225b Qz220e Qz225d Qz225c Qz225e.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qz32aa.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.


Theorem history_covered_modify_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (history_transfer_trans log en u v bs tx msg fence first Cov (history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Cov).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New & NewIndexes & NewOrder & NewLinks & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(conj(covered_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
(history_relocation_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links (history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.
End Qz32ad.

Module ReceiptHistoryCoveredTransfer.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qz2261 Qz220a Qz2254 Qz3 Qz1e67 Qz1eb6 Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz81 Qz129a Qze97 Qz12ab Qz8f2 Qz6ac Qz129f Qz129d Qz8c5 Qz1e69 Qz1eb8.
Import Qz225b Qz220e Qz225d Qz225c Qz225e.
Import ReceiptHistoryRelocationStep Qz32ad.
Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Import Parameters.

Theorem history_covered_account_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")address ->separated_account_commit_key tx address ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(history_covered_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en from address (proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold has_word in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End ReceiptHistoryCoveredTransfer.

Module Qz32af.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qzd65 Qz220f Qz220a Qz229a Qz220c Qz225c Qz220e Qz182f Qz225b Qz1839 Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qz156f Qzd52 Qz18 Qzdf2 Qz129e Qz2ac Qzd5d Qz81 Qz129a Qz55 Qzed2 Qz1659 Qzdd3 Qz1eae Qze97 Qz129c Qzc08 Qzf79 Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qzebc.
Import ReceiptHistoryRelocationStep Qz32aa.
Open Scope N_scope.
Import panProps.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Theorem history_created_transfer_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
has_word en(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
history_transfer_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
pose proof(modify_state_commit_journal_key en s ca (proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold has_word in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:preserves_reservations s z bs tx msg fence first).
{ intros X RX;refine(proj1(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(created_key_row z bs tx msg fence first ca account_row stop row
(created_key_keep s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
split.
{ pose proof(runtime_resident_set z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as TablesLast.
destruct(setter_layout_globals z last stop rv MapZ Stop Align Hi Eval)as(_ & top & Pt & _ & Le).
refine(covered_trans s z t tx msg _ (covered_trans z last t tx msg _
(covered_data last t tx msg (f_equal (@memory_globals F) End)(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End)))).
+ refine(covered_frame s z tx msg hp stop Ptr Stop (proj1 Span) Domain Byte (marked_links s tx Links) _).
exact(record_frame_owned s z bs pl rows n bo arr tx log builder msg fence first hp log journal_bytes
Tables (proj1 Layout) Ptr Own After Domain Byte (fun a Low Outside=>Write a (or_introl Low) ltac:(lia))).
+ destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
refine(covered_frame z last tx msg stop top Stop Pt (proj1 Le) D B
(marked_links z tx (fun spec I=>RowFrame spec I (Links spec I))) _).
exact(record_frame_peer z last bs pl rows n bo arr tx log builder msg fence first account_row _ ca value rv
(proj1 Layout) TablesLast Member ltac:(discriminate) ltac:(discriminate) Slot MapZ Tab Key Value Eval).
}
refine(history_relocation_trans log s z t bs tx msg fence first _ (history_relocation_trans log z last t bs tx msg fence first _
(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X (proj1 Layout) RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:resident_tx_key z (table_address row) ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(resident_tx_tables z last bs tx msg fence first account_row (table_address row) ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post & Keep & _).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p (or_intror I) W).
Qed.
End Qz32af.

Module Qz32b0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz225f Qz2262 Qz229a Qz24ce Qz2431 Qz2430 Qz2254 Qz225b Qz3 Qz1eb6 Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz81 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qz1eb4 Qze97 Qz5 Qz12ab Qz8f2 Qz6ac Qz6a5 Qz129f Qz129d Qz8c5 Qz1e69 Qz1eb8.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qz32af.
Open Scope N_scope.


Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.


Theorem history_created_modify_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->created_key en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (history_transfer_trans log en u v bs tx msg fence first Cov (history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Cov).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(created_key_keep en u bs tx msg fence first ca (fun X V=>proj1(proj2 Cov X V)) CK)as Held.
destruct(creation_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval)
as(New & NewIndexes & NewOrder & NewLinks & _).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_created_transfer_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links (history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).


Import Parameters.

Theorem history_readable_transfer_commit {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_account_commit_key tx sender \/created_key z bs tx msg fence first sender) ->
(separated_account_commit_key tx recipient \/created_key z bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\history_transfer_step log z t bs tx msg fence first.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout & Indexes & Floor & Links).
pose proof(transfer_table_bindings_at_reached en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_account_commit_key tx key \/created_key z bs tx msg fence first key)).
{ destruct(transfer_commit_reads_its_address en z sender recipient (proj1 Map) Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key & Addr & [Sep|Own]).
- destruct(commit_with_message z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)
as(New & NewIndexes & NewFloor & NewLinks & High & Message).
pose proof(history_covered_account_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact Step.
- destruct(creation_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)
as(New & NewIndexes & NewFloor & NewLinks & Keep & High & Message).
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact(history_created_modify_commit z t bs pl rows n bo arr tx log builder msg fence first ret key
Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run).
Qed.
End Qz32b0.

Module Qz32b1.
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
Import Qz1c5b Qzd65 Qz2244 Qz129a Qz2258 Qz182f Qz22f6 Qz3 Qz1 Qz44f Qz12bc Qz186f Qz1c51 Qz5d5 Qz81 Qzf19 Qz2f53 Qz203d Qze3 Qze99 Qze97 Qzf0d Qz5 Qz1e Qzddd Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem transfer_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
(runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\read_indexes s bs tx) ->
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
{ destruct Separated as[Lo|Hi];[exact(Qz2258.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key RM (proj2 Ix) Lo)|now left]. }
destruct(key_facts_of_lookup s bs tx key (proj2 Ix) L)as(Tx & Bl).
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
End Qz32b1.

Module Qz32b2.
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
Import Qz2262 Qz229a Qz2434 Qz2431 Qz2437 Qz2453 Qz2254 Qz2424 Qz22eb Qz220e Qz182f Qzd54 Qz3 Qz1eb6 Qz1 Qz24f7 Qz44f Qz1a9 Qz23 Qz12a0 Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz670 Qzddd Qz159.
Import ReceiptHistoryCoveredTransfer Qz32b0 ReceiptHistoryRelocationStep Qz32b1 Qzd52 Qz8f2 Qzf0d Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_indexed_commit input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_modify_state_commit) en ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "addr")addr ->readable_key bs tx msg fence first en addr ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
history_relocation_step log en t bs tx msg fence first.
Proof.
intros D start Site Path (R & Ix & Fields & Links) J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(dispatch_table_bounds input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order & K & Before & After & Cap).
destruct Key as[Sep|Created].
- assert(Range:separated_account_commit_key tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
exact(proj2(history_covered_account_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)).
- exact(proj2(history_created_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)).
Qed.
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).

Theorem history_nonce_word (X:word 64->N->Prop) base len watch input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached Qz1e.entry_call boot frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->memory t watch=memory s watch.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time RX Reg Cell JL BL WL WH.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\preserves_reservations s z bs tx msg fence first /\
memory z watch=memory s watch).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) Created). }
pose proof(proj1(proj2 L))as ReadIx.
pose proof(transfer_getter_tracked input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia) Floor ca (readable_key_reads bs tx msg fence first g ca Kg ReadIx) Arg
(conj(proj1 L)ReadIx) X (preserve_reservations_frame s g _ _ _ _ _ E X RX) watch
(conj WL(ex_intro _ base(ex_intro _ len(conj Reg Cell)))))as W.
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
- split;[|rewrite W,(f_equal memory E:memory g=memory s);reflexivity].
exact(preserve_reservations_trans s g z _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) Keep). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz & Rz & Wz).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(created_key_keep z u _ _ _ _ _ _ (fun X H=>proj1(relocation_heap z u _ _ _ _ _ hp top Frame X H)) Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
pose proof(history_indexed_commit input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as Keep.
pose proof(proj1(relocation_heap z u _ _ _ _ _ hp top Frame X (Rz X RX)))as Ru.
rewrite(f_equal memory End:memory t=memory last),(proj2(Keep X Ru) base len Reg (conj JL BL) watch Cell).
rewrite(table_older_words _ _ _ _ Frame watch);[exact Wz|].
destruct Live as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & Msg & Fit & _).
pose proof(table_heap_before _ _ _ _ Frame)as Old.
unfold heap_ptr_at in Ptr,Old;rewrite Old in Ptr;injection Ptr as <-.
lia.
Qed.
End Qz32b2.

Module Qz32b3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.

Import Qz1576.
Import Qzd65 Qzdef Qzc09 Qz10d5 Qz107e Qz8b7 Qz1180 Qz17c Qz15c6 Qz1e6f Qz114a Qz1a9 Qz6ad Qz152c Qz1aad Qz1321 Qz18 Qz2ac Qz15af Qz81 Qz2347 Qz15bf Qz1342 Qz165b Qz15c5 Qze99 Qze97 Qz5 Qz670 Qz1e Qz8f2 Qz6ac Qzc49 Qz159 Qz1b71 Qz22e7.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

(* Frame the shared block key workspace, including the branch of
   get_code that only fills the workspace before marking tx+40. *)
Theorem registered_key_area {F}(s t:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet bytes:
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a ->memory t a=memory s a) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
let Live:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links u in
Live s ->Live t.
Proof.
intros M Gl Dom Byte W Sub End (_ & _ & _ & TxEnd & Low) Live (Reg & Links).
assert(Keys:forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)by(intros;now rewrite Gl).
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(block_key_address bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
change(w2n hp<=scratchStart)in Max.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
split.
2:{ refine(payment_links_window s t bs tx msg fence first hp hp owns (block_key_address bs) 64 (w2n bs)
G H Stop (N.le_refl _) ltac:(right;split;lia) (or_introl Own) _ _ Dom Byte (N.le_refl _) (or_intror Prefix) _ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a X Y Off;apply W;lia. }
assert(RowWords:forall items,reusable_instance_group s hp owns items ->
forall a,lookup_layout_cell bs tx msg items a ->memory t a=memory s a).
{ intros items Group a [C|[C|[C|(r & b & len & R & Seg & C)]]];unfold contained_word in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg (Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold segment_apart in Far.
destruct Ready as(Base & _ & Str & Ready0).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(runtime_group_snapshot s bs tx msg fence first hp owns G H)as(os & fs & ws & _ & _ & _ & Group & Recover).
exact(Recover t hp Stop Al (conj(N.le_refl _)Max) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte (RowWords _ Group)).
- refine(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop (N.le_refl _) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs Dir Floors b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir ps rs zs floor Lists Floors b len Piece).
unfold contained_word in C;apply W;lia.
+ intros ix Name Ready Start b len Seg a C.
pose proof(instance_span s hp ix b len Ready Seg).
unfold contained_word in C;apply W;lia.
Qed.
End Qz32b3.

Module Qz32b4.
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
Import Qzd65 Qz184f Qz1837 Qz6aa Qz1787 Qzf7a Qz6a8 Qzd4 Qz3 Qz1 Qz1386 Qzed5 Qz18 Qzed2 Qzf7c Qzefe Qz11a9 Qz1829 Qze99 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qzf79 Qz6a5 Qzf83 Qz159 Qzc06 Qzd60 Qz8c5 Qzebc.
Open Scope N_scope.

Local Abbreviation setter := (function_body guestFn_htab_set).

Local Opaque evaluate guest_table guestAst.


Import Qz1d0a Qz107e Qz1051 Qz17c Qz1321 Qz2c04 Qz31e2 Qz3076 Qz3055 Qz15bf Qz1342 Qz22e7.

(* Warming replaces a single message row, possibly relocating its arrays.
   Neither the block and transaction rows nor the selected directory
   pieces belong to the row being updated. *)
Theorem registered_warm_query {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop) r hp key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
caller_table_links s ->covered_reads dir (w2n arr+128) (w2n tx) owns s ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->warm_query r hp key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links t /\covered_reads dir (w2n arr+128) (w2n tx) owns t.
Proof.
intros BsOwn TxOwn FenceOwn M (Group & Catalog) Links Covered Slot Row H Q ArgD Key Val Run.
destruct(warm_query_owned s t bs tx msg fence first r hp key value ret owns BsOwn TxOwn FenceOwn
M Group Slot Row H Q ArgD Key Val Run)as(Post & W & _ & top & Pt & Grow).
pose proof Group as(h0 & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first h0 old fresh warm owns)in L.
pose proof L as(Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
pose proof(heap_fold s hp h0 H Ptr)as E;subst h0.
destruct(warm_binding_spec s msg r Slot)as(spec & Member & AtSlot).
destruct(row_binding_member s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(reusable_address_unique s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a [B|[T|[Msg|(q & b & len & Iq & Seg & Cell)]]].
- exact(W bs 80 a BsOwn B).
- exact(W tx 72 a TxOwn T).
- apply(W fence _ a FenceOwn);unfold contained_word in *;clear -MF Fst Msg;lia.
- assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:table_address r<>table_address q)by(intro Bad;exact(nodup_app_distinct (old++fresh) warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(reusable_set_segment s t hp r key value ret (proj1 Row) H Max M ArgD Key Val Run b len a
Low Size End (proj1(apart_as_segments _ _)Peer b len Seg) Cell). }
pose proof(block_set_names s t ret M Run)as Names.
assert(Account:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts")).
{ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (setter,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
pose proof(Names (builder_index_name false)ltac:(cbn;tauto))as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof Covered as(h & parts & records & zones & ix & P & Frozen & Areas).
pose proof(heap_fold s hp h H P)as Eq;subst h.
split;[split;[exact Post|]|split].
- refine(frozen_cold_catalog s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm (w2n tx) parts records zones ix
M Catalog L Cold Pt Grow Account Name Dom Byte Frozen _).
intros b len Pick a C;exact(W b len a (proj1(Areas b len Pick)) C).
- exact(payment_cold_growth s t bs tx msg fence first hp top old fresh warm owns L Cold Pt Grow
(eq_trans(Names _ (or_introl eq_refl))Bs)(eq_trans(Names _ (or_intror(or_introl eq_refl)))Ts) Dom Byte Links).
- refine(covered_step dir (w2n arr+128) (w2n tx) owns s t hp top parts records zones ix
Covered Frozen M H Pt Grow Dom Byte Account Name _).
intros b len Pick a C;exact(W b len a (proj1(Areas b len Pick)) C).
Qed.
End Qz32b4.

Module Qz32b5.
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
Import Qz18d Qzd65 Qz1c6 Qz1cfc Qz1f00 Qz21bd Qz1d0a Qz8b7 Qzd4 Qz3 Qz1b0b Qz1 Qzf11 Qzd7b Qz4a Qzde Qz8b1 Qz18 Qz1374 Qz1c4d Qz3d2 Qz54 Qz6f5 Qz1659 Qz679 Qz1cfb Qzf0d Qz5 Qz670 Qzc08 Qz149 Qzd3 Qz159 Qzebc Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Import Qz32b4 Qz15bf Qz3076 Qz15c3 Qz22e9 Qz22e7.
Section Warm.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let Active:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.

Lemma warm_frame s t:state_frame t=state_frame s ->Active s ->Active t.
Proof.
intros Same (Reg & Links & Read).
exact(conj(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Reg)
(conj(caller_table_links_frame s t Same Links)(covered_same _ _ _ _ s t Same Read))).
Qed.

Lemma registered_address(s t:state 64 F) ev r hp addr ret:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Active s ->Active t.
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
apply(warm_frame fin t (eq_trans EndFrame Inner)).
pose proof(warm_frame s en eq_refl Init)as(Reg & Links & Read0).
exact(registered_warm_query en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
r hp addr (n2w 1) rv BsR TxR MsgR Men Reg Links Read0 (or_introl S152)
(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row) Hp (or_introl(or_intror(conj High Fit)))
eq_refl eq_refl eq_refl SetCall).
Qed.

Lemma registered_after(s t:state 64 F) ev r hp addr c ret:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Active s ->Active t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(warm_frame u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(warm_frame fin u Inner).
exact(registered_address en fin ev r hp addr rv Fr M Ev S168 (truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR (warm_frame s en eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact Init.
Qed.

Lemma registered_warm_local(s t o:state 64 F)root stack ev rec tail l (builder:Qz8b7.builder_region) a b c ck:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Active s ->Active t.
Proof.
intros M Original Name C0 E BsR TxR MsgR Init.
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
apply(warm_frame z t Ft).
exact(registered_after en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)
BsR TxR MsgR (warm_frame s en eq_refl Init)).
Qed.
End Warm.
End Qz32b5.

Module Qz32b6.
Import Qz1787.
Import Qz17c Qzf79 Qz3290 Qz1051.
Import Qz107e.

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
Import Qzd65 Qzdef Qz1d09 Qz182f Qz1c14 Qz1c28 Qz1c15 Qz1c24 Qz1d0a Qz1343 Qzef6 Qzf0c Qzd4 Qz3 Qz1385 Qzf18 Qz16a Qz1388 Qz1531 Qz138a Qzde Qz1c2d Qz11ff Qz473 Qz1019 Qzf20 Qz1bef Qz1c2b Qz1d08 Qzf21 Qz18 Qzdf7 Qzdf2 Qz9d Qze89 Qz67 Qz19a8 Qz1c51 Qz2ac Qz40 Qz123e Qz31e Qz81 Qz54 Qz1d0e Qz6f5 Qz1659 Qze97 Qz1828 Qzf0d Qz5 Qz670 Qzc08 Qz1010 Qz1577 Qz8f2 Qz6ac Qz1530 Qz6a5 Qz159 Qz8f Qz4f.
Import Qz137b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

Import Qz32b3 Qz32b4 Qz32b5 Qz31e0 Qz3076 Qz15bf Qz22e7 Qz1e6f Qz8b7 Qz22e9.
Lemma registered_warm_storage {F}(c t:state 64 F)bs pl rows n bo arr tx log buf msg fence first ev fl a b v ws dir floor packet bytes (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
216<=w2n bs ->mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log builder fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall p len,sel p len ->owns p len) ->
let Active:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) sel s in
Active c ->Active t.
Proof.
intros builder Floor M Fr Ev Sk Car Links Order Rx Run Sub Early Journal Incl Active (Rc & Lc & Reads).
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
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
assert(Q:warm_query b hp(block_key_address bs)).
{ right;refine(allocated_region_supplies_resident_query hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size (-> & ->) Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_ & _ & _ & _ & TF & FM & _).
pose proof(proj2 Order)as BT.
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
assert(Ie:Active e).
{ destruct(registered_key_area c e bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M G1 D1 B1 (fun ptr W=>U1 ptr W) Sub Early Journal (conj Rc Lc))as(R & L).
refine(conj R(conj L(covered_band dir tx (w2n arr+128) sel c e M Reads _ D1 B1 _ _ _))).
- intros h H;exists h;split;[exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))G1)H)|lia].
- exact(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))G1).
- exact(f_equal(fun g=>FLOOKUP g(builder_index_name false))G1).
- intros p len O Lo Hi x (Lx & _);apply U1;right;lia. }
destruct Ie as(Re0 & Le & Read).
assert(BsO:owns bs 80)by(apply Sub;left;left;left;split;reflexivity).
assert(TxO:owns tx 72)by(apply Sub;left;right;split;reflexivity).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
destruct(registered_warm_query e u2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns b hp _ _ v2
BsO TxO FenceO Me Re0 Le (covered_incl e dir _ _ sel owns Incl Read) (or_intror Field) Tb2 Hp Q T K V Run2)as(Ru & Lu & Cu).
destruct(warm_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u2 _ Final (conj Ru(conj Lu Cu)))as(Rf & Lf & _).
refine(conj Rf(conj Lf (covered_same _ _ _ _ u2 _ Final _))).
destruct(warm_query_owned e u2 bs tx msg fence first b hp _ _ v2 owns BsO TxO FenceO Me (proj1 Re0)
(or_intror Field) Tb2 Hp Q T K V Run2)as(_ & Words & _ & top & Pt & Grow).
pose proof(block_set_names e u2 v2 Me Run2)as Names.
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) sel e u2 Me Read _ Dom Byte _ (Names (builder_index_name false) ltac:(cbn;tauto)) _).
- intros h H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;exists top;auto.
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_htab_set,e)(proj1 Me) _ _ _ Run2);vm_compute;reflexivity.
- intros p len O _ _ x Cell;exact(Words p len x (Incl p len O) Cell).
Qed.
End Qz32b6.

Module Qz32b7.
Import Qzd65 Qz22e9 Qz8b7 Qz4a Qz54 Qz2347 Qzd4 Qz2e16 Qz3059 Qz234e Qz30f3.
Import Qz137b.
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
Import Qzdef Qz2ef Qz4f5 Qz1c6 Qz1c32 Qz1c46 Qz1c25 Qz1c0f Qz1c44 Qz101e Qz8b7 Qz3 Qz1 Qz1262 Qz16a Qz1384 Qz1386 Qz1531 Qz184e Qz1270 Qz11ff Qzd52 Qz18 Qzdf7 Qz9d Qz67 Qz2ac Qz102a Qz1024 Qze1 Qz31e Qz1c3b Qz81 Qzf19 Qz30f2 Qz30c9 Qze3 Qze97 Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1530 Qz159 Qz8f Qz14fd Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.


Import list.
Import alist.




Import Qz31cb Qz31c8 Qz1e6f Qz15bf Qz15c3 Qz22e7 Qz673 Qzdef Qz662 Qz6a5 Qz8c5 Qzd62 Qz670.
Import alignment.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.

Lemma transient_frame (s t:state 64 F):state_frame t=state_frame s ->G s ->G t.
Proof.
intros Same (R & W);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same R)|exact(caller_table_links_frame s t Same W)].
Qed.

Lemma transient_query (s:state 64 F):G s ->owned_query 52 owns (block_key_address bs).
Proof.
intros(R & _).
set(key:=block_key_address bs).
assert(Own:owns key 64)by(apply Cover;left;left;apply Qzdef.active_key_region).
pose proof(proj1 R)as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B).
destruct(B key 64 Own)as(_ & _ & Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
split;[exact Fit|].
assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j & J & ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address key 52 j Fit J).
pose proof(N.div_mod (w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod (w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt (w2n key+j)8 ltac:(discriminate));lia.
Qed.

Theorem registered_transient_tail (start u t:state 64 F) f rest ret:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
mapped start ->reached Qz1e.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
has_word u(strlit "k")(block_key_address bs) ->creation_journal_names u log ->G u ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros args site M At Kind Key Names Gu Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz81.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.

pose proof(proj1(proj1 Gu))as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
destruct(transient_frame u en eq_refl Gu)as(Reg & Links).
apply(transient_frame z (empty_locals(set_locals(locals u)z)) eq_refl).
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qz1024.call_child _ _ _ _ _ _ _ Here En))as Visit.
set(spec:=Build_record_table 64 52 56 8).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
assert(Mut:~List.In(record_offset spec)[8;24;40;56])by(vm_compute;intuition discriminate).
destruct Kind as[->| ->].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
destruct(payment_mutable_jset en z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab (block_key_address bs) val v
(path_mapped _ _ _ _ M Visit) Cover Names Bounds Member (N.le_refl _) Slot Mut (transient_query u Gu)
T K V Reg Body Links)as(R & W & _);exact(conj R W).
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
destruct(payment_mutable_jdel en z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab (block_key_address bs) v
(path_mapped _ _ _ _ M Visit) Cover Names Bounds Room Member Mut Slot T K Reg Body Links)as(R & W & _);exact(conj R W).
Qed.
End Driver.
End Qz32b7.

Module Qz32b8.
Import Qzd65 Qz22e9 Qz8b7 Qz4a Qz54 Qz2347 Qzd4 Qz2e16 Qz2348 Qzddd Qz32b7.
Import Qz137b.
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
Import Qzdef Qz2ef Qz4f5 Qz1c6 Qz1c32 Qz1c46 Qz1c25 Qz1c0f Qz1c44 Qz101e Qz8b7 Qz3 Qz1 Qz1262 Qz16a Qz1384 Qz1386 Qz1531 Qz184e Qz1270 Qz11ff Qzd52 Qz18 Qzdf7 Qz9d Qz67 Qz2ac Qz102a Qz1024 Qze1 Qz31e Qz1c3b Qz81 Qzf19 Qz30f2 Qz30c9 Qze3 Qze97 Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1530 Qz159 Qz8f Qz14fd Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.


Import list.
Import alist.




Import Qz31cb Qz31c8 Qz1e6f Qz15bf Qz15c3 Qz22e7 Qz673 Qzdef Qz662 Qz6a5 Qz8c5 Qzd62 Qz670.
Import alignment.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.


Theorem registered_transient (start e t:state 64 F) ret:
mapped start ->reached Qz1e.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
sok(params(strlit "set_transient_storage"))e ->creation_journal_names e log ->G e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros M0 At (Early & After) KeyGap Sk So Names0 Init Run.
pose proof(proj1(proj1 Init))as R.
pose proof Bounds as(_ & JB & BA & AT & _).
pose proof(path_mapped _ _ _ _ M0 At)as M.

pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz11ff.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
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

assert(Own:owns (block_key_address bs) 64)by(apply Cover;left;left;apply Qzdef.active_key_region).
assert(Gx:globals x2=globals e)by exact(eq_trans G2 G1).
assert(N2:creation_journal_names x2 log)by(unfold creation_journal_names;rewrite Gx;exact Names0).
assert(ScratchRoom:w2n(block_key_address bs)+52<=w2n arr+128)by lia.
assert(R2:G x2).
{ split.
- exact(registered_key_scratch_frame e x2 bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns
(block_key_address bs) 52 M (proj1 Init) (or_intror(conj eq_refl(conj eq_refl ScratchRoom))) Early ltac:(lia) Own
Gx (eq_trans Dom2 D1) (eq_trans B2 B1) W).
- refine(payment_links_window e x2 bs tx msg fence first h h owns (block_key_address bs) 64 0 R Hp
ltac:(unfold heap_ptr_at;rewrite Gx;exact Hp) (N.le_refl _) (or_intror(conj Early After)) (or_introl Own)
_ _ (eq_trans Dom2 D1) (eq_trans B2 B1) (N.le_0_l _) (or_introl eq_refl) _ (proj2 Init)).
+ now rewrite Gx.
+ now rewrite Gx.
+ intros a _ _ Away;apply W;lia. }
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with |-G ?last=>apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns t2 last eq_refl)end.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(registered_transient_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start x2 t2 (strlit "jdel") [] ret
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) K2 N2 R2 Ey).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & AllocRoom & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(AllocRoom Hi);change(w2n(n2w 32:word 64))with 32 in AllocRoom.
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
set(top:=heap_next h(n2w 32))in *.
assert(G5all:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord top))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G5all,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(Step:table_heap_frame x2 x5 h top).
{ constructor.
- unfold heap_ptr_at;rewrite Gx;exact Hp.
- unfold heap_ptr_at;rewrite G5all,FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold top,heap_next;apply aligned_align.
- lia.
- apply RestG;discriminate.
- apply RestG;discriminate.
- exact(eq_trans D5 D4').
- exact(eq_trans B5 B4).
- exact Keep. }
assert(R5:G x5).
{ split.
- refine(registered_table_heap_frame x2 x5 bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes h top
(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ L2)) (proj1 R2) (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Step _ _);
apply RestG;discriminate.
- exact(payment_runtime_frame x2 x5 bs tx msg fence first owns h top (proj1(proj1 R2)) Step (proj2 R2)). }
assert(N5:creation_journal_names x5 log).
{ unfold creation_journal_names;rewrite !RestG by discriminate;exact N2. }
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
lazymatch goal with |-_ /\caller_table_links ?last=>apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns t4 last eq_refl)end.
exact(registered_transient_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) K5 N5 R5 Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Driver.
End Qz32b8.

Module Qz32b9.
Import Qz8b7.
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
Import Qzd65 Qzdef Qz1d09 Qz182f Qz1c14 Qz1c28 Qz1c15 Qz1c24 Qz1d0a Qz1343 Qzef6 Qzf0c Qzd4 Qz3 Qz1385 Qzf18 Qz16a Qz1388 Qz1531 Qz138a Qzde Qz1c2d Qz11ff Qz473 Qz1019 Qzf20 Qz1bef Qz1c2b Qz1d08 Qzf21 Qz18 Qzdf7 Qzdf2 Qz9d Qze89 Qz67 Qz19a8 Qz1c51 Qz2ac Qz40 Qz123e Qz31e Qz81 Qz54 Qz1d0e Qz6f5 Qz1659 Qze97 Qz1828 Qzf0d Qz5 Qz670 Qzc08 Qz1010 Qz1577 Qz8f2 Qz6ac Qz1530 Qz6a5 Qz159 Qz8f Qz4f.
Import Qz137b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

Import Qz32b3 Qz32b6 Qz3076 Qz31e0 Qz107e.
Import Qz32b7 Qz32b8 Qz15bf Qz22e7 Qz1e6f Qzd62 Qz234e Qz2347 Qz165c Qz26ec Qz152d Qz1528 Qze97 Qz54.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.


Variable sel:word 64->N->Prop.
Hypothesis Incl:forall b len,sel b len ->owns b len.
Let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=F).

Theorem registered_load_writer (h x z:state 64 F) ev rec kb a b site f args body ls rt r:
let builder:=BuilderKeyBuffer buf in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
load_writers f=true ->lreach(function_body guestFn_op_sload)h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
f<>strlit "get_storage" ->qbb h ev rec x ->G x ->Read x ->G z /\Read z.
Proof.
intros builder M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Early OtherFn Bank Rx ReadX.
pose proof Bounds as(Before & JB & BA & AT & AF).
assert(Sub:forall p len,message_table_regions bs pl rows n bo arr tx log builder fence first p len ->owns p len)
by(intros p len O;apply Cover;now left).
assert(RM:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first)
by(exact(runtime_subset x bs tx msg fence first _ owns (proj1(proj1 Rx)) Sub)).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Above:globals z=globals x ->
(forall p,w2n arr+128<=w2n p ->memory z p=memory x p) ->Read z).
{ intros Gl Words;refine(covered_band dir tx (w2n arr+128) sel x z Mx ReadX _ D B _ _ _).
- intros h0 H;exists h0;split;[unfold heap_ptr_at;now rewrite Gl|lia].
- now rewrite Gl.
- now rewrite Gl.
- intros p len O Lo _ y (Ly & _);apply Words;lia. }
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof Order as(Lo & Hi).
pose proof(All _ _ (lreach_reached _ _ _ _ At))as Sx.
unfold load_writers in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia) At Here En Body Flow)as(Gl & W).
split;[|apply Above;[exact Gl|intros p LoP;apply W;right;lia]].
rename W into Words;rename KB into Kgap.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp0 & os & fs & warm0 & H & Al & Max & BL & TL & MF0 & Fst & Limit & _).
split.
* refine(registered_heap_above x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (w2n bs)
(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (proj1 Rx) Prefix (N.le_refl _) ltac:(lia) ltac:(lia) _ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
* assert(show_fence:w2n fence<=w2n hp0)by lia. refine(payment_links_window x z bs tx msg fence first hp0 hp0 owns hp0 0 (w2n bs)
(proj1(proj1 Rx)) H _ (N.le_refl _) (or_introl (show_fence)) (or_intror eq_refl) _ _ D B (N.le_refl _) (or_intror Prefix) _ (proj2 Rx)).
-- unfold heap_ptr_at;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
- apply bool_decide_spec in Other.
assert(Quiet:evm_quiet_fn f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Other as[->|[->| ->]].
+ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C Sx
ltac:(pose proof(w2n_lt tx);lia) Body)as(Gl & _ & _ & _ & W & _).
split;[exact(registered_key_area x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
Mx Gl D B W Sub Early Bounds Rx)|].
apply Above;[exact Gl|intros p Low;apply W;right;lia].
+ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB (All _ _ (reached_root _ _)) Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
set(c:=set_locals ls(dec_clock x)).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x c eq_refl Rx)as Rc.
destruct(registered_warm_storage c z bs pl rows n bo arr tx log buf msg fence first ev fl a' b' v ws dir floor packet bytes owns sel
ltac:(lia) Mx Fr (proj1(proj1(proj1(proj1 Bank)))) Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L
Order (rt_same x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl) Body Sub Early Bounds Incl
(conj(proj1 Rc)(conj(proj2 Rc)(covered_same _ _ _ _ x c eq_refl ReadX))))as(R & LinksZ & ReadZ).
exact(conj(conj R LinksZ)ReadZ).
+ contradiction.
Qed.
End Driver.
End Qz32b9.

Module Qz32ba.
Import Qz1051.
Import Qz8b7 Qz30cb Qz30f6 Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz1ef9 Qz21a3 Qz2360 Qz165e Qzd4 Qz17c Qzf98 Qz4a Qzde Qz1abc Qzd52 Qz473 Qz18 Qz1b1e Qz1c51 Qz31e Qz81 Qz316e Qz30ce Qz5 Qzdde Qz1e Qz159 Qz173 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz1576 Qz234e Qz3102 Qz32b9 Qz32b7 Qz31e0 Qz3076 Qz8b7 Qz15bf Qz22e7 Qz1e6f Qzd62 Qz159 Qz4f Qz54 Qz670.

Import Qz32b3 Qz165c Qz2347 Qz1cfe.
Import Qz3170 Qz107e.
Section Quiet.
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun u:S=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links u.
Let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory).
Definition quiet_registration (x:S):=G x /\Read x.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma quiet_older (x y:S):mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->
quiet_registration x ->quiet_registration y.
Proof.
intros Mx D B Keys W (Rx & C).
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split;[exact(payment_below_heap bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys (fun a Bound=>W a (N.le_trans _ _ _ Bound Max)) Rx)|].
refine(covered_band dir tx (w2n arr+128) sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q (_ & Eq);apply W;lia.
Qed.


Lemma quiet_operand_keep x y:mapped x ->operand_heap x y ->quiet_registration x ->quiet_registration y.
Proof.
intros M (Gl & D & B & W);exact(quiet_older x y M D B ltac:(intros;now rewrite Gl) W).
Qed.

Context (cacheTag:storage_pin).
Lemma registered_quiet_expand (start x t h:S) ev rec ws kb X site args p ls rt r:
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->
Qz81.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t /\(quiet_registration x ->quiet_registration t).
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After ((((R & Sx & Bank & Cell) & Layout & High) & Bf & Ba) & Rx).
split.
- exact(bundle_setup_expand cacheTag start x t h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r Cs Root Here M Fe Gap Enter Body Fl Before After (conj(conj(conj(conj R(conj Sx(conj Bank Cell)))(conj Layout High))(conj Bf Ba))Rx)).
-
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(quiet_older x t M Dom Be _ Low).
intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
+ exact(K key A).
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
Qed.
End Quiet.
End Qz32ba.

Module Qz32bb.
Import Qz1572 Qz2480 Qz1845.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Import Qz1458 Qz1787 Qz1573.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz177f Qz15bc.
Import Qz1843 Qz1831 Qzebc Qz1844.
Theorem registered_transaction_query_set (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->query_tx_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,heap_ptr_at t hp /\table_address row=dst /\truncate_row t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(query_tx_tables s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(query_tx_key_at s dst key hp item Supported H ltac:(congruence) RR)as(Rdy & JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(read_directory_insert s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value JK Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & Origin & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(table_address item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i & Off & Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(mutable_field_apart s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold gas_cell in Same|-*;rewrite (proj2 Tframe) in Same.
+ change(memory s(tx+n2w i)%w=Word(table_address item))in Same;congruence.
+ unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:catalog_protected_region parts records zones packet(w2n stop-w2n packet) ->
catalog_protected_region more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet & Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(catalog_warm_rows_after_peer_set s t hp top directory parts records zones more records zones msg Dir Growth (proj1 Span) Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold contained_word in *;lia].
Qed.
End Qz32bb.

Module Qz32bc.
Import Qz1659.
Import Qz229a Qz22eb Qz182f Qz1b0b.
Import Qz22e9 Qz32bb Qz1e68 Qz25d2 Qz2480 Qz1ebf Qz2347 Qz2482 Qz22e7.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Theorem readable_account_jset {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped entry ->reached commit entry jset s ->has_word entry(strlit "addr")key ->(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->
(forall b len,base b len ->owns b len) ->reg s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
caller_table_links s ->reg t /\caller_table_links t.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap Run Links.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
pose proof Ptr as H.
destruct(commit_jset_operands entry s tx (proj1 M) At Ts)as(tab & arg & val & _ & Slot & Tab & Key & Value).
pose proof(modify_state_commit_journal_key entry s key (proj1 M) Addr At)as K0.
change(has_word s(strlit "key")key)in K0;unfold has_word in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer commit entry s t h log tab key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R H Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
assert(TxWord:forall i,i<=64 ->gas_cell en tx i=gas_cell s tx i).
{ intros i Bound;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Field:gas_cell en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first h top owns log journal_bytes 0 (proj1 R) H Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown) _ _ Dom Byte (N.le_0_l _) (or_introl eq_refl) _ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Entries:preserves_reservations s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/owns b len).
refine(runtime_table_restriction en bs tx msg fence first both extra (fun b len I=>or_introl I) _).
exact(reserved_tables_across_journal s en bs tx msg fence first h top both log
(combine_runtime_regions s bs tx msg fence first extra owns Rt (proj1 R)) H Top Al Span Before After (or_intror Jown)
(Nm _ (or_introl eq_refl))(Nm _ (or_intror(or_introl eq_refl))) Dom Byte Write). }
assert(Qen:(separated_block_account_key bs key \/created_key en bs tx msg fence first key)).
{ destruct Q as[Sep|New];[now left|right;exact(created_key_keep s en _ _ _ _ _ _ Entries New)]. }
assert(Query:query_tx_key en tab key).
{ pose proof(proj1 Ren)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Te & _).
destruct(proj1(proj2(L bs tx Bs Te)) modified_account_spec Member)as(hr & r & Pr & Sr & Tr).
change(gas_cell en tx 16=Word(table_address r))in Sr.
assert(A:table_address r=tab)by congruence.
exists hr,r;exact(conj Pr(conj A(conj Tr(account_query en bs tx msg fence first owns tab hr r key
(proj1 Ren)(proj1(L bs tx Bs Te))Qen Field Pr A Tr)))). }
destruct(registered_transaction_query_set false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop modified_account_spec tab key val v owns
Base Me Ren Member ltac:(cbn;tauto || intuition discriminate) Query Field T K V Exec)as((hi & row & Hp & Address & New) & Rfin & Cells).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rfin)|].
apply(caller_table_links_frame fin t End).
exact(payment_runtime_set_by en fin bs tx msg fence first owns false modified_account_spec tab key val v (proj1 Ren)
ltac:(apply Base;left;left;left;left;auto) ltac:(apply Base;left;left;right;auto)
L ltac:(intro FalseEq;discriminate FalseEq) Member Field Me T K V (or_introl Query) Exec).
Qed.
End Qz32bc.

Module Qz32bd.
Import Qz32bc Qz31ca Qz25d4 Qz1ebf Qz1e Qze3.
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
Import Qzd65 Qz22e9 Qz8b7 Qz3 Qz1e66 Qz1e67 Qz1 Qz1e6f Qzd62 Qz18 Qz2ac Qz673 Qz81 Qz8b8 Qz2348 Qz31cb Qz15bf Qz15c3 Qz2d29 Qz1e6b Qz159 Qzddd Qz8c5 Qz1e69 Qz22e7.
Import Qz670 Qz54.
Import Qz1e6a Qz1ea6 Qzf0d Qz1659 Qz4f.
Open Scope N_scope.

Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Theorem destruct_account_commit input ctxt s0 k en t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) commit en ->
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->(owned_query 20 owns key \/separated_block_account_key bs key) ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->reg t /\caller_table_links t.
Proof.
intros D Root base reg Map Key Q Base Room (J & Cap) Geo Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s=>reg s /\caller_table_links s).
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
destruct Q as[Q|Sep].
2:{ destruct Geo as(Lo & Hi & Arr & Tx & Floor).
exact(readable_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map At Key (or_introl Sep) Base R Lo ltac:(lia) ltac:(lia) ltac:(lia) (proj1 Names)(proj2 Names) Eval W). }
destruct(payment_mutable_jset u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns commit_account_spec tab key val value
(path_mapped _ _ _ _ Map At) Base Names Geo ltac:(unfold tx_rows,commit_account_spec;cbn[List.In];tauto)
ltac:(unfold commit_account_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate)
Q Tab Ku Value R Eval W)as(Rt & L & Cells).
exact(conj Rt L).
+ pose proof(transfer_table_bindings_at_reached en u commit clear_storage (or_introl eq_refl) Code At)as Bind.
assert(Names:creation_journal_names u log).
{ split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
pose proof(proj1 R)as(h & _ & _ & _ & _ & _ & _ & Gap & _ & _ & _ & _ & Bs & Ts & _).
destruct(clear_storage_key input ctxt s0 k u clear_storage u bs tx log D
(reached_trans _ _ _ _ _ _ Root At)(reached_root _ _) Bs Ts (proj1 Names) Gap)as(Buf & End).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
exact(proj1(history_clear_word u v lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value
(path_mapped _ _ _ _ Map At) Base Room Names Geo Buf ltac:(lia)
heap_limit (or_intror(N.le_refl _)) R Eval ltac:(lia) W)).
Qed.
End Qz32bd.

Module Qz32be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e14 Qz8d7 Qz1d35 Qz1c6c Qz60c Qz479 Qz4f5 Qz56 Qz55 Qz54 Qze3 Qz81 Qz31e Qz8b8 Qz477 Qz473 Qz616 Qz18 Qz1e Qze1 Qz2ac Qzddd Qz159 Qz15bf Qzf0d Qz107e Qz1 Qz5 Qz3 Qz67 Qz4f Qz1d47 Qz1d45 Qz709 Qz1d34 Qz123e Qz173 Qz2b5 Qz17c ProtectedGlobal Qz48f Qz150a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1e61.

(* A scratch key can be read using the table links carried by Q. Give
   the setter both invariants at once, including at the first call. *)
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation registered s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Hypotheses (Room:w2n msg+176<=w2n packet)(Owned:owns packet bytes)(Before:forall a,watch a ->w2n a+8<=w2n packet).

Theorem read_joint_at_allocations (root:prog 64)
(Checked:invariant_check pure_statement (phrase_tree_check account_witness_site deployable_leaf 7) root=true)
(Q:state 64 F->Prop) t rv:
(forall s z h top,registered s ->table_heap_frame s z h top ->
(memory z=memory s \/(reached root entry (function_body guestFn_acct_empty)s /\
exists v,evaluate(function_body guestFn_acct_empty,s)=(Some(panSem.Return v),z))) ->Q s ->Q z) ->
(forall site f args x body ls rt r z,f=strlit "htab_set" ->
reached root entry site x ->calls_here site f args ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
lower<=clock z ->registered call ->Q call ->Q z /\registered z /\forall a,watch a ->memory z a=memory call a) ->
(forall body x z v,(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->Q x ->Q z) ->
mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->
lower<=clock t ->(forall body x z v,(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->registered z /\forall a,watch a ->memory z a=memory x a) ->registered entry ->Q entry ->
Q t /\registered t /\forall a,watch a ->memory t a=memory entry a.
Proof.
intros FrameQ SetterQ WitnessQ M Run Time Witness Init InitialQ.
set(P:=fun s:state 64 F=>Q s /\registered s /\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Eq Dom Byte (Observe & (Gr & Cat) & W).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
pose proof Gr as(h & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[exact(FrameQ s z h h (conj Gr Cat) Fr (or_introl Mem) Observe)|].
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms (conj Gr Cat) Owned Room Fr _ _);now rewrite Gl|
intros a A;rewrite Mem;exact(W a A)]. }
assert(Leaves:forall site f args x body ls rt r z,deployable_leaf f=true ->reached root entry site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->P call ->P z).
{ intros site f args x body ls rt r z Leaf At Here Enter call Ev Flow Cut (Observe & Reg & W).
unfold deployable_leaf in Leaf;apply orb_true_iff in Leaf as[Other|Empty].
- apply orb_true_iff in Other as[Setter|Storage];apply bool_decide_spec in Setter ||apply bool_decide_spec in Storage.
+ destruct(SetterQ site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg Observe)as(Obs & R & K).
split;[exact Obs|].
split;[exact R|intros a Seen;exact(eq_trans(K a Seen)(W a Seen))].
+ subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "ws_storage_root_of") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached root entry site x _ args body ls rt At Here Enter)as Root.
assert(Fn:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(Witness _ call z v (or_intror eq_refl) Root Ev Cut Reg)as(R & K).
split;[exact(WitnessQ _ call z v (or_intror eq_refl) Root Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))).
- apply bool_decide_spec in Empty;subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "acct_empty") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(entry_reached root entry site x _ args body ls rt At Here Enter)as Inside.
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
pose proof(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
destruct(empty_account_floor (w2n h)call z _ Mx (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Ev I)as(top & Top & Grow).
destruct(empty_account_alignment call z _ Mx (ex_intro _ h(conj Ptr Al)) Ev I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older call z h v Mx Ptr Max Ev)as Keep.
assert(Names:forall k,List.In k dispatch_names ->FLOOKUP(globals z)k=FLOOKUP(globals call)k).
{ intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(full_globals_sound k _ (preserves_key_sound k 5) (function_body guestFn_acct_empty) (Keys k K) call z _ (proj1 Mx) Ev). }
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
assert(Frame:table_heap_frame call z h top).
{ constructor;[exact Ptr|exact Top|exact Align|exact Grow|apply Names;cbn;tauto|apply Names;cbn;tauto|exact D|exact B|intros a Low;apply Keep;lia]. }
split;[exact(FrameQ call z h top Reg Frame (or_intror(conj Inside(ex_intro _ v Ev))) Observe)|].
split;[refine(registered_table_heap_frame call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mx Reg Owned Room Frame _ _);apply Names;cbn;tauto|].
intros a Seen;rewrite <-(W a Seen);apply Keep;pose proof(Before a Seen);pose proof(Fits packet bytes Owned);lia. }
assert(Atom:forall q x r z,account_witness_site q=true ->reached root entry q x ->evaluate(q,x)=(r,z) ->
launch_flow r ->lower<=clock z ->P x ->P z).
{ intros q x r z Match At Ev Flow Cut (Observe & Reg & W);apply account_witness_site_exact in Match;subst q.
destruct(witness_flow_return x z r (path_code _ _ (proj1 M) _ _ At) Ev Flow)as[v ->].
destruct(Witness _ x z v (or_introl eq_refl) At Ev Cut Reg)as(R & K).
split;[exact(WitnessQ _ x z v (or_introl eq_refl) At Ev Cut Reg Observe)|].
exact(conj R (fun a Seen=>eq_trans(K a Seen)(W a Seen))). }
assert(Plan:preserves_phrase root entry P root).
{ apply(mapped_invariant_check root entry P pure_statement (phrase_tree_check account_witness_site deployable_leaf 7) root M Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
exact(Same s z Ms (arithmetic_read_only_sound no_reads no_reads_sound p Pure s z o (proj1 Ms) Ev) D B Live).
- intros site f args Good Here x body ls rt r z At Live Enter Ev Flow.
pose proof(entry_reached root entry site x f args body ls rt At Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(checked_phrase_tree root entry P lower account_witness_site deployable_leaf M Same Atom Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia)
(Same x (set_locals ls(dec_clock x)) (path_mapped _ _ _ _ M At) eq_refl eq_refl eq_refl Live)).
- exact Checked. }
exact(Plan entry _ t(reached_root _ _)(conj InitialQ(conj Init(fun _ _=>eq_refl))) Run I).
Qed.
End Registration.
End Qz32be.

Module Qz32bf.
Import Qz15bf Qz15bc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz137a Qz1572 Qz1574 Qz182d Qz181c Qz6aa Qz1787 Qz107e Qz8b7 Qz114d Qz116d Qz118d Qz114f Qz6a8 Qzd4 Qz3 Qz2b5 Qz1 Qzd62 Qz4a Qzd5e Qz18 Qz143c Qzc0c Qzd5d Qzed2 Qz1395 Qze97 Qz670 Qzc08 Qzd5f Qz6a5 Qz159 Qzc06 Qzd60 Qz8c5 Qz10e4.
Import Qz1575.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Theorem registered_mark_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_heap s bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet (w2n stop-w2n packet) ->
mark_slot s bs tx dst ->supported_mark s owns dst key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_heap t bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet (w2n stop-w2n packet) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M (Runtime & Cat) Slot Supported Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(mark_tables s t bs tx msg fence first dst key value ret owns BsO TxO FenceO M Runtime Slot Supported Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Packet & IndexGap).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len O)|].
- destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(split_mark s bs tx dst old fresh Block Tx Slot)as(front & item & post & ListEq & Di & WhichItem & Replace).
set(peers:=front++post).
assert(Item:List.In item(old++fresh))by(rewrite ListEq;apply in_elt).
pose proof(proj1(proj1 Group item Item))as RR.
pose proof(widen_mark s hp owns extended item key (fun b len Own=>or_introl Own)(Supported hp item H ltac:(congruence) RR))as JK.
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(mark_directory_insert s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value JK Ne ExtBounds Dir Al Limit (Strong item Item WhichItem)
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
destruct(Replace arrays)as(oldNew & freshNew & NewList & Bind & FromOld).
fold new in NewList,FromOld.
assert(InclNew:forall r,List.In r(oldNew++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
destruct(Bind t Bot Bft)as[BoN TxN].
exists top,more,records,zones,oldNew,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact BoN|split;[exact TxN|]]]].
split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exact New. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- destruct(FromOld r OldR)as[->|OldIn];[exfalso;exact(Ne new PeerR eq_refl)|now left].
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
destruct Packet as((p & size & Cover & L & R) & Sep).
split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep].
Qed.
End Qz32bf.

Module Qz32c0.
Import Qz473 Qz31e.
Import List.
Import Qz4f.
Import Qzd62 Qz15bc.
Import ListNotations.
Import Qz670 Qz81 Qz477 Qz54.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz873 Qz874 Qz6aa Qz3 Qz1 Qz1e62 Qz150a Qz18 Qz2ac Qz673 Qz123e Qz304e Qz2482 Qz5 Qz6a5 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Parameters.
Import Qzd65 Qz1574 Qz1575 Qz2480 Qz1572 Qz8b7 Qzd4 Qz4a Qzc0c Qz32bf Qz15bf Qze97 Qzf0d Qzc08 Qz159 Qzd60 Qz8c5 Qzebc Qz22e7 Qzeed Qzed2 Qz1839.

(* Select the actual linked row. Its width is determined by the field
   read by the getter, including on an empty account table. *)
Lemma scratch_account_key {F}(s:state 64 F)bs tx msg fence first owns dst key:
runtime_tables_owning s bs tx msg fence first owns ->caller_table_links s ->
(gas_cell s tx 8=Word dst \/gas_cell s bs 72=Word dst) ->
w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
query_tx_key s dst key.
Proof.
intros (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Links Slots Hi Fit.
destruct(Links bs tx Bs Ts)as(_ & Fields & hb & br & Pb & Sb & Rb & Wb).
destruct Slots as[T|B].
- set(spec:=Build_record_table 8 20 24 32).
assert(I:List.In spec tx_rows)by(left;reflexivity).
destruct(Fields spec I)as(h & q & P & S & Tr).
change(gas_cell s tx 8=Word(table_address q))in S.
rewrite S in T;injection T as <-.
destruct(row_binding_member s tx tx_rows fresh spec Tx I)as(pre & r & post & Eq & (_ & Field) & Width & _).
change(gas_cell s tx 8=Word(table_address r))in Field.
assert(In:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(reusable_address_unique s hp h r q (proj1(proj1 Gr r In))(proj1 Tr));congruence).
subst r;exists h,q;split;[exact P|split;[reflexivity|split;[exact Tr|left;split;[exact Hi|now rewrite Width]]]].
- rewrite(proj2 Sb)in B;injection B as <-.
exists hb,br;split;[exact Pb|split;[reflexivity|split;[exact Rb|left;split;[exact Hi|now rewrite Wb]]]].
Qed.

Theorem linked_getter_setters {F} deploy (Source:creation_read_root deploy)(en:state 64 F) lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) arg:
mapped en ->(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")arg ->
(forall (call:state 64 F) dst,runtime_tables_owning call bs tx msg fence first owns ->caller_table_links call ->
(gas_cell call tx 8=Word dst \/gas_cell call bs 72=Word dst) ->query_tx_key call dst arg) ->
forall site args x body ls rt r z,
reached deploy en site x ->calls_here site (strlit "htab_set") args ->
Qz81.entry_call x (strlit "htab_set") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
lower<=clock z ->registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links call ->caller_table_links z /\
registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->Qz670.contained_word b len a ->memory z a=memory call a.
Proof.
intros M Sub Addr Resolve site args x body ls rt r z At Here Enter call Ev Flow Cut Live Links.
pose proof(proj1 Live)as Reg.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached deploy en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(read_set_destination deploy en call Source (proj1 M) Inside)as(field & holder & dst & key & Kind & Fields).
pose proof Reg as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
- rewrite Ts in G;injection G as <-;pose proof(creation_read_key deploy en call arg key Source (proj1 M) Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links (or_introl Slot))as Q.
split.
+ exact(payment_runtime_set_by call z bs tx msg fence first owns false (Build_record_table 8 20 24 32)
dst arg (n2w 1) v Reg B T0 Links ltac:(intro E;discriminate E) ltac:(left;reflexivity)
Slot Mx Dst Key Val (or_introl Q) Ev).
+ refine(registered_mark_set call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg (n2w 1) v owns
Sub Mx Live _ (linked_mark_support call owns dst arg Q) Dst Key Val Ev).
right;exists (Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact Slot]].
- rewrite Bs in G;injection G as <-;pose proof(creation_read_key deploy en call arg key Source (proj1 M) Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links (or_intror Slot))as Q.
split.
+ exact(payment_runtime_set_by call z bs tx msg fence first owns true account_index_table
dst arg (n2w 1) v Reg B T0 Links (fun _=>eq_refl) ltac:(apply in_or_app;right;left;reflexivity)
Slot Mx Dst Key Val (or_introl Q) Ev).
+ exact(registered_mark_set call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg (n2w 1) v owns
Sub Mx Live (or_introl Slot) (linked_mark_support call owns dst arg Q) Dst Key Val Ev).
Qed.
End Qz32c0.

Module Qz32c1.
Import HostMemory.
Import Qz2480 Qz4a Qzd4.
Import Qz4f Qz32be Qz32c0.
Import Qz304c.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz17ea Qzd65 Qz8b7 Qz3 Qz1 Qz1e62 Qzd62 Qz44f Qz23 Qz473 Qz18 Qz1e14 Qz2ac Qz5d5 Qz673 Qz31e Qz81 Qz2347 Qz304d Qz1e61 Qz15bf Qz1d2a Qze3 Qzf0d Qz5 Qz1e Qzddd Qz1631 Qz22e7.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Qz2e0e Qz2e0f.
Section ReadLinks.
Variable deploy:prog 64.

Theorem linked_getter_links (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached Qz1e.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->
(forall (call:state 64 HostMemory.HostMemory) dst,runtime_tables_owning call bs tx msg fence first owns ->caller_table_links call ->
(gas_cell call tx 8=Word dst \/gas_cell call bs 72=Word dst) ->query_tx_key call dst key) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(read_joint_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Included _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0119.Qz2e0f.pre_getter_checked]) caller_table_links mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(payment_links_packet s t bs tx msg fence first h top owns h 0 (proj1 Reg) H T
(proj1 S) ltac:(lia) (or_intror eq_refl) B G Dom Byte (fun a Bound _=>Keep a Bound) Q).
- intros site f args x body ls rt r z -> Site Args Enter call Body Flow Cut Reg Q.
destruct(linked_getter_setters deploy Choice en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve
site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L & R & _).
split;[exact L|split;[exact R|contradiction]].
- intros child x z v Kind At Ev Cut Reg Q.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
exact(payment_witness_links child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) U P (proj1 Reg) Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D (reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
Qed.

Theorem scratch_getter_links (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached Qz1e.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Hi Fit Init Links.
refine(linked_getter_links Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key _ Init Links).
intros call dst R L S;exact(scratch_account_key call bs tx msg fence first owns dst key R L S Hi Fit).
Qed.
End ReadLinks.
End Qz32c1.

Module Qz32c2.
Import Qz473 Qz31e.
Import List.
Import Qz4f.
Import Qzd62 Qz15bc.
Import ListNotations.
Import Qz670 Qz81 Qz477 Qz54.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz873 Qz874 Qz6aa Qz3 Qz1 Qz1e62 Qz150a Qz18 Qz2ac Qz673 Qz123e Qz304e Qz2482 Qz5 Qz6a5 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Parameters.
Import Qzd65 Qz1574 Qz1575 Qz2480 Qz1572 Qz8b7 Qzd4 Qz4a Qzc0c Qz32bf Qz15bf Qze97 Qzf0d Qzc08 Qz159 Qzd60 Qz8c5 Qzebc Qz22e7 Qzeed Qzed2 Qz1839.


Import Qz2fd9 Qz2244 Qz32c0 Qz12bc Qz8f2 Qz1ebf Qz26ec.

(* Before each individual read mark, derive the query again using
   current rows. The account and block indexes can grow independently. *)
Lemma separated_account_query {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first dst key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->w2n(block_key_address bs)+59<=w2n tx ->
(gas_cell s tx 8=Word dst \/gas_cell s bs 72=Word dst) ->
separated_block_account_key bs key ->query_tx_key s dst key.
Proof.
intros R Links Gap Slot Sep.
assert(Key:lookup_key s bs tx key).
{ destruct Sep as[Low|Hi];[|now left].
exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key
(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first R Links Gap)Low). }
destruct Key as[(Hi & Fit)|((h & a & H & A & Ra & _ & Ka) & (k & b & K & B & Rb & _ & Kb))].
- exact(scratch_account_key s bs tx msg fence first _ dst key R Links Slot Hi Fit).
- destruct R as(hp & os & fs & ws & P & Al & _).
unfold heap_ptr_at in H,K;rewrite P in H,K;injection H as <-;injection K as <-.
destruct Slot as[T|T].
+ exists hp,a;split;[exact P|split;[pose proof(proj2 A);congruence|]].
exact(conj Ra(read_query_phase true s hp a key Ra Al Ka)).
+ exists hp,b;split;[exact P|split;[pose proof(proj2 B);congruence|]].
exact(conj Rb(read_query_phase true s hp b key Rb Al Kb)).
Qed.
End Qz32c2.

Module Qz32c3.
Import Qz1.
Import Qz304c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz21bc Qz8b7 Qz3 Qz1e6f Qzd62 Qz44f Qz1a9 Qz23 Qz18 Qz2ac Qz5d5 Qz15af Qz81 Qz8b8 Qz2f98 Qz304e Qz304f Qz2f97 Qz2e2c Qz2e21 Qz15bf Qz1d2a Qze3 Qz5 Qzd2a Qz1e Qz8f2 Qz1631 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz229a Qz182f Qz26ec Qz662 Qz673 Qz670 Qz304f Qz304e Qz15bf Qzf0d Qz22e7.
Import alignment.

Lemma created_address_owned {F}(s:state 64 F)bs tx msg fence first addr owns:
runtime_tables_owning s bs tx msg fence first owns ->owns addr 24 ->
aligned 3 addr ->owned_query 20 owns addr.
Proof.
intros(hp & os & fs & wm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) Own Al.
destruct(Bounds addr 24 Own)as(_ & _ & Hi).
assert(Fit:w2n addr+20<=dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Fit|].
apply aligned_iff in Al;change(w2n addr mod 8=0)in Al.
intros a(j & J & ->);exists addr,24;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address addr 20 j Fit J).
pose proof(N.div_mod (w2n addr)8 ltac:(discriminate)).
pose proof(N.div_mod (w2n addr+j)8 ltac:(discriminate)).
pose proof(N.mod_lt (w2n addr+j)8 ltac:(discriminate));lia.
Qed.

(* Join the CREATE reservation for this invocation only. The caller
   receives its original table ownership after the read. *)
Theorem created_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start (function_body guestFn_get_account) en ->reached Qz1e.entry_call start (function_body guestFn_get_account) en ->
evaluate((function_body guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

has_word en(strlit "addr")key ->created_key en bs tx msg fence first key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg (Al & _ & X & RX & Address) (Reg & Cat) Links.
set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations en bs tx msg fence first owns X Reg RX)as Both.
pose proof(created_address_owned en bs tx msg fence first key wide Both (or_intror Address) Al)as Query.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(B:wide bs 80)by(left;apply Included;left;left;left;left;auto).
assert(T:wide tx 72)by(left;apply Included;left;left;right;auto).
destruct(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room (fun p len R=>or_introl(Included p len R)) (ex_intro _ key(conj Arg Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) en lower bs tx msg fence first wide key
(path_mapped _ _ _ _ M Root) B T Arg Query) (conj Both Cat) Links)as((Rt & Ct) & Lt).
exact(conj(conj(runtime_subset mid bs tx msg fence first owns wide Rt (fun p len R=>or_introl R))Ct)Lt).
Qed.
End Qz32c3.

Module Qz32c4.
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
Import Qzd65 Qz22e9 Qz107e Qz8b7 Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qz1e5e Qzd62 Qz4a Qzd52 Qz18 Qz2ac Qz673 Qz81 Qz2347 Qz2482 Qz15bf Qz1e65 Qzdd3 Qz159 Qz8c5 Qz22e7.
Open Scope N_scope.

Import alignment.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Theorem payment_account_jset {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped entry ->reached commit entry jset s ->has_word entry(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->reg s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
caller_table_links s ->caller_table_links t.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap Run Links.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).

destruct(commit_jset_operands entry s tx (proj1 M) At Ts)as(tab & arg & val & _ & Slot & Tab & Key & Value).
pose proof(modify_state_commit_journal_key entry s key (proj1 M) Addr At)as K0.
change(has_word s(strlit "key")key)in K0;unfold has_word in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer commit entry s t h log tab key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
assert(TxWord:forall i,i<=64 ->gas_cell en tx i=gas_cell s tx i).
{ intros i Bound;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Field:gas_cell en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
apply(caller_table_links_frame fin t End).
refine(payment_runtime_set en fin bs tx msg fence first owns false modified_account_spec tab key val v (proj1 Ren)
ltac:(apply Base;left;left;left;left;auto) ltac:(apply Base;left;left;right;auto)
_ ltac:(intro FalseEq;discriminate FalseEq) Member Field (path_mapped _ _ _ _ M Visit) T K V (proj1 Q)(proj2 Q) Exec).
refine(payment_links_window s en bs tx msg fence first h top owns log journal_bytes 0 (proj1 R) Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown) _ _ Dom Byte (N.le_0_l _) (or_introl eq_refl) _ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia.
Qed.
End Qz32c4.

Module Qz32c5.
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
Import Qzd65 Qz22e9 Qz8b7 Qzd4 Qz3 Qz1 Qz1e5e Qzd6a Qzd62 Qzd52 Qz18 Qz2ac Qz673 Qz81 Qz54 Qz55 Qz2348 Qz32c4 Qz1e68 Qz15bf Qz15c3 Qz1e6b Qz159 Qzddd Qz1e69 Qz22e7 Qz1e5d.
Open Scope N_scope.

Import alignment.
Import panLang.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Theorem payment_nonce_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
caller_table_links en ->commit_rows t tx fence /\reg t /\caller_table_links t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo J Cap Init Rows Run Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>commit_rows s tx fence /\reg s /\caller_table_links s).
assert(Lift:forall s z,state_frame z=state_frame s ->P s ->P z).
{ intros s z E (C & R & W);split;[change(commit_rows(state_frame z)tx fence);now rewrite E|split].
- exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(caller_table_links_frame s z E W). }
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte ((S & hp & H & A) & R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(carried_storage_before s z tx fence S Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem].
- refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(payment_runtime_frame s z bs tx msg fence first owns h h (proj1 R) Fr W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval (C & R & W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code Visit)as Bind.
destruct(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])
ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]) C Eval)as(C1 & R1 & Kept).
split;[exact C1|split;[exact R1|]].
exact(payment_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])
ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]) Eval W).
- pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same u v Mu Data D B (conj C(conj R W))). }
exact(observed_commit_return en t P ret Map Run Lift Same Writers (conj Rows(conj Init Links))).
Qed.
End Qz32c5.

Module Qz32c6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1e61 Qz15bf Qzf0d Qz17ca Qz178c Qz1787 Qz673 Qzd65 Qzd62 Qz8b7 Qz2ac Qz18 Qz873 Qz874 Qzcf0 Qzc0c Qz6a5 Qz6aa Qz8c5 Qz81 Qze1 Qze3 Qz31e Qz4a Qz1 Qz5 Qz3 Qz159 Qz670 Qz184 Qz55 Qz123e Qz173 Qz48f Qz150a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz1d32 Qz1d2f Qz649 Qz31f Qz318 Qzaa7.
Import Qz1e62 Qz32c0.
Local Abbreviation optional_body:=(function_body guestFn_get_account_optional).
Lemma optional_creation_read_key {F}(en u:state 64 F) key actual:
code en=guest_table ->has_word en(strlit "addr")key ->reached optional_body en setter u ->has_word u(strlit "key")actual ->actual=key.
Proof.
intros C Addr At Local;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents optional_body en u setter C ltac:(reflexivity) ltac:(reflexivity) At eq_refl)
as(site & x & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 deploy_reads_only) optional_body en site x C ltac:(first [exact(proj2 deploy_reads_only)|vm_compute;reflexivity]) Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
lazymatch goal with |- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(read_key_at_site optional_body en key C ltac:(first [exact deploy_read_path|vm_compute;reflexivity]) Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold matches_dispatch_set in Mark;destruct site;try discriminate Mark;
repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;
apply andb_true_iff in Mark as(_ & Args);apply matched_arguments in Args;
cbn[calls_here]in Here;destruct Here as[-> Eq];rewrite <-Eq,Args in Enter.
all:match type of Enter with context[table_arguments ?f]=>destruct(account_setter_entry x f _ _ _ (path_code _ _ C _ _ Visit) Enter)
as(_ & holder & dst & k & (_ & _ & _ & _ & Key & _) & Arg)end;
cbn [table_source] in Arg;unfold has_word in *;rewrite Key in Local;rewrite Arg in Word;injection Local as <-;now injection Word.
Qed.

Theorem optional_read_set_destination {F}(s u:state 64 F):
code s=guest_table ->reached optional_body s setter u ->
exists field holder tab key,(field=Qz873.transaction_reads \/field=block_reads) /\
field_table_entry u field holder tab key.
Proof.
intros C At;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents optional_body s u setter
C ltac:(reflexivity) ltac:(reflexivity) At eq_refl)as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 deploy_set_sites_checked) optional_body s site caller C ltac:(first [exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity]) Visit)as Good.
assert(Mat:deploy_fields args=true).
{ destruct site;cbn [calls_here]in Here;try contradiction;
destruct Here as[-> ->];change(negb(deploy_fields args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold deploy_fields in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:matches_table ?f ?xs=true |- _ =>
rewrite(matched_arguments f xs H)in Enter;
destruct(account_setter_entry caller f setter ls rt (path_code _ _ C _ _ Visit) Enter)
as(_ & h & tab & key & Fields & _);exists f,h,tab,key;auto end.
Qed.
Import Qz473 Qz31e.
Import List.
Import Qz4f.
Import Qzd62 Qz15bc.
Import ListNotations.
Import Qz670 Qz81 Qz477 Qz54.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz873 Qz874 Qz6aa Qz3 Qz1 Qz1e62 Qz150a Qz18 Qz2ac Qz673 Qz123e Qz304e Qz2482 Qz5 Qz6a5 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Parameters.
Import Qzd65 Qz1574 Qz1575 Qz2480 Qz1572 Qz8b7 Qzd4 Qz4a Qzc0c Qz32bf Qz15bf Qze97 Qzf0d Qzc08 Qz159 Qzd60 Qz8c5 Qzebc Qz22e7 Qzeed Qzed2 Qz1839.

(* Select the actual linked row. Its width is determined by the field
   read by the getter, including on an empty account table. *)
Theorem optional_linked_getter_setters {F}(en:state 64 F) lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) arg:
mapped en ->(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")arg ->
(forall (call:state 64 F) dst,runtime_tables_owning call bs tx msg fence first owns ->caller_table_links call ->
(gas_cell call tx 8=Word dst \/gas_cell call bs 72=Word dst) ->query_tx_key call dst arg) ->
forall site args x body ls rt r z,
reached optional_body en site x ->calls_here site (strlit "htab_set") args ->
Qz81.entry_call x (strlit "htab_set") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
lower<=clock z ->registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links call ->caller_table_links z /\
registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->Qz670.contained_word b len a ->memory z a=memory call a.
Proof.
intros M Sub Addr Resolve site args x body ls rt r z At Here Enter call Ev Flow Cut Live Links.
pose proof(proj1 Live)as Reg.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached optional_body en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(optional_read_set_destination en call (proj1 M) Inside)as(field & holder & dst & key & Kind & Fields).
pose proof Reg as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
- rewrite Ts in G;injection G as <-;pose proof(optional_creation_read_key en call arg key (proj1 M) Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links (or_introl Slot))as Q.
split.
+ exact(payment_runtime_set_by call z bs tx msg fence first owns false (Build_record_table 8 20 24 32)
dst arg (n2w 1) v Reg B T0 Links ltac:(intro E;discriminate E) ltac:(left;reflexivity)
Slot Mx Dst Key Val (or_introl Q) Ev).
+ refine(registered_mark_set call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg (n2w 1) v owns
Sub Mx Live _ (linked_mark_support call owns dst arg Q) Dst Key Val Ev).
right;exists (Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact Slot]].
- rewrite Bs in G;injection G as <-;pose proof(optional_creation_read_key en call arg key (proj1 M) Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links (or_intror Slot))as Q.
split.
+ exact(payment_runtime_set_by call z bs tx msg fence first owns true account_index_table
dst arg (n2w 1) v Reg B T0 Links (fun _=>eq_refl) ltac:(apply in_or_app;right;left;reflexivity)
Slot Mx Dst Key Val (or_introl Q) Ev).
+ exact(registered_mark_set call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg (n2w 1) v owns
Sub Mx Live (or_introl Slot) (linked_mark_support call owns dst arg Q) Dst Key Val Ev).
Qed.
Import HostMemory.
Import Qz2480 Qz4a Qzd4.
Import Qz4f Qz32be Qz32c0.
Import Qz304c.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz17ea Qzd65 Qz8b7 Qz3 Qz1 Qz1e62 Qzd62 Qz44f Qz23 Qz473 Qz18 Qz1e14 Qz2ac Qz5d5 Qz673 Qz31e Qz81 Qz2347 Qz304d Qz1e61 Qz15bf Qz1d2a Qze3 Qzf0d Qz5 Qz1e Qzddd Qz1631 Qz22e7.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Qz2e0e Qz2e0f.
Theorem optional_linked_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start optional_body en ->reached Qz1e.entry_call start optional_body en ->
evaluate(optional_body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->
(forall (call:state 64 HostMemory.HostMemory) dst,runtime_tables_owning call bs tx msg fence first owns ->caller_table_links call ->
(gas_cell call tx 8=Word dst \/gas_cell call bs 72=Word dst) ->query_tx_key call dst key) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(read_joint_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Included _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
optional_body ltac:(vm_compute;reflexivity) caller_table_links mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(payment_links_packet s t bs tx msg fence first h top owns h 0 (proj1 Reg) H T
(proj1 S) ltac:(lia) (or_intror eq_refl) B G Dom Byte (fun a Bound _=>Keep a Bound) Q).
- intros site f args x body ls rt r z -> Site Args Enter call Body Flow Cut Reg Q.
destruct(optional_linked_getter_setters en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve
site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L & R & _).
split;[exact L|split;[exact R|contradiction]].
- intros child x z v Kind At Ev Cut Reg Q.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
exact(payment_witness_links child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) U P (proj1 Reg) Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D (reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
Qed.
End Qz32c6.

Module Qz32c7.
Import Qzd4 Qz184.
Import Qz1ebf Qz2480.
Import HostMemory.
Import Qz1.
Import Qz304c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz21bc Qz8b7 Qz3 Qz1e6f Qzd62 Qz44f Qz1a9 Qz23 Qz18 Qz2ac Qz5d5 Qz15af Qz81 Qz8b8 Qz2f98 Qz304e Qz304f Qz2f97 Qz2e2c Qz2e21 Qz15bf Qz1d2a Qze3 Qz5 Qzd2a Qz1e Qz8f2 Qz1631 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz229a Qz182f Qz26ec Qz662 Qz673 Qz670 Qz304f Qz304e Qz15bf Qzf0d Qz22e7.
Import alignment.

Import Qz2fd9 Qz32c6 Qz32c2 Qz2482 Qz203d Qze97 Qz1839 Qz159 Qz2244.
Theorem registered_optional_key input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start (function_body guestFn_get_account_optional) en ->reached Qz1e.entry_call start (function_body guestFn_get_account_optional) en ->
evaluate((function_body guestFn_get_account_optional),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

w2n(block_key_address bs)+59<=w2n tx ->
has_word en(strlit "addr")key ->(separated_block_account_key bs key \/created_key en bs tx msg fence first key) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Gap Arg Mode (Reg & Cat) Links.
destruct Mode as[Sep|(Al & Low & X & RX & Address)].
- refine(optional_linked_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg _ (conj Reg Cat) Links).
intros x dst R L S;exact(separated_account_query x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first dst key
(runtime_subset x bs tx msg fence first _ owns R (fun p len O=>Included p len (or_introl O))) L Gap S Sep).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations en bs tx msg fence first owns X Reg RX)as Both.
assert(Resolve:forall (x:state 64 HostMemory.HostMemory) dst,runtime_tables_owning x bs tx msg fence first wide ->caller_table_links x ->
(gas_cell x tx 8=Word dst \/gas_cell x bs 72=Word dst) ->query_tx_key x dst key).
{ intros x dst R L S.
pose proof(receipt_lookup_indexes x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(runtime_subset x bs tx msg fence first _ wide R (fun p len O=>or_introl(Included p len (or_introl O)))) L Gap)as Ix.
destruct(created_key_reads x bs tx msg fence first key
(conj Al(conj Low(ex_intro _ wide(conj R(or_intror Address))))) (proj2(proj2 Ix)))as(T & B).
apply payment_resident_query.
destruct S as[Slot|Slot];[destruct T as(h & q & H & (_ & Eq) & Live & _ & Q)|destruct B as(h & q & H & (_ & Eq) & Live & _ & Q)];
exists h,q;refine(conj H(conj _(conj Live Q)));congruence. }
destruct(optional_linked_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room (fun p len R=>or_introl(Included p len R)) Arg Resolve (conj Both Cat) Links)
as((Rt & Ct) & Lt).
exact(conj(conj(runtime_subset mid bs tx msg fence first owns wide Rt (fun p len R=>or_introl R))Ct)Lt).
Qed.
End Qz32c7.

Module Qz32c8.
Import Qz473 Qz31e.
Import List.
Import Qz4f.
Import Qzd62 Qz15bc.
Import ListNotations.
Import Qz670 Qz81 Qz477 Qz54.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz873 Qz874 Qz6aa Qz3 Qz1 Qz1e62 Qz150a Qz18 Qz2ac Qz673 Qz123e Qz304e Qz2482 Qz5 Qz6a5 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Parameters.
Import Qzd65 Qz1574 Qz1575 Qz2480 Qz1572 Qz8b7 Qzd4 Qz4a Qzc0c Qz32bf Qz15bf Qze97 Qzf0d Qzc08 Qz159 Qzd60 Qz8c5 Qzebc Qz22e7 Qzeed Qzed2 Qz1839.

(* Select the actual linked row. Its width is determined by the field
   read by the getter, including on an empty account table. *)
Import Qz32b7 Qz8d5 Qz8c3 Qz1299 Qz1296 Qz1386 Qz1293 Qz184.
Section Marks.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).

Lemma registered_tx_read (s t:state 64 F) key phase:
mapped s ->G s ->heap_account_read phase s tx key ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->G t.
Proof.
intros M R (hp & item & H & Slot & Row & Size & Phase) Arg Run.
pose proof(proj1(proj1 R))as(h & os & fs & wm & Ptr & Al & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(heap_fold s hp h H Ptr)as ->.
destruct(returning_mark_read s t 8 "addr" tx (table_address item) key (proj1 M) Ts Slot Arg Run)
as(en & fin & ret & Dst & Key & Val & Entry & Ev & Exit).
destruct(cross s en Entry R)as(Live & Links).
assert(Mx:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(heap_account_read_frame phase s en tx key Entry (ex_intro _ hp(ex_intro _ item(conj H(conj Slot(conj Row(conj Size Phase)))))))
as(h0 & r & H0 & (_ & Eq) & Ready & _ & K).
pose proof(proj1 Live)as(hw & _ & _ & _ & P & A & _).
pose proof(heap_fold en h0 hw H0 P)as ->.
assert(S:gas_cell en tx 8=Word(table_address item))by(rewrite(f_equal(fun z=>gas_cell z tx 8)Entry:gas_cell en tx 8=gas_cell s tx 8);exact(proj2 Slot)).
assert(Q:query_tx_key en (table_address item) key).
{ exists h0,r;split;[exact H0|split;[rewrite S in Eq;injection Eq;auto|exact(conj Ready(read_query_phase phase en h0 r key Ready A K))]]. }
apply(cross fin t Exit);split.
- refine(proj1(registered_mark_set en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop _ key (n2w 1) ret owns
Cover Mx Live _ (linked_mark_support en owns _ key Q) Dst Key Val Ev)).
right;exists (Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact S]].
- exact(payment_runtime_set_by en fin bs tx msg fence first owns false (Build_record_table 8 20 24 32)
(table_address item) key (n2w 1) ret (proj1 Live) ltac:(apply Cover;left;left;left;left;auto)
ltac:(apply Cover;left;left;right;auto) Links ltac:(intro E;discriminate E)
ltac:(left;reflexivity) S Mx Dst Key Val (or_introl Q) Ev).
Qed.

Lemma registered_block_read (s t:state 64 F) key ret:
mapped s ->G s ->heap_block_read s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros M R (hp & item & H & Slot & Row & Size & Phase) Arg Run.
pose proof(proj1(proj1 R))as(h & os & fs & wm & Ptr & Al & _ & _ & _ & _ & _ & _ & Bs & _).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(en & fin & v & actual & Entry & Exit & Bind & Dst & Key & Val & Ev).
unfold has_word in Bind,Arg;rewrite Arg in Bind;injection Bind as <-.
destruct(cross s en Entry R)as(Live & Links).
assert(Mx:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(heap_block_read_frame s en bs key Entry (ex_intro _ hp(ex_intro _ item(conj H(conj Slot(conj Row(conj Size Phase)))))))
as(h0 & r & H0 & (_ & Eq) & Ready & _ & K).
pose proof(proj1 Live)as(hw & _ & _ & _ & P & A & _).
pose proof(heap_fold en h0 hw H0 P)as ->.
assert(S:gas_cell en bs 72=Word(table_address item))by(rewrite(f_equal(fun z=>gas_cell z bs 72)Entry:gas_cell en bs 72=gas_cell s bs 72);exact(proj2 Slot)).
assert(Q:query_tx_key en (table_address item) key).
{ exists h0,r;split;[exact H0|split;[rewrite S in Eq;injection Eq;auto|exact(conj Ready(read_query_phase true en h0 r key Ready A K))]]. }
apply(cross fin t Exit);split.
- exact(proj1(registered_mark_set en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop _ key (n2w 1) v owns
Cover Mx Live (or_introl S) (linked_mark_support en owns _ key Q) Dst Key Val Ev)).
- exact(payment_runtime_set_by en fin bs tx msg fence first owns true account_index_table
(table_address item) key (n2w 1) v (proj1 Live) ltac:(apply Cover;left;left;left;left;auto)
ltac:(apply Cover;left;left;right;auto) Links (fun _=>eq_refl)
ltac:(apply in_or_app;right;left;reflexivity) S Mx Dst Key Val (or_introl Q) Ev).
Qed.
End Marks.
End Qz32c8.

Module Qz32c9.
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
Import Qz1c5b Qzd65 Qz2244 Qz182f Qz22f6 Qz3 Qz1 Qz44f Qz12bc Qz186f Qz1c51 Qz5d5 Qz81 Qzf19 Qz2f53 Qz203d Qze3 Qze99 Qze97 Qzf0d Qz5 Qz1e Qzddd Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem history_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz32c9.

Module Qz32ca.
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
Import Qz18d Qzd65 Qz1c6 Qz1cfc Qz1f00 Qz21bd Qz1d0a Qz8b7 Qzd4 Qz3 Qz1b0b Qz1 Qzf11 Qzd7b Qz4a Qzde Qz8b1 Qz18 Qz1374 Qz1c4d Qz3d2 Qz54 Qz6f5 Qz1659 Qz679 Qz1cfb Qzf0d Qz5 Qz670 Qzc08 Qz149 Qzd3 Qz159 Qzebc Qz4f.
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

Lemma history_warm_keeps {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b c ck:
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
{ destruct(Qz21bd.bal_warm_regions s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c ck M Original Name C0 E owns Rt)as(more & Final & Sub).
exact(runtime_table_restriction t bs tx msg fence first more owns Sub Final). }
intros p len x Own Cell;refine(eq_trans(f_equal(fun z=>memory z x)Ft)_).
exact(history_after_keeps en z ev a hp(ev+n2w 240)%w c rv bs tx msg fence first O Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)
BsR TxR MsgR (owning_state_frame s en bs tx msg fence first O eq_refl RO) p len x (or_introl Own) Cell).
Qed.
End Qz32ca.

Module Qz32cb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qze6b Qz1cfc Qz21bc Qz21be Qz1eff Qz1f02 Qz1cfe Qz1f00 Qz8b7 Qze68 Qz1 Qz1c1f Qze05 Qz450 Qz44f Qz4a Qzde Qzc14 Qz23 Qz1305 Qz12bc Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qz1374 Qze6a Qz2ac Qz5d5 Qze93 Qz81 Qz129a Qz54 Qz32c9 Qz32ca Qze3 Qzf0d Qz5 Qz1cf9 Qz1e Qz1577 Qz1c58 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

(* A watched word stays in a reserved interval, whose table witness may change. *)
Section Prefix.
Context {F:Type}(origin:state 64 F)(bs tx msg fence first addr:word 64).
Definition read_watch (s:state 64 F):=
memory s addr=memory origin addr /\
exists owns,runtime_tables_owning s bs tx msg fence first owns /\Qz1c58.tracked owns bs addr.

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

Theorem history_account_tail input ctxt s0 k fb T chg (ext:bool) h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz1e.entry_call start fb h ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
let Rows:=read_watch h bs tx msg fence first addr in
(ext=true ->forall en z v aa ak,
reached Qz1e.entry_call start (account_lookup_body ext) en ->lower<=clock z ->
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
assert(WarmSite:reached Qz1e.entry_call start bal_warm u4).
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
pose proof(Qze3.reached_trans _ _ _ _ _ _ Root In)as Site.
assert(RowsE:Rows en)by exact(watch_frame h bs tx msg fence first addr u5 en eq_refl Rows5).
assert(HZ:startup_stack z ev rec /\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site ltac:(lia) Ben Kaddr Body RowsE).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
refine(watch_forward h bs tx msg fence first addr en z _ _ RowsE).
exact(proj1(account_region_frame input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) (proj1(proj1 Ien))
(proj1(proj2(proj1(proj2(proj2 Ben))))) Sponge _ Kp Kb Kaddr)).
destruct RowsE as(_ & owns & R & Tr).
exact(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Body ltac:(lia) Sponge _ (or_introl(or_intror(conj Hi Fit))) Kaddr (proj1(proj2(proj2(proj2 Ben)))) owns R addr Tr). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(watch_stack h bs tx msg fence first addr T u6 last ev rec 3 r Lim Ct (path_mapped _ _ _ _ Ms Next) Fr
(startup_stack_data z u6 ev rec eq_refl (proj1 HZ)) Tail Lf
(watch_frame h bs tx msg fence first addr z u6 eq_refl (proj2 HZ))).
Qed.
End Qz32cb.

Module Qz32cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz8c3 Qzd65 Qzdef Qz4f5 Qz1c6 Qz220d Qz3 Qz1b0b Qz1 Qz150 Qz1d04 Qz16a Qze50 Qzcdf Qz127e Qz18 Qz3b5 Qz67 Qz1c4d Qz2ac Qzef Qz55 Qzdee Qz1659 Qzcde Qze97 Qzf0d Qz5 Qz670 Qz8f2 Qz6a5 Qz173 Qz8c5 Qz4f.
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
End Qz32cc.

Module Qz32cd.
Import Qz473 Qz31e.
Import List.
Import Qz4f.
Import Qzd62 Qz15bc.
Import ListNotations.
Import Qz670 Qz81 Qz477 Qz54.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz873 Qz874 Qz6aa Qz3 Qz1 Qz1e62 Qz150a Qz18 Qz2ac Qz673 Qz123e Qz304e Qz2482 Qz5 Qz6a5 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Parameters.
Import Qzd65 Qz1574 Qz1575 Qz2480 Qz1572 Qz8b7 Qzd4 Qz4a Qzc0c Qz32bf Qz15bf Qze97 Qzf0d Qzc08 Qz159 Qzd60 Qz8c5 Qzebc Qz22e7 Qzeed Qzed2 Qz1839.


(* The catalog carries a strong table at each read-mark field. Resolve
   its address once, then use the same owned query for both updates. *)
Theorem owned_transaction_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst key value ret (owns:word 64->N->Prop) spec:
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links s ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->
gas_cell s tx(record_offset spec)=Word dst ->
owned_query (record_key_size spec) owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links t) /\
forall b len a,owns b len ->Qz670.contained_word b len a ->memory t a=memory s a.
Proof.
intros Sub M Reg Links Member Off Slot Query Tab K V Run.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(payment_runtime_set s t bs tx msg fence first owns false spec dst key value ret
(proj1 Reg) B T Links ltac:(discriminate) Member Slot M Tab K V (proj1 Query)(proj2 Query)Run)as Lt.
assert(Support:supported_mark s owns dst key).
{ intros hp r P Addr Ready;right.
destruct(proj2 Reg)as(h & parts & records & zones & old & fresh & index & H & _ & _ & Tx & Group & Strong & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(row_binding_member s tx _ _ spec Tx Member)as(xs & q & ys & Eq & (_ & Field) & Width & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(reusable_address_unique s h h r q Ready (proj1(proj1 Group q I)));congruence).
subst r;split;[apply Strong;[exact I|right;exists(record_offset spec);auto]|now rewrite Width]. }
destruct(registered_mark_set s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst key value ret owns
Sub M Reg (or_intror(ex_intro _ spec(conj Member(conj Off Slot)))) Support Tab K V Run)as(Rt & Keep).
exact(conj(conj Rt Lt)Keep).
Qed.
End Qz32cd.

Module Qz32ce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.

Import Qz32b3 Qz32cd Qz32b7 Qz1e6f Qz15bf Qz22e7.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.

Theorem registered_get_code (s t:state 64 F)rv:
let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+64<=w2n arr+128 ->G s ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->G t.
Proof.
intros key M Sk Early Inv Run.
assert(Sub:forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros;apply Cover;now left).
assert(Frame:forall u v:state 64 F,mapped u ->G u ->
memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->G v).
{ intros u v Mu T Mem Gl D B;refine(registered_key_area u v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
Mu Gl D B _ Sub Early Bounds T);intros;now rewrite Mem. }
assert(Fit:w2n key+52<=dimword 64)by(destruct Bounds as(_ & _ & _ & E & _);pose proof(w2n_lt tx);lia).
destruct(get_code_storage_key_transition s t key rv M Sk Fit Run)
as[(Same & Dom & Byte)|(u & mid & At & K & Gl & D & B & Write & Mark & Final & Dom & Byte)].
- exact(Frame s t M Inv (f_equal fst Same)(f_equal snd Same) Dom Byte).
- pose proof(registered_key_area s u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M Gl D B Write Sub Early Bounds Inv)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(returning_mark_read u mid 40 "k" tx (table_address q) key (proj1 Mu) Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(Bound:gas_cell en tx(record_offset spec)=Word(table_address q)).
{ change(gas_cell(state_frame en)tx 40=Word(table_address q));rewrite Entry;exact(proj2 Slot). }

pose proof(transient_query bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(owned_transaction_mark en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (table_address q) key (n2w 1) r owns spec
Cover Me (proj1 Ie)(proj2 Ie) Member ltac:(cbn;tauto) Bound Query Tab Key Val Ev)as(Done & _).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain & _ & _ & _ & _ & _ & Code & _);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
exact(Frame mid t Mid End (f_equal fst Final)(f_equal snd Final) Dom Byte).
Qed.
End Lookup.
End Qz32ce.

Module Qz32cf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1280 Qz1cfc Qz2221 Qz2a47 Qz182f Qz8b7 Qz3 Qz1 Qz1d01 Qz44f Qz23 Qz1299 Qz1296 Qz12bc Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz54 Qz32cb Qz32cc Qz32c9 Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz173 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz32c1 Qz32ce Qz32b3 Qz32b7 Qz1e6f Qz15bf Qz22e7 Qz304c Qzd62 Qzd65 Qz1631.
Section Lookup.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.

Theorem registered_ext_lookup input ctxt s0 k ex ef v lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ex ->G ef.
Proof.
intros D start (out & Init & Path) U P Time Nib Sp Pl Early Addr Hi Fit Run Gex.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ex en eq_refl Gex)as Gen.
pose proof(scratch_getter_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target
D U P Nib Sp Pl ltac:(lia) ltac:(lia)
(ex_intro _ out(conj Init(Qze3.reached_trans _ _ _ _ _ _ Path In)))
(Qze3.reached_trans _ _ _ _ _ _ At In) Body ltac:(lia) Room Cover eq_refl Hi Fit (proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last1 ef Ft1).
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

pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof(proj1(proj1 Ge2)) as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(registered_get_code bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds en2 z2 v2 Me2 Sk Early Ge2 Body2)as G2.
apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }

apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u2 last2 Final).
exact(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z2 u2 eq_refl G2).
Qed.
End Lookup.
End Qz32cf.

Module Qz32d0.
Import Qz55.
Import Qz1051.
Import Qz8b7 Qz30cb Qz30f6 Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz1ef9 Qz21a3 Qz2360 Qz165e Qzd4 Qz17c Qzf98 Qz4a Qzde Qz1abc Qzd52 Qz473 Qz18 Qz1b1e Qz1c51 Qz31e Qz81 Qz316e Qz30ce Qz5 Qzdde Qz1e Qz159 Qz173 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz1576 Qz234e Qz3102 Qz32b9 Qz32b7 Qz31e0 Qz3076 Qz8b7 Qz15bf Qz22e7 Qz1e6f Qzd62 Qz159 Qz4f Qz54 Qz670.

Import Qz32b3 Qz165c Qz2347 Qz1cfe.
Import Qz3170 Qz107e.
Import Qz32ba Qz2348 Qzddd Qz223e Qz1386.
Import alignment.

(* The price suffix can allocate fresh buffers, but never changes the
   words below the old heap pointer. Compose at the exact heap boundary. *)
Lemma quiet_fresh_next (s x y:S):
fresh_step s x ->fresh_step x y ->fresh_step s y.
Proof.
intros(h & mid & [H P A L B T D E W] & K & Sx)
(q & top & [Q R Al U B1 T1 D1 E1 W1] & K1 & Sy).
pose proof(heap_fold x mid q P Q)as ->.
exists h,top;split.
- constructor;try assumption;try lia;try congruence.
intros a End;rewrite W1 by lia;exact(W a End).
- split;[intros k Ne;now rewrite K1,K|intros a Bound;now rewrite Sy,Sx].
Qed.

Lemma quiet_fresh_data (s x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
fresh_step s x ->fresh_step s y.
Proof.
intros G D E (h & top & [H P A L B T D0 E0 W] & K & Sx).
pose proof(f_equal fst G:memory y=memory x)as Mem.
pose proof(f_equal snd G:globals y=globals x)as Gl.
exists h,top;split.
- constructor;[exact H|unfold heap_ptr_at;now rewrite Gl|exact A|exact L|now rewrite Gl|now rewrite Gl|congruence|congruence|intros;now rewrite Mem,W].
- split;[intros;now rewrite Gl,K|intros;now rewrite Mem,Sx].
Qed.

Section Quiet.
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).

Lemma quiet_fresh_init (s:S):Reg s ->fresh_step s s.
Proof.
intros ((R & _) & _).
pose proof(proj1 R)as(h & os & fs & wm & Ptr & Al & Max & _).
exists h,h;split;[constructor;auto;lia|auto].
Qed.

Lemma quiet_fresh_registration (s t:S):
owns packet bytes ->w2n msg+176<=w2n packet ->mapped s ->Reg s ->fresh_step s t ->Reg t.
Proof.
intros Owned Room M ((R & Links) & C)(hp & top & Frame & Keys & _).
assert(A:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;discriminate).
assert(I:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))by(apply Keys;discriminate).
split.
- split.
+ exact(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M R Owned Room Frame A I).
+ exact(payment_runtime_frame s t bs tx msg fence first owns hp top (proj1 R) Frame Links).
- destruct Frame as[H T Al Bounds _ _ D B Keep].
pose proof(proj1 R)as(h & os & fs & wm & Ptr & _ & _ & _ & Fit & Fm & Mf & Limit & _).
pose proof(heap_fold s hp h H Ptr)as ->.
refine(covered_band dir tx (w2n arr+128) sel s t M C _ D B A I _).
+ intros q Q;rewrite(heap_fold s hp q H Q);exists top;exact(conj T(proj1 Bounds)).
+ intros b len _ _ End a (_ & L);apply Keep;lia.
Qed.
End Quiet.
End Qz32d0.

Module Qz32d1.

Import Qz30cb Qz314b Qz30c9.
Import alignment.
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
Import Qz1280 Qz223e Qz21c0 Qz182f Qz8b7 Qzf0c Qz3 Qz1 Qzf90 Qze05 Qz189f Qz1a9 Qzde Qz3d1 Qz480 Qz127b Qz23 Qzd52 Qz473 Qz206d Qz1c2b Qz24ec Qz24f3 Qz24f0 Qz24ed Qz1bee Qz12de Qz18 Qz186f Qz1374 Qz2ac Qz5d5 Qz15af Qz81 Qz11c8 Qz129a Qzf19 Qz54 Qz3172 Qz30ba Qz3030 Qz30fa Qz308e Qz30ce Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz159 Qz173 Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Import Qz32d0 Qz32ba.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section TrackCache.
Context (cacheTag:storage_pin).
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Context (sys:S)(lower:N)(ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Index:=(fun x=>fixed_read_seed x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
Definition quiet_code_registration:=
forall en z v,reached frame_dispatch_call sys ec en ->lower<=clock z ->
Index en ->Layout en ->Reg en ->evaluate(ec,en)=(Some(panSem.Return v),z) ->Reg z.

Lemma registered_price_read input ctxt s0 k ex ef v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys cost_program ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->
Index ex ->evaluate(cost_program,ex)=(Some(panSem.Return v),ef) ->
Layout ex ->Reg ex ->quiet_code_registration ->Reg ef.
Proof.
intros D start Sys Visit U P Time Before After Fe Gap Ix (target & Sponge & Order & (RM & Cache & Idx) & Addr & Target) Run Seed Init Code.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in *.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
set(Q:=fun y:S=>rjbL ex ev rec y /\exists z,mapped z /\ Reg z /\ fresh_step z y).
enough(Result:Q ef).
{ destruct Result as(_ & z & Mz & Rz & Step).
exact(quiet_fresh_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel z ef Owned Room Mz Rz Step). }
refine(price_suffix ex ef v Q Mx Run _ (fun x H=>proj2(proj2(proj1 H))) _ _).
- intros x y E Dom B (Bx & z & Mz & Rz & Step).
split;[exact(rjbL_data ex x y ev rec E Bx)|].
exists z;exact(conj Mz(conj Rz(quiet_fresh_data z x y E Dom B Step))).
- intros x y Step (Bx & z & Mz & Rz & Prior).
split;[exact(fresh_light x y ex ev rec Fe Gap Step Bx)|].
exists z;exact(conj Mz(conj Rz(quiet_fresh_next z x y Prior Step))).
-
intros b ls rt val z Enter Body.
pose proof Enter as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(In:reached cost_program ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qze3.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(light_ext_code input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge Fe Gap (qbb_data ex ex en ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))
(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(read_indexes_state_frame ex en _ _ eq_refl Idx)Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W & Buf).
split.
+ exact(conj W(conj Buf(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
+ assert(Rz:Reg z).
{ refine(Code en z val (reached_trans _ _ _ _ _ _ Visit In) ltac:(lia) _
(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed) _ Body).
* exists target;exact(conj Sponge(conj Order(conj
(conj(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(conj(linked_cache_state_frame ex en _ _ eq_refl Cache)(read_indexes_state_frame ex en _ _ eq_refl Idx)))
(conj eq_refl (lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl))))).
* exact(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room ex en Mx ltac:(repeat split;reflexivity) Init). }
exists z;exact(conj(mapped_preserved _ _ _ _ Body Mx)(conj Rz
(quiet_fresh_init bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel z Rz))).
Qed.

Lemma registered_code_site input ctxt s0 k ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped sys ->frame_record ev ->w2n rec+104<=w2n ev ->quiet_code_registration ->
forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached frame_dispatch_call sys p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->Reg x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->
Index(set_locals ls(dec_clock x)) ->Reg z.
Proof.
intros D start Site U P Before After Ms Fr Gap Code f args x p ls rt out z Kind Reach Bx Old Rx Enter Eval Good Lz Idx.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(path_mapped _ _ _ _ Ms Reach)as Men.
assert(C:panSem.code x=guest_table)by exact(proj1 Men).
pose proof(pinned_frame cacheTag x en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Old)as Len.
pose proof(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room x en Men ltac:(repeat split;reflexivity) Rx)as Ren.
destruct Enter as(vs & _ & Found & _).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(Code en z rv Reach Lz Idx Len Ren Eval).
+ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite C in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Eval).
- assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(registered_price_read input ctxt s0 k en z rv ev rec D Site Reach U P Lz Before After Fr Gap
(rjbL_data en x en ev rec eq_refl Bx) Idx Eval Len Ren Code).
+ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(price_error_free en z ex C Eval).
Qed.

End TrackCache.
End Qz32d1.

Module Qz32d2.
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
Import Qz1c5b Qz1280 Qzd65 Qz1cfc Qz2221 Qz2a47 Qz182f Qz8b7 Qz3 Qz1 Qz1d01 Qz44f Qz23 Qz1299 Qz1296 Qz12bc Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz54 Qz32cb Qz32cc Qze3 Qze97 Qzf0d Qz5 Qz1e Qz8f2 Qz173 Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem history_lookup_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,lookup_key s bs tx key ->has_word s(strlit "addr")key ->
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
{ destruct(key_facts_of_lookup s bs tx key (proj2(proj2 Ix)) Query)as(Tx & Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _) RM Tables BsR TxR MsgR Sponge key Tx Bl Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
}
intros a (Lo & b & len & R & C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R) C)].
Qed.

Theorem history_ext_lookup input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall origin addr,w2n(block_key_address bs)+64<=w2n addr ->
read_watch origin bs tx msg fence first addr ex ->read_watch origin bs tx msg fence first addr ef.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Mode Run origin addr Above Watch.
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
(Qze3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front & owns & R & Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_lookup_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) Sponge target Key Kaddr
(conj RMen(conj(linked_cache_state_frame ex en _ _ eq_refl C)Idxen)) owns R addr Tr)as Kept.
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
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
End Qz32d2.

Module Qz32d3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1280 Qz1cfc Qz2221 Qz2a47 Qz182f Qz8b7 Qz3 Qz1 Qz1d01 Qz44f Qz23 Qz1299 Qz1296 Qz12bc Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz54 Qz32cb Qz32cc Qz32c9 Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz173 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz32c1 Qz32ce Qz32b3 Qz32b7 Qz1e6f Qz15bf Qz22e7 Qz304c Qzd62 Qzd65 Qz1631.
Import Qz32cf Qz32d1 Qz32ba Qz32d2 Qz32cb Qz31e0 Qz3076 Qz30b8 Qz24f0 Qz1a9 Qz480 Qz159 Qz308e Qz670 Qz17c Qz1051 Qz107e Qzc54 Qzf0d Qzc08.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Lookup.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.


Definition heap_lookup_registration (start:S) lower:=
forall en z v target,under_output start(function_body guestFn_get_account)en ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),z) ->lower<=clock z ->
has_word en(strlit "addr")target ->
heap_account_read true en tx target ->heap_block_read en bs target ->G en ->G z.

Lemma registered_relative_code input ctxt s0 k ex ef v lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start(function_body guestFn_ext_code_of)ex ->
lower<=clock ef ->w2n(block_key_address bs)+64<=w2n arr+128 ->
has_word ex(strlit "addr")target ->heap_account_read true ex tx target ->heap_block_read ex bs target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ex ->
heap_lookup_registration start lower ->G ef.
Proof.
intros D start (out & Init & Path) Time Early Addr TKey BKey Run Gex Getter.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Init Path)as At.

assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ex en eq_refl Gex)as Gen.
pose proof(Getter en z v1 target
(ex_intro _ out(conj Init(Qze3.reached_trans _ _ _ _ _ _ Path In)))
Body ltac:(lia) eq_refl (heap_account_read_frame true ex en tx target eq_refl TKey)
(heap_block_read_frame ex en bs target eq_refl BKey) Gen)as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last1 ef Ft1).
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

pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof(proj1(proj1 Ge2)) as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(registered_get_code bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds en2 z2 v2 Me2 Sk Early Ge2 Body2)as G2.
apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }

apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u2 last2 Final).
exact(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z2 u2 eq_refl G2).
Qed.

Theorem quiet_code_from_getter input ctxt s0 k lower sys (sel:word 64->N->Prop) cacheTag workspace kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start frame_dispatch_call sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n bs<=w2n arr+128 ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall p len,sel p len ->owns p len) ->
heap_lookup_registration start lower ->
quiet_code_registration cacheTag bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel sys lower workspace kb X.
Proof.
intros D start (out & Init & Path) U P Nib Sp Pl Low Early Sub Getter ex ef v Reach Time
(target & Sponge & Order & (RM & Cache & Idx) & Addr & Lookup) _ (Reg & Covered) Run.
assert(Origin:under_output start(function_body guestFn_ext_code_of)ex)
by(exists out;exact(conj Init(Qze3.reached_trans _ _ _ _ _ _ Path Reach))).
pose proof(Qze3.reached_trans _ _ _ _ _ _ Init(Qze3.reached_trans _ _ _ _ _ _ Path Reach))as At.
split.
- destruct Lookup as[(Hi & Fit)|(T & B)].
+ exact(registered_ext_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Cover Room Bounds input ctxt s0 k ex ef v lower target D Origin U P Time Nib Sp Pl Early Addr Hi Fit Run Reg).
+ exact(registered_relative_code input ctxt s0 k ex ef v lower target D Origin Time Early Addr T B Run Reg Getter).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) sel ex ef Mx Covered _ Dom Byte _ _ _).
+ intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(returning_marked_heap_floor (function_body guestFn_ext_code_of) ex ef (w2n hp) _ (proj1 Mx)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_ext_code_of,ex)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_ext_code_of,ex)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ intros p len O Above _ q Cell.
destruct Cell as(L & H).
refine(proj1(history_ext_lookup input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first target
D At U P Time Sponge RM Cache Idx Order Addr Lookup Run ex q ltac:(lia) _)).
split;[reflexivity|exists owns;split;[exact(proj1(proj1 Reg))|]].
split;[lia|exists p,len;exact(conj(Sub p len O)(conj L H))].
Qed.
End Lookup.
End Qz32d3.

Module Qz32d4.
Import Qz6a5 Qz173.
Import Qz26ec Qzf19.
Import HostMemory.
Import Qz2480 Qz4a Qzd4.
Import Qz4f Qz32be Qz32c0.
Import Qz304c.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz17ea Qzd65 Qz8b7 Qz3 Qz1 Qz1e62 Qzd62 Qz44f Qz23 Qz473 Qz18 Qz1e14 Qz2ac Qz5d5 Qz673 Qz31e Qz81 Qz2347 Qz304d Qz1e61 Qz15bf Qz1d2a Qze3 Qzf0d Qz5 Qz1e Qzddd Qz1631 Qz22e7.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Qz2e0e Qz2e0f.
Import Qz32c8 Qz32b7 Qz1296 Qz1299 Qz1297 Qze97 Qze99 Qz182f Qz185e Qze1c Qz8c3 Qz1c6 Qzcdb Qz8d7 Qz8c5 Qz54 Qz186f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation tail:=(after_account_mark opt).
Section Lookup.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).

Theorem registered_heap_optional input ctxt s0 k lower (s t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start opt s ->evaluate(opt,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
has_word s(strlit "addr")key ->heap_account_read true s tx key ->heap_block_read s bs key ->G s ->G t.
Proof.
intros D start U P Nib Sp Pl Floor Arr Origin Run Time Addr Phase Block R.
pose proof Origin as(out & Init & Path).
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root opt s)as Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
set(builder:=BuilderKeyBuffer buf)in *.
assert(Tables:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first).
{ exact(runtime_subset s bs tx msg fence first _ owns (proj1(proj1 R)) (fun b len W=>Cover b len (or_introl W))). }
pose proof Run as Whole.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
pose proof(registered_tx_read bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover s u key true Ms R Phase Addr Mark)as Gu.
destruct(heap_account_read_mark true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(transaction_read_keeps_heap_block s u bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Block (or_introl eq_refl) Ms Addr Mark)as BlockU.
assert(AtTail:reached opt s tail u).
{ exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Ms AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(cross u t Same Gu).
- apply(cross last t Exit).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(registered_tx_read bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover mark marked key false Mm
(cross u mark Entry Gu)(heap_account_read_frame false u mark tx key Entry PhaseU) AddrM MarkM)as Gz.
pose proof(transaction_read_keeps_heap_block mark marked bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Rm (heap_block_read_frame u mark bs key Entry BlockU) (or_introl eq_refl) Mm AddrM MarkM)as BlockZ.
pose proof(path_mapped _ _ _ _ Ms AtBlock)as Mz.
destruct(block_lookup_frame_reached_read _ _ marked last key value AtBlock (proj1 Mz)
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read)
as[Frame|(m & z & before & done_ & v & AtMark & E & K & Write & Next & _ & Witness & Body & End)].
+ exact(cross marked last Frame Gz).
+ apply(cross done_ last End).
pose proof(registered_block_read bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover m z key v
(path_mapped _ _ _ _ Ms AtMark) (cross marked m E Gz)
(heap_block_read_frame marked m bs key E BlockZ) K Write)as Gm.
destruct(cross z before Next Gm)as(Reg & Links).
destruct(under_output_nibble input ctxt s0 k _ s _ before pl D Origin Witness Nib)as(nib & Bound & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root Witness)as At.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Witness Whole Body))as Cut.
split.
* exact(account_witness_mode false _ input ctxt s0 k before done_ lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib value owns
(or_introl eq_refl) Prefix D At Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Body Cut).
* exact(payment_witness_links _ input ctxt s0 k before done_ lower bs tx msg fence first nib value owns (or_introl eq_refl) Prefix D
At Bound ltac:(lia) U P (proj1 Reg) Body Cut Links).
Qed.
End Lookup.
End Qz32d4.

Module Qz32d5.
Import Qz32c7 Qz229a Qz182f Qz22eb Qz8f2.
Import Qz6a5 Qz173.
Import Qz26ec Qzf19.
Import HostMemory.
Import Qz2480 Qz4a Qzd4.
Import Qz4f Qz32be Qz32c0.
Import Qz304c.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz17ea Qzd65 Qz8b7 Qz3 Qz1 Qz1e62 Qzd62 Qz44f Qz23 Qz473 Qz18 Qz1e14 Qz2ac Qz5d5 Qz673 Qz31e Qz81 Qz2347 Qz304d Qz1e61 Qz15bf Qz1d2a Qze3 Qzf0d Qz5 Qz1e Qzddd Qz1631 Qz22e7.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Qz2e0e Qz2e0f.
Import Qz32c8 Qz32b7 Qz1296 Qz1299 Qz1297 Qze97 Qze99 Qz182f Qz185e Qze1c Qz8c3 Qz1c6 Qzcdb Qz8d7 Qz8c5 Qz54 Qz186f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation tail:=(after_account_mark opt).
Import Qz32d3 Qz32d4 Qzab5 Qze7 Qzbfc Qz2ef Qz1c5b Qz906 Qz64 Qz450 Qz1194 Qz2348 Qz107e.
Import extra.
Import finite_map.
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).
Section Lookup.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).

Theorem registered_paid_getter input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n msg+176<=w2n packet ->
w2n(block_key_address bs)+59<=w2n tx ->
forall s t ret key,under_output start(function_body guestFn_get_account)s ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
has_word s(strlit "addr")key ->readable_key bs tx msg fence first s key ->G s ->G t.
Proof.
intros D start U P Nib Sp Pl Floor Arr Room Gap s t ret key (out & Init & Path) Run Time Addr Key R.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root (function_body guestFn_get_account) s)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose proof Run as Whole.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Tm:G mid).
{ pose proof(cross s en eq_refl R)as Re.
refine(registered_optional_key input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid value key
D U P Nib Sp Pl Floor Arr _ (reached_trans _ _ _ _ _ _ Root Read) Get _ Room Cover Gap _ _ (proj1 Re)(proj2 Re)).
- exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Read)).
- exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Read Whole Get)).
- cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Addr.
rewrite Addr in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm.
- destruct Key as[K|K];[now left|right].
exact(created_key_keep s en bs tx msg fence first key (preserve_reservations_frame s en _ _ _ _ _ eq_refl) K). }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(cross mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(cross u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_account) s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Reg & Links).
pose proof(proj1 Reg)as(hp & os & fs & wm & Ptr & Align & High & L1 & L2 & L3 & L4 & L5 & _).
destruct(Qz1194.returning_empty_account_heap_frame start b u hp Map (Qz450.declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Root At)Ptr Align High ltac:(lia) Empty)as(next & Alloc & Keys).
split.
- refine(registered_table_heap_frame b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next
(path_mapped _ _ _ _ Ms At) Reg (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Alloc _ _);apply Keys;cbn;tauto.
- exact(payment_runtime_frame b u bs tx msg fence first owns hp next (proj1 Reg) Alloc Links).
Qed.
End Lookup.
End Qz32d5.

Module Qz32d6.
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
Import Qz2437 Qz2449 Qzd54 Qz8b7 Qzf3 Qz24f8 Qz24f7 Qz250d Qz2504 Qz44f Qz1a9 Qz186f Qz2ac Qz5d5 Qz81 Qz11c8 Qz30d2 Qz30e1 Qz30ba Qz308e Qze3 Qz5 Qz1e Qz8f2.
Import Qz8c3 Qzd65 Qz1c6 Qz229a Qz182f Qz242f Qz1839 Qzd4 Qz3 Qz1 Qz18 Qz54 Qz55 Qz1659 Qzeff Qz670 Qz12ab Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz8f Qz4f.
Import Qz32b2 ReceiptHistoryCoveredDestroy ReceiptHistoryRelocationStep Qzd52 Qzf0d.
Local Opaque evaluate guestAst guest_table.
Open Scope N_scope.

Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem history_created_mark {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
created_key s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
forall X:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first X ->
forall ptr len a,X ptr len ->contained_word ptr len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(returning_sequence created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply return_zero_state in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh created_row TxRows Member)as(pre & stored & post & Rows & (Slot & _)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h & row & Hp & Cell & Live).
change(heap_ptr_at s hp)in Ptr.
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
assert(Val:table_address stored=table_address row)
by(pose proof(proj2 Slot)as Stored;change(gas_cell s tx 56=panSem.Word(table_address stored))in Stored;
change(gas_cell s tx 56=panSem.Word(table_address row))in Cell;congruence).
rewrite Val in Slot.
destruct(returning_mark_read s mid 56 "addr" tx (table_address row)addr (proj1 Map)Ts Slot Addr Mark)
as(en & fin & value & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Ce:gas_cell en tx 56=panSem.Word(table_address row))
by(change(gas_cell(state_frame en)tx 56=panSem.Word(table_address row));rewrite Entry;exact Cell).
pose proof(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry)Ready)as LiveE.
pose proof(truncate_row_data s en hp row (f_equal(@memory 64 F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(created_key_row en bs tx msg fence first addr created_row hp row
(created_key_keep s en bs tx msg fence first addr (preserve_reservations_frame s en _ _ _ _ _ Entry) Safe)
Member eq_refl Ce Pe (proj1 RowE))as Query.
intros X RX ptr0 len0 a Part InA.
pose proof(preserve_reservations_frame s en bs tx msg fence first Entry X RX)as RE.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations en bs tx msg fence first base X (proj1 LiveE) RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:resident_tx_key en (table_address row) addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(resident_tx_tables en fin bs tx msg fence first created_row (table_address row) addr (n2w 1)value
O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(_ & W & _).
change(memory(state_frame mid)a=memory(state_frame s)a).
rewrite Exit,<-Entry.
exact(W ptr0 len0 a (or_intror Part) InA).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_creation_prelude (X:word 64->N->Prop) base len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower (d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(child_prelude,s)=(None,z) ->
runtime_tables_owning s bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->memory z watch=memory s watch.
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre RX Reg W JL BL WL WH.
destruct(dispatch_table_bounds input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)
as(_ & _ & Before & After & _).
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
pose proof(preserve_reservations_frame s a _ _ _ _ _ A X RX)as RA.
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd).
destruct(dispatch_table_bounds input ctxt s0 k d _ a bs pl rows n bo arr tx log builder msg fence first D Root Ra(proj1 Ta)Ja)
as(Order & Buf & _ & _ & Cap).
destruct Ta as(Live & Ix & Fields & Links).
destruct(proj2(history_covered_destroy_storage a b bs pl rows n bo arr tx log builder msg fence first ret
Ma Live Ix Fields Links Order Buf Before After Ja Cap Del) X RA)as(RB & Saved).
pose proof(preserve_reservations_frame b c _ _ _ _ _ B X RB)as RC.
pose proof(preserve_reservations_frame v e _ _ _ _ _ E X (Keep X RC))as RE.
rewrite(f_equal memory F:memory z=memory f).
rewrite(history_nonce_word X base len watch input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg (or_intror Ke) Je Floor Inc ltac:(lia) RE Reg W JL BL WL WH).
rewrite(f_equal memory E:memory e=memory v).
rewrite(history_created_mark c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark X RC base len watch Reg W).
rewrite(f_equal memory B:memory c=memory b),(Saved base len Reg (conj JL BL) watch W).
now rewrite(f_equal memory A:memory a=memory s).
Qed.
End Qz32d6.

Module Qz32d7.
Import Qz54 Qz159 Qz1a9 Qz32b2 Qz32ba Qz31e0 Qz670 Qz17c Qzc54 Qz1051 Qz12ab Qzd52.
Import HostMemory.
Import Qz450.
Import Qz32bd Qz32c1 Qz32c2 Qz26ec Qz8f2 Qz1ebf Qzd4 Qz32c3 Qz182f Qz1659 Qz22eb.
Import Qz304c.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qzd65 Qz8b7 Qz3 Qz1 Qz1e6f Qz2e0e Qzd62 Qz44f Qz23 Qz18 Qz2ac Qz5d5 Qz673 Qzd5d Qz81 Qz304e Qz304f Qz2348 Qz32c5 Qz1e68 Qz2e2d Qz15bf Qz1d2a Qz2e2f Qz2e0f Qze3 Qz5 Qz1e Qz1e69 Qz1eb8 Qz1ec3 Qz1631 Qz22e7.
Open Scope N_scope.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Opaque evaluate guest_table guestAst.

Import Qz32b7 Qz32d5 Qzf0d Qz2424 Qz23b0 Qz229a Qz186f Qz107e.
Local Abbreviation increment:=(function_body guestFn_increment_nonce).

(* A created address can have its own reservation. Hold it across
   get_account, allocation and the journal commit, then restrict back. *)
Theorem registered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start increment en ->reached Qz1e.entry_call start increment en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "addr")key ->readable_key bs tx msg fence first en key ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->reg en ->evaluate(increment,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->reg t /\caller_table_links t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor (out & Init & Path) Root Room Sub Arg Key Names Geo GapKey Reg Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Extend:exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
runtime_tables_owning en bs tx msg fence first wide /\
(owned_query 20 wide key \/separated_block_account_key bs key)).
{ destruct Key as[Sep|(Al & Low & X & RX & Address)].
- exists owns;exact(conj(fun _ _ H=>H)(conj(proj1 Reg)(or_intror Sep))).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations en bs tx msg fence first owns X (proj1 Reg) RX)as Both.
exists wide;exact(conj(fun _ _ H=>or_introl H)(conj Both
(or_introl(created_address_owned en bs tx msg fence first key wide Both (or_intror Address) Al)))). }
destruct Extend as(wide & Incl & Both & Query).
assert(Cover:forall b len,base b len ->wide b len)by(intros;apply Incl;now apply Sub).
set(G:=fun x:state 64 HostMemory.HostMemory=>registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\caller_table_links x).
assert(Ge:G en)by exact(conj(conj Both(proj2 Reg))Links).
assert(Read:forall g z v,reached increment en getter g ->state_frame g=state_frame en ->
has_word g(strlit "addr")key ->evaluate(getter,g)=(Some(panSem.Return v),z) ->G z).
{ intros g z v At E Addr Get.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Time.
refine(registered_paid_getter bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide Cover
input ctxt s0 k lower D U P Nib Sponge Bl Floor Arr Room GapKey g z v key
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path At))) Get ltac:(lia) Addr _
(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en g E Ge)).
destruct Key as[Sep|Created];[now left|right].
exact(created_key_keep en g _ _ _ _ _ _ (preserve_reservations_frame en g _ _ _ _ _ E) Created). }
unshelve epose proof(nonce_to_commit_full en t ret key Me Arg _ Run)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Addr Get.
destruct(proj1(proj1(Read g z val V E Addr Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Rz & Lz).
pose proof(mapped_preserved _ _ _ _ Get (path_mapped _ _ _ _ Me Visit))as Mz.
destruct Fresh as[H T Al Span Keys Dom Byte Keep High].
assert(Gu:G u).
{ split;[|exact(payment_runtime_frame z u bs tx msg fence first wide hp top (proj1 Rz) Frame Lz)].
refine(registered_table_heap_frame z u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top Mz Rz
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Frame _ _);apply Keys;discriminate. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Time.
pose proof(creation_journal_reached increment en _ u log (proj1 Me) ltac:(split;vm_compute;reflexivity) At Names)as J.
pose proof(destruct_account_commit input ctxt s0 k u last lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key v
D (reached_trans _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ Me At) A Query Cover Room J Geo (proj1 Gu) Body ltac:(lia) (proj2 Gu))as Final.
destruct(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide last t End Final)as((Tables & Cat) & L).
exact(conj(conj(runtime_table_restriction t bs tx msg fence first wide owns Incl Tables)Cat)L).
Qed.

Theorem covered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key d (sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start frame_dispatch_call d ->reached frame_dispatch_call d increment en ->
indexed_transfer_tables en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall b len,sel b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "addr")key ->readable_key bs tx msg fence first en key ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+64<=w2n log ->evaluate(increment,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
let Q:=quiet_registration bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns sel in
Q en ->Q t.
Proof.
intros D start base U P Nib Sponge Bl Arr Floor (out & Init & Path) Visit Ix Sub Room Cover Arg Key Names Geo Gap Run Time Q (Reg & Covered).
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
split.
- exact(registered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key
D U P Nib Sponge Bl Arr Floor (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path Visit))) At Room Cover Arg Key Names Geo ltac:(destruct Geo as(BL & LB & BA & AT & AF);lia) (proj1 Reg) Run Time (proj2 Reg)).
- destruct(evaluate_invariants _ _ _ _ Run)as(DomT & _ & ByteT & _).
refine(covered_band dir tx (w2n arr+128) sel en t Ms Covered _ DomT ByteT _ _ _).
* intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Hptr & _ & Max & _).
unfold heap_ptr_at in Hptr,H0;rewrite Hptr in H0;injection H0 as <-.
destruct(returning_marked_heap_floor (function_body guestFn_increment_nonce) en t (w2n hp) _ (proj1 Ms)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Hptr(conj(N.le_refl _)Max)))Run)as(newhp & Hnew & Span).
exists newhp;exact(conj Hnew(proj1 Span)).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_increment_nonce,en)(proj1 Ms) _ _ _ Run);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_increment_nonce,en)(proj1 Ms) _ _ _ Run);vm_compute;reflexivity.
* intros b0 len Own High End watch Cell.
destruct Geo as(BL & LB & BA & AT & AF).
pose proof(proj1(proj1 Reg))as(_ & _ & _ & _ & _ & _ & _ & _ & TxFence & FenceMsg & _).
refine(history_nonce_word owns b0 len watch input ctxt s0 k d en t key lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ret
D Root Visit U P Ms Ix Arg Key (proj1 Names) ltac:(lia) Run Time (proj1(proj1 Reg)) (Sub b0 len Own) Cell _ _ _ _);
unfold contained_word in Cell;lia.
Qed.
End Qz32d7.

Module Qz32d8.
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
Import Qzd65 Qzdef Qz22e9 Qz10d5 Qz8b7 Qzd4 Qz3 Qz16e2 Qz1e6f Qzd62 Qz16a Qz4a Qz18 Qz2e13 Qz2ac Qz8b8 Qz54 Qz2348 Qz31c8 Qz2347 Qz31c9 Qz15bf Qz2e16 Qz15c3 Qz2e17 Qz670 Qz8f2 Qz6a5 Qz159 Qzddd Qz8c5 Qz1e69 Qz22e7.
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
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qzdef.active_key_region).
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
End Qz32d8.

Module Qz32d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import Qz8c3 Qzd65 Qz22e9 Qz2ef Qz1c6 Qz8b7 Qzd4 Qz3 Qz1 Qz2e03 Qz1e62 Qzd62 Qz18 Qz15b0 Qz2022 Qz11fd Qz54 Qz55 Qz2482 Qz15bf Qz15c3 Qz1659 Qzf0d Qz5 Qzc08 Qz6a5 Qzd60 Qz8c5 Qz8f Qz22e7.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem payment_mark_body {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
deployable_key_region s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
caller_table_links s ->caller_table_links t.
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
assert(L:caller_table_links en)by exact(caller_table_links_frame s en Entry Links).
apply(caller_table_links_frame fin (empty_locals mid) Exit).
exact(payment_runtime_set en fin bs tx msg fence first wide false spec (table_address stored) key (n2w 1) value G
ltac:(left;apply Base;left;left;left;left;auto) ltac:(left;apply Base;left;left;right;auto)
L ltac:(intro FalseEq;discriminate FalseEq) Member Cell Me Dst K V (proj1 Query)(proj2 Query) E).
Qed.
Theorem payment_mark_call {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
creation_key_at_route en bs tx msg fence first owns ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
caller_table_links s ->caller_table_links t.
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
apply(caller_table_links_frame fin (set_locals(locals s)fin) eq_refl).
exact(payment_mark_body call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v
(fun b len O=>or_introl(Base b len O)) M (conj Group(proj2 Reg)) KR Execute (caller_table_links_frame s call eq_refl Links)).
Qed.
End Qz32d9.

Module Qz32da.
Import Qz54 Qz159 Qz1a9 Qz32b2 Qz32ba Qz31e0 Qz670 Qz17c Qzc54 Qz1051 Qz12ab Qzd52.
Import HostMemory.
Import Qz450.
Import Qz32bd Qz32c1 Qz32c2 Qz26ec Qz8f2 Qz1ebf Qzd4 Qz32c3 Qz182f Qz1659 Qz22eb.
Import Qz304c.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qzd65 Qz8b7 Qz3 Qz1 Qz1e6f Qz2e0e Qzd62 Qz44f Qz23 Qz18 Qz2ac Qz5d5 Qz673 Qzd5d Qz81 Qz304e Qz304f Qz2348 Qz32c5 Qz1e68 Qz2e2d Qz15bf Qz1d2a Qz2e2f Qz2e0f Qze3 Qz5 Qz1e Qz1e69 Qz1eb8 Qz1ec3 Qz1631 Qz22e7.
Open Scope N_scope.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Opaque evaluate guest_table guestAst.

Import Qz32b7 Qz32d5 Qzf0d Qz2424 Qz23b0 Qz229a Qz186f Qz107e.
Local Abbreviation increment:=(function_body guestFn_increment_nonce).

Import Qz2437 Qz2449 Qzd54 Qz8b7 Qzf3 Qz24f8 Qz24f7 Qz250d Qz2504 Qz44f Qz1a9 Qz186f Qz2ac Qz5d5 Qz81 Qz11c8 Qz30d2 Qz30e1 Qz30ba Qz308e Qze3 Qz5 Qz1e Qz8f2.
Import Qz8c3 Qzd65 Qz1c6 Qz229a Qz182f Qz242f Qz1839 Qzd4 Qz3 Qz1 Qz18 Qz54 Qz55 Qz1659 Qzeff Qz670 Qz12ab Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz8f Qz4f.
Import Qz32b2 ReceiptHistoryCoveredDestroy ReceiptHistoryRelocationStep Qzd52 Qzf0d.
Local Opaque evaluate guestAst guest_table.

Import Qz32d6 Qz32d7 Qz32d8 Qz32d9 Qz2e07 Qz1e62 Qz1646.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem registered_creation_prelude bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (sel:word 64->N->Prop) m ca input ctxt s0 k lower (d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->
under_output start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+64<=w2n log ->(forall b len,sel b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(child_prelude,s)=(None,z) ->
let Q:=quiet_registration bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns sel in
Q s ->Q z.
Proof.
intros D start builder base U P Nib Sponge Bl Arr (out & Init & Path) Rd DRun Cut M T J Geo Gap Sub Room Cover Cm Cell K Kind Sp Pre Q (Reg & Covered).
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof Geo as(BL & LB & BA & AT & AF).
split.
- destruct(prelude_trace_run s z m ca (proj1 M) Cm Kind Cell Pre)as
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

assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd).
destruct(dispatch_table_bounds input ctxt s0 k d _ a bs pl rows n bo arr tx log builder msg fence first D Root Ra(proj1 Ta)Ja)
as(_ & Buf & _ & _ & Cap).
pose proof(@transient_frame HostMemory.HostMemory bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns)as Frame.
pose proof(Frame s a A Reg)as Ga.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ra DRun Del)as TimeA.
pose proof(payment_destroy_storage a b lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret
Ma Cover Room (conj Ja Cap) Geo Buf ltac:(lia) (proj1 Ga) Del ltac:(lia) (proj2 Ga))as Gb.
pose proof(Frame b c B Gb)as Gc.
assert(Key:deployable_key_region c bs tx msg fence first owns).
{ destruct Kc as(Al & _ & X & RX & Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations c bs tx msg fence first owns X (proj1(proj1 Gc)) RX)as Both.
exists ca,X;exact(conj Addr(conj Both(created_address_owned c bs tx msg fence first ca wide Both (or_intror Address) Al))). }
pose proof(proj1(proj2(created_mark_registered c v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns rv
Cover Mc (proj1 Gc) Key Mark)))as Rv.
pose proof(payment_mark_body c v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns rv
Cover Mc (proj1 Gc) Key Mark (proj2 Gc))as Lv.
pose proof(Frame v e E (conj Rv Lv))as Ge.
destruct(dispatch_table_bounds input ctxt s0 k d _ e bs pl rows n bo arr tx log builder msg fence first D Root Re(proj1 Te)Je)
as(_ & _ & _ & _ & CapE).
apply(Frame f z F).
exact(registered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns e f r ca
D U P Nib Sponge Bl Arr ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path Re)))
(reached_trans _ _ _ _ _ _ Root Re) Room Cover Arg (or_intror Ke) (conj Je CapE) Geo ltac:(lia)
(proj1 Ge) Inc ltac:(lia) (proj2 Ge)).
- destruct(evaluate_invariants _ _ _ _ Pre)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) sel s z M Covered _ Dom Byte _ _ _).
+ intros h H.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(resuming_marked_heap_floor child_prelude s z (w2n hp) _ (proj1 M)
eq_refl eq_refl eq_refl (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Pre Logic.I)as(top & Pt & Span).
exists top;exact(conj Pt(proj1 Span)).
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (child_prelude,s)(proj1 M) _ _ _ Pre);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (child_prelude,s)(proj1 M) _ _ _ Pre);vm_compute;reflexivity.
+ intros b len Own High End watch W.
pose proof(proj1(proj1 Reg))as(_ & _ & _ & _ & _ & _ & _ & _ & TxFence & FenceMsg & _).
refine(history_creation_prelude owns b len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u s z
D U P Root Rd DRun Cut M T J ltac:(lia) Cm Cell K Kind Sp Pre (proj1(proj1 Reg)) (Sub b len Own) W _ _ _ _);
unfold contained_word in W;lia.
Qed.
End Qz32da.

Module Qz32db.
Import Qz44f Qz159.
Import Qzd65 Qzd62.
Import Qz32da Qz32ba Qz3076 Qz32b7 Qz1e6f Qz304c Qz1631 Qz1659 Qzf0d.
Import Qz30c9 Qz30cc.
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
Import Qz229a Qz2437 Qz2451 Qz1862 Qzd54 Qz8b7 Qzd4 Qz2c5 Qz1 Qz24f7 Qz250d Qz250f Qz1c2a Qz1a9 Qz4a Qzde Qz23 Qzd52 Qz1c2b Qz24eb Qz18 Qz2f4a Qz2ac Qz5d5 Qzf5e Qz81 Qz11c8 Qz54 Qz300c Qz300d Qz300e Qz30d9 Qz300a Qz3182 Qz2f4b Qz30ba Qz2efd Qz308e Qz30b5 Qze3 Qz5 Qz1cf9 Qz1e Qze8a Qz8f2 Qz63.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma registered_creation_throw sel ws kb input ctxt s0 k lower (a u w last e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ex cell dir floor packet stop owns (chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->
under_output start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
launch_for w msg ->evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
let Q:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
Q w ->Q last.
Proof.
intros D start builder base U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo Gap Sub Room Cover
((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous) Launch Run Q (Reg & Covered).
destruct Under as(out & Init & Route).
pose proof(reached_trans _ _ _ _ _ _ Init Route)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(launch_tables_at_live w bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & _ & _ & _ & _ & _ & Sp & _).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:indexed_start_for w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(indexed_exception_for msg w last ex(proj1 Mw)Seed Run)as(s & z & (_ & Kind & Name) & At & Frame & Pre & Data).
destruct(prelude_frame_tables w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts & Ks).
assert(Cms:has_word s(strlit "cm")m)by(unfold has_word;rewrite Name;exact Cm).
assert(CellS:gas_cell s m 32=panSem.Word ca)by(unfold gas_cell;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Dl & _ & ByteLast & _).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz & _ & B & _).
assert(Dom:memaddrs last=memaddrs z)by(now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w)).
assert(Byte:be last=be z)by(now rewrite ByteLast,B,(f_equal be Frame:be s=be w)).
assert(Older:forall a,w2n a+8<=scratchStart ->memory last a=memory z a).
{ intros;now rewrite(f_equal fst Data:memory last=memory z). }
assert(Qs:Q s)by exact(conj(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w s Frame Reg)
(covered_same _ _ _ _ w s Frame Covered)).
pose proof(registered_creation_prelude bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen m ca input ctxt s0 k lower a u s z
D U P Nib Sponge Bl Arr (ex_intro _ out(conj Init Route)) Path Body Cut Ms Ts Js Geo Gap Sub Room Cover Cms CellS Ks Kind Sps Pre Qs)as Qz.
refine(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room z last (mapped_preserved _ _ _ _ Pre Ms) Dom Byte _ Older Qz).
intros name _;now rewrite(f_equal snd Data:globals last=globals z).
Qed.
End TrackCache.
End Qz32db.

Module Qz32dc.
Import Qz32b7 Qz32ba Qz3076 Qz2ac.
Import Qz30cc Qz30c9.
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
Import Qz1ef9 Qz3 Qz17c Qz2ee Qz3c8 Qz3e4 Qz4a Qz2c2 Qzde Qz8b1 Qzd52 Qz3de Qz473 Qz18 Qz3dc Qz81 Qz54 Qz30ba Qz308e Qz30b5 Qz30ce Qz1576 Qz5 Qz18a1 Qz18ac Qz3db Qz159.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Start.
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Step:=(quiet_registration bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Lemma same_step (x y:S):state_frame y=state_frame x ->Step x ->Step y.
Proof.
intros Eq (G & Reads);split.
- exact(transient_frame bs pl rows n bo arr tx log buf cell dir lo msg fence first packet stop owns x y Eq G).
- exact(covered_same _ _ _ _ x y Eq Reads).
Qed.
Lemma registered_paid_start (s t:S) ev rec ret:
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
exact(quiet_older bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room st u Mst D Byte Keys
(fun a Bound=>Words a ltac:(lia)) (same_step z st Hst (Keep en z _ Site Entry B eq_refl))). }
destruct Pre as(R & Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(same_step last t End).
refine(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room before last
_ (conj G(conj D(conj Byte Low))) Prev).
change(mapped(state_frame before)).
destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- rewrite S0;exact(mapped_preserved _ _ _ _ B Men).
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
rewrite Res;apply(mapped_preserved _ _ _ _ Hand).
change(mapped(state_frame handler));rewrite S0;exact(mapped_preserved _ _ _ _ B Men).
Qed.
End Start.
End Qz32dc.

Module Qz32dd.
Import Qz107e Qz114a.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qzed2 Qz6a5 Qze96.

Import Qz31e2 Qz3076 Qz3055 Qz1342 Qz15bf Qz22e7 Qzd5a Qz1f45.
Import Qz31e3 Qz31e0.
Import Qz1c74 Qz32ba Qz8b7 Qzd65 Qz1386.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem registered_world_interval (s t:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first (owns:word 64->N->Prop) packet bytes hp top sel:
mapped s ->(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n bs<=w2n arr+128 ->heap_ptr_at s hp ->
quiet_registration bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
quiet_registration bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel t.
Proof.
intros M Sub Floor Ptr0 (((Runtime & Cat) & Links) & C0) End Al Grow Keys Dom Byte Mem.
destruct Runtime as(h0 & old & fresh & warm & Layout).
pose proof(heap_fold s hp h0 Ptr0 (proj1 Layout))as ->.
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in Layout.
assert(Lay:runtime_lookup_layout s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm).
{ destruct Layout as(P & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds).
do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(Sub b k O))]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l O P0;exact(Ap b k c l(Sub b k O)P0)]. }
assert(Keep:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;exact(Mem a (lookup_layout_above_block s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)
(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)). }
assert(Low:forall a,w2n arr+128<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a).
{ pose proof Layout as(_ & _ & _ & _ & TF & FM & Top & FH & _);intros;apply Mem;lia. }
pose proof C0 as(h & parts & records & zones & ix & Ptr & Frozen & Span).
pose proof Layout as(H & _ & _ & _ & Fit & _ & _ & _ & Bs & Ts & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep.
destruct C as[B|[T|[MsgCell|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split;[split;[split|]|].
- refine(keep_lookup_rows s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;now apply Keep.
- refine(frozen_cold_catalog s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm
(w2n tx) parts records zones ix M Cat Layout Cold End (proj1 Grow) (Keys _ _) (Keys _ _) Dom Byte Frozen _).
* cbn;tauto.
* cbn;tauto.
* intros b len P a C;pose proof(Span b len P)as(_ & L & Hi).
unfold contained_word in C;apply Low;lia.
- exact(payment_cold_growth s t bs tx msg fence first hp top old fresh warm owns Layout Cold End (proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts) Dom Byte Links).
- refine(covered_band dir tx (w2n arr+128) sel s t M C0 _ Dom Byte (Keys _ _) (Keys _ _) _).
+ intros h0 P0;unfold heap_ptr_at in H,P0;rewrite H in P0;injection P0 as <-;exists top;exact(conj End(proj1 Grow)).
+ cbn;tauto.
+ cbn;tauto.
+ intros base len Own High Hi watch Cell;apply Low;unfold contained_word in Cell;lia.
Qed.
End Qz32dd.

Module Qz32de.
Import Qz32dd Qz32ba Qz1ef9 Qz1051 Qz107e Qz15bf Qzd65.
Import Qz30cc Qz30c9.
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
Import Qz2373 Qz23ec Qz26ba Qz23e6 Qz26ab Qz8b7 Qz2f2 Qz17c Qz1218 Qz450 Qz150a Qz44f Qzde Qz8b1 Qz23 Qz319 Qzd52 Qz455 Qz18 Qz616 Qz1956 Qz3dc Qze1 Qz31e Qz81 Qz479 Qz308e Qz30ce Qze3 Qz5 Qz12ab Qz1e Qz8b3.
Import Qz30cc Qz30c9.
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
Import Qz2373 Qz21fc Qz21fe Qz26ba Qz23e7 Qz23e6 Qz23e9 Qz8b7 Qze68 Qz3 Qz17c Qz1218 Qz150a Qz172e Qz4a Qzde Qz172f Qz8b1 Qz23 Qzd52 Qz473 Qz18 Qz2ac Qz123e Qz18bd Qz60d Qz3dc Qz197f Qze1 Qz31e Qz81 Qz479 Qz55 Qz308e Qz30b5 Qz30ce Qz1b5b Qze3 Qz5 Qz12ab Qz1e Qz8b3.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Section Effects.
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(quiet_registration bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Sub:forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len.
Hypothesis Low:w2n bs<=w2n arr+128.
Lemma registered_emit input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
Reg x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Reg y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a _ Below.
refine(emitter_older_word input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Below _ Run).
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
refine(registered_world_interval x y bs pl rows n bo arr tx log buf cell dir lo msg fence first owns packet bytes hp top sel Mx Sub Low Ptr Init Stop Align Span _ Dom Byte Keep).
- intros name [<-|[<-|[<-|[<-|[]]]]].
1,2:assert(All:forall key,List.In key storage_globals ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)
by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];
exact(run_keeps_key _ _ Cl (function_body guestFn_emit_transfer_log,x) (proj1 Mx) Em _ _ Run));apply All;cbn;tauto.
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_emit_transfer_log,x) (proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_emit_transfer_log,x) (proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
Qed.
Lemma registered_dispatch input ctxt s0 k (p:S) child ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->active_child p child ->frame_record child ->
w2n sponge_frontier<=w2n ws ->w2n ws<=w2n bs ->FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Reg site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Front Le World site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(stop & End & Span).
assert(SB:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
assert(Range:heap_in_range en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Pure:writes_other_heap precompile_dispatch=true)by(vm_compute;reflexivity).
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
(precompile_dispatch,en)Hit Pure _ _ Run (finish_resumes r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

assert(W:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) prologue p _ _ Cp eq_refl Visit));exact World. }
refine(registered_world_interval x y bs pl rows n bo arr tx log buf cell dir lo msg fence first owns packet bytes hp stop sel (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) At) Sub Low Ptr Init End Align Span _ Dom Byte _).
2:{ intros a Above Below;exact(world_dispatch_word input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front W Ptr Lim ltac:(lia) Below Run Flow). }
- intros name [<-|[<-|[<-|[<-|[]]]]].
1,2:assert(All:forall key,List.In key storage_globals ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)
by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];
exact(run_keeps_key _ _ Cl (precompile_dispatch,en) C B _ _ Run));apply All;cbn;tauto.
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (precompile_dispatch,en) C _ _ _ Run);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (precompile_dispatch,en) C _ _ _ Run);vm_compute;reflexivity.
Qed.
End Effects.
End Qz32de.

Module Qz32df.
Import Qz30cc Qz30c9.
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
Import alignment.
Import Parameters.
Import Qzf64 Qz21bf Qz1cfd Qz2351 Qz21c1 Qzd4 Qz3 Qz3c9 Qz188a Qz189f Qz44f Qz1a9 Qz4a Qzde Qz2c8 Qz3d1 Qz480 Qz127b Qzd52 Qz473 Qz1aff Qz477 Qz1bee Qz18 Qz872 Qz1374 Qz2ac Qz5d5 Qz15af Qz31e Qz81 Qz479 Qz54 Qz55 Qz30ba Qz316d Qz308e Qz30b5 Qz1cc Qz5 Qz1e Qz12c1 Qz1895 Qz159 Qz63 Qz4f Qz68.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Import Qz316e Qz1cfe.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

(* Plain setup steps expose only memory and globals. Retain the last
   mapped writer exit until we need to transport the registration. *)
Section Registered.
Context (cacheTag:storage_pin)(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Context (G:S->Prop)(Keep:forall x y,mapped x ->operand_heap x y ->G x ->G y).
Local Abbreviation Q:=(bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Layout:=(fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x /\above_active_frame h x ev).
Definition delayed_registration (x:S):=exists y,mapped y /\operand_heap y x /\G y.

Lemma delay_here x:mapped x ->G x ->delayed_registration x.
Proof. intros M H;exists x;refine(conj M(conj _ H));repeat split;reflexivity. Qed.

Lemma delay_force x:delayed_registration x ->G x.
Proof. intros(y & M & O & H);exact(Keep y x M O H). Qed.

Lemma delay_move x z:operand_heap x z ->delayed_registration x ->delayed_registration z.
Proof.
intros(A & B & C & D)(y & M & (E & F & J & W) & H).
exists y;refine(conj M(conj _ H)).
split;[now rewrite A|split;[now rewrite B|split;[now rewrite C|]]].
intros q L;now rewrite D,W.
Qed.

Lemma registered_quiet_prefix f0 pre r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state h ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer h ev ->guest_arenas h ->Layout h ->G h ->
(forall site f args,member_name setup_writers f=true ->calls_here site f args ->
forall x p ls rt rv z,reached(started_prefix(function_body f0))h site x ->Q x ->G x ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->
finish_or_error rv ->Q z /\G z) ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Init Wr Run Flow.
destruct(setup_log_site h ev rec 88 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 88)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Tracked:=fun x=>Extra x /\delayed_registration x).
assert(Move:forall x y,setup_plain x y ev ->Tracked x ->Tracked y).
{ intros x y (Heap & _ & Above) ((L & High) & Snap);split.
- split;[exact(pinned_operand cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- exact(delay_move x y Heap Snap). }
assert(Inv:((copy_watch h pre bs tx msg fence first ev rec a /\Tracked pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\
record_words h pre rec).
{ refine(record_step h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here x p ls rt rv z Visit (((Watch & Ext & Snap) & BG) & Rec) Enter Body Good.
destruct(Wr site f args Name Here x p ls rt rv z Visit (conj(conj(conj Watch Ext)BG)Rec) (delay_force _ Snap) Enter Body Good)
as((((Wz & ExtZ) & BGz) & RecZ) & Next).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M Visit).
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ Body Mx).
exact(conj(conj(conj Wz(conj ExtZ(delay_here z Mz Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(delay_here h M Init)]. }
destruct Inv as((((_ & Stack & _ & Word) & (L & High) & Snap) & BG) & Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj (delay_force _ Snap) Word))).
intros q [[(i & I & ->)|Up] _];[apply Record;lia|exact(High q Up)].
Qed.
End Registered.
End Qz32df.

Module Qz32e0.
Import Qz32de Qz32df Qz1cfe.
Import Qz32dd Qz32ba Qz1ef9 Qz1051 Qz107e Qz15bf Qzd65.
Import Qz30cc Qz30c9.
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
Import Qz2373 Qz23ec Qz26ba Qz23e6 Qz26ab Qz8b7 Qz2f2 Qz17c Qz1218 Qz450 Qz150a Qz44f Qzde Qz8b1 Qz23 Qz319 Qzd52 Qz455 Qz18 Qz616 Qz1956 Qz3dc Qze1 Qz31e Qz81 Qz479 Qz308e Qz30ce Qze3 Qz5 Qz12ab Qz1e Qz8b3.
Import Qz30cc Qz30c9.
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
Import Qz2373 Qz21fc Qz21fe Qz26ba Qz23e7 Qz23e6 Qz23e9 Qz8b7 Qze68 Qz3 Qz17c Qz1218 Qz150a Qz172e Qz4a Qzde Qz172f Qz8b1 Qz23 Qzd52 Qz473 Qz18 Qz2ac Qz123e Qz18bd Qz60d Qz3dc Qz197f Qze1 Qz31e Qz81 Qz479 Qz55 Qz308e Qz30b5 Qz30ce Qz1b5b Qze3 Qz5 Qz12ab Qz1e Qz8b3.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Section Effects.
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(quiet_registration bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Sub:forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len.
Hypothesis Low:w2n bs<=w2n arr+128.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma registered_paid_prologue input ctxt s0 k (p z:S) child floor lower r ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
w2n sponge_frontier<=w2n ws ->w2n ws<=w2n bs ->FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->
Reg p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Reg t) ->
Reg z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Front Le World Init Run Flow Time Move.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
assert(Check:checked_effects prologue_mutates prologue=true)by(vm_compute;reflexivity).
set(Tracked:=delayed_registration Reg).
assert(Data:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte;apply(delay_move Reg x y);exact(conj(f_equal snd Eq)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq)))). }
pose proof(delay_force Reg (quiet_operand_keep bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room))as Force.
refine(Force z (checked_effects_sound prologue p Tracked Data prologue_mutates _ Mp _ Check p r z (reached_root _ _)(delay_here Reg p Mp Init) Run _)).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here x b ls rt v y At Prev Enter Body Good.
pose proof(path_mapped _ _ _ _ Mp At)as Mx.
refine(delay_here Reg y (mapped_preserved _ _ _ _ Body Mx) _).
destruct(mutates_names f Name)as[->|[->| ->]].
- exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(registered_dispatch bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Sub Low
input ctxt s0 k p child ws D Root Ev Fr Front Le World site args Here x b ls rt v y At (Force x Prev) Enter Body Good).
- assert(F:fresh_logs_above x child floor).
{ apply(fresh_log_fields_memory_frame p x child floor Fr Fresh).
intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At (ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ (proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(quiet_call_finishes_as_return x y (strlit "emit_transfer_log") args b ls rt v C ltac:(vm_compute;reflexivity) Enter Body Good)as(rv & ->).
assert(B:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

exact(registered_emit bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Sub Low
input ctxt s0 k (set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F
(Force (set_locals ls(dec_clock x)) (Data x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev)) Body).
Qed.
End Effects.
End Qz32e0.

Module Qz32e1.
Import Qz32bd Qz32c1 Qz32c2 Qz26ec Qz8f2 Qz1ebf Qzd4 Qz32c3 Qz182f Qz1659 Qz22eb.
Import Qz304c.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qzd65 Qz8b7 Qz3 Qz1 Qz1e6f Qz2e0e Qzd62 Qz44f Qz23 Qz18 Qz2ac Qz5d5 Qz673 Qzd5d Qz81 Qz304e Qz304f Qz2348 Qz32c5 Qz1e68 Qz2e2d Qz15bf Qz1d2a Qz2e2f Qz2e0f Qze3 Qz5 Qz1e Qz1e69 Qz1eb8 Qz1ec3 Qz1631 Qz22e7.
Open Scope N_scope.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Opaque evaluate guest_table guestAst.

Theorem destruct_move_support input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start move en ->reached Qz1e.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->(owned_query 20 owns sender \/separated_block_account_key bs sender) ->(owned_query 20 owns recipient \/separated_block_account_key bs recipient) ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->reg t /\caller_table_links t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo GapKey Init Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(transfer_table_bindings_at_reached en u move b (or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->creation_journal_names u log).
{ intros b u At;destruct Names as(A & B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
refine((fun result=>conj(proj1 result)(proj1(proj2 result)))
(registered_transfer_with_invariant en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ (fun _=>False)
caller_table_links lower ret _ Me Links Init
(Sub _ _ (or_intror(conj eq_refl eq_refl))) Room (fun _ E=>False_rect _ E) _ Run Cut)).
- intros x z h top _ R Frame Upper W.
exact(payment_runtime_frame x z bs tx msg fence first owns h top (proj1 R) Frame W).
- intros b u v value [->| ->] At Body Time Reg Held.
+ assert(O:under_output start getter u).
{ destruct Origin as(o & V & Earlier);exists o;exact(conj V(reached_trans _ _ _ _ _ _ Earlier At)). }
assert(Key:exists key,has_word u(strlit "addr")key /\(owned_query 20 owns key \/separated_block_account_key bs key)).
{ destruct(transfer_getter_address en u sender recipient (proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
assert(End:reg v /\caller_table_links v).
{ destruct Operand as[Query|Sep].
- exact(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value
D U P Nib Sponge Bl Floor Arr O To Body Time Room Sub (ex_intro _ key(conj Addr Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) u lower bs tx msg fence first owns key (path_mapped _ _ _ _ M To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Addr Query) Reg Held).
- refine(linked_getter_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key
D U P Nib Sponge Bl Floor Arr O To Body Time Room Sub Addr _ Reg Held).
intros call dst Rc Lc Slot.
exact(separated_account_query call bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first dst key
(runtime_subset call bs tx msg fence first _ owns Rc (fun p len H=>Sub p len(or_introl H))) Lc GapKey Slot Sep). }
exact(conj(proj1 End)(conj(proj2 End)(fun _ E=>False_rect _ E))).
+ assert(Key:exists key,has_word u(strlit "addr")key /\(owned_query 20 owns key \/separated_block_account_key bs key)).
{ destruct(transfer_commit_reads_its_address en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
destruct(destruct_account_commit input ctxt s0 k u v lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
D (reached_trans _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ Me At) Addr Operand Sub Room (J _ u At) Geo Reg Body Time Held)as(End & L).
exact(conj End(conj L(fun _ E=>False_rect _ E))).
Qed.

Lemma transfer_sender_registration input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start move en ->reached Qz1e.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->readable_key bs tx msg fence first en sender ->(owned_query 20 owns recipient \/separated_block_account_key bs recipient) ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->reg t /\caller_table_links t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
destruct QS as[Sep|(Al & Low & X & RX & Address)].
- exact(destruct_move_support input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient (or_intror Sep) QR Names Geo Gap Init Run Cut Links).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations en bs tx msg fence first owns X (proj1 Init) RX)as Both.
pose proof(created_address_owned en bs tx msg fence first sender wide Both (or_intror Address) Al)as Query.
assert(Other:owned_query 20 wide recipient \/separated_block_account_key bs recipient).
{ destruct QR as[(Fit & Read)|Sep];[left|now right].
split;[exact Fit|intros a W;destruct(Read a W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell)]. }
destruct(destruct_move_support input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room (fun p len H=>or_introl(Sub p len H)) Sender Recipient (or_introl Query) Other Names Geo Gap
(conj Both(proj2 Init)) Run Cut Links)as((Tables & Cat) & L).
exact(conj(conj(runtime_table_restriction t bs tx msg fence first wide owns (fun p len H=>or_introl H) Tables)Cat)L).
Qed.

Theorem paid_move_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start move en ->reached Qz1e.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->readable_key bs tx msg fence first en sender ->readable_key bs tx msg fence first en recipient ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->reg t /\caller_table_links t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
destruct QR as[Sep|(Al & Low & X & RX & Address)].
- exact(transfer_sender_registration input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS (or_intror Sep) Names Geo Gap Init Run Cut Links).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations en bs tx msg fence first owns X (proj1 Init) RX)as Both.
pose proof(created_address_owned en bs tx msg fence first recipient wide Both (or_intror Address) Al)as Query.
destruct(transfer_sender_registration input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room (fun p len H=>or_introl(Sub p len H)) Sender Recipient QS (or_introl Query) Names Geo Gap
(conj Both(proj2 Init)) Run Cut Links)as((Tables & Cat) & L).
exact(conj(conj(runtime_table_restriction t bs tx msg fence first wide owns (fun p len H=>or_introl H) Tables)Cat)L).
Qed.

Theorem destruct_move_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start move en ->reached Qz1e.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->readable_key bs tx msg fence first en sender ->separated_block_account_key bs recipient ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->reg t /\caller_table_links t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
exact(paid_move_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS (or_introl QR) Names Geo Gap Init Run Cut Links).
Qed.
End Qz32e1.

Module Qz32e2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz229a Qz2434 Qz2453 Qz2454 Qz220e Qz182f Qz2680 Qz26a9 Qz3 Qz1eb6 Qz1 Qz150a Qz1386 Qz44f Qz23 Qz12a0 Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz1ec6 Qz2ac Qz5d5 Qz123e Qze1 Qz81 Qz11c8 Qze3 Qz5 Qz670 Qz12ab Qz1e Qz8f2 Qz6ac Qzddd Qz173 Qz1eb8 Qz1ec3.
Import Qz32b0 Qz32b1 Qz2f53 Qz1c58 Qzf0d.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Theorem history_transfer_word_region (held:word 64->N->Prop) base len watch input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start move en ->
runtime_tables_owning en bs tx msg fence first held ->held base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176) ->R en ->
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
R fin /\preserves_reservations en fin bs tx msg fence first /\memory fin watch=memory en watch.
Proof.
intros D start R Root Input Region Cell LogEnd KeyEnd WatchEnd Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\preserves_reservations en x bs tx msg fence first /\memory x watch=memory en watch).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
apply(returning_transfer_observed en fin P value M (conj Live(conj(fun _ V=>V)eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte (Tables & Own & Word);split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ split;[intros X V;exact(proj1(relocation_data x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
rewrite(f_equal fst Same:memory y=memory x);exact Word.
- intros x ((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Tables & Idx & Fields & Links) & Own & Word) Frame Upper _ _;split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Fields Links Frame).
+ split;[intros X V;exact(proj1(relocation_heap x y bs tx msg fence first hp top Frame X(Own X V)))|].
destruct Tables as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & Top & Limit & _).
pose proof(heap_fold x hp h (table_heap_before _ _ _ _ Frame) Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame watch);[exact Word|lia].
- intros site args Here x body ls rt r y At (Tables & Own & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:preserves_reservations en z bs tx msg fence first).
{ intros X V;exact(preserve_reservations_frame x z _ _ _ _ _ eq_refl X(Own X V)). }
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_block_account_key bs key \/created_key z bs tx msg fence first key)).
{ destruct(transfer_getter_address en z sender recipient (proj1 M) Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\preserves_reservations z y bs tx msg fence first /\
forall a,contained_word msg 176 a ->memory y a=memory z a).
{ destruct Safe as[K|K].
- exact(separated_creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time).
- exact(creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time). }
destruct Out as(New & Keep & Words).
split;[exact New|split;[exact(preserve_reservations_trans en z y _ _ _ _ _ Oz Keep)|]].

assert(Q:receipt_query z bs tx key).
{ destruct Safe as[Sep|Cr];[now left|right;exact(created_key_reads z bs tx msg fence first key Cr (proj1(proj2 Tz)))]. }
refine(eq_trans (transfer_getter_tracked input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time Sponge key Q Addr (conj(proj1 Tz)(proj1(proj2 Tz))) held (Oz held Input) watch _) Word).
split;[unfold contained_word in Cell;lia|exists base,len;auto].
- intros u last rv Seen (Ready & Own & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/created_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/created_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(created_key_keep en u _ _ _ _ _ _ Own K)]. }
destruct(history_readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & _ & Keep).
split;[exact New|split].
+ intros X V;exact(proj1(Keep X (Own X V))).
+ exact(eq_trans (proj2(Keep held (Own held Input)) base len Region (conj LogEnd KeyEnd) watch Cell) Word).
Qed.

Theorem history_transfer_word (held:word 64->N->Prop) base len watch input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start move en ->
runtime_tables_owning en bs tx msg fence first held ->held base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n(block_key_address bs)+64<=w2n base ->
w2n watch+8<=w2n tx ->R en ->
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
R fin /\preserves_reservations en fin bs tx msg fence first /\memory fin watch=memory en watch.
Proof.
intros D start R Root Input Region Cell LogEnd KeyEnd WatchEnd.
exact(history_transfer_word_region held base len watch input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient
D Root Input Region Cell LogEnd KeyEnd (or_introl WatchEnd)).
Qed.
End Qz32e2.

Module Qz32e3.
Import Qz32e1 Qz32e2 Qz24c5 Qz1cfe.
Import Qz44f Qz1c58.
Import Qz1c5a Qz32d5 Qz32c9 Qz8f2 Qz229a.
Import Qz32c1 Qz32ce Qz32b3 Qz32b7 Qz1e6f Qz15bf Qz22e7 Qz304c Qzd62 Qzd65 Qz1631.
Import Qz32cf Qz32d1 Qz32ba Qz32d2 Qz32cb Qz31e0 Qz3076 Qz30b8 Qz24f0 Qz1a9 Qz480 Qz159 Qz308e Qz670 Qz17c Qz1051 Qz107e Qzc54 Qzf0d Qzc08.
Import Qz30d7 Qz30c9.
Import asm.
Import Qz30c9 Qz30cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e51 Qz1f3e Qz229a Qz261c Qz1f3f Qz182f Qz225b Qz10d5 Qzd54 Qz8b7 Qzd4 Qz3 Qz17c Qz450 Qz150a Qz1a9 Qzde Qze50 Qz32a Qz8b1 Qz23 Qz6ad Qz1ebf Qzd52 Qzce7 Qzcca Qz876 Qz473 Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz3d2 Qz8eb Qz123e Qz3dc Qz1ec8 Qze1 Qz31e Qz1d56 Qz81 Qz11c8 Qz308e Qz30b5 Qz3153 Qze3 Qzf0d Qz5 Qz670 Qz12ab Qz1e Qz8f2 Qz6ac.
Import Qz233a Qz261d.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.



Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

(* Track the concrete root message, even though the transfer arguments
   are loaded from the nested message on the scratch stack. *)
Theorem registered_paid_switch buf cell dir floor packet (stop:word 64)(owns sel:word 64->N->Prop) input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor anchor fence first packet (w2n stop-w2n packet) owns sel in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start prologue en ->
under_output start prologue en ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n anchor+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/created_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
Step t.
Proof.
intros builder Step D start U P Pro (out & Out & Origin) Nib Sp Pl Bounds Room Cover Sub Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f3e.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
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
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop0 & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.Qz1f3f.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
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
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
pose proof(readable_key_keep en m block tx anchor fence first sender Preserve SR)as Sy.
pose proof(readable_key_keep en m block tx anchor fence first recipient Preserve RR)as Ry.
pose proof Bounds as(_ & JB & BA & AT & AF).
assert(Gm:Step m).
{ refine(quiet_operand_keep block pl rows n bo arr tx j buf cell dir floor anchor fence first packet (w2n stop-w2n packet) owns sel
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room en m Me _ Old).
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Gm as(Reg & Covered).
assert(Jm:FLOOKUP(globals m)(strlit "journal")=Some(ValWord j))by now rewrite G.
assert(Cm:FLOOKUP(globals m)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by now rewrite G.
split.
- exact(paid_move_registered input ctxt s0 k lower block pl rows n bo arr tx j buf cell dir floor anchor fence first packet stop owns m t v sender recipient
D U P Nib Sp Pl ltac:(lia) ltac:(lia) (ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ Origin Move))) At Room Cover Sender Recipient Sy Ry (conj Jm Cm) Bounds ltac:(lia) (proj1 Reg) Run Time (proj2 Reg)).
- destruct(evaluate_invariants _ _ _ _ Run)as(DomT & _ & ByteT & _).
refine(covered_band dir tx (w2n arr+128) sel m t Ms Covered _ DomT ByteT _ _ _).
* intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Hptr & _ & Max & _).
unfold heap_ptr_at in Hptr,H0;rewrite Hptr in H0;injection H0 as <-.
destruct(returning_marked_heap_floor (function_body guestFn_move_ether) m t (w2n hp) _ (proj1 Ms)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Hptr(conj(N.le_refl _)Max)))Run)as(newhp & Hnew & Span).
exists newhp;exact(conj Hnew(proj1 Span)).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_move_ether,m)(proj1 Ms) _ _ _ Run);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_move_ether,m)(proj1 Ms) _ _ _ Run);vm_compute;reflexivity.
* intros base len Own High End watch Cell.
pose proof(history_transfer_word owns base len watch input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient
D At (proj1(proj1 Reg)) (Sub base len Own) Cell ltac:(lia) ltac:(lia) ltac:(unfold contained_word in Cell;lia)
Initial U P Run Time ltac:(lia) Sender Recipient Sy Ry Order ltac:(now rewrite G) Before BeforeTx Jm Cm)as(_ & _ & Keep).
exact Keep.
Qed.
End Qz32e3.

Module Qz32e4.
Import Qz32df Qz2374 Qz2240 Qz1b56 Qzfc.
Import Qz30cc Qz30c9.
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
Import alignment.
Import Parameters.
Import Qzf64 Qz21bf Qz1cfd Qz2351 Qz21c1 Qzd4 Qz3 Qz3c9 Qz188a Qz189f Qz44f Qz1a9 Qz4a Qzde Qz2c8 Qz3d1 Qz480 Qz127b Qzd52 Qz473 Qz1aff Qz477 Qz1bee Qz18 Qz872 Qz1374 Qz2ac Qz5d5 Qz15af Qz31e Qz81 Qz479 Qz54 Qz55 Qz30ba Qz316d Qz308e Qz30b5 Qz1cc Qz5 Qz1e Qz12c1 Qz1895 Qz159 Qz63 Qz4f Qz68.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Import Qz316e Qz1cfe.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

(* Plain setup steps expose only memory and globals. Retain the last
   mapped writer exit until we need to transport the registration. *)
Section Registered.
Context (cacheTag:storage_pin)(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Context (G:S->Prop)(Keep:forall x y,mapped x ->operand_heap x y ->G x ->G y).
Local Abbreviation Q:=(bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Layout:=(fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x /\above_active_frame h x ev).
Lemma registered_paid_prefix f0 pre r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state h ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer h ev ->guest_arenas h ->Layout h ->G h ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->Qz2240.sender_site site=true) ->
forall x p ls rt rv z,reached(before_mark funds_mark(function_body f0))h site x ->Q x ->G x ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->
finish_or_error rv ->Q z /\G z) ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Init Wr Run Flow.
destruct(setup_log_site h ev rec 88 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 88)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Tracked:=fun x=>Extra x /\delayed_registration G x).
assert(Move:forall x y,setup_plain x y ev ->Tracked x ->Tracked y).
{ intros x y (Heap & _ & Above) ((L & High) & Snap);split.
- split;[exact(pinned_operand cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- exact(delay_move G x y Heap Snap). }
assert(Inv:((copy_watch h pre bs tx msg fence first ev rec a /\Tracked pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\
record_words h pre rec).
{ refine(paid_record_watch h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit (((Watch & Ext & Snap) & BG) & Rec) Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit (conj(conj(conj Watch Ext)BG)Rec) (delay_force G Keep _ Snap) Enter Body Good)
as((((Wz & ExtZ) & BGz) & RecZ) & Next).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M Visit).
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ Body Mx).
exact(conj(conj(conj Wz(conj ExtZ(delay_here G z Mz Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(delay_here G h M Init)]. }
destruct Inv as((((_ & Stack & _ & Word) & (L & High) & Snap) & BG) & Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj (delay_force G Keep _ Snap) Word))).
intros q [[(i & I & ->)|Up] _];[apply Record;lia|exact(High q Up)].
Qed.
End Registered.
End Qz32e4.

Module Qz32e5.
Import Qz32e4 Qz2240 Qzfc Qz1b56 Qz2ea6 Qz2377 Qz318.
Import Qz30c9.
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
Import alignment.
Import Parameters.
Import Qz3 Qz1197 Qz189f Qz44f Qz1a9 Qz2c8 Qz3d1 Qz480 Qz127b Qzd52 Qz473 Qz18 Qz186f Qz872 Qz1374 Qz2ac Qz5d5 Qz15af Qz31e Qz81 Qz54 Qz3170 Qz316e Qz308e Qz1cc Qze3 Qz1e Qz159 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Import Qz32df Qz32ba Qz477 Qz188a Qz1bee Qzde Qz5 Qzd4.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma registered_paid_sites (start s h t:S) op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
cell dir floor packet bytes owns sel lower:
let f0:=opcode_decl op in
reached Qz1e.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
mapped start ->lower<=clock t ->(op=241 \/op=242) ->
evaluate(function_body f0,h)=(r,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state h ev rec ->
placed_frame_buffer h ev ->guest_arenas h ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->
let Q:=bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
(forall site f args x p ls rt rv z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
(f=strlit "get_account" ->Qz2240.sender_site site=true) ->
reached(before_mark funds_mark(function_body f0))h site x ->calls_here site f args ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
Q x ->G x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->Q z /\G z) ->
forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros f0 Site Hit M Time Op Run Before After Fr Gap St Buf Arena Layout G Owned Room Seed Init Q Wr pre result E Fl.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Kind:f0=guestFn_op_callcode \/f0=guestFn_op_call)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(registered_paid_prefix cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X G
(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room)
f0 pre result ltac:(tauto) (path_mapped _ _ _ _ Ms Hit) Fr Gap St Before After Buf Arena Seed Init _ E Fl).
intros site f args Name Here Sender x p ls rt rv z Visit Ix Reg Enter Body Good.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ (reached_root (function_body f0) h) Visit Here)as(site' & Path & Call).
assert(At:reached(function_body f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }

destruct(classic(f=strlit "extend_memory"))as[->|Ne].
-
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
destruct(registered_quiet_expand bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room cacheTag start x z h ev rec ws kb X site' args p ls rt rv
(proj1 M) (reached_trans _ _ _ _ _ _ Site LocalSite) Call
(path_mapped _ _ _ _ Ms LocalSite) Fr Gap Enter Body Good Before After Ix)as(B & Fwd);exact(conj B(Fwd Reg)).
- pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
assert(Wm:member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 Mh)cc_no_alive Visit)as No.
subst f;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
assert(Options:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive").
{ destruct Wm as[W|W];[apply member_name_in in W;cbn[setup_writers List.map List.In]in W;clear -W Ne;intuition congruence|tauto]. }
exact(Wr site f args x p ls rt rv z Options Sender Visit Here (reached_trans _ _ _ _ _ _ Hit At)
Ix Reg Enter Body Good (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End Qz32e5.

Module Qz32e6.
Import Qz30c9.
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
Import alignment.
Import Parameters.
Import Qz3 Qz1197 Qz189f Qz44f Qz1a9 Qz2c8 Qz3d1 Qz480 Qz127b Qzd52 Qz473 Qz18 Qz186f Qz872 Qz1374 Qz2ac Qz5d5 Qz15af Qz31e Qz81 Qz54 Qz3170 Qz316e Qz308e Qz1cc Qze3 Qz1e Qz159 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Import Qz32df Qz32ba Qz477 Qz188a Qz1bee Qzde Qz5 Qzd4.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma registered_quiet_sites (start s h t:S) op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
cell dir floor packet bytes owns sel lower:
let f0:=opcode_decl op in
reached Qz1e.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
mapped start ->lower<=clock t ->(op=244 \/op=250) ->
evaluate(function_body f0,h)=(r,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state h ev rec ->
placed_frame_buffer h ev ->guest_arenas h ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->
let Q:=bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
(forall site f args x p ls rt rv z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->
reached(started_prefix(function_body f0))h site x ->calls_here site f args ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
Q x ->G x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->Q z /\G z) ->
forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros f0 Site Hit M Time Op Run Before After Fr Gap St Buf Arena Layout G Owned Room Seed Init Q Wr pre result E Fl.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(registered_quiet_prefix cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X G
(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room)
f0 pre result Kind (path_mapped _ _ _ _ Ms Hit) Fr Gap St Before After Buf Arena Seed Init _ E Fl).
intros site f args Name Here x p ls rt rv z Visit Ix Reg Enter Body Good.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ (reached_root (function_body f0) h) Visit Here)as(site' & Path & Call).
assert(At:reached(function_body f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
apply member_name_in in Name;cbn[setup_writers List.map List.In]in Name.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
-
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
destruct(registered_quiet_expand bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room cacheTag start x z h ev rec ws kb X site' args p ls rt rv
(proj1 M) (reached_trans _ _ _ _ _ _ Site LocalSite) Call
(path_mapped _ _ _ _ Ms LocalSite) Fr Gap Enter Body Good Before After Ix)as(B & Fwd);exact(conj B(Fwd Reg)).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Name Ne;intuition congruence) Visit Here (reached_trans _ _ _ _ _ _ Hit At)
Ix Reg Enter Body Good (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End Qz32e6.

Module Qz32e7.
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
Import Qz1cfc Qz221f Qz218f Qz2188 Qz8b7 Qzd4 Qz3 Qz1 Qzd7b Qz4a Qzd52 Qz18 Qz1374 Qz2ac Qz31e Qz81 Qz30de Qz1cfb Qz5 Qzc08 Qz1010 Qz4f.
Import Qz3146 Qz32ca Qz308e Qz21bd Qzf0d Qzd65 Qz1b0b Qz1659 Qz1c4d Qz670.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step x:=(store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma history_destruction_warm (h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz81.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->
Step z /\forall base len watch,X base len ->contained_word base len watch ->memory z watch=memory x watch.
Proof.
intros M B At Here En Run Old.
destruct Old as(Rt & item & address & inner & Pl & Gaps & Loc & High & Rs & Sep).
destruct(destruction_warm o bs pl rows n bo arr tx log buf address msg fence first (w2n tx) kb ws item inner Before After
h x z root stack ev rec tail l a b site args body ls rt v M B At Here En Run (conj Rs Pl))as((Rnew & Pnew) & _).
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

set(O:=fun b len=>X b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning y bs tx msg fence first O).
{ exact(combine_runtime_regions y bs tx msg fence first X _ (owning_state_frame x y bs tx msg fence first X eq_refl Rt) RM). }
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
split.
- split.
+ refine(runtime_table_restriction z bs tx msg fence first O X (fun _ _ H=>or_introl H) _).
exact(warm_address_regions y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152
Hi ltac:(now rewrite Bytes) BsR TxR MsgR RO).
+ exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc(conj High(conj Rnew Sep))))).
- intros base len watch Held Cell.
exact(history_address_keeps y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152
Hi ltac:(now rewrite Bytes) BsR TxR MsgR RO base len watch (or_introl Held) Cell).
Qed.
End Warm.
End Qz32e7.

Module Qz32e8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2073 Qzf0c Qzd4 Qz3 Qzf6f Qz1 Qz2e96 Qz2e76 Qz2e75 Qz188a Qzd7b Qz1a9 Qz4a Qzde Qz8b1 Qz473 Qz1f22 Qzf45 Qz18 Qz872 Qz2071 Qz2ac Qz3d2 Qz31e Qz81 Qz54 Qzed2 Qz1cc Qze97 Qz1cfb Qz5 Qz670 Qzc08 Qzf73 Qz173 Qz2072 Qz26a0 Qz207b Qz1345 Qz63.
Import Qz2a4a Qz2238 Qz32cb Qzf0d Qz182f Qz4f Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.


Import alignment.
Lemma launch_warm_watch (o x z:S) q ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt r:
mapped x ->frame_record ev ->
message_setup_state x ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
setup_key (set_locals ls(dec_clock x)) ev ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
read_watch o bs tx msg fence first q x ->read_watch o bs tx msg fence first q z.
Proof.
intros Mx Fr Px (addr & Key & Rel) Enter Run Flow Old.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(y:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(warm_address_no_evm y z ex(proj1 Mx)Run). }
pose proof(message_setup_same x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as Py.
destruct(watch_frame o bs tx msg fence first q x y eq_refl Old)as(Eq & X & Rt & LowQ & base & len & Held & Cell).
pose proof(proj1(launch_warm_packet X y z ev rec addr v bs pl rows n bo arr tx log builder msg fence first Fr Mx Py Rel Key Run X Rt))as Post.
split;[|exists X;split;[exact Post|split;[exact LowQ|exists base,len;auto]]].
refine(eq_trans _ Eq).
destruct Py as(_ & _ & (Act & _) & _ & a & b & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).

destruct Rt as(h & os & fs & ws & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & Gr & _ & Bounds).
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
inversion Warm as[|spec peer specs peers Pair Rest];subst ws.
pose proof Pair as((_ & Slot) & _).
change(gas_cell y msg 152=Word(table_address peer))in Slot.
assert(I:List.In peer((os++fs)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Same.
pose proof(reusable_address_unique y hp hp a peer (proj1 Row)(proj1(proj1 Gr _ I))Same)as Id.
subst peer.
destruct(Bounds base len Held)as(Low & Span & Top).
refine(warm_address_keeps_segment y z ev hp a addr v base len Mx Act
(conj (scalar_frame_access y ev 168 Mx Fr ltac:(lia) eq_refl) S168) Key(proj1 Row)Hp Lim Run
Low Span Top (proj1(apart_as_segments _ _)(proj2(proj1 Gr _ I)) _ _ Held) q Cell).
Qed.
End Qz32e8.

Module Qz32e9.
Import Qz8b7 Qz1386 Qzef6 Qze96.
Import Qz159.
Import Qz31e0.
Import Qz32e7 Qz32b5 Qz3290 Qz3076 Qz32b7 Qz15bf Qz22e7 Qz1f21 Qze93 Qz1f22 Qz1d03 Qz221d Qz134c Qz1051 Qz17c Qz107e Qzd62 Qzde.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2073 Qzf0c Qzd4 Qz3 Qzf6f Qz1 Qz2e96 Qz2e76 Qz2e75 Qz188a Qzd7b Qz1a9 Qz4a Qzde Qz8b1 Qz473 Qz1f22 Qzf45 Qz18 Qz872 Qz2071 Qz2ac Qz3d2 Qz31e Qz81 Qz54 Qzed2 Qz1cc Qze97 Qz1cfb Qz5 Qz670 Qzc08 Qzf73 Qz173 Qz2072 Qz26a0 Qz207b Qz1345 Qz63.
Import Qz2a4a Qz2238 Qz32cb Qzf0d Qz182f Qz4f Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.


Import alignment.
Import Qz2390 Qz32b4 Qz1d0a Qz32ba Qz32e8 Qze97 Qzebc Qz1c4d Qz1b0b Qzd65 Qz670 Qz1659.
Import lemmas.
Section Warm.
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation G:=(quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Lemma quiet_warm_writer (x z:S) ev rec args p ls rt r:
let builder:=BuilderKeyBuffer buf in
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
(forall b len,sel b len ->owns b len) ->
mapped x ->frame_record ev ->
message_setup_state x ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
setup_key (set_locals ls(dec_clock x)) ev ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
G x ->G z.
Proof.
intros builder Bs Tx Fence Incl Mx Fr Px Rel0 Enter Run Flow ((Reg & Links0) & Rx).
destruct Rel0 as(addr & Key & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(y:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(warm_address_no_evm y z ex(proj1 Mx)Run). }
pose proof(message_setup_same x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as Py.
destruct Py as(_ & _ & (Act & _) & _ & a & b & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).


assert(WQ:warm_query a hp addr).
{ destruct Rel as(h & P & K).
pose proof(heap_fold y hp h Hp P)as E;subst h.
destruct(warm_row_header y hp ev a b Rows')as(Tab & Ord & Cap).
rewrite Ord,Cap,Tab,w2n_n2w,N.mod_small in K.
- left;now rewrite Bytes.
- pose proof(proj1 Row)as(_ & _ & _ & _ & _ & _ & _ & End & _).
pose proof(w2n_lt hp);lia. }
pose proof(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns x y eq_refl
(conj Reg(conj Links0(covered_incl x dir _ _ sel owns Incl Rx))))as Init.
destruct(warm_address_event y z ev a addr v Fr Mx Act S168 Key Run)
as[Same|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y z Same Init)as(A & B & _).
exact(conj(conj A B)(covered_same _ _ _ _ x z Same Rx)).
- destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y entry Start Init)as(A & B & C).
assert(Me:mapped entry).
{ split;[exact(eq_trans(f_equal (@code 64 _) Start)(proj1 Mx))|exact(eq_trans(f_equal (@memaddrs 64 _) Start)(proj2 Mx))]. }
assert(Slot:gas_cell entry msg 152=Word(table_address a))by(rewrite <-S152;exact(f_equal(fun x=>gas_cell x msg 152)Start)).
assert(He:heap_ptr_at entry hp)by(unfold heap_ptr_at;rewrite(f_equal (@globals 64 _) Start:globals entry=globals y);exact Hp).
pose proof(truncate_row_data y entry hp a (f_equal (@memory 64 _) Start) (f_equal (@memaddrs 64 _) Start) (f_equal (@be 64 _) Start) Row)as Re.
pose proof(registered_warm_query entry fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns
a hp addr _ ret Bs Tx Fence Me A B C (or_introl Slot) Re He WQ T K V SetCall)as Post.
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns fin z End Post)as(Az & Bz & _).
refine(conj(conj Az Bz)_).
destruct(warm_query_owned entry fin bs tx msg fence first a hp addr _ ret owns Bs Tx Fence
Me (proj1 A) (or_introl Slot) Re He WQ T K V SetCall)as(_ & W & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) sel y z Mx (covered_same _ _ _ _ x y eq_refl Rx) _ Dom Byte _ _ _).
+ intros q H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(checked_success_heap_growth (function_body guestFn_warm_address) y z hp (Some(panSem.Return v))
ltac:(vm_compute;reflexivity) Mx Hp Al Lim Run Logic.I)as(top & Pt & _ & Grow & _).
exists top;auto.
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_warm_address,y)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_warm_address,y)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ intros q len O _ _ u Cell.
rewrite(f_equal (@memory 64 _) End:memory z=memory fin), (W q len u (Incl q len O) Cell).
exact(f_equal(fun t=>memory t u)Start).
Qed.
End Warm.
End Qz32e9.

Module Qz32ea.
Import Qz12c1.
Import Qz32e5.
Import Qz21bc Qz2377 Qz223b Qz22eb Qz182f Qz2240 Qz8b7 Qz1b56 Qzf0c Qzd4 Qz3 Qz1197 Qz318 Qz189f Qz44f Qz1a9 Qz4a Qz2c8 Qz12fd Qz3d1 Qzfc Qz480 Qz127b Qzd52 Qz473 Qz24f3 Qz24f0 Qz1bee Qz18 Qz186f Qz872 Qz1374 Qz2ac Qz2e77 Qz2e99 Qz2ea6 Qz5d5 Qz31e Qz81 Qz479 Qz54 Qz55 Qz3170 Qz316f Qz3186 Qz3167 Qz316e Qz308e Qze3 Qze97 Qz5 Qz1e Qz159 Qz207b Qz1345 Qz63 Qz4f.
Import Qz23 Qz3173 Qz11c8 Qz8f2.
Import Qz32e6 Qz32ba Qz32e9 Qz3172 Qz477.
Import Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz235c Qz235d Qz182f Qz2238 Qz2237 Qzf97 Qz8b7 Qz2073 Qzf0c Qzd4 Qz3 Qzf6f Qz2e74 Qzf94 Qz2e96 Qz2e76 Qz2e75 Qz188a Qz189f Qz44f Qz1a9 Qz4a Qzde Qz2c8 Qz12fd Qz3d1 Qz480 Qz127b Qzd52 Qz2e97 Qz473 Qz24f3 Qz24f0 Qz1bee Qz18 Qz186f Qz872 Qz1374 Qzf8b Qz2071 Qz2ac Qz5d5 Qz15af Qz1c63 Qz31e Qz81 Qz54 Qz55 Qz316f Qz3171 Qz316e Qz302d Qz3032 Qz308e Qz1cc Qze3 Qze97 Qz5 Qz1e Qz159 Qzf73 Qz2072 Qz207b Qz2070 Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_paid_reads input ctxt s0 k lower (s u h t:S) op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz1e.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->guest_arenas h ->guest_arenas s ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
(forall site f args x p ls rt rv z,
(f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(f=strlit "get_account" ->sender_site site=true) ->
reached(funds_setup op)h site x ->calls_here site f args ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->G x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->
((f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first) ->
preserves_reservations x z bs tx msg fence first /\Layout z /\G z) ->
forall pre result,evaluate(funds_setup op,h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Before After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Layout G Owned Room Seed Init builder RM Lay Links W1 W2 Targ Wr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(paid_dispatch_read input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(registered_paid_sites cacheTag start s h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower
Site Hit M (N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Body Run)) Op Run Before After Fr Gap
(executing_stack_data s h ev rec (f_equal (@memory_globals _)Eq) Ex) (buffer_data_transfer s h ev (f_equal (@memory_globals _)Eq) Buf) Ah Owned Room Seed Init _).
intros site f args x p ls rt rv z Ty Sender At Here Reach Ix Reg Enter Eval Good Lz.
pose proof Lay as(Floor & Order & Ind & Handles).
assert(J:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(setup_at_dispatch s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(paid_bundle_warm_origin s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as(Setup & Key).
split.
2:{ exact(quiet_warm_writer bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel x z ev rec args p ls rt rv
Bs Tx Fence Incl (path_mapped _ _ _ _ Mh At) Fr Setup Key Enter Eval Good Reg). }
destruct Setup as(_ & _ & _ & _ & R).
exact(bundle_setup_warm cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv
(path_mapped _ _ _ _ Mh At) Fr Gap Before After R Enter Eval Good Key Ix). }
assert(Wm:member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive").
{ destruct Ty as[->|[->|[->|[->|A]]]];try (left;vm_compute;reflexivity);tauto. }
assert(Ne:f<>strlit "extend_memory")by(clear -Ty;intuition congruence).
destruct Ix as((((R & St & Bank & Cell) & Old & High) & BG) & Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(paid_record_writers x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here
x p ls rt rv z At Bx Enter Eval Good)as(((Sz & _) & Bz) & Keep).
enough(Result:preserves_reservations x z bs tx msg fence first /\Layout z /\G z).
{ destruct Result as(Res & Next & Snap);split;[|exact Snap].
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold gas_cell;rewrite Keep;[exact(Record i I)|rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(regions_compose h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+ intros b c A B;unfold gas_cell in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+ rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr site f args x p ls rt rv z _ Sender At Here Reach Bx Old Reg Enter Eval Good Lz _).
- destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(handler_setup_writer f W Ne Nw).
- intro Kind.
refine(fixed_paid_handler_seed input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End Qz32ea.

Module Qz32eb.
Import Qz6a5 Qz173.
Import Qz26ec Qzf19.
Import HostMemory.
Import Qz2480 Qz4a Qzd4.
Import Qz4f Qz32be Qz32c0.
Import Qz304c.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz17ea Qzd65 Qz8b7 Qz3 Qz1 Qz1e62 Qzd62 Qz44f Qz23 Qz473 Qz18 Qz1e14 Qz2ac Qz5d5 Qz673 Qz31e Qz81 Qz2347 Qz304d Qz1e61 Qz15bf Qz1d2a Qze3 Qzf0d Qz5 Qz1e Qzddd Qz1631 Qz22e7.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Qz2e0e Qz2e0f.
Import Qz32c8 Qz32b7 Qz1296 Qz1299 Qz1297 Qze97 Qze99 Qz182f Qz185e Qze1c Qz8c3 Qz1c6 Qzcdb Qz8d7 Qz8c5 Qz54 Qz186f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation tail:=(after_account_mark opt).
Import Qz32d3 Qz32d4 Qzab5 Qze7 Qzbfc Qz2ef Qz1c5b Qz906 Qz64 Qz450 Qz1194 Qz2348 Qz107e.
Import extra.
Import finite_map.
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).
Section Lookup.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).

Theorem quiet_heap_getter input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n msg+176<=w2n packet ->
heap_lookup_registration bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start lower.
Proof.
intros D start U P Nib Sp Pl Floor Arr Room s t ret key (out & Init & Path) Run Time Addr Phase Block R.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root (function_body guestFn_get_account) s)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose proof Run as Whole.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Tm:G mid).
{ refine(registered_heap_optional bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower en mid key value D U P Nib Sp Pl Floor Arr _ Get _ _
(heap_account_read_frame true s en tx key eq_refl Phase)(heap_block_read_frame s en bs key eq_refl Block)(cross s en eq_refl R)).
- exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Read)).
- exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Read Whole Get)).
- cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Addr.
rewrite Addr in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(cross mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(cross u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_account) s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Reg & Links).
pose proof(proj1 Reg)as(hp & os & fs & wm & Ptr & Align & High & L1 & L2 & L3 & L4 & L5 & _).
destruct(Qz1194.returning_empty_account_heap_frame start b u hp Map (Qz450.declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Root At)Ptr Align High ltac:(lia) Empty)as(next & Alloc & Keys).
split.
- refine(registered_table_heap_frame b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next
(path_mapped _ _ _ _ Ms At) Reg (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Alloc _ _);apply Keys;cbn;tauto.
- exact(payment_runtime_frame b u bs tx msg fence first owns hp next (proj1 Reg) Alloc Links).
Qed.
End Lookup.
End Qz32eb.

Module Qz32ec.
Import Qz23 Qz3173 Qz11c8 Qz8f2.
Import Qz32e6 Qz32ba Qz32e9 Qz3172 Qz477.
Import Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz235c Qz235d Qz182f Qz2238 Qz2237 Qzf97 Qz8b7 Qz2073 Qzf0c Qzd4 Qz3 Qzf6f Qz2e74 Qzf94 Qz2e96 Qz2e76 Qz2e75 Qz188a Qz189f Qz44f Qz1a9 Qz4a Qzde Qz2c8 Qz12fd Qz3d1 Qz480 Qz127b Qzd52 Qz2e97 Qz473 Qz24f3 Qz24f0 Qz1bee Qz18 Qz186f Qz872 Qz1374 Qzf8b Qz2071 Qz2ac Qz5d5 Qz15af Qz1c63 Qz31e Qz81 Qz54 Qz55 Qz316f Qz3171 Qz316e Qz302d Qz3032 Qz308e Qz1cc Qze3 Qze97 Qz5 Qz1e Qz159 Qzf73 Qz2072 Qz207b Qz2070 Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_quiet_reads input ctxt s0 k lower (s u h t:S) op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz1e.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer h ev ->guest_arenas h ->guest_arenas s ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
(forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->G x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first ->
G z) ->
forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Before After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Layout G Owned Room Seed Init builder RM Lay Links W1 W2 Wr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:launch_fn op=f0)by(unfold f0;destruct Op as[->| ->];reflexivity).
pose proof(inner_dispatch_read input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(registered_quiet_sites cacheTag start s h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower
Site Hit M (N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Body Run)) Op Run Before After Fr Gap
(executing_stack_data s h ev rec (f_equal (@memory_globals _)Eq) Ex) Buf Ah Owned Room Seed Init _).
intros site f args x p ls rt rv z Ty At Here Reach Ix Reg Enter Eval Good Lz.
destruct Ty as[->|Ty].
- destruct(quiet_warm_origin s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as(Setup & Key).
split.
2:{ exact(quiet_warm_writer bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel x z ev rec args p ls rt rv
Bs Tx Fence Incl (path_mapped _ _ _ _ Mh At) Fr Setup Key Enter Eval Good Reg). }
destruct Setup as(_ & _ & _ & _ & R).
exact(bundle_setup_warm cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv
(path_mapped _ _ _ _ Mh At) Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:member_name setup_writers f=true /\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R & St & Bank & Cell) & Old & High) & BG) & Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(early_record_writer input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk (proj1 W)(proj2 W) Here x p ls rt rv z At Bx Enter Eval Good)
as(((Sz & _) & Bz) & Keep).
enough(Result:preserves_reservations x z bs tx msg fence first /\Layout z /\G z).
{ destruct Result as(Res & Next & Snap);split;[|exact Snap].
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold gas_cell;rewrite Keep;[exact(Record i I)|rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(regions_compose h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+ intros b c A B;unfold gas_cell in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+ rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
enough(Index:fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first).
{ destruct(bundle_code_writer cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz Index)as(Res & Post).
exact(conj Res(conj Post(Wr f args x p ls rt rv z Kind Reach Bx Old Reg Enter Eval Good Lz Index))). }
destruct Lay as(Floor & Order & Ind & Handles).
assert(J:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(setup_at_dispatch s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
change(reached(started_prefix(function_body f0))h site x)in At.
rewrite <-Lf in At,Root,Cbk.
refine(fixed_early_handler_seed input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End Qz32ec.

Module Qz32ed.
Import Qz32ea Qz318d Qz318c.
Import Qz32d3 Qz32eb Qz32d1 Qz32ec Qz304c Qz1e6f Qz1631 Qzd62 Qzd65.
Import Qz23 Qz3173 Qz11c8 Qz8f2.
Import Qz32e6 Qz32ba Qz32e9 Qz3172 Qz477.
Import Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz235d Qz2238 Qz2237 Qzf97 Qz2073 Qzf6f Qz2e74 Qzf94 Qz2e96 Qz2e76 Qz2e75 Qz188a Qzde Qz2e97 Qzf8b Qz2071 Qz15af Qz1c63 Qz3171 Qz302d Qz3032 Qz1cc Qzf73 Qz2072 Qz2070.
Import Qz12c1.
Import Qz32e5.
Import Qz21bc Qz2377 Qz223b Qz22eb Qz182f Qz2240 Qz8b7 Qz1b56 Qzf0c Qzd4 Qz3 Qz1197 Qz318 Qz189f Qz44f Qz1a9 Qz4a Qz2c8 Qz12fd Qz3d1 Qzfc Qz480 Qz127b Qzd52 Qz473 Qz24f3 Qz24f0 Qz1bee Qz18 Qz186f Qz872 Qz1374 Qz2ac Qz2e77 Qz2e99 Qz2ea6 Qz5d5 Qz31e Qz81 Qz479 Qz54 Qz55 Qz3170 Qz316f Qz3186 Qz3167 Qz316e Qz308e Qze3 Qze97 Qz5 Qz1e Qz159 Qz207b Qz1345 Qz63 Qz4f.
Import Qz23 Qz3173 Qz11c8 Qz8f2.
Import Qz32e6 Qz32ba Qz32e9 Qz3172 Qz477.
Import Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz235c Qz235d Qz182f Qz2238 Qz2237 Qzf97 Qz8b7 Qz2073 Qzf0c Qzd4 Qz3 Qzf6f Qz2e74 Qzf94 Qz2e96 Qz2e76 Qz2e75 Qz188a Qz189f Qz44f Qz1a9 Qz4a Qzde Qz2c8 Qz12fd Qz3d1 Qz480 Qz127b Qzd52 Qz2e97 Qz473 Qz24f3 Qz24f0 Qz1bee Qz18 Qz186f Qz872 Qz1374 Qzf8b Qz2071 Qz2ac Qz5d5 Qz15af Qz1c63 Qz31e Qz81 Qz54 Qz55 Qz316f Qz3171 Qz316e Qz302d Qz3032 Qz308e Qz1cc Qze3 Qze97 Qz5 Qz1e Qz159 Qzf73 Qz2072 Qz207b Qz2070 Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_paid_accounts input ctxt s0 k lower (s u h t:S) op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet (stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
under_output start frame_dispatch_call s ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->guest_arenas h ->guest_arenas s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
(forall site f args x p ls rt rv z,
(f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
(f=strlit "get_account" ->sender_site site=true) ->
reached(funds_setup op)h site x ->calls_here site f args ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->G x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->
G z) ->
forall pre result,evaluate(funds_setup op,h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ Wr.
pose proof Origin as(out & O & Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;left;right;auto).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
refine(registered_paid_reads cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel
D Site Hit U P Body Low Fa Op Eq Run Flow BL After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Owned Room Seed Init RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Reg Enter Eval Good Lz Index.
destruct(classic(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost"))as[Kind|Other].
- destruct(bundle_code_snapshot cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap BL After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz (Index Kind))as(R & Q & _).
refine(conj R(conj Q _)).
refine(registered_code_site cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room s lower ws kb X
input ctxt s0 k ev rec D Site U P BL After Ms Fr Gap _ f args x p ls rt rv z Kind Reach Bx Old Reg Enter Eval Good Lz (Index Kind)).
refine(quiet_code_from_getter bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover Room Bounds
input ctxt s0 k lower s sel cacheTag ws kb X D Origin U P Nib Sp Pl ltac:(lia) ltac:(lia) Incl _).
exact(quiet_heap_getter bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia) ltac:(lia) Room).
- assert(Cases:f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive")by(clear -Names Other;tauto).
pose proof(Wr site f args x p ls rt rv z Cases Sender At Here Reach Bx Old Reg Enter Eval Good Lz)as Next.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Cases as[->|[-> ->]].
+ destruct(paid_bundle_sender cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work BL After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ (Sender eq_refl) Here
x p ls rt rv z At Enter Eval Good Old)as(R & Q & _);exact(conj R(conj Q Next)).
+ pose proof(paid_dispatch_read input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(paid_bundle_alive cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work BL After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old)as(R & Q & _);exact(conj R(conj Q Next)).
Qed.
End TrackCache.
End Qz32ed.

Module Qz32ee.
Import Qz44f Qz1c58.
Import Qz1c5a Qz32d5 Qz32c9 Qz8f2 Qz229a.
Import Qz32c1 Qz32ce Qz32b3 Qz32b7 Qz1e6f Qz15bf Qz22e7 Qz304c Qzd62 Qzd65 Qz1631.
Import Qz32cf Qz32d1 Qz32ba Qz32d2 Qz32cb Qz31e0 Qz3076 Qz30b8 Qz24f0 Qz1a9 Qz480 Qz159 Qz308e Qz670 Qz17c Qz1051 Qz107e Qzc54 Qzf0d Qzc08.
Import Qz30d7 Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz229a Qz223b Qz2244 Qz22eb Qz182f Qz2240 Qz8b7 Qz1b56 Qzf0c Qz3 Qze05 Qz188a Qz1a9 Qzde Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qz12bc Qz473 Qz24f3 Qz1f22 Qz18 Qz185f Qz185e Qz2ac Qz2e77 Qz2eb2 Qz2e7e Qz5d5 Qz31e Qz81 Qz11c8 Qz54 Qz30de Qz30d0 Qz315c Qz308e Qz203d Qze3 Qze97 Qz5 Qz1e Qz173 Qz1345 Qz63.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.


Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma registered_paid_sender input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet (stop:word 64)(owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
sender_site site=true ->calls_here site(strlit "get_account")args ->
forall x p ls rt r z,reached(funds_setup op)e site x ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns sel in
G x ->G z.
Proof.
intros D start builder Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl (out & Init & Path) Nib Sp Pl Bounds KeyGap Room Cover Sub G (Reg & Covered).
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(paid_handler_pass input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Regions).
destruct(cut_invocation_anchor a u e x z funds_mark _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz & Rp).
assert(Ev:active_child e ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(sender_lookup_address op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr Ev At Yes Here En Ix (runtime_readable_sender op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a x addr Regions Key)))as(key & Key & Arg).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct En as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Visit.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Ken:readable_key bs tx msg fence first en key).
{ destruct Key as[K|K];[now left|right].
exact(created_key_keep x en bs tx msg fence first key (preserve_reservations_frame x en _ _ _ _ _ eq_refl) K). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x en eq_refl Reg)as Re.
split.
+ refine(registered_paid_getter bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia) ltac:(lia) Room ltac:(lia) en z rv key _ Run Lz Arg Ken Re).
exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Rp)).
+ pose proof(history_getter_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Lz (proj1 Lay) key (readable_key_reads bs tx msg fence first en key Ken (proj2(proj2 Ien))) Arg Ien owns (proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) sel en z Mx (covered_same _ _ _ _ x en eq_refl Covered) _ Dom Byte _ _ _).
* intros h H.
pose proof(proj1(proj1 Re))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(get_account_heap_grows en z (w2n hp) rv (proj1 Mx) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max))) Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_get_account,en)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_get_account,en)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
* intros b len O L _ addr Cell;apply Frozen;split;[unfold contained_word in Cell;lia|exists b,len;exact(conj(Sub b len O)Cell)].
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Run).
Qed.
End TrackCache.
End Qz32ee.

Module Qz32ef.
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
Import Qzd65 Qz1862 Qz182f Qz22f6 Qz3 Qz1 Qz44f Qz23 Qz1c50 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz81 Qz1659 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem history_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,((account_key_phase true s tx key /\account_block_key s bs key) \/
(table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key)) ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X /\frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kind Ka RM X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
assert(Result:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O bs s t).
{ destruct Kind as[(Kp & Kb)|(Kp & Kb)].
- exact(tri_optional_account_tables (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88). }
destruct Result as(_ & Own & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I) Own)|].
intros a (Lo & b & len & R & C).
apply Keep;split;[exact Lo|exists b,len;exact(conj(or_intror R) C)].
Qed.
End Qz32ef.

Module Qz32f0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz4f5 Qz1cfc Qz221f Qz2126 Qz105f Qz8b7 Qz3 Qz1 Qz44f Qz1a9 Qz4a Qz23 Qzd52 Qz12bc Qz18 Qz186f Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qz30de Qz30cf Qze3 Qz5 Qz1010 Qz1e Qz4f.
Import Qz3144 Qz32ef Qz308e Qz30b5 Qzf0d Qz1c58.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem history_alive_bundle input ctxt s0 k sys (en z o:S) ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z /\frozen X bs en z.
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
assert(Child:reached(function_body guestFn_is_account_alive)en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
assert(Mid:C y /\frozen X bs en y).
{ pose proof(store_operand en x bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Live)as Initial.
destruct Initial as(Rt & item & address & inner & (Place & Cache) & Gaps & Loc0 & High & Rows & Sep).
destruct(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge target (or_introl(conj Kp Kb)) eq_refl (proj1 I) X Rt)as(Next & Keep).
split;[split;[exact Next|]|exact Keep].
exists item,address,inner;refine(conj _ (conj Gaps(conj Loc0(conj High(conj _ Sep))))).
- exact(dispatch_optional_cache input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia) Layout Sponge target (or_introl(conj Kp Kb)) eq_refl Cache Place).
- exact(optional_rows input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n tx) inner
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge Before After target Kp Kb eq_refl Rows). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ intros q Tq;exact(eq_trans(f_equal(fun g=>fst g q)Data)(proj2 Mid q Tq)). }
eapply(store_operand y _ bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact(proj1 Mid)].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem history_destruction_alive input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached Qz1e.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
Qz81.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z /\frozen X bs x z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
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
exact(history_alive_bundle input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf msg fence first (ev+n2w 240)%w ws X
D Sys (reached_trans _ _ _ _ _ _ Hit Into) U P Time Sponge Before After Layout
(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl (conj Hi Fit) (store_operand x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After (conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Old) Run).
Qed.
End Qz32f0.

Module Qz32f1.
Import Qz55.
Import Qz22e7 Qze97.
Import Qz32f0 Qz2129 Qze93 Qz234e Qzde Qz54 Qz670.
Import Qz32c7 Qz31e0 Qz3076 Qz32b7 Qz1e6f Qz15bf Qzd65 Qzd62 Qzc54 Qz1051 Qz17c Qz107e Qz159 Qz1ebf Qz146d Qz304c Qz1631 Qz8f2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz4f5 Qz1cfc Qz221f Qz2126 Qz105f Qz8b7 Qz3 Qz1 Qz44f Qz1a9 Qz4a Qz23 Qzd52 Qz12bc Qz18 Qz186f Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qz30de Qz30cf Qze3 Qz5 Qz1010 Qz1e Qz4f.
Import Qz3144 Qz32ef Qz308e Qz30b5 Qzf0d Qz1c58.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem registered_alive_bundle input ctxt s0 k sys (en z o:S) ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X cell dir floor packet (stop:word 64)(owns:word 64->N->Prop) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
under_output start main sys ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
frame_record ev ->startup_stack en ev rec ->G en ->R en ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z /\G z /\R z /\startup_stack z ev rec.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode G R (out & Init & Origin) Nib Sp Pl Bounds Gap Room Sub Fr Stack Reg Rx Live Run.
destruct(history_alive_bundle input ctxt s0 k sys en z o ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X
D Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run)as(Post & Keep).
split;[exact Post|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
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
assert(Child:reached(function_body guestFn_is_account_alive)en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
pose proof Bounds as(_ & JB & BA & AT & AF).
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns en x eq_refl Reg)as Gx.
assert(Gy:G y).
{ exact(registered_optional_key input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y _ target
D U P Nib Sp Pl ltac:(lia) ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Origin At)))
(reached_trans _ _ _ _ _ _ Sys At) B ltac:(lia) Room Sub Gap eq_refl (or_introl(or_intror Mode)) (proj1 Gx)(proj2 Gx)). }
pose proof(optional_startup_stack input ctxt s0 k x y target _ lower bs pl rows n bo arr tx log builder msg fence first ev rec
D M0 (reached_trans _ _ _ _ _ _ Sys At) (proj1 I) Kp eq_refl Fr (startup_stack_data en x ev rec eq_refl Stack)
U P B ltac:(lia))as Sy.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> Exit.
assert(Same:state_frame z=state_frame last)by(subst z;reflexivity).
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
assert(Dg:globals last=globals y)by exact(f_equal snd Data).
pose proof(proj1(proj1 Gy))as(top & _ & _ & _ & H & _).
split.
- apply(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last z Same).
refine(payment_below_heap bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns y last top
My (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room Dom Byte H _ _ Gy).
+ intros;now rewrite Dg.
+ intros q _;exact(f_equal(fun g=>fst g q)Data).
- split;[|exact(startup_stack_data y z ev rec (eq_trans(f_equal (@memory_globals _) Same)Data) Sy)].
apply(covered_same _ _ _ _ last z Same).
destruct(evaluate_invariants _ _ _ _ B)as(Dm & _ & Bt & _).
refine(covered_band dir tx (w2n arr+128) X en last M Rx _ (eq_trans Dom Dm) (eq_trans Byte Bt) _ _ _).
+ intros h H0.
pose proof(proj1(proj1 Gx))as(hp & os & fs & wm & Ptr & _ & Max & _).
change(heap_ptr_at x h)in H0;unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(returning_marked_heap_floor (function_body guestFn_get_account_optional) x y (w2n hp) _ (proj1 M)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))B)as(q & Q & Span).
exists q;split;[unfold heap_ptr_at;now rewrite Dg|exact(proj1 Span)].
+ rewrite Dg;refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_get_account_optional,x)(proj1 M) _ _ _ B);vm_compute;reflexivity.
+ rewrite Dg;refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_get_account_optional,x)(proj1 M) _ _ _ B);vm_compute;reflexivity.
+ intros base len Own High _ watch Cell;rewrite <-(f_equal (fun st=>memory st watch) Same:memory z watch=memory last watch);apply Keep;split;[unfold contained_word in Cell;lia|exists base,len;auto].
Qed.

Theorem registered_destruction_alive input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet (stop:word 64)(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached Qz1e.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
Qz81.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
under_output start main sys ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
C x ->G x ->R x ->startup_stack x ev rec ->C z /\G z /\R z /\startup_stack z ev rec.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run G R Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack.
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
exact(registered_alive_bundle input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf msg fence first (ev+n2w 240)%w ws X cell dir floor packet stop owns ev rec
D Sys (reached_trans _ _ _ _ _ _ Hit Into) U P Time Sponge Before After Layout
(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl (conj Hi Fit) Out Nib Sp Pl Bounds Gap Room Sub Fr (startup_stack_data x y ev rec eq_refl Stack)
(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)
(covered_same _ _ _ _ x y eq_refl Covered)
(store_operand x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After (conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Old) Run).
Qed.
End Qz32f1.

Module Qz32f2.
Import Qz32f1 Qz26ec Qze93 Qz1bee.
Import Qz44f Qz1c58.
Import Qz1c5a Qz32d5 Qz32c9 Qz8f2 Qz229a.
Import Qz32c1 Qz32ce Qz32b3 Qz32b7 Qz1e6f Qz15bf Qz22e7 Qz304c Qzd62 Qzd65 Qz1631.
Import Qz32cf Qz32d1 Qz32ba Qz32d2 Qz32cb Qz31e0 Qz3076 Qz30b8 Qz24f0 Qz1a9 Qz480 Qz159 Qz308e Qz670 Qz17c Qz1051 Qz107e Qzc54 Qzf0d Qzc08.
Import Qz30d7 Qz30c9.
Import asm.
Import Qz30d7 Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2377 Qz223b Qz182f Qz8b7 Qz1b56 Qzf0c Qz3 Qzf6f Qz1197 Qze05 Qz2e76 Qz188a Qz1a9 Qz4a Qzde Qz12fd Qz480 Qzd52 Qz473 Qz24eb Qz24f3 Qz1f22 Qz18 Qz186f Qz2ac Qz2ea0 Qz5d5 Qze1 Qz31e Qz81 Qz11c8 Qz54 Qz55 Qz315b Qz3144 Qz30ba Qz308e Qze3 Qz5 Qz1e Qz173 Qz207b Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma registered_paid_alive input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X cell dir floor packet (stop:word 64)(owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
opcode_decl 241=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w 241)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup 241)e P ->
calls_here site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(funds_setup 241)e site x ->
Qz81.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->finish_or_error res ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
rjbL x ev rec x ->
(forall b len,sel b len ->X b len) ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->

let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns sel in
G x ->G fin.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed Bx Incl Origin Nib Sp Pl Bounds KeyGap Room Cover G (Reg & Covered).
destruct(cut_invocation_anchor a u e x fin funds_mark _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(paid_code_success input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call alive_clear
D U Saved (or_introl eq_refl) M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(alive_path_frame _ paid_alive_path _ _ _ (path_code _ _ (proj1 M) _ _ Rz) Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(lookup_indexes_frame z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(funds_alive_operand 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) M Fe (proj1 J) site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n heap_limit<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
pose proof(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)as Pin.
assert(Small:store_bundle inner bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct(proj1(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X cacheTag inner Pin))
as(Rt & item & address & items & Place & Gap0 & Loc & High & Rows & Sep).
split;[exact(runtime_subset inner bs tx msg fence first sel X Rt Incl)|].
exists item,address,items;refine(conj Place(conj Gap0(conj Loc(conj _ (conj Rows _))))).
- intros b len H;exact(High b len(Incl b len H)).
- intros q I b n0 c sz O;apply(Sep q I b n0 c sz).
destruct O as[O|O];[left;exact(Incl b n0 O)|now right]. }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x inner eq_refl Reg)as Re.
destruct(registered_alive_bundle input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf msg fence first _ ws sel cell dir floor packet stop owns ev rec
D Site Rp U Saved Lz Floor Before After Work Ien Arg Range Origin Nib Sp Pl Bounds ltac:(lia) Room Cover Fe
(startup_stack_data x inner ev rec eq_refl (proj1(proj1(proj1 Bx)))) Re (covered_same _ _ _ _ x inner eq_refl Covered)
Small Run)as(_ & Post & Read & _).
exact(conj Post Read).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Qz32f2.

Module Qz32f3.
Import Qz32ed Qz32ee Qz32f2.
Import Qz32ea Qz318d Qz318c.
Import Qz32d3 Qz32eb Qz32d1 Qz32ec Qz304c Qz1e6f Qz1631 Qzd62 Qzd65.
Import Qz23 Qz3173 Qz11c8 Qz8f2.
Import Qz32e6 Qz32ba Qz32e9 Qz3172 Qz477.
Import Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz235d Qz2238 Qz2237 Qzf97 Qz2073 Qzf6f Qz2e74 Qzf94 Qz2e96 Qz2e76 Qz2e75 Qz188a Qzde Qz2e97 Qzf8b Qz2071 Qz15af Qz1c63 Qz3171 Qz302d Qz3032 Qz1cc Qzf73 Qz2072 Qz2070.
Import Qz12c1.
Import Qz32e5.
Import Qz21bc Qz2377 Qz223b Qz22eb Qz182f Qz2240 Qz8b7 Qz1b56 Qzf0c Qzd4 Qz3 Qz1197 Qz318 Qz189f Qz44f Qz1a9 Qz4a Qz2c8 Qz12fd Qz3d1 Qzfc Qz480 Qz127b Qzd52 Qz473 Qz24f3 Qz24f0 Qz1bee Qz18 Qz186f Qz872 Qz1374 Qz2ac Qz2e77 Qz2e99 Qz2ea6 Qz5d5 Qz31e Qz81 Qz479 Qz54 Qz55 Qz3170 Qz316f Qz3186 Qz3167 Qz316e Qz308e Qze3 Qze97 Qz5 Qz1e Qz159 Qz207b Qz1345 Qz63 Qz4f.
Import Qz23 Qz3173 Qz11c8 Qz8f2.
Import Qz32e6 Qz32ba Qz32e9 Qz3172 Qz477.
Import Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz235c Qz235d Qz182f Qz2238 Qz2237 Qzf97 Qz8b7 Qz2073 Qzf0c Qzd4 Qz3 Qzf6f Qz2e74 Qzf94 Qz2e96 Qz2e76 Qz2e75 Qz188a Qz189f Qz44f Qz1a9 Qz4a Qzde Qz2c8 Qz12fd Qz3d1 Qz480 Qz127b Qzd52 Qz2e97 Qz473 Qz24f3 Qz24f0 Qz1bee Qz18 Qz186f Qz872 Qz1374 Qzf8b Qz2071 Qz2ac Qz5d5 Qz15af Qz1c63 Qz31e Qz81 Qz54 Qz55 Qz316f Qz3171 Qz316e Qz302d Qz3032 Qz308e Qz1cc Qze3 Qze97 Qz5 Qz1e Qz159 Qzf73 Qz2072 Qz207b Qz2070 Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_paid_setup input ctxt s0 k lower (s u h t:S) op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet (stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
under_output start frame_dispatch_call s ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->guest_arenas h ->guest_arenas s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
(forall b len,sel b len ->X b len) ->
forall pre result,evaluate(funds_setup op,h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ InX.
pose proof Origin as(out & O & Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
refine(registered_paid_accounts cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel
D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Room Seed Init RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Cases Sender At Here Reach Bx Old Reg Enter Eval Good Lz.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Cases as[->|[-> ->]].
+ exact(registered_paid_sender input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet stop owns sel
D BL After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ (Sender eq_refl) Here
x p ls rt rv z At Enter Eval Good Origin Nib Sp Pl Bounds KeyGap Room Cover Incl Reg).
+ pose proof(paid_dispatch_read input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
exact(registered_paid_alive cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X cell dir floor packet stop owns sel
D Work BL After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old Bx InX Origin Nib Sp Pl Bounds KeyGap Room Cover Reg).
Qed.
End TrackCache.
End Qz32f3.

Module Qz32f4.
Import Qz2ac.
Import Qz32ba Qz295f Qz269e Qzd4 Qze93.
Import Qz30c9 Qz30cc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz23cc Qz23ce Qz2231 Qz235a Qz1f3c Qz222a Qz2230 Qz1b56 Qz3 Qz1899 Qz188a Qz1a9 Qzde Qzfc Qz8b1 Qz1b44 Qzd52 Qz473 Qz477 Qz1bee Qze0 Qz18 Qz186f Qz5d5 Qz15af Qz81 Qz54 Qz55 Qz30ba Qz308e Qze3 Qz5 Qz1e Qz86c Qz63 Qz68.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma registered_paid_exit input ctxt s0 k lower (s h t:S) f0 r ev rec ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\Reg x in
(forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre) ->
(forall pre u en mid val,
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
(exists target,caller_path funds_mark target u(function_body f0)h) ->
memory_globals pre=memory_globals u ->r=Some(panSem.Return val) ->
reached(function_body f0)h begin_generic en ->active_child en ev ->memory_globals en=memory_globals u ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->state_frame t=state_frame mid ->
paid_addresses u en ->rjbL h ev rec pre ->Layout pre ->Reg mid /\driver_stack_placed mid) ->
Reg t /\driver_stack_placed t.
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
assert(Reject:forall pre,mapped pre ->rjbL h ev rec pre ->Layout pre ->rejection_tail pre t ev ->
Reg t /\driver_stack_placed t).
{ intros pre Mp ((Ex & _) & _) (L & Snap) Tail.
destruct(creation_site pre ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Watch:copy_watch pre pre bs tx msg fence first ev rec (ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
destruct(refund_read_frame pre t Path)as(Dom & Byte & Keys).
split;[|exists ev,rec;auto].
exact(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre t
Mp Dom Byte Keys (refund_below_scratch pre t Path) Snap). }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(funds_run h t f0 r ev (fun _=>True) Kind Shape Exec (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & L).
destruct(Reject t (mapped_preserved _ _ _ _ Early Mh) LiveP L(rejection_tail_same t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & L).
destruct(classic(rejection_tail pre t ev))as[Tail|No].
{ destruct(Reject pre (mapped_preserved _ _ _ _ Run Mh) LiveP L Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(function_body f0)h begin_generic en ->guest_arenas en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys A) _).
destruct(evaluate(begin_generic,en))as[res z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Here Exec E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(funds_success f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
destruct(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP L)as(Post & child & cr & F & Floor & Fit & Stack).
split.
- refine(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room mid t
(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ Mh Reach)) _ Post).
exact(conj(f_equal (@globals 64 _) Back)(conj(f_equal (@memaddrs 64 _) Back)(conj(f_equal (@be 64 _) Back)
(fun a _=>f_equal(fun x=>memory x a)Back)))).
- exists child,cr;exact(conj F(conj Floor(conj Fit(startup_stack_data mid t child cr (f_equal (@memory_globals _)Back) Stack)))).
Qed.
End Loss.
End TrackCache.
End Qz32f4.

Module Qz32f5.
Import Qz22e7.
Import Qz12ab Qz12bc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz223b Qz22eb Qzf0c Qz3 Qz188a Qz44f Qz1a9 Qzde Qz480 Qz127b Qz23 Qz24f3 Qz18 Qz2ac Qz2e7e Qz2f68 Qz5d5 Qz81 Qz54 Qz2517 Qze3 Qze97 Qz5 Qz1e Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma registered_sender_tables input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->

forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) ->caller_table_links pre ->
indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\readable_current_key h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(paid_sender_result input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))
Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)
as((Cells & Reg) & (R & _ & Reads) & Journal).
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Time bs tx Bs Ts)as(Order & Linked & _).
assert(Tables:indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first)
by exact(conj R(conj Reads(conj Order Linked))).
destruct(runtime_readable_sender 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Cells)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End Qz32f5.

Module Qz32f6.
Import Qz32d3 Qz32eb Qz32d1 Qz32ec Qz304c Qz1e6f Qz1631 Qzd62 Qzd65.
Import Qz23 Qz3173 Qz11c8 Qz8f2.
Import Qz32e6 Qz32ba Qz32e9 Qz3172 Qz477.
Import Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz235c Qz235d Qz182f Qz2238 Qz2237 Qzf97 Qz8b7 Qz2073 Qzf0c Qzd4 Qz3 Qzf6f Qz2e74 Qzf94 Qz2e96 Qz2e76 Qz2e75 Qz188a Qz189f Qz44f Qz1a9 Qz4a Qzde Qz2c8 Qz12fd Qz3d1 Qz480 Qz127b Qzd52 Qz2e97 Qz473 Qz24f3 Qz24f0 Qz1bee Qz18 Qz186f Qz872 Qz1374 Qzf8b Qz2071 Qz2ac Qz5d5 Qz15af Qz1c63 Qz31e Qz81 Qz54 Qz55 Qz316f Qz3171 Qz316e Qz302d Qz3032 Qz308e Qz1cc Qze3 Qze97 Qz5 Qz1e Qz159 Qzf73 Qz2072 Qz207b Qz2070 Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_quiet_setup input ctxt s0 k lower (s u h t:S) op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet (stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
under_output start frame_dispatch_call s ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer h ev ->guest_arenas h ->guest_arenas s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2.
pose proof Origin as(out & O & Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;left;right;auto).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
refine(registered_quiet_reads cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel
D Site Hit U P Body Low Fa Op Eq Run Flow BL After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Owned Room Seed Init RM Lay Links W1 W2 _).
refine(registered_code_site cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room s lower ws kb X
input ctxt s0 k ev rec D Site U P BL After Ms Fr Gap _).
refine(quiet_code_from_getter bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover Room Bounds
input ctxt s0 k lower s sel cacheTag ws kb X D Origin U P Nib Sp Pl ltac:(lia) ltac:(lia) Incl _).
exact(quiet_heap_getter bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia) ltac:(lia) Room).
Qed.
End TrackCache.
End Qz32f6.

Module Qz32f7.
Import Qz6f5.
Import Qze3.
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
Import Qz2358 Qz21b6 Qz2353 Qz2352 Qz236b Qzd4 Qz3 Qz2b5 Qz188a Qzd7b Qzf2 Qz4a Qz2c2 Qzde Qz8b1 Qz18a0 Qz4e7 Qzf61 Qz18 Qzdbc Qz2c4 Qze91 Qz2ac Qze5f Qz81 Qz54 Qz55 Qze87 Qz49e Qze43 Qz5 Qz86c Qzf56 Qz63.
Import Qz3d1 Qz1374 Qz3ca Qz188f Qz3b9.
Import Qz236c Qz236d Qz378 Qz1349.
Import Qz236e Qz170f.
Import Qz21b8 Qz1f3f Qz4eb Qz60f Qz17c Qzddd Qze50 Qz159.
Import Qz1b62 Qz172f Qz172e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz236f Qz18a4 Qz1c72 Qze93 Qz3de Qz15af Qze6f Qz1e.

Lemma quiet_child_stack input ctxt s0 k (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->message_site s t ev rec ->
driver_stack_placed t.
Proof.
intros D Root Ms Ga Fr0 Gap0 ((Ev & Old & Emp0 & _) & _)
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len).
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
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & Placed & _).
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

assert(At:reached Qz1e.entry_call (set_clock k s0) (function_body guestFn_frame_start) entry)
by exact(reached_trans _ _ _ _ _ _ Root LocalStart).
assert(Ready:startup_stack entry child cr).
{ refine(conj Ev'(conj Cur'(conj _ _))).
- exact(installed_frame_words input ctxt s0 k _ _ entry (strlit "evm_empty") D At (or_introl eq_refl)).
- apply(placed_stack_from_fields opened entry child Placed).
+ intros a (i & I & ->);apply Above.
destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+ destruct Placed as(base & height & cap & f & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & Bot & Fits & Max).
rewrite Gentry;exists f,top;auto. }
assert(Q:quiet_transfer entry (load_table(memory entry) child 112)).
{ pose proof(load_cell_word entry child 112)as L;rewrite Ptr in L;injection L as E;rewrite <-E.
exact(upper_quiet_transfer site entry msg(w2n msg)Room(N.le_refl _)(mapped_addrs site entry Msite Men) HighCell Qt). }
exists child,cr;refine(conj Fr(conj Bottom(conj Gap _))).
exact(startup_stack_data final t child cr Final
(initialized_quiet_start_stack input ctxt s0 k entry final child cr out D At Men Ready Fr Gap Q Body)).
Qed.
End Qz32f7.

Module Qz32f8.
Import Qz32f7 Qz32dd Qz32ba Qz15af Qzd65 Qz8b7 Qz2151 Qz17c Qz1051 Qz107e Qz31e Qz455 Qz2f2 Qz450.
Import Qz30cc Qz30c9.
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
Import Qz236f Qz2358 Qz2353 Qz269d Qz23d8 Qz26a7 Qz3 Qz188a Qz44f Qzde Qze50 Qz3d1 Qz480 Qz23 Qzd52 Qz1bee Qz18 Qz1374 Qz2c Qz2ac Qzf57 Qz81 Qz55 Qz308e Qz30ce Qz1cc Qze3 Qz5 Qz1e Qz86c Qz159 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma registered_quiet_push input ctxt s0 k op (h pre en mid:S) ev rec root stack tail bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes (owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body(opcode_decl op)) h ->
(op=244 \/op=250) ->
evaluate(started_prefix(function_body(opcode_decl op)),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body(opcode_decl op))h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
rjbL h ev rec pre ->frame_record ev ->w2n rec+104<=w2n ev ->log_between en ev rec ->
current_chain en ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
w2n sponge_frontier<=w2n ws ->w2n bs<=w2n arr+128 ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
pinned_bundle cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb X ->
let Reg:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
Reg pre ->Reg mid /\driver_stack_placed mid.
Proof.
intros D start GlobalHit Op Prefix Data Reach Args Launch ((Stack & _) & _ & Arena) Fr Sep Log Cs N Front Low Sub LayoutPre Reg Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ GlobalHit Reach))as Men.
assert(Aen:guest_arenas en).
{ unfold guest_arenas,arena_pointers;rewrite <-(f_equal snd Data:globals pre=globals en);exact Arena. }
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Stack)as St.
pose proof(reached_message_site en mid ev rec (proj1 Men) Aen Fr Sep St Log Args Launch)as Push.
pose proof(child_entry_at en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(quiet_launch_keys en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(_ & q & address & items & (_ & Cache) & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as At.
split.
2:{ exact(quiet_child_stack input ctxt s0 k en mid ev rec D At Men Aen Fr Sep St Push). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qz450.declaration_base _ _ _ D).
assert(Range:heap_in_range en).
{ destruct Aen as(p & fp & sp & (H & _) & B & L & _ & _ & _ & A & _).
exists p;exact(conj H(conj B(conj L A))). }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
(begin_generic,en) At eq_refl _ _ Launch Logic.I (N.le_0_l _) Range)as(stop & Hz & _ & Lim & Al).
pose proof(child_heap_growth en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
assert(Dom:memaddrs mid=memaddrs pre)by(rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be mid=be pre)by(rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Mem:forall a0,w2n ws<=w2n a0 ->w2n a0+8<=w2n top ->memory mid a0=memory pre a0).
{ intros a0 Above Below.
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & World & _).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(world_startup input ctxt s0 k op h en mid ev rec tail root stack ws top D GlobalHit Op Reach Entry World Front He HighTop a0 Above Below).
}
destruct LayoutPre as(_ & item & ad & inner & (Placed & Cache0) & _).
destruct(cache_slot_below_block pre ws bs item (proj1 Cache0) Placed)as(_ & Bound).
refine(registered_world_interval pre mid bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes top stop sel
(mapped_preserved _ _ _ _ Prefix (path_mapped _ _ _ _ M GlobalHit)) Sub Low Htop Init Hz Al
(conj Growth Lim) _ Dom Byte _).
- intros name [<-|[<-|[<-|[<-|[]]]]];rewrite(f_equal snd Data:globals pre=globals en).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (begin_generic,en)(proj1 Men) _ _ _ Launch);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (begin_generic,en)(proj1 Men) _ _ _ Launch);vm_compute;reflexivity.
- intros a Above Below;apply Mem;lia.
Qed.
End TrackCache.
End Qz32f8.

Module Qz32f9.
Import Qz32ba Qz295f Qz269e Qzd4 Qze93.
Import Qz30cc Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz2231 Qz235a Qz222a Qz2229 Qz2230 Qz3 Qz1899 Qz188a Qz1a9 Qzde Qz8b1 Qz1b4b Qz1b44 Qzd52 Qz3de Qz473 Qz1b4d Qz477 Qz1bee Qze0 Qz18 Qz186f Qz872 Qz2ac Qz5d5 Qz15af Qzf57 Qz81 Qz54 Qz55 Qz30ba Qz308e Qz1cc Qze3 Qz5 Qz1e Qz86c Qz68.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma registered_quiet_exit input ctxt s0 k lower (s h t:S) f0 r ev rec ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\Reg x in
(forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\gas_cell pre ev 88=gas_cell h ev 88) ->
(forall pre en mid,evaluate(started_prefix(function_body f0),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f0)h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
rjbL h ev rec pre ->Layout pre ->gas_cell pre ev 88=gas_cell h ev 88 ->
(exists v,r=Some(panSem.Return v)) ->state_frame t=state_frame mid ->Reg mid /\driver_stack_placed mid) ->
Reg t /\driver_stack_placed t.
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
assert(Reject:forall pre,mapped pre ->rjbL h ev rec pre ->Layout pre ->rejection_tail pre t ev ->
Reg t /\driver_stack_placed t).
{ intros pre Mp ((Ex & _) & _) (L & Snap) Tail.
destruct(creation_site pre ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Watch:copy_watch pre pre bs tx msg fence first ev rec (ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
destruct(refund_read_frame pre t Path)as(Dom & Byte & Keys).
split;[|exists ev,rec;auto].
exact(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre t
Mp Dom Byte Keys (refund_below_scratch pre t Path) Snap). }
assert(Args:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))Qz1b4b.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
-
destruct(checked_call_post op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & (Pin & Rpre) & Log).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ subst flag;destruct(Push pre en mid Run Data R Q E LiveP (conj Pin Rpre) Log (ex_intro _ _ eq_refl) (One eq_refl))as(Post & child & cr & F & Floor & Fit & Stack).
pose proof(One eq_refl)as Final.
split.
- refine(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room mid t
(mapped_preserved _ _ _ _ E (path_mapped _ _ _ _ Mh R)) _ Post).
exact(conj(f_equal (@globals 64 _) Final)(conj(f_equal (@memaddrs 64 _) Final)(conj(f_equal (@be 64 _) Final)
(fun a _=>f_equal(fun x=>memory x a)Final)))).
- exists child,cr;exact(conj F(conj Floor(conj Fit(startup_stack_data mid t child cr (f_equal (@memory_globals _)Final) Stack)))). }
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E No)as Depth.
exact(Reject pre (mapped_preserved _ _ _ _ Run Mh) LiveP (conj Pin Rpre) (rejection_tail_sound h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit)).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(checked_throw op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & (Pin & Rpre) & Log);exact(Reject t (mapped_preserved _ _ _ _ Early Mh) LiveP (conj Pin Rpre)(rejection_tail_same t ev)). }
destruct(Prefix pre None Run I)as(LiveP & (Pin & Rpre) & Log).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre (mapped_preserved _ _ _ _ Run Mh) LiveP (conj Pin Rpre) (throw_generic_tail h pre en mid t f0 ev exn Mh Run Data R A (ex_intro _ empty Empty) Ga E F)).
Qed.
End Loss.
End TrackCache.
End Qz32f9.

Module Qz32fa.
Import Qz32a7 Qze93.
Import Qz32db.
Import Qz12ab.
Import Qz1bef Qz22eb Qz2504.
Import Qz44f Qz159.
Import Qzd65 Qzd62.
Import Qz32da Qz32ba Qz3076 Qz32b7 Qz1e6f Qz304c Qz1631 Qz1659 Qzf0d.
Import Qz30c9 Qz30cc.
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
Import Qz2451 Qz1862 Qz24f7 Qz250f Qz1c2a Qz1c2b Qz24eb Qz2f4a Qz300d Qz300e Qz300a Qz3182 Qz2f4b.
Import Qz2437 Qz2450 Qz298a Qz2458 Qz2452 Qz2a58 Qz1f3a Qzd54 Qzd4 Qz2c5 Qz17c Qz60f Qz1 Qz250d Qz1218 Qz150a Qz2c2 Qzde Qz1ec9 Qze1 Qzf5e Qz300c Qz30d9 Qz3025 Qz317f Qz2efd Qz1cf9 Qze8a Qz8c5.
Import Qz32dc Qz32e0 Qz32e3 Qz32a6 Qz2151 Qz2358 Qz251e Qz182f Qz24c5 Qz26ba.
Import Qz2373 Qz23e6 Qz2528 Qz2521 Qz172e Qz44f Qz4a Qz3de Qz8b8 Qz55 Qz30ba Qz317c Qz3190 Qz317d Qz317e Qz30b5 Qz30ce.
Import Qz1cfe.
Import Qz32f3 Qz32f4 Qz32f5 Qzfc Qz1b56.
Import Qz229a Qz223b Qz26bb Qz2527 Qz22eb Qz8b7 Qz1623 Qzf0c Qz3 Qz189f Qz1a9 Qze50 Qz3d1 Qz8b1 Qz480 Qz127b Qzd52 Qz473 Qz24f3 Qz18 Qz186f Qz1374 Qz2ac Qz5d5 Qz15af Qz81 Qz54 Qz318e Qz1061 Qz316e Qz2f69 Qz308e Qze3 Qze97 Qz1828 Qz5 Qz12ab Qz1e Qz86c Qz159 Qz1c7 Qz1345 Qz63 Qz4f.
Import Qz2353.
Import Qz32f6 Qz32f8 Qz32f9 Qz188f Qz3ca.
Import Qz32d3 Qz32eb Qz32d1 Qz32ec Qz304c Qz1e6f Qz1631 Qzd62 Qzd65.
Import Qz23 Qz3173 Qz11c8 Qz8f2.
Import Qz32e6 Qz32ba Qz32e9 Qz3172 Qz477.
Import Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz235c Qz235d Qz182f Qz2238 Qz2237 Qzf97 Qz8b7 Qz2073 Qzf0c Qzd4 Qz3 Qzf6f Qz2e74 Qzf94 Qz2e96 Qz2e76 Qz2e75 Qz188a Qz189f Qz44f Qz1a9 Qz4a Qzde Qz2c8 Qz12fd Qz3d1 Qz480 Qz127b Qzd52 Qz2e97 Qz473 Qz24f3 Qz24f0 Qz1bee Qz18 Qz186f Qz872 Qz1374 Qzf8b Qz2071 Qz2ac Qz5d5 Qz15af Qz1c63 Qz31e Qz81 Qz54 Qz55 Qz316f Qz3171 Qz316e Qz302d Qz3032 Qz308e Qz1cc Qze3 Qze97 Qz5 Qz1e Qz159 Qzf73 Qz2072 Qz207b Qz2070 Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.


Import Qz1576 Qzdbc Qz2520.
Local Example open_keys:forallb(fun key=>forallb(Qz17c.entry_ok key opening_calls)(functions guestAst) &&
Qz17c.keeps_key key opening_calls (function_body guestFn_frame_open))(strlit "ws"::catalog_opcode_keys)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma registered_creation_frame sel ws kb input ctxt s0 k lower (a u z last e:S) ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns (chosen:word 64->N->Prop) m v ca sender (sp:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
under_output start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->creation_journal_bounds bs tx log bo arr floor ->
w2n sponge_frontier<=w2n ws ->pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
(forall b len,chosen b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
frame_record ev ->w2n rec+104<=w2n ev ->
let Q:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
reached frame_dispatch_call a open_target z ->
start_bindings z ev rec m(n2w 2) ->scalar_locals z(strlit "csnap"::resume_args) ->
guest_arenas z ->qbb e ev rec z ->indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first ->
gas_cell z m 32=panSem.Word ca ->created_key z bs tx msg fence first ca ->
gas_cell z m 16=panSem.Word sender ->readable_key bs tx msg fence first z sender ->
w2n m+176<=w2n sp ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->
Q z ->evaluate(open_target,z)=(Some(panSem.Return v),last) ->Q last /\driver_stack_placed last.
Proof.
intros D boot builder base U P Nib Sp Pl (o & Out & Origin) DRun Time J0 Bounds Front Seed Incl RoomP Cover Fr Sep Q
Reach (_ & Ez & Cz & Cm & Kind) Sc Arena Bank Tbl Target K From Sender Room Ptr Held Eval.
pose proof(reached_trans _ _ _ _ _ _ Out Origin)as Site.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Reach))as Mz.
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

destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(De:memaddrs entry=memaddrs z)by(rewrite(reached_domain _ _ _ _ At);symmetry;exact(reached_domain _ _ _ _ Reach)).
assert(Be0:be entry=be z)by(rewrite(reached_byte_order _ _ _ _ At);symmetry;exact(reached_byte_order _ _ _ _ Reach)).

assert(Keys:forall key,List.In key (strlit "ws"::catalog_opcode_keys) ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)open_keys key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;split;reflexivity).
pose proof(path_mapped _ _ _ _ M Entry)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Entry (or_introl eq_refl))as Em.
assert(Mode:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
split.
2:{ assert(St:startup_stack entry child cr).
{ refine(creation_stack_at_start op opened entry ev rec m child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) _ _ _ Bound Msg Tag Open G Act C Other Fc Em).
- unfold active_child;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge. }
exists child,cr;refine(conj Fc(conj Bottom(conj Gap _))).
exact(startup_stack_data final last child cr End
(paid_start_placed input ctxt s0 k lower entry final child cr out m D M Entry Mi St Fc Gap Bottom Link Mode U P TimeE Call)). }
assert(Started:Q final).
2:{ refine(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen Owned RoomP final last
(mapped_preserved _ _ _ _ Call Mi) _ Started).
exact(conj(f_equal snd End)(conj(eq_trans Dl(eq_sym(eq_trans Df De)))(conj(eq_trans Bl(eq_sym(eq_trans Bf Be0)))
(fun a _=>f_equal(fun d=>fst d a)End)))). }
refine(registered_paid_start bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen Owned RoomP entry final child cr out
Mi Em Act C Fc Bottom Gap _ Call).
intros p y r Pro Eq Body Flow.
pose proof(N.le_trans _ _ _ TimeE(reached_subrun_clock _ _ _ _ _ _ _ _ Pro Call Body))as TimeP.
pose proof(reached_trans _ _ _ _ _ _ Entry Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
assert(Initial:Q p).
{ refine(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen Owned RoomP z p Mz
(eq_trans(f_equal (@memaddrs 64 _)Eq) De) (eq_trans(f_equal (@be 64 _)Eq) Be0) _ _ Held).
- intros key I;rewrite(f_equal globals Eq:globals p=globals entry);exact(Keys key (or_intror I)).
- intros q L;rewrite(f_equal memory Eq:memory p=memory entry);apply Lower;lia. }
destruct Seed as(_ & item & ad & inner & (Placed & Cache) & _).
destruct(cache_slot_below_block a ws bs item (proj1 Cache) Placed)as(_ & Limit).
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & World & _).
assert(W:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals Eq:globals p=globals entry),Keys by now left.
rewrite(dispatch_journal input ctxt s0 k a _ z (strlit "ws") D Site Reach ltac:(split;vm_compute;reflexivity));exact World. }
assert(Ap:active_child p child)by(change(active_child(state_frame p)child);now rewrite Eq).
pose proof Bounds as(BL & LB & BA & AT & AF).
refine(registered_paid_prologue bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen
(fun b len H=>Cover b len(or_introl H)) ltac:(lia) Owned RoomP input ctxt s0 k p y child (cr+n2w 103)%w lower r ws
D Visit Ap Fc ltac:(lia) _ _ Front ltac:(lia) W Initial Body Flow TimeP _).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite Eq;exact Fresh.
- intros w High;exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child m D U P Entry ltac:(now rewrite Call) Act Fc Link Bottom Mode Pro Eq w ltac:(lia)).
- assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory Eq:memory p=memory entry)).
assert(H:globals p=globals entry)by exact(f_equal globals Eq).
exact(registered_paid_switch buf cell dir floor packet stop owns chosen input ctxt s0 k lower p r y child m
bs pl rows n bo arr tx log msg fence first sender ca D U P Visit
(ex_intro _ o(conj Out(reached_trans _ _ _ _ _ _ Origin(reached_trans _ _ _ _ _ _ At Pro))))
Nib Sp Pl Bounds RoomP Cover Incl Initial Body TimeP Ap Fc (eq_trans(Cells _ _)Link)
(indexed_transfer_tables_same_data entry p _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Te)
ltac:(now rewrite H) (eq_trans(Cells _ _)Sent) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ Eq) SenderEntry)
(readable_key_keep entry p _ _ _ _ _ ca (preserve_reservations_frame entry p _ _ _ _ _ Eq) (or_intror Ke))).
Qed.
End TrackCache.
End Qz32fa.

Module Qz32fb.
Import Qz55.
Import Qz15af Qze93 Qz32fa.
Import Qz32db.
Import Qz12ab.
Import Qz1bef Qz22eb Qz2504.
Import Qz44f Qz159.
Import Qzd65 Qzd62.
Import Qz32da Qz32ba Qz3076 Qz32b7 Qz1e6f Qz304c Qz1631 Qz1659 Qzf0d.
Import Qz30c9 Qz30cc.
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
Import Qz229a Qz2437 Qz2451 Qz1862 Qzd54 Qz8b7 Qzd4 Qz2c5 Qz1 Qz24f7 Qz250d Qz250f Qz1c2a Qz1a9 Qz4a Qzde Qz23 Qzd52 Qz1c2b Qz24eb Qz18 Qz2f4a Qz2ac Qz5d5 Qzf5e Qz81 Qz11c8 Qz54 Qz300c Qz300d Qz300e Qz30d9 Qz300a Qz3182 Qz2f4b Qz30ba Qz2efd Qz308e Qz30b5 Qze3 Qz5 Qz1cf9 Qz1e Qze8a Qz8f2 Qz63.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma registered_creation_open sel ws kb input ctxt s0 k lower (a u w mid e:S) ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns (chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->
under_output start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
frame_record ev ->w2n rec+104<=w2n ev ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
launch_for w msg ->evaluate(sc_call,w)=(None,mid) ->
let Q:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
Q w ->exists child z last rv ca sender (sp:word 64),reached frame_dispatch_call a open_target z /\
start_bindings z ev rec child(n2w 2) /\scalar_locals z(strlit "csnap"::resume_args) /\
guest_arenas z /\qbb e ev rec z /\indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first /\
gas_cell z child 32=panSem.Word ca /\created_key z bs tx msg fence first ca /\
gas_cell z child 16=panSem.Word sender /\readable_key bs tx msg fence first z sender /\
w2n child+176<=w2n sp /\FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord child) /\
Q z /\evaluate(open_target,z)=(Some(panSem.Return rv),last) /\state_frame mid=state_frame last.
Proof.
intros D start builder base U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap
((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous) Launch Run Q (Reg & Covered).
destruct Under as(out & Init & Route).
pose proof(reached_trans _ _ _ _ _ _ Init Route)as Root.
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
destruct(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(executing_scratch_ptr s ev rec(proj1(proj1(qbb_frame e w s ev rec Frame Bank))))as(top & H & Bound & Cap).
rewrite Sp in H;injection H as <-.
assert(Time:lower<=clock(snd(evaluate(frame_dispatch_call,a))))by(now rewrite Body).
assert(Qs:Q s)by exact(conj(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w s Frame Reg)
(covered_same _ _ _ _ w s Frame Covered)).
pose proof(registered_creation_prelude bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen m ca input ctxt s0 k lower a u s z
D U P Nib Sponge Bl Arr (ex_intro _ out(conj Init Route)) Path Body Cut Ms T J Geo GapKey Sub RoomP Cover Cm Cell K Kind Sp Pre Qs)as Qz.
assert(Cells:forall i,i<176 ->gas_cell z m i=gas_cell s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;apply Above;lia. }
assert(Child:child=m).
{ destruct Bind as(_ & _ & _ & L & _).
unfold has_word in Cm,L;rewrite Names in L by auto;rewrite Cm in L;now injection L. }
subst child.
exists m,z,last,rv,ca,sender,sp.
refine(conj Visit(conj Bind(conj Keys(conj (creation_open_arenas input ctxt s0 k lower _ a z D U P Root Visit Time)
(conj Iz(conj Tz(conj _ (conj Kz(conj _ (conj _ (conj Room(conj _ (conj Qz(conj RunO Exit)))))))))))))).
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(created_key_keep s z _ _ _ _ _ _ All Cr)].
- rewrite Close by(cbn;tauto);exact Sp.
Qed.

Lemma registered_stack_frame (x y:S):state_frame y=state_frame x ->driver_stack_placed x ->driver_stack_placed y.
Proof.
intros E (ev & rec & Fr & Lo & Hi & St).
exists ev,rec;exact(conj Fr(conj Lo(conj Hi(startup_stack_data x y ev rec (f_equal (@memory_globals _)E) St)))).
Qed.

Lemma registered_creation_child sel ws kb input ctxt s0 k lower (a u w mid e:S) v ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns (chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n sponge_frontier<=w2n ws ->pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
under_output start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
frame_record ev ->w2n rec+104<=w2n ev ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
let Q:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
Q w ->launch_for w msg ->evaluate(sc_call,w)=(v,mid) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
Q mid /\(v=None ->driver_stack_placed mid).
Proof.
intros D start builder base U P Nib Sponge Bl Front Bundle Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap
Seed Q Held Launch Run Cases.
assert(Arr:w2n pl<=w2n arr+128)by(destruct Geo as(BL & LB & BA & _);lia).
destruct Cases as[->|[err ->]].
- destruct(registered_creation_open sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen
D U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap Seed Launch Run Held)
as(child & z & last & rv & ca & sender & sp & Visit & Bind & Keys & Arena & Bank & Tables & To & Key & From & Read & Space & Ptr & Qz & Call & Exit).
destruct(registered_creation_frame cacheTag sel ws kb input ctxt s0 k lower a u z last e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen child rv ca sender sp
D U P Nib Sponge Bl Under Body Cut Journal Geo Front Bundle Sub RoomP Cover Fr Gap Visit Bind Keys Arena Bank Tables To Key From Read Space Ptr Qz Call)as((R & C) & Stack).
split;[|intro;exact(registered_stack_frame last mid Exit Stack)].
exact(conj(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last mid Exit R)
(covered_same _ _ _ _ last mid Exit C)).
- split;[|discriminate].
exact(registered_creation_throw cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first err cell dir floor packet stop owns chosen
D U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Seed Launch Run Held).
Qed.
End TrackCache.
End Qz32fb.

Module Qz32fc.
Import Qz22e9 Qz32fb.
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
Import Qz662 Qzd4 Qz8b1 Qz2e5 Qz673 Qz2fab Qz2faa Qz2fac Qz2e2c Qz60b Qz5 Qz670 Qz3b9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qzf0d Qz182f Qz2e04 Qz2e03.

Definition driver_target (s:state 64 HostMemory.HostMemory) bs tx msg fence first:=
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\gas_cell s msg 32=Word ptr) \/
(creation_placement s msg /\exists key extra,gas_cell s msg 32=Word key /\
runtime_tables_owning s bs tx msg fence first extra /\owned_query 20 extra key).




Lemma reserve_driver_target (s:state 64 HostMemory.HostMemory) bs tx msg fence first (owns:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->
driver_target s bs tx msg fence first ->
exists wider:word 64->N->Prop,
runtime_tables_owning s bs tx msg fence first wider /\
(forall b len,owns b len ->wider b len) /\
((exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\gas_cell s msg 32=Word ptr) \/
(exists key,gas_cell s msg 32=Word key /\aligned 3 key=true /\w2n msg+176<=w2n key /\owned_query 20 wider key)).
Proof.
intros R [Low|(Place & key & extra & Name & T & Q)].
- exists owns;auto.
- exists(fun b len=>owns b len \/extra b len).
split;[exact(join_reservations s bs tx msg fence first owns extra R T)|split;[auto|]].
destruct(Place key Name)as(A & L).
right;exists key;refine(conj Name(conj A(conj L(conj (proj1 Q) _)))).
intros a At;destruct(proj2 Q a At)as(b & len & Claim & Cell).
exists b,len;exact(conj(or_intror Claim)Cell).
Qed.
End Qz32fc.

Module Qz32fd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

(* The witness cache can already have grown in an earlier transaction.
   Its arrays need only clear the original output allocations. *)
Definition cache_array_gap (bs arr:word 64) (item:table_instance) :=
forall b len,instance_segments item b len ->
w2n b+len<=w2n bs \/ w2n arr+128<=w2n b.

Lemma runtime_entry_cache (start s:state 64 HostMemory.HostMemory) bs arr tx msg fence first world item owns:
witness_cache_after_workspaces start world ->cache_placed s world bs ->
live_cache s world item ->cache_array_gap bs arr item ->
runtime_tables_owning s bs tx msg fence first owns ->
(forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->owns b len) ->
entry_cache start s bs arr.
Proof.
intros Work Placed (h & Ptr & _ & _ & _ & Cache) Gap
(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & _ & _ & Group & _) Own.
exists h,world,item;refine(conj Ptr(conj Work(conj Cache(conj Placed _)))).
intros b len Seg;destruct(Gap b len Seg)as[Low|Late];[now left|right;split;[exact Late|]].
intros top xs Bind Ready r I c k Sg.
assert(Old:forall q,List.In q old ->List.In q((old++fresh)++warm)).
{ intros q J;apply in_or_app;left;apply in_or_app;now left. }
assert(E:xs=old).
{ refine(reusable_bound_rows_agree s top hp bs _ xs old Bind Bl _ _).
- intros q Iq;exact(fresh_instance_is_reusable s top q (Ready q Iq)).
- intros q Iq;exact(proj1(proj1 Group q(Old q Iq))). }
subst xs;exact(proj2(proj1 Group r(Old r I))b len c k(Own b len Seg Late)Sg).
Qed.


Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.

Lemma results_cache_keys key:
(key=strlit "ws" \/ key=strlit "heap_ptr") ->
call_global_check key (preserves_key key 5) frame_results=true.
Proof. intros [-> | ->];vm_compute;reflexivity. Qed.

(* Result stores touch the packet. A grown array may be above the
   packet, so protection of just the older words would be insufficient. *)
Theorem wrapper_results_cache (start s t:state 64 HostMemory.HostMemory) bs arr tx msg fence first world item (owns:word 64->N->Prop) packet rv:
mapped s ->has_word s(strlit "out")packet ->
w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->
witness_cache_after_workspaces start world ->cache_placed s world bs ->
live_cache s world item ->cache_array_gap bs arr item ->
(forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->
segment_apart b len packet 96 /\owns b len) ->
runtime_tables_owning t bs tx msg fence first owns ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
entry_cache start t bs arr.
Proof.
intros M Out Before End Work Place (hp & Ptr & A & Cap & Low & Cache) Gap Apart Tables Run.
assert(Keys:forall k,k=strlit "ws" \/ k=strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (results_cache_keys k K) s t _ (proj1 M) Run). }
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ intros a Bound;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by lia;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
refine(runtime_entry_cache start t bs arr tx msg fence first world item owns Work _ _ Gap Tables
(fun b len Seg Late=>proj2(Apart b len Seg Late))).
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists hp;split;[unfold heap_ptr_at;rewrite Keys by auto;exact Ptr|].
refine(conj A(conj Cap(conj Low(cache_regions_frame s t hp hp world item Cache (N.le_refl _) (Keys _ (or_introl eq_refl)) Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold contained_word in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold segment_apart in Sep;lia.
Qed.
End Qz32fd.

Module Qz32fe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.


Import Qz32fd Qz139d Qz139e.
Import list.

Theorem process_results_cache (start s t:state 64 HostMemory.HostMemory) bs arr tx msg fence first world item (owns:word 64->N->Prop) packet bytes rv:
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->owns packet bytes ->96<=bytes ->
witness_cache_after_workspaces start world ->cache_placed s world bs ->
live_cache s world item ->cache_array_gap bs arr item ->
(forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->
segment_apart b len packet 96 /\owns b len) ->
runtime_tables_owning s bs tx msg fence first owns ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
entry_cache start t bs arr.
Proof.
intros M Out Room Owned End Work Place Live Gap Apart Tables Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (Check k K) s t _ (proj1 M) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
pose proof(w2n_lt hp)as Limit.
refine(wrapper_results_cache start s t bs arr tx msg fence first world item owns packet rv
M Out ltac:(lia) ltac:(lia) Work Place Live Gap Apart _ Run).
refine(reserved_tables_across_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align
(conj(N.le_refl _)High) Room Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound Off;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by lia;lia.
Qed.
End Qz32fe.

Module Qz32ff.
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
Import Qz1612 Qz1c09 Qz20d6 Qzd4 Qz3 Qz17c Qz1 Qz1393 Qz44f Qz176c Qzd1b Qz1391 Qz18 Qz5d5 Qze1 Qz8c7 Qz81 Qz321f Qz3220 Qz5 Qzc08 Qz1e Qz8cb Qzce0 Qz159 Qz8f.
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->
entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros M B U P Time At Run C Before Cache.
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)as(h & H & Tx & _ & Dom & Byte & Older).
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & _ & _ & T & Ptr & _ & Cap & _).
rewrite Tx in T;injection T as <-.
refine(sparse_entry_cache start s t bs pl rows n bo arr cell h stop C Before H Ptr ltac:(lia) Dom Byte _ _ Cache).
- exact(run_keeps_key _ _ (proj1 fresh_world_check)(Qz8c7.fresh_tx_call,s)
(path_code _ _ (proj1 M) _ _ At)(proj2 fresh_world_check) _ t Run).
- intros a L E _;exact(Older a L E).
Qed.
End Qz32ff.
