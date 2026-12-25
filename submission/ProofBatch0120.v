From Candidate Require Import ProofBatch0007 ProofBatch0014 ProofBatch0057 ProofBatch0097 ProofBatch0098 ProofBatch0108 ProofBatch0023 ProofBatch0070 ProofBatch0071 ProofBatch0080 ProofBatch0006 ProofBatch0000 ProofBatch0119 ProofBatch0062 ProofBatch0058 ProofBatch0002 ProofBatch0044 ProofBatch0042 ProofBatch0035 ProofBatch0083 ProofBatch0082 ProofBatch0081 ProofBatch0055 ProofBatch0021 ProofBatch0024 ProofBatch0004 ProofBatch0011 ProofBatch0053 ProofBatch0064 ProofBatch0094 ProofBatch0095 ProofBatch0089 ProofBatch0096 ProofBatch0040 ProofBatch0012 ProofBatch0051 ProofBatch0100 ProofBatch0056 ProofBatch0010 ProofBatch0101 ProofBatch0065 ProofBatch0039 ProofBatch0072 ProofBatch0075 ProofBatch0066 ProofBatch0034 ProofBatch0001 ProofBatch0063 ProofBatch0054 ProofBatch0038 ProofBatch0052 ProofBatch0091 ProofBatch0027 ProofBatch0032 ProofBatch0003 ProofBatch0028 ProofBatch0060 ProofBatch0076 ProofBatch0084 ProofBatch0022 ProofBatch0036 ProofBatch0013 ProofBatch0045 ProofBatch0048 ProofBatch0049 ProofBatch0029 ProofBatch0025 ProofBatch0043 ProofBatch0050 ProofBatch0112 ProofBatch0111 ProofBatch0086 ProofBatch0031 ProofBatch0030 ProofBatch0041 ProofBatch0073 ProofBatch0059 ProofBatch0077 ProofBatch0088 ProofBatch0069 ProofBatch0068 ProofBatch0090 ProofBatch0009 ProofBatch0015 ProofBatch0016 ProofBatch0078 ProofBatch0067 ProofBatch0019 ProofBatch0020 ProofBatch0008 ProofBatch0005 ProofBatch0026 ProofBatch0061 ProofBatch0037 ProofBatch0087 ProofBatch0074 ProofBatch0085 ProofBatch0033 ProofBatch0046 ProofBatch0116 ProofBatch0117 ProofBatch0102 ProofBatch0118 ProofBatch0107 ProofBatch0092 ProofBatch0113 ProofBatch0099 ProofBatch0106 ProofBatch0109.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation SubmissionModel NatE Challenge Observations.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qz2e80.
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

Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qz2375 Qz2382 Qz2891 Qz2e9 Qz15ea Qz165e Qz1af7 Qz1ac0 Qzd4 Qz3 Qz2e7f Qz1197 Qzf98 Qz4a Qzde Qzfc Qz8b1 Qz1abc Qz7ca Qz473 Qz1c1d Qz1bee Qz1b27 Qz18 Qze6a Qz1b1e Qz2ac Qz2e7a Qz31e Qz81 Qz55 Qz5 Qz1e Qz173.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Lemma expand_cells {F}(start x z o:state 64 F) site ev rec args p ls rt r:
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->
Qz81.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
creation_cells x z ev.
Proof.
intros Cs Root Here Mx Fe Gap((Sx & Ox) & Bf & Ba) Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).

destruct(expand_facts u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(_ & _ & _ & Keys & High & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split.
- refine(conj D(conj B(conj _ _))).
+ intros k In;apply Keys;cbn in In|-*;tauto.
+ intros a [L|H];[exact(Low a L)|].
apply High;[lia|apply above_field_disjoint;lia|apply above_field_disjoint;lia].
- unfold gas_cell;apply High;try(apply(creation_disjoint ev Fe);lia).
pose proof(proj1(proj2 Fe))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma compose_cells {F}(x y z:state 64 F)ev:
creation_cells x y ev ->creation_cells y z ev ->creation_cells x z ev.
Proof. intros(A & B)(C & D);exact(conj(outer_trans x y z ev A C)(eq_trans D B)). Qed.

Definition account_initial f:=initial_bnd f ||bool_decide(f=strlit "extend_memory").
Definition account_segment:=before_mark account_mark(creation_prefix false).
Example account_initial_checked:checked_extra_effects (fun _=>false)(effect_function account_initial 5)account_segment=true.
Proof. vm_compute;reflexivity. Qed.

Lemma account_segment_keep {F}(start e y:state 64 F) ev rec:
panSem.code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn_op_create)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
rjbL e ev rec e ->evaluate(account_segment,e)=(None,y) ->creation_cells e y ev /\rjbL e ev rec y.
Proof.
intros Cs Root M Fe Gap Ie Run.
set(o:=e).
set(Q:=fun x=>rjbL e ev rec x /\creation_cells e x ev).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E D B (I & L);split;[exact(rjbL_data e x z ev rec E I)|].
apply(compose_cells e x z ev L);split;[exact(outer_data x z ev E D B)|unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x)]. }
assert(I0:Q e)by exact(conj Ie(conj(outer_data e e ev eq_refl eq_refl eq_refl)eq_refl)).
enough(Post:Q y)by exact(conj(proj2 Post)(proj1 Post)).
refine(checked_extra_effects_sound account_segment e Q T _(checked_function_invocation _ _ Q T account_initial _ M 5)M (fun _=>false) _ _ account_initial_checked e None y(reached_root _ _)I0 Run Logic.I).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix & Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(reached_cut_call account_mark _ _ _ _ _ _ _ _ (reached_root (creation_prefix false)e) At Here)as(q & A & Hq).
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Root A Hq)as(w & V & Hw).
split;[exact(light_extend start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)|].
exact(compose_cells e x z ev Len(expand_cells start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)). }
unfold initial_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+ exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At (conj Ix Len) Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(compose_cells e x z ev Len(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+ apply bool_decide_spec in Pop;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(compose_cells e x z ev Len(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros;discriminate.
Qed.

Lemma creation_reached_cells {F}(start e x:state 64 F) ev rec site args:
panSem.code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn_op_create)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->rjbL e ev rec e ->
reached(creation_prefix false)e site x ->calls_here site(strlit "get_account")args ->
creation_cells e x ev /\active_child x ev.
Proof.
intros C Reach M Fe Gap I At Here.
assert(Site:account_mark site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Qz15ea.binding_spine_path account_mark account_clear account_closed _ (proj1 account_shape) e x site(proj1 M)At Site)as Path.
destruct(before_mark_state _ _ _ _ _ Path)as(t & Run & Same).
destruct(account_segment_keep start e t ev rec C Reach M Fe Gap I Run)as(Fx & ((Sx & _) & _)).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
- apply(compose_cells e t x ev Fx);split.
+ refine(outer_data t x ev(eq_sym Same)_ _).
* rewrite D,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity.
* rewrite B;exact(Qz7ca.reached_byte_order _ _ _ _ At).
+ unfold gas_cell;rewrite(f_equal fst Same:memory t=memory x);reflexivity.
- unfold active_child;rewrite <-(f_equal snd Same:globals t=globals x);exact(proj1(proj1 Sx)).
Qed.
End Qz2e80.

Module Qz2e81.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qzf64 Qzd65 Qz12ff Qz21bc Qz223b Qz1f3c Qz21c2 Qz1f3b Qz22eb Qz2380 Qz2381 Qz2240 Qz15ea Qz6aa Qzd4 Qz3 Qz1 Qz4a Qzde Qz8b1 Qz12bc Qz184 Qz1f22 Qz18 Qz12fe Qzc0c Qz2ac Qz24f9 Qzd5d Qz31e Qz81 Qz54 Qz55 Qzed2 Qz128a Qz1293 Qze97 Qz5 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.


Import Qz2e7e Qz2e80 Qz2518 Qz2375 Qz2e79 Qz2e7a Qz1bee Qz1e.

Lemma creation_runtime (start h x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
panSem.code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn_op_create)h ->
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->rjbL h ev rec h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->readable_target bs tx msg fence first h ev ->
reached(creation_prefix false)h site x ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->readable_rt(set_locals ls(dec_clock x)).
Proof.
intros C Reach M Fr Gap I Idx Target At Here Enter.
destruct(creation_reached_cells start h x ev rec site args C Reach M Fr Gap I At Here)as((Outer & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells & Pass).
destruct Outer as(D & B & Keys & Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals h)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys Same D B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(runtime_readable_sender 241 h h x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>readable_key_regions bs tx msg fence first h x addr Pass))
as(pm & key & Ptr & Safe & Old & Now & Mode).
destruct(readable_create_argument h x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode))))) Slot)as(addr & Addr & Key).
assert(Phase:readable_phase true x tx addr).
{ destruct(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Ix))(band_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(runtime_tables_data x en _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ix) eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Addr.
Qed.
End Qz2e81.

Module Qz2e82.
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
Import Qz8c3 Qzd65 Qz6aa Qzd4 Qz3 Qz1 Qz8d5 Qz4a Qz184 Qz1321 Qz18 Qz54 Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* Both access-table handles and all other words of the message are
   in the same interval reserved by the runtime table group. *)

Import Qz16fc Qzeed Qzebc Qzed2 Qz1850 Qz1386 Qzc06.

Definition warm_link {F}(s t:state 64 F)msg:=linked_slot s msg 152 ->linked_slot t msg 152.

Lemma warm_link_data {F}(s t:state 64 F) msg:
state_frame t=state_frame s ->warm_link s t msg.
Proof.
intros Frame L hp Ptr.
destruct(L hp ltac:(change(heap_ptr_at(state_frame s)hp);rewrite <-Frame;exact Ptr))as(r & Cell & Row).
exists r;split.
- exact(eq_trans(f_equal(fun x=>gas_cell x msg 152)Frame)Cell).
- exact(truncate_row_data s t hp r(f_equal memory Frame)(f_equal memaddrs Frame)(f_equal be Frame)Row).
Qed.

(* Re-identify the row at the new heap bound by its table address. *)
Lemma warm_link_segments {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
memaddrs t=memaddrs s ->be t=be s ->gas_cell t msg 152=gas_cell s msg 152 ->
(forall r b len a,List.In r warm ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
warm_link s t msg.
Proof.
intros(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & Gr & _)
(top & os & fs & ws & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ws & G & _) D B Field Keep Init h Ptr.
pose proof(heap_fold t h top Ptr P)as Eq;subst top.
destruct(Init hp H)as(r & S & Tr).
destruct(row_binding_member _ _ _ _ (Build_record_table 152 20 24 4) Warm (or_introl eq_refl))
as(pr & q & po & Eq & (_ & Slot) & _).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;now right).
change(gas_cell s msg 152=Word(table_address q))in Slot;rewrite S in Slot;injection Slot as Same.
pose proof(reusable_address_unique s hp hp r q (proj1 Tr)(proj1(proj1 Gr q I)) Same)as Id;subst q.
pose proof(truncate_row_segments s t hp r Tr D B(fun b len a=>Keep r b len a Iq))as Post.
destruct(row_binding_member _ _ _ _ (Build_record_table 152 20 24 4) Ws (or_introl eq_refl))
as(pre & item & rest & E & (_ & Cell) & _).
change(gas_cell t msg 152=Word(table_address item))in Cell;rewrite Field,S in Cell;injection Cell as Adr.
assert(It:List.In item((os++fs)++ws))by(apply in_or_app;right;rewrite E;apply in_elt).
pose proof(proj1(proj1 G item It))as Ready.
pose proof(reusable_address_unique t hp h r item(proj1 Post)Ready Adr)as Id;subst item.
exists r;exact(conj(eq_trans Field S)(conj Ready(proj2 Post))).
Qed.

Lemma warm_link_below {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
warm_link s t msg.
Proof.
intros(h & old & fresh & warm & L) T Ptr D B K.
pose proof(heap_fold s hp h Ptr(proj1 L))as Eq;subst h.
refine(warm_link_segments s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L T D B _ _).
- destruct L as(_ & _ & _ & BT & TF & FM & Top & Fit & _).
unfold gas_cell;apply K;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r b len a I Seg Cell.
destruct L as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G & _).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b len G Ir Seg)as Low.
destruct(proj1(proj1 G r Ir))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold contained_word in Cell;apply K;lia.
Qed.
End Qz2e82.

Module Qz2e83.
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
Import Qz8c3 Qzd65 Qz6aa Qzd4 Qz3 Qz1 Qz8d5 Qz4a Qz184 Qz1321 Qz18 Qz54 Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5.
Import Qz2e82 Qz1829 Qzc06.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* Both access-table handles and all other words of the message are
   in the same interval reserved by the runtime table group. *)
Definition message_cells {F}(s t:state 64 F)(tx msg:word 64):=
(forall off,off+8<=176 ->gas_cell t msg off=gas_cell s msg off) /\warm_link s t msg.
Lemma message_cells_frame {F}(s t:state 64 F)tx msg:
state_frame t=state_frame s ->message_cells s t tx msg.
Proof. intros Eq;split;[|exact(warm_link_data s t msg Eq)]. intros off _;exact(f_equal(fun x=>gas_cell x msg off)Eq). Qed.
Lemma message_cells_trans {F}(s u t:state 64 F)tx msg:
message_cells s u tx msg ->message_cells u t tx msg ->message_cells s t tx msg.
Proof. intros(A & L)(B & R);split;[|exact(fun H=>R(L H))]. intros off I;exact(eq_trans(B off I)(A off I)). Qed.
Lemma message_cells_heap {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
message_cells s t tx msg.
Proof.
intros R0 R1 H0 D B K;split;[revert R0 R1 H0 D B K|exact(warm_link_below s t bs pl rows n bo arr tx log builder msg fence first hp R0 R1 H0 D B K)].
intros(h & old & fresh & warm & H & _ & _ & BT & TF & FM & Top & Fit & _ & _ & _ & Tx & _ & G & _) R Ptr Dom Byte Keep.

unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
intros off Fit0;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma message_cells_set {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
(List.In item old \/
exists spec,List.In spec tx_rows /\(record_offset spec=8 \/record_offset spec=40) /\
List.In item fresh /\leaf_table_slot s tx(record_offset spec)(table_address item)) ->
mapped s ->state_frame en=state_frame s ->state_frame t=state_frame fin ->
has_word en(strlit "t")(table_address item) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
message_cells s t tx msg.
Proof.
intro Layout;pose proof Layout as(H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
intros Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|(spec & _ & _ & I & _)];apply in_or_app;left;apply in_or_app;auto. }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Re:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(reusable_set_segment en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)(proj2(proj1 Group item In)) b len Ob) Cell). }

assert(Fields:forall off,off+8<=176 ->gas_cell t msg off=gas_cell s msg off).
{ intros off Bound;unfold gas_cell;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Fields|].
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(warm_link_segments s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout Post _ _ (Fields 152 ltac:(lia)) _).
- change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Exit,<-Entry;exact D.
- change(be(state_frame t)=be(state_frame s));rewrite Exit,<-Entry;exact B.
- intros q b len a Iq Seg Cell.
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;now right).
assert(Ne:table_address item<>table_address q).
{ refine(nodup_app_distinct (old++fresh) warm item q ND _ Iq).
destruct Where as[Old|(spec & _ & _ & J & _)];apply in_or_app;auto. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg)Cell).
Qed.
Lemma message_cells_read {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset spec)name,s)=(None,t) ->
message_cells s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay) Post Member Off M A Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx & _).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot A Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
refine(message_cells_set s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret
Lay Post _ M Entry Exit T K V Body).
right;exists spec;refine(conj Member(conj Off(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.

Lemma message_cells_block {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
message_cells s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay) Post M Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
refine(message_cells_set s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv
Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End Qz2e83.

Module Qz2e84.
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
Import Qz1c5b Qz1280 Qz8c3 Qz1c6 Qz229a Qz2221 Qz2244 Qz1f10 Qz22eb Qz225e Qz220e Qz182f Qz24c6 Qz22f3 Qz22f6 Qz8d7 Qz8b7 Qz3 Qz1 Qz2e83 Qz44f Qz1287 Qz23 Qz1297 Qz1281 Qz12bc Qz1c50 Qz127e Qz18 Qz186f Qzdf7 Qz185f Qz185e Qze1c Qz1c4f Qz2ac Qz5d5 Qzcdb Qz81 Qz12b1 Qz129a Qzf19 Qz54 Qz203d Qze3 Qze99 Qze97 Qz12ad Qz5 Qz1e Qz8f2 Qz6a5 Qz159 Qzddd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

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
Import SourceSemantics Parameters.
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
Import Parameters.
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
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).

Definition message_post_effect(s t:state 64 F):=RM t /\message_cells s t tx msg.
Lemma message_post_frame(s t:state 64 F):RM s ->state_frame t=state_frame s ->message_post_effect s t.
Proof. intros R E;exact(conj(proj1(query_frame bs pl rows n bo arr tx log builder msg fence first s t R E))(message_cells_frame s t tx msg E)). Qed.
Lemma message_post_trans(s u t:state 64 F):message_post_effect s u ->message_post_effect u t ->message_post_effect s t.
Proof. intros(_ & A)(B & C);exact(conj B(message_cells_trans s u t tx msg A C)). Qed.
Lemma message_post_heap_words(s t:state 64 F) hp:RM s ->RM t ->heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->message_post_effect s t.
Proof. intros A B H D E Keep;exact(conj B(message_cells_heap s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma message_post_mark phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
message_post_effect s t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(query_mark bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T & _) & K).
split;[split;[exact T|]|exact K].
exact(message_cells_read s t bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" key
R T (or_introl eq_refl) (or_introl eq_refl) M A Run).
Qed.
Local Abbreviation Q:=message_post_effect.
Local Abbreviation Move:=message_post_frame.
Local Abbreviation Join:=message_post_trans.

Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma message_post_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(conj Tz(message_cells_block mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness (proj1 B) Read)as End.
exact(Join s mark t Start (Join mark marked t W (Join marked before t B (Join before done_ t End (Move done_ t (proj1 End) Exit))))).
Qed.

Lemma message_post_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(message_post_mark true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(message_post_mark false mark marked key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(C & _).
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(message_post_block marked last key value AtBlock (proj1 C) BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read)as D.
exact(Join u mark t B (Join mark marked t C (Join marked last t D (Move last t (proj1 D) Exit)))).
Qed.
End Account.

Theorem account_message_post_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
message_post_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(message_post_effect bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(message_post_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl) _ _ _ _ Run).
- intros u v E A;exact(message_post_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(message_post_frame bs pl rows n bo arr tx log builder msg fence first u v (proj1 A) E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next (proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(message_post_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(message_post_heap_words bs pl rows n bo arr tx log builder msg fence first u v hp (proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(message_post_trans bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(message_post_optional bs pl rows n bo arr tx log builder msg fence first (function_body guestFn_get_account) s Ms _
en last key v At (proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(account_block_key_frame_k s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(message_post_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep).
Qed.
Theorem local_resident_cells input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
message_post_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=message_post_effect bs pl rows n bo arr tx log builder msg fence first).
pose proof(@message_post_trans HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_account_optional) s Ms (Q s) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run (message_post_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(message_post_frame bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
exact(Join s x y I (conj T (message_cells_read x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr R T (or_introl eq_refl) (or_introl eq_refl) Mx A Mark))).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I (conj T (message_cells_block x y bs pl rows n bo arr tx log builder msg fence first v R T Mx Mark))).
- intros x y rv AtW Rm Read I.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(message_post_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
Theorem created_local_cells input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->w2n sponge_frontier<=w2n bs ->
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->read_indexes s bs tx ->
storage_key_order bs tx ->has_word s(strlit "addr")target ->created_key s bs tx msg fence first target ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache t tx buf /\read_indexes t bs tx /\
preserves_reservations s t bs tx msg fence first /\message_cells s t tx msg.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr Mode Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache u tx buf /\read_indexes u bs tx /\
preserves_reservations s u bs tx msg fence first /\message_cells s u tx msg).
change(R t).
refine(returning_account_frame_k input ctxt s0 k(function_body guestFn_get_account)s s t ret R D At(reached_root _ _)
(conj Tables(conj C(conj Idx(conj(fun _ V=>V)(message_cells_frame s s tx msg eq_refl)))))_ _ _ _ Run).
- intros u v E(Ru & Cu & Iu & Own & Rec).
exact(conj(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)
(conj(linked_cache_state_frame u v _ _ E Cu)(conj(read_indexes_state_frame u v _ _ E Iu)
(conj(fun X H=>preserve_reservations_frame u v bs tx msg fence first E X(Own X H))
(message_cells_trans s u v tx msg Rec (message_cells_frame u v tx msg E)))))).
- intros u(Ru & _ & _).
pose proof Ru as(hp & old & fresh & warm & H & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru & Cu & Iu & Own & Rec)HF.
pose proof Ru as(h0 & old & fresh & warm & H0 & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold heap_ptr_at in H0,Hb;rewrite Hb in H0;injection H0 as <-.
split;[exact(runtime_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+ exact(linked_cache_older_words u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+ split;[exact(read_indexes_block_words u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))|].
split;[intros X H;exact(proj1(relocation_heap u v bs tx msg fence first hp next HF X(Own X H)))|].
exact(message_cells_trans s u v tx msg Rec (message_cells_heap u v bs pl rows n bo arr tx log builder msg fence first hp Ru
(runtime_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF) Hb (table_memory_domain _ _ _ _ HF)
(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))).
- intros en last v Reach Eq AddrP(Re & Ce & Ie & Own & Rec)OptRun.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
pose proof(Qze3.reached_trans _ _ _ _ _ _ At Reach)as Site.
destruct(created_key_reads en bs tx msg fence first target (created_key_keep s en _ _ _ _ _ _ Own Mode) Ie)as(Tx & Bl).
destruct(local_resident_indexes input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first
D Site U P ltac:(lia) Sponge ltac:(unfold storage_key_order in Order;lia) (conj Re(conj Ce Ie)) Tx Bl (AddrP target Addr) OptRun)
as(Rl & Cl & Il).
refine(conj Rl(conj Cl(conj Il(conj _ _)))).
+ intros X H;exact(resident_reservations input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P OptRun ltac:(lia) Sponge target Tx Bl (AddrP target Addr) Re X(Own X H)).
+ exact(message_cells_trans s en last tx msg Rec (proj2(local_resident_cells input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P OptRun ltac:(lia) Sponge target Tx Bl (AddrP target Addr) Re))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creator_getter_cells input ctxt initial k (c z:S) key lower bs pl rows n bo arr tx log builder msg fence first v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot (function_body guestFn_get_account)c ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lookup_indexes c bs pl rows n bo arr tx log builder msg fence first ->
has_word c(strlit "addr")key ->readable_key bs tx msg fence first c key ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate(function_body guestFn_get_account,c)=(Some(panSem.Return v),z) ->lower<=clock z ->
preserves_reservations c z bs tx msg fence first /\
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\message_cells c z tx msg.
Proof.
intros D boot Into U P Ic Addr Key Floor Order Call Time.
destruct Key as[Key|Created].
2:{ destruct(created_local_cells input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor (proj1 Ic)(proj1(proj2 Ic))(proj2(proj2 Ic)) Order Addr Created Call)
as(Post & Cache & Ix & Pass & Records).
exact(conj Pass(conj(conj Post(conj Cache Ix))Records)). }
assert(Mode:lookup_key c bs tx key).
{ destruct Key as[Low|Hi];[exact(paid_low_key c bs pl rows n bo arr tx log builder msg fence first key Ic Low)|now left]. }
destruct Ic as(R & Cache & Ix).
destruct(key_facts_of_lookup c bs tx key Ix Mode)as(Tx0 & Bl0).
split.
{ intros owns X;exact(proj1(account_relocation input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx0 Bl0 Addr R owns X)). }
split;[exact(getter_cache_key input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor R Cache Ix Order Addr Mode Call)|].
exact(proj2(account_message_post_effect input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx0 Bl0 Addr R)).
Qed.
End Qz2e84.

Module Qz2e85.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23b0 Qz22eb Qz182f Qzd4 Qz2e7f Qz1386 Qz44f Qz4a Qzde Qz8b1 Qz12bc Qz1322 Qz24eb Qz1c74 Qz1321 Qz2e7a Qz2e79 Qz54 Qz5 Qz670.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section Live.
Context (ev bs pl rows n bo arr tx log msg fence first:word 64).

Definition sender_live builder (x:S):=
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first x ev.

Lemma sender_live_frame builder (x z:S):
state_frame z=state_frame x ->sender_live builder x ->sender_live builder z.
Proof.
intros E (I & T).
exact(conj(lookup_indexes_frame x z _ _ _ _ _ _ _ _ _ _ _ _ E I)
(readable_target_frame bs tx msg fence first x z ev E T)).
Qed.

Lemma sender_live_cells builder (x z:S):active_child x ev ->active_child z ev ->
creation_cells x z ev ->sender_live builder x ->sender_live builder z.
Proof.
intros Ex Ez (Outer & Slot) (Idx & Target).
destruct(outer_effect x z ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells & Pass).
destruct Outer as(D & B & Keys & Writes).
exact(conj(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first x z
(conj Ex Idx)Keys (eq_trans Ez(eq_sym Ex)) D B(fun a A=>Writes a(or_introl A))))
(readable_target_regions bs tx msg fence first x z ev Pass Cells Slot Target)).
Qed.

Lemma sender_live_fresh builder (x z:S) hp stop:
frame_record ev ->w2n sponge_frontier<=w2n bs ->
fresh_output x z hp stop ->sender_live builder x ->sender_live builder z.
Proof.
intros Fr Floor Out ((RM & Cache & Idx) & Target).
destruct RM as(h & old & fresh & warm & L).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Floor
(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs") ltac:(discriminate))as BG.
pose proof(G(strlit "ts") ltac:(discriminate))as TG.
split.
- split.
+ exists stop,old,fresh,warm;exact(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
+ exact(layout_message_indexes x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P (proj1 Span) Cache Idx D B Keep).
- pose proof(layout_reservations x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Pass.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
refine(readable_target_regions bs tx msg fence first x z ev _ _ _ Target).
+ intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ A=>A)).
+ split.
* pose proof L as(_ & _ & _ & _ & _ & _ & Top & FH & _).
apply Keep;right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* intros a Above;apply High;lia.
+ unfold gas_cell;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Live.
End Qz2e85.

Module Qz2e86.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz2375 Qz229a Qz2518 Qz22eb Qz182f Qz3 Qz1 Qz2e80 Qzde Qz12bc Qz1bee Qz18 Qz2e7a Qz2e7e Qz24f9 Qz2e79 Qz31e Qz81 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_sender_key (start h x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
panSem.code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn_op_create)h ->
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->rjbL h ev rec h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->readable_target bs tx msg fence first h ev ->
reached(creation_prefix false)h site x ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->
let c:=set_locals ls(dec_clock x)in
exists key,has_word c(strlit "addr")key /\readable_key bs tx msg fence first c key /\readable_phase true c tx key.
Proof.
intros C Reach M Fr Gap I Idx Target At Here Enter c.
destruct(creation_reached_cells start h x ev rec site args C Reach M Fr Gap I At Here)as((Outer & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells & Pass).
destruct Outer as(D & B & Keys & Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals h)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys Same D B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(runtime_readable_sender 241 h h x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>readable_key_regions bs tx msg fence first h x addr Pass))
as(pm & key & Ptr & Safe & Old & Now & Mode).
destruct(readable_create_argument h x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode))))) Slot)as(addr & Addr & Key).
assert(Phase:readable_phase true x tx addr).
{ destruct(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Ix))(band_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

exists addr;split;[exact Addr|split;[|exact(readable_frame true x c tx addr eq_refl Phase)]].
destruct Key as[A|Created];[left;exact A|right].
exact(created_key_keep x c bs tx msg fence first addr (preserve_reservations_frame x c bs tx msg fence first eq_refl)Created).
Qed.
End Qz2e86.

Module Qz2e87.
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
Import Qz23b8 Qz23b9 Qz23ba Qz23bc Qz23bd Qz3 Qz1 Qz150 Qz44f Qz197 Qz378 Qz414 Qz41a Qz67 Qz389 Qz5 Qz10cb Qz159 Qz173 Qz4f.

Import Qz23be Qz23b1 Qz2389 Qz2388 Qz2375 Qz23b2 Qz23b0 Qz1bee Qz1c2d Qz1c23 Qz1889 Qz63 Qz2ac Qzde Qz1cf9 Qz18 Qz81.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Definition output_frame (fn:decl 64):Prop:=
forall (e z:S) hp stop ret,
mapped e ->Scratch e ->heap_ptr_at e stop ->aligned 3 stop ->
w2n hp+24<=w2n stop ->w2n stop<=w2n heap_limit ->
has_word e(strlit "out")hp ->
evaluate(function_body fn,e)=(Some(panSem.Return ret),z) ->writer_cells e z hp.

Theorem create_output_frame:output_frame guestFn_compute_contract_address.
Proof.
intros e z hp stop ret (C & _) Layout H _ Room Cap Out Run.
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
assert(Small:w2n sponge_frontier<=scratchStart)by(vm_compute;discriminate).
split;intros a;unfold watched_address in Keep;change(w2n heap_limit)with scratchStart in *;intros;apply Keep;lia.
Qed.

Theorem create2_output_frame:output_frame guestFn_compute_create2_contract_address.
Proof.
intros e z hp stop ret (C & _) Layout H _ Room Cap Out Run.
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
assert(Small:w2n sponge_frontier<=scratchStart)by(vm_compute;discriminate).
split;intros a;unfold watched_address in Keep;change(w2n heap_limit)with scratchStart in *;intros;apply Keep;lia.
Qed.

Lemma fresh_output_light {F}(x y o:state 64 F) ev rec hp stop:
frame_record ev ->w2n rec+104<=w2n ev ->fresh_output x y hp stop ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros Fe Gap HF (Banks & Buffer & fp0 & fp & sp & (Hp & Fp & Sp) & L & H & A & B & C & Al & Af & As0).
pose proof(fresh_globals _ _ _ _ HF)as G;pose proof(fresh_high _ _ _ _ HF)as Hi.
pose proof(fresh_old _ _ _ _ HF)as Hb;unfold heap_ptr_at in Hb;rewrite Hp in Hb;injection Hb as <-.
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k I;apply G;cbn[frame_keys map List.In]in I;repeat destruct I as[<-|I];try discriminate 1;contradiction. }
destruct(executing_scratch_ptr x ev rec(proj1 Banks))as(ptr & _ & Lo & Hr).
destruct(high_keys_banks o x y ev rec Fe Gap Keys(fun a Ha=>Hi a ltac:(lia))Banks Buffer)as(W & Buf).
split;[exact W|split;[exact Buf|]].
exists stop,fp,sp;split.
- split;[exact(fresh_new _ _ _ _ HF)|];rewrite (G(strlit "frame_mem_ptr")) by discriminate 1;rewrite (G(strlit "scratch_ptr"))by discriminate 1;auto.
- pose proof(fresh_span _ _ _ _ HF)as Span;change(w2n heap_limit)with scratchStart in Span.
unfold ordered_arenas;split;[lia|split;[lia|exact(conj A(conj B(conj C(conj(fresh_aligned _ _ _ _ HF)(conj Af As0)))))]].
Qed.


Lemma creation_pair_light (h:S) ev rec second:
mapped h ->Scratch h ->frame_record ev ->w2n rec+104<=w2n ev ->
pair_rule(creation_prefix second)h(rjbL h ev rec).
Proof.
intros M Layout Fe Gap.
apply pair_from_output;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(heap_next hp size)).
{ destruct I as(_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
refine(fresh_output_light x z h ev rec hp(heap_next hp size)Fe Gap _ I).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(creation_scratch h en second _ M Layout Visit)as ScratchE.
destruct(writer_destination en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(e:=set_locals ls(dec_clock en))in *.
refine(writer_fresh x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:heap_ptr_at e(heap_next hp size)).
{ change(heap_ptr_at en(heap_next hp size));unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(salt_cells e z hp val (proj1 Me) Dest _ Run).
change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
change(w2n heap_limit)with scratchStart in Cap;lia.
- exact(create_output_frame e z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
- exact(create2_output_frame e z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
Qed.
End Qz2e87.

Module Qz2e88.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qz2375 Qz1ac0 Qz2e80 Qze6a Qz5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

(* Check the allocation and the only use that writes the new buffer together. *)
Definition fills_output (k:mlstring) (size:word 64) f (args:list(exp 64)):bool:=
match args with
|[_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 32) &&bool_decide(f=strlit "u256_to_be32")
|[_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_contract_address")
|[_;_;_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_create2_contract_address")
|_=>false end.

Definition output_pair k size f args tail:prog 64:=
DecCall k One(strlit "alloc")[panLang.Const size](Seq(panLang.Call(Some(None,None))f args)tail).

Definition sender_boundary (second:bool) f:=account_initial f ||(negb second &&bool_decide(f=strlit "get_account")).
Fixpoint sender_pair second (fuel:nat) (q:prog 64):bool:=

match fuel,q with
|S n,DecCall k One g [panLang.Const size] (Seq(panLang.Call(Some(None,None))f args)tail)=>
bool_decide(g=strlit "alloc") &&fills_output k size f args &&
checked_extra_effects(sender_pair second n)(effect_function(sender_boundary second)5)tail
|_,_=>false end.




Lemma sender_pair_inv second n q:
sender_pair second n q=true ->
exists fuel k size f args tail,n=S fuel /\q=output_pair k size f args tail /\
fills_output k size f args=true /\
checked_extra_effects(sender_pair second fuel)(effect_function(sender_boundary second)5)tail=true.
Proof.
destruct n as[|n];cbn[sender_pair];intros H;[discriminate H|].
cbn[orb]in H.
repeat match type of H with context[match ?u with _=>_ end]=>destruct u;try discriminate H end.
apply andb_true_iff in H as[Both Check];apply andb_true_iff in Both as[Name Fill].
apply bool_decide_spec in Name;subst.
do 6 eexists;split;[reflexivity|split;[reflexivity|auto]].
Qed.
End Qz2e88.

Module Qz2e89.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qz165e Qzd4 Qz3 Qzf98 Qz1387 Qz4a Qzde Qz2c8 Qz17b Qz8b1 Qz1abc Qz11ff Qz473 Qz1bee Qz18 Qz1b1e Qz2e7a Qz47a Qz4c6 Qz31e Qz81 Qz5 Qz1e Qz190 Qz173 Qz17a.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Opaque evaluate guestAst guest_table.


Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Definition warming_cells {F}(x z:state 64 F) ev:=
outer_frame x z ev /\gas_cell z ev 168=gas_cell x ev 168.

Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:frame_record ev.

Lemma warming_disjoint i:i<280 ->i<>168 ->(ev+n2w 168)%w<>(ev+n2w i)%w.
Proof.
intros A B E;apply(f_equal (@w2n 64))in E.
pose proof(proj1(proj2 Fe))as High;change(w2n ev+280<=2965299200)in High.
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma warming_pop (x z:state 64 F)args p ls rt rr:
mapped x ->active_child x ev ->Qz81.entry_call x(strlit "stack_pop")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->finish_or_error rr ->warming_cells x z ev.
Proof.
intros M E Enter Body Fl.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) Enter Qz1387.pop_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
- destruct(active_frame_read en ev 16 M Fe E ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp v E Read Body)as(G & _ & W).
split;[refine(conj D(conj B(conj _ _)))|unfold gas_cell;apply W;apply warming_disjoint;lia].
+ rewrite G;auto.
+ intros a Low;apply W;apply(outer_disjoint ev Fe a 16 Low);lia.
- pose proof(pop_exception_memory en z tag ex(proj1 M)Body)as Eq.
split;[exact(outer_data x z ev Eq D B)|unfold gas_cell;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
Qed.

Lemma warming_charge (x z:state 64 F)args p ls rt rr:
mapped x ->active_child x ev ->Qz81.entry_call x(strlit "charge_gas")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->finish_or_error rr ->warming_cells x z ev.
Proof.
intros M Ev Enter Body Fl.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) Enter Fn)as ->.
pose proof(charge_exception_unchanged (set_locals ls(dec_clock x)) z tag ex (proj1 M) Body)as Eq.
split;[exact(outer_data x z ev Eq D B)|unfold gas_cell;rewrite(f_equal fst Eq:memory z=memory(set_locals ls(dec_clock x)));reflexivity]. }
split;[exact(outer_charge ev Fe x z _ args p ls rt v (or_introl eq_refl) M Ev Enter Body)|].
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) Enter Fn)as ->.
set(en:=set_locals ls(dec_clock x))in *.
unfold gas_cell;set(addr:=(ev+n2w 168)%w).
assert(Safe:table_writes_separate (function_body guestFn_charge_gas) en addr).
{ apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 M) Ev (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl).
intros i In;apply warming_disjoint;cbn in In;intuition lia. }
exact(run_memory_cell (function_body guestFn_charge_gas) en addr (proj1 M) Safe (_,en)(reached_root _ _) (Qz17b.checked_callee _ _ _ _ _ _ (proj1 M) Enter) _ z Body).
Qed.
End Writes.
Lemma expand_warming_cells {F}(start x z o:state 64 F) site ev rec args p ls rt r:
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->
Qz81.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
warming_cells x z ev.
Proof.
intros Cs Root Here Mx Fe Gap((Sx & Ox) & Bf & Ba) Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).

destruct(expand_facts u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(_ & _ & _ & Keys & High & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split.
- refine(conj D(conj B(conj _ _))).
+ intros k In;apply Keys;cbn in In|-*;tauto.
+ intros a [L|H];[exact(Low a L)|].
apply High;[lia|apply above_field_disjoint;lia|apply above_field_disjoint;lia].
- unfold gas_cell;apply High;try(apply(warming_disjoint ev Fe);lia).
pose proof(proj1(proj2 Fe))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz2e89.

Module Qz2e8a.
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
Import Qz23b8 Qz2375 Qz2891 Qz23b0 Qz23b2 Qz23b1 Qz2389 Qz1af7 Qz1ac0 Qzd4 Qz3 Qz2e7f Qz2e80 Qz2e87 Qz2e85 Qz2e88 Qz1197 Qz44f Qzde Qz41a Qz1c1d Qz1bee Qz1b27 Qz18 Qze6a Qz2ac Qz2e7a Qz31e Qz81 Qz479 Qz55 Qz5 Qz4a Qz1386 Qz2e89 Qz1e Qz159 Qz4f.
Import Qz2e82.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Scan.
Context (e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).

Definition sender_scan builder (x:S):=rjbL e ev rec x /\sender_live ev bs pl rows n bo arr tx log msg fence first builder x /\
gas_cell x ev 168=gas_cell e ev 168 /\gas_cell x msg 152=gas_cell e msg 152 /\warm_link e x msg.
Lemma cells_scan builder (x z:S):
sender_scan builder x ->rjbL e ev rec z ->creation_cells x z ev ->gas_cell z ev 168=gas_cell x ev 168 ->sender_scan builder z.
Proof.
intros (Ix & L & A & B & Link) Iz C W.
pose proof(sender_live_cells ev bs pl rows n bo arr tx log msg fence first builder x z
(proj1(proj1(proj1(proj1 Ix)))) (proj1(proj1(proj1(proj1 Iz)))) C L)as Post.
refine(conj Iz(conj Post(conj(eq_trans W A)(conj _ _)))).
destruct(proj1(proj1 L))as(hp & old & fresh & warm & H & _ & Limit & _ & _ & _ & Top & Fit & _).
change(w2n hp<=scratchStart)in Limit.
- refine(eq_trans _ B);unfold gas_cell;apply(proj2(proj2(proj2(proj1 C))));left.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros Init;destruct(proj1 C)as(D & Byte & _ & Writes).
destruct(proj1(proj1 L))as(hp & old & fresh & warm & H & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
refine(warm_link_below x z bs pl rows n bo arr tx log builder msg fence first hp (proj1(proj1 L))(proj1(proj1 Post)) H D Byte _ (Link Init)).
intros q _ U;apply Writes;left;lia.
Qed.

Lemma sender_cut_origin early second p x f args:
reached(creation_cut early second)e p x ->calls_here p f args ->
exists site,reached(creation_prefix second)e site x /\calls_here site f args.
Proof.
destruct early;intros At Here.
- exact(reached_cut_call ca_mark _ _ _ _ _ _ _ _ (reached_root _ _) At Here).
- exists p;exact(conj At Here).
Qed.

Lemma sender_pair_rule builder second early:
mapped e ->keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->w2n sponge_frontier<=w2n bs ->frame_record ev ->w2n rec+104<=w2n ev ->
pair_rule(creation_cut early second)e(sender_scan builder).
Proof.
intros M Layout Floor Fe Gap.
apply pair_from_output;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(heap_next hp size)).
{ destruct (proj1 I) as(_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(heap_next hp size)).
{ destruct I as(Ix & Live & A & B0 & Link).
refine(conj(fresh_output_light x z e ev rec hp _ Fe Gap Out Ix)
(conj(sender_live_fresh ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live) _)).
destruct(proj1(proj1 Live))as(h & old & fresh & warm & H & _ & _ & BT & TF & FM & Top & Fit & _).
pose proof(heap_fold x hp h P H)as ->.
refine(conj(eq_trans _ A)(conj(eq_trans _ B0)_)).
3:{ intros Init.
pose proof(sender_live_fresh ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Post.
refine(warm_link_below x z bs pl rows n bo arr tx log builder msg fence first hp (proj1(proj1 Live))(proj1(proj1 Post)) P
(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out) _ (Link Init)).
intros q L U;apply(fresh_low _ _ _ _ Out);lia. }
all: unfold gas_cell.
- apply(fresh_high _ _ _ _ Out);destruct Fe as(L & R & _).
change(w2n ev+280<=2965299200)in R;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);exact(N.le_trans _ _ _ L(N.le_add_r _ _)).
- apply(fresh_low _ _ _ _ Out);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(creation_scratch e en second _ M Layout (cut_discard_origin early second e en f args Visit))as ScratchE.
destruct(writer_destination en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(entry:=set_locals ls(dec_clock en))in *.
refine(writer_fresh x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:heap_ptr_at entry(heap_next hp size)).
{ change(heap_ptr_at en(heap_next hp size));unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(salt_cells entry z hp val (proj1 Me) Dest _ Run).
change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
change(w2n heap_limit)with scratchStart in Cap;lia.
- exact(create_output_frame entry z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
- exact(create2_output_frame entry z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
Qed.
Theorem sender_scan_prefix builder (start:S) (second early:bool):
panSem.code start=guest_table ->
reached Qz1e.entry_call start(function_body(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->
w2n sponge_frontier<=w2n bs ->frame_record ev ->w2n rec+104<=w2n ev ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
(second=false ->forall site args,calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix second)e(sender_scan builder)site(strlit "get_account")args) ->
preserves_phrase(creation_cut early second)e(sender_scan builder)(creation_cut early second).
Proof.
intros Cs Root M Floor Fe Gap Layout Writers.
pose proof(sender_pair_rule builder second early M Layout Floor Fe Gap)as Pair.
set(o:=e).
set(Q:=sender_scan builder).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E D B I;apply(cells_scan builder x z I);[exact(rjbL_data o x z ev rec E(proj1 I))|split;[exact(outer_data x z ev E D B)|unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x)]|unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x)]).

assert(CheckCut:checked_extra_effects(sender_pair second 2)(effect_function(sender_boundary second)5)(creation_cut early second)=true)
by(destruct early,second;vm_compute;reflexivity).
enough(Scan:forall depth q,checked_extra_effects(sender_pair second depth)(effect_function(sender_boundary second)5)q=true ->
preserves_phrase(creation_cut early second)e Q q)by exact(Scan _ _ CheckCut).
intros depth;induction depth using lt_wf_ind.
intros stmt Check.
refine(checked_extra_effects_sound (creation_cut early second) e Q T _(checked_function_invocation _ _ Q T (sender_boundary second) _ M 5)M (sender_pair second depth) _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix & Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ga].
2:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
destruct(sender_cut_origin early second site x _ _ At Here)as(w & V & Hw).
exact(Writers Off w args Hw x p ls rt r0 z V (conj Ix Len) Enter Body Fl). }
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(sender_cut_origin early second site x _ _ At Here)as(orig & Ro & Co).
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Root Ro Co)as(w & V & Hw).
refine(cells_scan builder x z (conj Ix Len) (light_extend start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl) _ _).
2:exact(proj2(expand_warming_cells start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)).
exact(expand_cells start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl). }
unfold initial_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+ exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At (conj Ix Len) Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
refine(cells_scan builder x z (conj Ix Len)(conj Bz0(conj Bz Az)) _ _).
* exact(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
* exact(proj2(warming_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+ apply bool_decide_spec in Pop;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
refine(cells_scan builder x z (conj Ix Len)(conj Bz0(conj Bz Az)) _ _).
* exact(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
* exact(proj2(warming_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros q Sp.
destruct(sender_pair_inv _ _ _ Sp)as(fuel & k & size & f & args & tail & E & -> & Fill & Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End Scan.
End Qz2e8a.

Module Qz2e8b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2375 Qz22eb Qzd4 Qz3 Qz2e81 Qz2e84 Qz2e85 Qz2e86 Qz2e8a Qze05 Qz44f Qz1a9 Qz4a Qzde Qz1c1d Qz1bee Qz1f22 Qz18 Qzdf7 Qz2ac Qz24f9 Qz5d5 Qz31e Qz81 Qz479 Qze3 Qz5 Qz1cf9 Qz1e Qz173.
Import Qz2e82.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_getter_scan input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(function_body guestFn_op_create)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix false)e(sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order (Ie & (Idx & Target) & _) Here x p ls rt r z At (Ix & Live) Enter Body Fl.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL e ev rec z).
{ refine(readable_inv_anch input ctxt s0 k lower a u e e ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(creation_runtime start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt'
C Root M Fr Gap Ie Idx Target At' Here Enter'). }
split;[exact Iz|].
destruct(cut_invocation_anchor a u e x z create_mark (function_body guestFn_op_create) site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time & Rp).
destruct(creation_sender_key start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key & Addr & Key & Phase).
destruct Enter as(vs & _ & L & _);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
destruct Live as(Live & Slot & Msg & Links).
destruct(sender_live_frame ev bs pl rows n bo arr tx log msg fence first builder x c eq_refl Live)as(Ic & Tc).
destruct(creator_getter_cells input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Ic Addr Key Floor Order Body Time)as(Pass & Post & Cells & Linked).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Sp & Lo & Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros q B;exact(readable_account_high input ctxt s0 k c z rv q sp lower bs pl rows n bo arr tx log builder msg fence first
D Into (proj1 Ic) key Phase Addr Sp ltac:(lia) ltac:(lia) U P Body Time). }
split.
2:{ refine(conj(eq_trans _ Slot)(conj(eq_trans(Cells 152 ltac:(lia))Msg)(fun H=>Linked(warm_link_data x c msg eq_refl (Links H))))).
unfold gas_cell;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact Post|].
refine(readable_target_regions bs tx msg fence first c z ev _ (conj (Cells 32 ltac:(lia)) _) _ Tc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ X=>X)).
- intros q Top;apply High;lia.
- unfold gas_cell;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz2e8b.

Module Qz2e8c.
Import Qz8f2.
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
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qz2a82 Qzce1 Qzce0 Qz2a73 Qzfda Qzfdf Qz4a.
Import Qz2a84 Qz2a83 Qzcdb Qzcee Qzd14 Qz1d81 Qz874 Qz873 Qz679 Qz8f Qz600.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qzcdc.


Import Qz8d8 Qz66f Qz672.
Import Qzefe Qze97 Qze98 Qz8d6 Qz8d5.

Import Qz2a88.

(* A reusable block read whose table is also apart from an extra gap segment gb..gb+gn. *)
Definition reusable_read_record_gap {F}(en:state 64 F) bo owner tab (gb:word 64)(gn:N):=
exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot en bs 72 (table_address r) /\
heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\reusable_instance_ready en hp r /\Qzc08.table_stride r=24 /\24<=gn /\
forall base bytes,(base=bo /\bytes=72) \/ (base=owner /\bytes=72) \/ (base=tab /\bytes=88) \/ (base=gb /\bytes=gn) ->
88<=w2n base /\w2n base+bytes<=w2n hp /\let ar:=table_arrays_at r in
table_outside_segment base bytes (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qzc08.table_stride r).

Theorem reusable_read_record_gap_base {F}(en:state 64 F) bo owner tab gb gn:
reusable_read_record_gap en bo owner tab gb gn ->reusable_read_record en bo owner tab.
Proof.
intros(bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & _ & Outside).
exists bs,hp,r;repeat (split;[eassumption|]);intros base bytes In;apply Outside;intuition.
Qed.

Theorem reusable_read_preserves_gap_word {F}(en fin:state 64 F)bo owner tab gb gn val (a:word 64):
mapped en ->reusable_read_record_gap en bo owner tab gb gn ->contained_word gb gn a ->
evaluate(record_read,en)=(Some(panSem.Return val),fin) ->memory fin a=memory en a.
Proof.
intros M (bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & Wide24 & Outside) Cell Mark.
destruct(returning_block_mark en fin bs (table_address r) val (proj1 M) Bs Slot Mark)as(u & z & rv & key & Entry & Exit & Addr & T & K & V & Call).
destruct(Outside gb gn ltac:(intuition))as(Lo & Hi & Apart).
change(memory(state_frame fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:reusable_instance_ready u hp r).
{ destruct Ready as(Low & Width & Wide & Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame en u hp hp (table_address r) (table_bytes r) (Qzc08.table_stride r) 3 (table_arrays_at r) Content (N.le_refl _) Width Stride).
- exact(f_equal (@memaddrs 64 _) Entry).
- exact(f_equal (@be 64 _) Entry).
- intros b0 n0 cell Seg At;change(memory(state_frame u)cell=memory en cell);now rewrite Entry. }
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at(state_frame u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(state_frame u));now rewrite Entry).
rewrite(reusable_set_segment u z hp r key (n2w 1) rv Ru Hu Cap Mu T K V Call gb gn a Lo Wide24 Hi Apart Cell).
change(memory(state_frame u)a=memory en a);now rewrite Entry.
Qed.
End Qz2e8c.

Module Qz2e8d.
Import Qz8f2.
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
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qz2a82 Qzce1 Qzce0 Qz2a73 Qzfda Qzfdf Qz4a.
Import Qz2a84 Qz2a83 Qzcdb Qzcee Qzd14 Qz1d81 Qz874 Qz873 Qz679 Qz8f Qz600.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz2a87 Qzaa1.


Import Qz2a89.

Import Qz8d8 Qz66f Qz672.
Import Qzefe Qze97 Qze98 Qz8d6 Qz8d5.
Import Qz2a88 Qze99 Qz675.
Import Qz2e8c Qz2a8a.

(* System block lookups whose reusable read table is also apart from the gap gb..gb+gn. *)
Definition system_block_lookup_ownership_gap {F}(sys:state 64 F) lower bo (gb:word 64)(gn:N):=forall st last rv target owner tab stop,
reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
lower<=clock last ->has_word st(strlit "addr")target ->code_row_at st owner tab stop ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals st) ->
heap_ptr_at sys owner ->block_prefix_frame sys st owner ->
forall en,reached block_lookup_tail st record_read en ->state_frame en=state_frame st ->
has_word en(strlit "addr")target ->reusable_read_record_gap en bo owner tab gb gn.

Lemma ownership_gap_base {F}(sys:state 64 F) lower bo gb gn:
system_block_lookup_ownership_gap sys lower bo gb gn ->system_block_lookup_ownership sys lower bo.
Proof.
intros Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
right;right;exact(reusable_read_record_gap_base _ _ _ _ _ _ (Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key)).
Qed.

(* The entry read table with the extra gap apartness of its table. *)
Definition entry_system_read_table_gap {F}(s:state 64 F) cap bo (gb:word 64)(gn:N):=exists bs r,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 (table_address r) /\
88<=w2n bs /\w2n bs+80<=w2n cap /\88<=w2n bo /\
reusable_instance_ready s cap r /\Qzc08.table_stride r=24 /\
(let ar:=table_arrays_at r in table_outside_segment bo 72 (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qzc08.table_stride r)) /\
88<=w2n gb /\24<=gn /\w2n gb+gn<=w2n bo /\
let ar:=table_arrays_at r in table_outside_segment gb gn (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qzc08.table_stride r).

Theorem entry_system_read_to_reusable_gap {F}(s en:state 64 F) bo owner tab (stop:word 64) gb gn:
entry_system_read_table_gap s owner bo gb gn ->block_prefix_frame s en owner ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->w2n tab+88<=w2n stop ->
allocated_through(w2n stop)(globals en) ->reusable_read_record_gap en bo owner tab gb gn.
Proof.
intros(bs & r & Bs & Slot & BL & BH & BoL & (Low & Width & Wide & Content) & Stride & Outside & GLo & GW & GHi & GOut)
(G & Dom & Byte & Cells) Old Gap Tab (hp & H & Bound & Cap).
pose proof(reusable_table_contents_segments s owner (table_address r) (table_bytes r) (Qzc08.table_stride r) (table_arrays_at r) Content Low Wide)as Bounds.
assert(R:reusable_instance_ready en hp r).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s en owner hp (table_address r) (table_bytes r) (Qzc08.table_stride r) 3 (table_arrays_at r) Content ltac:(lia) Width Stride Dom Byte).
intros b n a Seg [L Hi];destruct(Bounds b n Seg)as(Lb & _ & End);apply Cells;lia. }
assert(Loaded:leaf_table_slot en bs 72 (table_address r)).
{ destruct Slot as(D & Val);split;[now rewrite Dom|unfold gas_cell;rewrite Cells;[exact Val|rewrite frame_slot_offset by(pose proof(w2n_lt owner);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt owner);lia);lia]]. }
exists bs,hp,r;split;[now rewrite G|split;[exact Loaded|split;[exact H|split;[exact Cap|split;[exact R|split;[exact Stride|split;[exact GW|]]]]]]].
intros base bytes Region;destruct Region as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat first [exact Outside|exact GOut|split;[lia|]].
all:unfold table_outside_segment;repeat split;right;apply N.le_trans with(w2n owner);try lia.
all:apply Bounds;unfold array_segments,table_segment;auto 8.
Qed.

Lemma entry_table_system_ownership_gap {F}(sys:state 64 F) lower bo gb gn:
(forall owner,heap_ptr_at sys owner ->entry_system_read_table_gap sys owner bo gb gn) ->
system_block_lookup_ownership_gap sys lower bo gb gn.
Proof.
intros Entry st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
apply(entry_system_read_to_reusable_gap sys en bo owner tab stop gb gn (Entry owner H));try assumption.
- change(block_prefix_frame sys(state_frame en)owner);now rewrite Frame.
- exact(proj1(proj2(proj2 Row))).
- change(allocated_through(w2n stop)(globals(state_frame en)));now rewrite Frame.
Qed.
End Qz2e8d.

Module Qz2e8e.
Import Qz8f2.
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
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qz2a82 Qzce1 Qzce0 Qz2a73 Qzfda Qzfdf Qz4a.
Import Qz2a84 Qz2a83 Qzcdb Qzcee Qzd14 Qz1d81 Qz874 Qz873 Qz679 Qz8f Qz600.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qzaa1.





Import Qzefe Qze97 Qze98 Qz8d6.
Import Qze99 Qz675.
Import Qz2e8c Qz2a8a.

Import Qz2e8d Qz2a89.
Import Qz2a84 Qzd14 Qzcee Qz2a87.
Import Qz8e9.
Import Qzcdc.
Import Qz8d8 Qz66f Qz672 Qz8d5 Qz2a88.

(* The beneficiary word x in the environment gap survives one system body run, on the same decomposition as bo+off. *)
Theorem matched_code_row_continuation_x input ctxt s0 k sys result fin lower bo off target ret owner tab stop (x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals result) ->
code_row_at result owner tab stop ->system_code_continuation sys result fin target ret ->
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->w2n x+8<=w2n bo ->
exists ready last,reached body sys system_ext_tail ready /\evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\memory ready(bo+n2w off)%w=memory result(bo+n2w off)%w /\memory ready x=memory result x.
Proof.
intros D start Sys U P Time Run Name Small Old Gap (hp & H & Bound & Cap) Row
(lookup & codefin & cv & At & Code & Key & Done & Keep) XBuf XBo.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as C.
assert(G:FLOOKUP(globals lookup)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C (eq_refl:keeps_key(strlit "bo")outside_block_callers body=true) At));exact Name).
pose proof(reached_return_time _ _ _ _ At)as End;rewrite Run,Code in End;cbn[snd]in End.
destruct(system_lookup_workspaces _ start sys lookup lower bo (proj2(proj2 lookup_workspace_sites)) M (declaration_base _ _ _ D) U P Sys At ltac:(pose proof(evaluate_clock _ _ _ _ Code);lia) G)
as(_ & Front & buf & nib & Klo & Nlo & Live).
destruct(Keep hp H Cap)as(next & New & Sizes & Ts & Dom & _ & Cells).
pose proof(proj1(proj2(proj2 Row)))as Fit.
assert(Look:code_row_at lookup owner tab stop).
{ apply(code_row_frame_cells result lookup owner tab stop Row Ts Dom);unfold gas_cell.
- apply Cells;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros n Sm;apply Cells;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
set(a:=(bo+n2w off)%w);assert(Pos:w2n a=w2n bo+off)by(unfold a;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
pose proof(code_lookup_prior_word lookup codefin next owner tab stop buf cv a (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)
New (proj2 Sizes) Look ltac:(lia) Gap ltac:(lia) (proj1(Live _ _ (reached_root _ _))) ltac:(lia) ltac:(lia) ltac:(lia) Code)as W.
pose proof(XBuf _ _ _ At (proj1(Live _ _ (reached_root _ _))))as XB.
pose proof(code_lookup_prior_word lookup codefin next owner tab stop buf cv x (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)
New (proj2 Sizes) Look ltac:(lia) Gap ltac:(lia) (proj1(Live _ _ (reached_root _ _))) ltac:(lia) ltac:(lia) ltac:(lia) Code)as WX.
destruct Done as(ready & finish & Visit & Eq & Tail & Frame & Clock);exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- change(memory(state_frame ready)a=memory result a);rewrite Eq;change(memory codefin a=memory result a);rewrite W;apply Cells;lia.
- change(memory(state_frame ready)x=memory result x);rewrite Eq;change(memory codefin x=memory result x);rewrite WX;apply Cells;lia.
Qed.

Theorem block_lookup_x_word input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn (x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body sys ->reached body sys block_lookup_tail st ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals st) ->
code_row_at st owner tab stop ->has_word st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
(forall en,reached block_lookup_tail st record_read en ->state_frame en=state_frame st ->
has_word en(strlit "addr")target ->reusable_read_record_gap en bo owner tab gb gn) ->
contained_word gb gn x ->w2n x+8<=w2n bo ->w2n sponge_frontier<=w2n x ->
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n x) ->
memory last x=memory st x.
Proof.
intros D start Sys At U P Time Name Old Gap Credit Row Addr Run Own XGap XBo XSp XNib.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)as Ms.
destruct(block_lookup_frame_reached_read _ st st last target rv (reached_root _ _) (proj1 Ms) Addr Run)
as[Eq|(en & fin & before & done_ & val & MarkAt & Entry & Key & Mark & Next & _ & ReadAt & Read & Exit)].
- change(memory(state_frame last)x=memory st x);now rewrite Eq.
- pose proof(path_mapped _ _ _ _ Ms MarkAt)as Me.
pose proof(proj1(proj2(proj2 Row)))as Fit.
pose proof(reusable_read_preserves_gap_word en fin bo owner tab gb gn val x Me (Own en MarkAt Entry Key) XGap Mark)as W.
assert(Ce:allocated_through(w2n stop)(globals en))by(change(allocated_through(w2n stop)(globals(state_frame en)));now rewrite Entry).
pose proof(mark_heap_credit (w2n stop) _ (proj2 mark_heap_checks) en fin _ Me Ce Mark Logic.I)as Cf.
assert(Cb:allocated_through(w2n stop)(globals before))by(change(allocated_through(w2n stop)(globals(state_frame before)));now rewrite Next).
destruct Cb as(hp & H & Bound & Cap).
pose proof(Qze3.reached_trans _ _ _ _ _ _ At ReadAt)as Here.
pose proof(reached_return_time _ _ _ _ Here)as End;rewrite Read in End;cbn[snd]in End.
assert(G:FLOOKUP(globals before)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1(path_mapped _ _ _ _ M Sys)) (eq_refl:keeps_key(strlit "bo")outside_block_callers body=true) Here));exact Name).
destruct(system_lookup_workspaces after_block_read start sys before lower bo (proj1(proj2 lookup_workspace_sites)) M (declaration_base _ _ _ D) U P Sys Here ltac:(pose proof(evaluate_clock _ _ _ _ Read);lia) G)
as(_ & Front & buf & nib & Klo & Nlo & Live).
pose proof(XNib _ _ _ Here (proj1(proj2(Live _ _ (reached_root _ _)))))as XN.
pose proof(initialized_witness_word input ctxt s0 k before done_ hp nib x lower rv D (Qze3.reached_trans _ _ _ _ _ _ Sys Here) H Cap ltac:(lia)
(proj1(proj2(Live _ _ (reached_root _ _)))) ltac:(lia) ltac:(lia) U P Read ltac:(lia))as Witness.
change(memory(state_frame last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x).
rewrite(witness_word_kept before done_ x rv (path_code _ _ (proj1 Ms) _ _ ReadAt) Witness Read).
change(memory(state_frame before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite W.
change(memory(state_frame en)x=memory st x);now rewrite Entry.
Qed.

Theorem system_code_from_block_read_x input ctxt s0 k sys fin lower bo off ret gb gn (x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->system_block_lookup_ownership_gap sys lower bo gb gn ->
contained_word gb gn x ->88<=w2n x ->w2n x+8<=w2n bo ->w2n sponge_frontier<=w2n x ->
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n x) ->
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->
exists ready last,reached body sys system_ext_tail ready /\evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\memory ready(bo+n2w off)%w=memory sys(bo+n2w off)%w /\memory ready x=memory sys x.
Proof.
intros D start Sys U P Time Run Name Small OwnG XGap X88 XBo XSp XNib XBuf.
pose proof(ownership_gap_base sys lower bo gb gn OwnG)as Own.
destruct(system_two_marks_with_code_row input ctxt s0 k sys fin lower bo off ret D Sys U P Time Run Name Small)
as(st & last & rv & target & At & Read & Cut & Addr & Fresh & (owner & tab & stop & Row & Old & Gap & Credit & Base & Prefix) & result & Exit & Carry).
destruct(matched_block_lookup_code_row input ctxt s0 k sys st last lower bo off target owner tab stop rv D Sys At U P ltac:(rewrite Run;exact Time) Name Small Old Gap Credit Row Addr Read
(Own st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix))as(Rlast & Word).
pose proof(block_lookup_x_word input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn x D Sys At U P ltac:(rewrite Run;exact Time) Name Old Gap Credit Row Addr Read
(OwnG st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix) XGap XBo XSp XNib)as WordX.
assert(PreX:memory st x=memory sys x)by(apply(proj2(proj2(proj2 Prefix)));lia).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(returning_marked_heap_floor block_lookup_tail st last (w2n stop) rv (path_code _ _ (path_code _ _ (proj1 M) _ _ Sys) _ _ At) eq_refl eq_refl eq_refl Credit Read)as Limit.
assert(R:code_row_at result owner tab stop)by(change(code_row_at(state_frame result)owner tab stop);now rewrite Exit).
assert(Cr:allocated_through(w2n stop)(globals result))by(change(allocated_through(w2n stop)(globals(state_frame result)));now rewrite Exit).
destruct(matched_code_row_continuation_x input ctxt s0 k sys result fin lower bo off target ret owner tab stop x D Sys U P Time Run Name Small Old Gap Cr R Carry XBuf XBo)
as(ready & finish & Visit & Tail & Frame & Clock & End & EndX).
exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- rewrite End;change(memory(state_frame result)(bo+n2w off)%w=memory sys(bo+n2w off)%w);rewrite Exit;exact(eq_trans Word Fresh).
- rewrite EndX;change(memory(state_frame result)x=memory sys x);rewrite Exit;exact(eq_trans WordX PreX).
Qed.
End Qz2e8e.

Module Qz2e8f.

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

Import Qz1e Qz5d5 Qz17c Qz81 Qze1 Qz3 Qz5 Qz23 Qz450 Qz18 Qz1da Qz8b1 Qze3 Qz54.

Import Qz60b.

Import Qz173 Qz18 Qz2ac.


Import Qz31b.

Import Qz1.

Import Qz8b1 Qz18 Qz1e Qze1 Qz81 Qz54 Qz5 Qz3 Qze3.

Import Qz17c.

Import Qz5d5 Qz1ecd Qz173 Qz54.



Import Qz3 Qz5d5 Qz1ecd Qze1 Qz81 Qz54 Qz5 Qz1e.

Import Qz60b Qz18b3 Qz18 Qz23 Qz2ac.


Import Base.
Import SourceSemantics.

Import Qz3 Qz1 Qz44f Qz23 Qz18 Qz2ac Qz5d5 Qze1 Qz81 Qze3 Qz5 Qz1e Qz8f2 Qz6ac Qz173.

Import Qz8b1.
Import Parameters.
Import extra.

Import Qz54.

Import Qz1ecd Qz60b Qz18b3.

Import Qze3 Qz17c Qz8b1 Qz450.



Import Qz1fe6.

Import Qz17c Qz81 Qze1 Qze3 Qz1e Qz54 Qz5 Qz3 Qz5d5 Qz60b.

Import Qz54.


Import Qz1e Qze1 Qz81 Qze3 Qz8b1 Qz5 Qz3 Qz18.


Import Qz1e Qz81 Qze1 Qz5 Qz3 Qze3 Qz17c.



Import list.

Import Qz17c Qz1e Qz81 Qze1 Qz5 Qz3 Qze3.



Import Qz1f3e.


Import Qz18b3.


Import Qz1e Qz3 Qz5 Qz18 Qz8b1 Qz1da Qz81 Qze1 Qze3 Qz54 Qz1c6 Qz173 Qz1.


Import Qz2ac.

Import Qze97.






Import Qz5d5.

Import Qz18b3 Qz1959 Qz60b Qz23 Qz450 Qz31b.


Import Qz1959 Qz18b3 Qz1e Qz5d5 Qz23 Qz450 Qz18 Qz3 Qz5.

Import Qz3 Qz5 Qz1 Qz8b1 Qz1da Qz81 Qz54.

Import Qz18 Qz17c Qz159 Qze3.



Import Qz173 Qz2ac Qze1.










Import Qz5d5 Qz1e Qze1 Qz450 Qz23.


Import Qz60b Qz1959 Qz8ad.





Import Qz31b.




Import Qz1ff3 Qz1f3e Qz1ff4.

Import Qz18b3 Qz5d5.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.

Import Qz1fc3 Qz1fbc Qz1ecd Qz60b Qz1fcd Qz1959 Qz1f7 Qz1f0 Qz1f1 Qz1e Qz208 Qz19fb Qz1454 Qzcb8 Qz8ad Qz450 Qz23 Qz18 Qz3 Qz5 Qz81.


Import Qz1fe6 Qze3.


Import Qz18b3 Qz1e Qz18 Qz3 Qz5 Qz81 Qz450 Qz23 Qz1 Qze3 Qz54 Qz5d5 Qz1da Qze1 Qz17c.

Import Qz8b1 Qz1da.

Import Qz1f3e.

Import Relations.

Import Qz5d5 Qz31b Qz1 Qz8b1 Qze3 Qz2ac Qz1da.
Import Qz1ff3.

Import Qz60b.
Import panSem.

Import Qz54.

Import lemmas.

Import Qz3 Qz5 Qz1 Qz18.
Import asm.









Import alignment.




Import Qz81.

Import Qz54.

Import Qz8b1.

Import Qze3 Qze1 Qz2ac.


Import Qz17c.

Import Qz2ac.

Import Qz17c.






Import Qz5d5.

Import Qz3 Qz5.

Import Qz1 Qz18.


Import Qz81.

Import Qz173.


Import Qze1 Qz2ac Qze3 Qz23 Qz1e Qz81.


Import Qz159.

Import Qz17c Qzc08.





Import Qz54.










Import Qz1959.



Import Qz1959.
Import finite_map alist.
Import Qz5 Qz3 Qz81 Qze1 Qz1.






Import Qz1e.




Import Qz173.


Import Qz18.





Import Qze3.

Import Qz2ac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.

Import Qz208 Qz1e Qz3 Qz18 Qz81.

Import Qz1c2 Qz5.





Import Qz173.


Import Qz81.






Import Qz60b.



Import Qz5 Qz3 Qz81 Qze1 Qz1.

Import Qze3 Qz31b.

Import Qz5 Qz1.

Import Qz18.
Import Qz3.


Import Qz81.


Import alist.
Import panProps.
















Import Qz44f Qz1e Qz23 Qz450.


Import Qz31b.

Import Qze3 Qz17c.

Import Qz31b.

Import Qze1.

Import Qz5d5.


Import Qz3 Qz5 Qz1.







Import Qz18.


Import Qz5 Qz3 Qz81 Qze1.



Import Qz1e Qzcc1 Qzcb8.


Import Qz1da.


Import Qz3 Qz1 Qz5 Qz18.





Import Qz54.



Import Qz81 Qze3.


Import Qz5d5.



Import Qz1959.









Import Qz159.





















Import Qz8b1 Qz81 Qze1 Qz5 Qz3 Qz18 Qz17c Qz1454 Qze3.


Import Qz2ac Qz5 Qz3 Qz54 Qze3 Qz1e Qz18 Qz81.

Import Qz2ac Qze3 Qze1.

Import Qz8b1 Qz1 Qz5 Qz3 Qz81 Qze1 Qz2ac Qz18 Qz17c Qz159 Qz54.


Import Qz17c Qz81.

Import Qze3.

Import Qz3 Qz5 Qz1 Qz8b1 Qz1da Qz81 Qz54.


Import Qz17c Qz173 Qz1c6.

Import Qze3.

Import Qz17c.


Import Qz159.

Import Qz2ac.







Import Qz8b1 Qz18 Qz159 Qz5 Qz3 Qz81 Qz1.
Import Qz2ac Qze3.

Import Qz8b1 Qz18 Qz159 Qz5 Qz3 Qz81 Qz1 Qz2ac Qze3 Qz54 Qz17c.




Import Qz3 Qz5 Qz1.

Import Qz8b1 Qz1da Qz81 Qz54.

Import Qz18 Qz17c Qz159 Qze3.


Import Qz173 Qz2ac Qze1.








Import Qz1c6.

Import Qz1e.



Import Qz44f.

Import Qz23 Qz31b Qz6ad.

Import Qz8e9.

Import Qz5d5.

Import Qze97.






Import Qz450.


Import Qzd5d Qz8f2.

Import Qzcca Qz6ac.


Import Qzd60 Qz670.

Import Qz6aa Qzc08.







Import Qz1c2 Qzcb8.

Import Qzd57 Qzcc1 Qzcc3 Qzcc2 Qzd4f.




Import words alignment.




















Import Parameters SourceSemantics.
Import option.




Import Qz6ad.

Import Qz8e8.











Import ZArith.










Import Qz159.

Import Classical.


Import Qz5 Qz18 Qz81 Qz1 Qze97.

Import Qz6aa.

Import Qz6ac Qz44f.


Import Qz6aa Qz6ac.

Import Qz5 Qz6ac.

Import Qzc08 Qz670 Qz54.


Import Qz2ac.

Import Qz54.

Import Qzc08 Qzd5d Qze97.



Import Qz17c Qze97.

Import Qz6ad Qz17c Qz18 Qz1c6.

Import Qzd60.

Import Qz670.








Import Qzd60.














Import Qz18.

Import Qz159.


Import Qze1.



Import Qz17c.


Import Qz3 Qz5 Qz1 Qz8b1 Qz173 Qz18 Qz17c.







Import Qz173 Qz1c6 Qz17c.



Import Qz1 Qz8b1 Qz81 Qz18 Qz3 Qz5 Qze3 Qz2ac Qz17c.













Import Qz17c.


Import Qz8ad Qz23 Qz450 Qz5d5.





Import Qz159.



Import Qz1e Qz81 Qze1 Qz2ac Qz18 Qz5 Qz3 Qz1 Qz54 Qz8b1 Qz23 Qz17c Qze3 Qz1da.

Import Qz8b1.
Import Qz5d5.



Import Qz54 Qz81 Qz5 Qz1e Qz3 Qze1.



Import Qz3 Qz5 Qze3 Qz81.



Import Qze1.

Import Qz18.




Import Qz31b Qz5d5.

Import Qz44f Qz81.

Import Qz17c Qz54 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz173 Qz1 Qz2ac.



Import Qz8b1.








Import Qz8b1 Qz18 Qz159 Qz5 Qz3 Qz81 Qz1 Qz2ac Qze3.

Import Qzc08.

Import Qz54.

Import Qz1da Qz23 Qz8ad Qz1959 Qz1e.

Import Qz159 Qz450.


Import Qz8ad.

Import Qz1e Qz5d5 Qz81 Qze1 Qze3 Qz23 Qz450 Qz54 Qz18 Qz2ac Qz5 Qz3 Qz1da Qz31b Qz1 Qz8b1 Qz17c.


Import Qz1959.


Import Qz18.





Import Qz18.

Import Qz3 Qz5 Qz1 Qz18.

Import Qz54.




Import Qz5 Qz3 Qz1 Qz54.

Import Qz81 Qz18.




Import Qz81 Qz18.



Import Qz18.

Import Qz54.


Import Qz1da Qze1 Qz1e.
Import Qz23 Qz173.

Import Qz17c.

Import Qz60b.






Import Qz159.











Import Qz173.






Import Qz450.


Import Qz3 Qz5 Qz1 Qz54.







Import Qz18.

Import Qz81.




Import Qz159 Qz1 Qz670 Qz5 Qz3 Qz18.


Import Qz18 Qz54.

Import Qz2ac.
Import SourceAllocation.




Import Qz670.









Import Qz670 Qz159.

Import Qz8b1.




Import Qz6aa Qze97.





Import Qz18.

Import Qz2ac Qze3.

Import Qz54.




Import Qz1c6.





Import Qz8b1.










Import Qz173 Qz1 Qz81 Qz3 Qz5 Qz18 Qz54 Qze3.


Import Qz206a.








Import Qz17c.


Import Qz54.



Import Qz54.



Import Qz159.


Import Qz1959.




Import Qz31b.



Import Qz3 Qz18 Qz5 Qz8b1 Qz81 Qz1.









Import Qz31b.


Import Qz5 Qz3 Qz81 Qz17c Qz8b1 Qze3 Qz18 Qz2ac.

Import Qz18.

Import Qz1959 Qz8b1.



Import Qz159.





Import Qz18 Qz670 Qz159.

Import Qz1959.

Import Qz670.







Import Qz1c6.



Import Qz1959 Qz5d5 Qz1e Qze3 Qz23 Qz18.


Import Qz31b.






Import Qz1959.







Import Qz8f2.








Import Qz54.




Import Qz54.



Import Qz17c.




















Import Qz1c6.



Import Qz3 Qz18.

Import Qz5 Qz81.










Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz159 Qz54 Qz1 Qz670.



Import Qz1c6.

Import Qz17c.


Import Qz670.

Import Qz173 Qze1 Qz2ac.





Import Qz8f2.

Import Qzd5d.


Import Qze97.

Import Qzc08 Qzd60.






Import Qz6aa.




Import Qz6aa Qzd5d Qze97 Qz670 Qzc08 Qz159 Qzd60.

Import Qz17c Qz450 Qz44f Qz23 Qz31b Qz18 Qz8e9 Qz5d5 Qze1 Qz81 Qze97 Qz5 Qz1e Qz159.
Import Qz670.

Import Qz3 Qz17c Qz6ad Qz8e9 Qze1 Qz81 Qz8e8 Qz5 Qz1e.


Import Qz6aa.

Import Qzd5d Qz8f2.


Import Qz5d5.

Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz1 Qz6ac.

Import Qz6ad Qz1e Qz173 Qz18.

Import Qze3 Qz1e Qz159.

Import Qz2ac Qz23 Qz6aa Qz1e.



Import Qz450 Qz1 Qz44f.

Import Qz2ac Qz173.

Import Qz44f.



Import Qz44f.


Import Qz31b.

Import Qz1c6.


Import Qz17c.

Import Qz1c2.

Import Qzcb8.



Import Qzd57 Qzcc1 Qzcc3 Qzcc2 Qz54.

Import Qz8f2.

Import Qzc08 Qzcca Qzd4f.


Import Qzd60.



Import Qz670 Qze97.

Import Ast HostMemory.

Import Qz1c6 Qz3 Qz1 Qz450 Qz44f Qz23 Qz18 Qz2ac Qz54 Qz81 Qze3 Qze97 Qz5 Qz1e Qz159 Qz173.


Import Qzc08 Qz670 Qz8b1.

Import Qz6aa Qzd60 Qze97.





Import Qz6aa.

Import Qz6aa Qz3 Qz1 Qz18 Qz54 Qze97 Qz5 Qz670 Qzc08 Qz159 Qzd60.


Import Qz1c6 Qz3 Qz1 Qz18 Qz2ac Qz81 Qz54 Qze97 Qz5.


Import Qz670.

Import Qzd5d.

Import Qzd60.


Import Qzd60.



Import Qze97.




Import Qz8e9.



Import Qzcca.




Import Qze97 Qz8f2.








Import Qz5 Qz3 Qz6aa Qze97 Qzc08 Qz670 Qz159.





Import Qz5 Qz3 Qz1 Qz18 Qz159.

Import Qz81 Qze1 Qz5d5 Qz1e.


Import Qze3 Qz159.

Import Qz54.








Import Qz670.







Import Qz1c6 Qz17c.


Import Qz6aa.


Import Qz2ac.

Import Qz6ad Qz44f Qz2ac.




Import Qz8e8 Qz8e9.






Import Qz670.

Import Qze97.




Import Qz5 Qz3 Qz159 Qz18 Qz1 Qz173.

Import Qz1c6.

Import Qz17c.


Import Qze1 Qz1e Qz450 Qz81 Qz18 Qz54.

Import Qz81 Qz54 Qz1.

Import Qz5 Qz3.

Import Qz1da.

Import Qz3 Qz18 Qz5.


Import Qz5 Qz81 Qze1.

Import Qz17c.

Import Qz31b.


Import Qze3 Qz159.

Import Qz44f.

Import Qz173.








Import Qz2ac Qze3.


Import Qz17c.






Import Qz450 Qz23.
















Import Qz5 Qz3 Qz1 Qz18 Qz8b1.



Import Qz81 Qze1 Qz2ac.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz208.

Import Qz19fb Qz1454 Qzcb8.






Import Qz23 Qz450 Qz18.








Import Qz3 Qz5 Qz81 Qz1 Qz8b1 Qz18.






Import Qz670.

Import Qz670 Qzd60 Qze97 Qz8f2.


Import Qz670.







Import Qz159.



Import Qz5 Qz3 Qz1.

Import Qz18.

Import Qz159 Qze97 Qzc08.


Import Qz670.

Import Qz3 Qz1 Qzd57 Qz18 Qz2ac Qzd5d Qz54 Qz81 Qze97 Qz5 Qz670 Qz159.

Import Qz6aa Qzd60.


Import Qz670 Qze97.


Import Qz159.




Import Qz159.

Import Qz1 Qz5 Qz3.

Import Qz18 Qz81.

Import Qz18 Qz17c.




Import Qz159.

Import Qz3 Qz1 Qz5 Qz18.

Import Qz159 Qz5 Qz3.









Import Qz54.




Import Qz670.






Import Qzc08 Qze97.







Import Qz670.









Import Qz23 Qz450 Qz17c.





Import Qz18 Qz1e Qz5 Qz3 Qz23 Qz450 Qz81 Qz159.

Import Qz2ac Qze3 Qz54 Qz173 Qz1 Qz17c Qz8b1 Qze1 Qzc08.


Import Qz670.





Import Qz2ac.



Import Qze3 Qz5d5 Qz450 Qz8ad.




Import Qz18b3.


Import Qz1959 Qz60b.



Import Qzd5d Qzd57 Qzd4f.

Import Qz5d5 Qz5 Qz3.

Import Qz81 Qze1 Qz17c.

Import Qz1 Qz6ac Qz6ad.

Import Qz1e Qz18 Qz173 Qze3.

Import Qz159.

Import Qz2ac Qz23 Qz6aa.

Import Qz450 Qz44f.



Import Qz31b.

Import Qz1c6.

Import Qz1c2 Qzcb8.

Import Qzd57.

Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc08 Qzcca.

Import Qzd4f Qz670.

Import Qzd5d Qzd60.

Import Qz8e9.



Import Qze97.
































Import Qz1da.



Import Qze1 Qze3.






Import Qz450.

Import Qz1959.



Import Qz8b1.








Import Qz6aa Qz54 Qze97 Qz670 Qzc08 Qz159 Qzd60.




Import Qz23 Qz1e.

Import Qz44f Qz5d5.








Import Qzc08 Qz670 Qz8b1.

Import Qz1c6.





Import Qz8f2.







Import Qze97 Qz17c.






Import Qz5.

Import Qz81.

Import Qz81 Qz5.



Import Qze3.







Import Qz5 Qz3 Qz18.


Import Qz5d5 Qz450.

Import Qz5 Qz81 Qze1.


Import Qz5 Qz3 Qz81.

Import Qz54.


Import Qz1.


Import Qz2ac.

Import Qze97.

Import Qz670 Qze97.



Import Qz8b1.


Import Qz81.


Import Qz18.



Import Qz5 Qz3 Qz81 Qze1.

Import Qz1.


Import Qz5 Qz18 Qz81 Qz1e Qze3 Qz159 Qze1.

Import Qz3 Qz1.

Import Qz173.



Import Qz81.







Import Qz54.


Import Qz5 Qz18.

Import Qzd5d.


Import Qze97 Qz159.

Import Qz670.




Import Qz8b1.




Import Qz450 Qz23.


Import Qz54 Qz5 Qz3 Qz81 Qze1 Qz1da Qz1e Qz173.


Import Qz31b Qz1da Qze1 Qz81 Qz5 Qz1e.

Import Qz207e Qz207a Qz2079 Qz2078.

Import Qz1da.
Import Qz5 Qz3 Qz81 Qz1.

Import Qz1e Qz18.

Import Qz2ac Qz23.

Import Qz44f.












Import Qz8ad.



Import Qz17c Qz31b Qze1.

Import Qz159.


Import Qz8b1.


Import Qz1e Qz23 Qz18 Qz2ac Qz1da Qz3 Qz5 Qz54 Qz8ad Qz81 Qz450 Qz1c6.

Import Qz1fe6 Qz18b3.



Import Qz1da.
Import Qz8f2.

Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz1 Qz6ac.

Import Qz6ad Qz1e Qz173 Qz18.

Import Qze3 Qz159.

Import Qz2ac Qz23 Qz6aa.

Import Qz450 Qz44f.






Import Qz1c2.


Import Qz670.










Import Qz8b1.



Import Qz1393.












Import Qzcca.




Import Qz2ac Qz8b1.








Import Qzd5d.


Import Qzd5d.


Import Qzc08 Qz159.



Import Qze97.



Import Qz8b1.


Import Qzd5d.

Import Qzd5d Qz670.



Import Qz8e9.

















Import Qzc08 Qzd60.






Import Qz1da.



Import Qz8b1.

























Import Qz60b.





































Import Qz1e Qz18.

Import Qz5 Qz3 Qz81 Qz1da Qz1e.

Import Qz1.

Import Qz23 Qz18 Qz2ac Qz8ad.


Import Qz5 Qz81 Qz1da Qz1e.


Import Qze1.


















Import Qze3.


Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz1.

Import Qz1e Qz18.

Import Qze3 Qz159.

Import Qz2ac Qz23 Qz6aa.


Import Qz450 Qz44f.
Import Qz31b.

Import Qzcb8.
Import Qzcc1 Qzcc3 Qz54.

Import Qzc08 Qzcca.


Import Qzd5d.
























Import Qzcc3 Qz31b.





Import Qzd5d.



Import Qzd5d.


Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz1.

Import Qz6ad Qz1e Qz18.
Import Qz2ac.

Import Qz44f.
Import Qzcc1 Qzcc3 Qzcc2.


Import Qz1393.




Import Qz5 Qz3 Qz81 Qze1 Qz1da Qz1e Qz173.

Import Qze1 Qz1.



Import Qz31b.

Import Qz1e.


Import Qz31b.


Import Qz207e.

Import Qz1da Qz17c Qz5d5 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz159 Qz23 Qz1.

Import Qz450.

Import Qze3 Qz31b.



Import Qzc08 Qze97.

Import Qz31b Qz8b1.



Import Qze3 Qz1fe6.

Import Qz450.


Import Qze97.



Import Qz2d05.

Import Qz8b1 Qz54 Qze3 Qz1 Qz17c Qz81 Qze1 Qz2ac Qz18 Qz1e Qz5 Qz3 Qz173.

Import Qz159 Qz140e Qz670.

Import Qz8b1.


Import Qz1 Qz17c Qz81 Qze1 Qz2ac Qz18 Qz1e Qz5 Qz3 Qz173.

Import Qz8b1 Qz23 Qz450 Qze3 Qz31b Qz5d5.

Import Qz1da Qz18b3 Qz81 Qz450.





Import Qze3.

Import Qz6ac Qz23 Qz450.


Import Qz8b1.





Import Qz5d5.


Import Qz31b Qz1c6 Qze3.

Import Qz159 Qz8b1.




Import Qz17c Qz5 Qz18 Qz1e Qze3 Qz81 Qz1.



Import Qze97 Qz18 Qzc08 Qz159 Qz1 Qz54 Qz81 Qz5 Qz3 Qz8b1.


Import Qz18.


Import Qz54.






Import Qz5 Qz3 Qz17c.




Import Qz450 Qze97 Qz140e Qz670 Qz159 Qz8b1 Qze3 Qz54 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz1da Qz1 Qz23 Qz5d5 Qz17c.



Import Qz44f Qz8f2 Qz8b1 Qz173.



Import Qz2ac Qz18 Qz1e Qze1 Qz81 Qze3.

Import Qz5 Qz3 Qz173.



Import Qzc08 Qz670 Qz159 Qzd5d Qzd60 Qz6aa Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz3 Qz5 Qz17c.


Import Qze97.

Import Qz140e.

Import Qz17c Qz54.




Import Qz1c6.








Import Qz18.


Import Qz17c.

Import Qz2ac.

Import Qz1e Qz81 Qze1 Qz18 Qz2ac Qz3 Qz5.

Import Qze3 Qz1 Qz173 Qz17c.

Import Qz8b1.

Import Qz17c.


Import Qz17c.

Import Qzc08 Qz670.

Import Qz159.




Import Qzc08 Qz670 Qz1 Qz1c6 Qz159 Qz18 Qz81 Qz5 Qz3.

Import Qz5 Qz3 Qz159 Qz18 Qz54 Qz81 Qzc08 Qz670 Qz1c6 Qz1.



Import Qze97.

Import Qz670 Qzc08 Qz159.

Import Qzd60.


Import Qz1623 Qz3 Qz17c Qz1 Qz1393 Qz44f Qz31b Qz18 Qz2ac Qz81 Qze3 Qz5 Qz670 Qzc08 Qz159 Qz173 Qz1615.

Import Qze97 Qzc08 Qz54 Qz670.



Import Qze97.





Import Qzc08 Qz670 Qz17c Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qz1 Qz159 Qz2ac Qze3.

Import Qze97.



Import Qzc08 Qze97 Qz670 Qz159 Qz81 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1.











Import pan_commonProps.

Import Qz8f2 Qz1393 Qzd57 Qz44f.

Import Qzc08 Qzd5d Qz10e0 Qz670 Qz159.

Import Qze97.

Import Qzd60 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81.

Import Qz6aa Qzd60.









Import Qze97 Qzd60 Qz159 Qz670 Qzc08 Qz1.

Import Qzd5d.

Import Qz6aa.



Import Qz1e Qz17c Qz173 Qz81 Qzc08.


Import Qz6aa.


Import Qzc08.

Import Qze97.





Import Qze97.


Import Qze3 Qz2ac Qz173 Qz17c.



Import Qz2d0f.

Import Qz17c.



Import Qz140e Qz670 Qz159.




Import Qz81.

Import Qz2ac.

Import Qz17c Qz1e Qz1 Qz54 Qz18 Qz23 Qze1.

Import Qz5 Qz3 Qz173 Qz1c6 Qz159 Qze3 Qz81.


Import Qz18 Qz159.

Import Qz1c6.






Import Qz81 Qz54.






Import Qze3 Qz17c.

Import Qz670.









Import Qz17c.








Import Qz6aa Qz670 Qzc08 Qze97 Qz159 Qzd60.




Import Qz44f.








Import Qzc08.

Import Qzc08.


Import Qz159 Qz1e Qze3 Qze1 Qz81 Qz1 Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.


Import Qzc08 Qz670.

Import Qz54.

Import Qz17c.



Import Qz44f.


Import Qz1e Qz81 Qze1 Qz5 Qz3 Qz1 Qz2ac Qz173.

Import Qz18 Qz1e.

Import Qze3.







Import Qz5 Qz3 Qz81 Qze1 Qze3 Qz2ac Qz18 Qz1e Qz173 Qz159 Qz1.

Import Qz18.


Import Qz1e Qz44f Qz23.





Import Qzc08 Qz670 Qz1 Qz1c6 Qz159 Qz18 Qz81 Qz5 Qz3.

Import Qze97 Qz54 Qz5 Qz81 Qze1.

Import Qzd60.

Import Qz31b Qz2ac Qze3 Qz81.

Import Qz5 Qz3 Qz81 Qz18.

Import Qz5 Qz3 Qz17c Qz6ad Qz18 Qze1 Qz81 Qze3 Qz1e Qz6ac Qz159.

Import Qz450 Qz23 Qz8f2 Qzcca Qz18 Qz670 Qzc08.

Import Qz1.

Import Qz1c6.


Import Qz1 Qz81 Qze1.

Import Qz173.

Import Qz3 Qz18 Qz2ac Qz5 Qz54 Qz670.


Import Qze3 Qz1e Qz159.


Import Qze97 Qz670 Qzc08 Qzd5d.



Import Qzc08 Qz670 Qz159.

Import Qz3 Qz1 Qz81 Qz18 Qz1e Qze1 Qz2ac.


Import Qz5 Qz3 Qz81 Qze1 Qz18 Qz173 Qz2ac Qze3 Qz54 Qz159 Qz17c Qz1 Qz23.




Import Qz1e Qz1c6 Qz670.








Import Qz81 Qz18 Qz140e Qz670 Qz159 Qz1 Qz2ac Qz23 Qz5 Qz3.

Import Qz54 Qz17c Qz31b Qz173.



Import Qz60b Qz81 Qze1 Qz5 Qz17c.

Import Qz5 Qz1.

Import Qz3.





Import Qz31b Qz1e Qze3 Qz159.

Import HostMemory.

Import Qz159 Qze1.


Import Qz3 Qz5 Qz1.

Import Qz1c6 Qz18.





Import Qz5.

Import Qz173.


Import Qz44f.




Import Qz173.


Import Qz2ac Qze3.

Import Qze97.








Import Qz670 Qzc08.

Import Qz140e.

Import Qzd60.




Import Qze97 Qzc08.




Import Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzd60 Qzd5d Qz6aa Qzc08 Qz670 Qz8f2 Qz54 Qz1 Qz2ac.




Import Qz3.
























Import Qz3 Qz5 Qz81 Qze1 Qz6ad Qz8e9 Qz159 Qz1e Qze3 Qz18 Qz1.

Import Qz8e8 Qz17c Qz173.


Import Qz44f.

Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz159 Qz1.


Import Qz44f.

Import Qz17c.






Import Qz8e9 Qz8e8.

Import Qz8e9.

Import Qz8e9.




Import Qz173.

Import Qz5d5.

Import Qz1da Qz23 Qz159 Qz450.

Import Qz17c Qze3 Qz2ac.


Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz159 Qz1.


Import Qz81.



Import Qz5 Qz81 Qze1 Qze3 Qz31b.







Import Qze1 Qz17c.

Import Qz6aa.



Import Qz173 Qz6ac Qz1da Qz6ad Qz8e9 Qz2ac.

Import Qz17c.

Import Qz8e9 Qz31b Qz5d5 Qz17c Qz18 Qz1e Qz81 Qze1 Qz5 Qz3 Qz2ac Qze3 Qz23 Qz450 Qz159 Qz44f.

Import Qz8e9.



Import Qz17c Qz450 Qz23 Qz18 Qz8e9 Qz5d5 Qze1 Qz81 Qze3 Qz5 Qz159 Qz1e Qz173.







Import Qz2ac Qz18 Qz6aa Qz81 Qze1 Qze3 Qz1 Qz5 Qz3 Qz159 Qz670 Qz173.


Import Qz5 Qz1 Qz81 Qz3.



Import Qz54 Qze3 Qz81 Qz18 Qz1e Qze1 Qz2ac Qz159 Qz1 Qz5 Qz3 Qz173 Qz17c.






Import Qz81 Qze3 Qz17c Qz173.


Import Classical_Prop FunctionalExtensionality PropExtensionality.


Import Qz173.



Import Qz159 Qz81 Qze3.














Import Qz159 Qz81.

Import Qzc08.


Import Qz54.


Import Qz1e Qz3 Qz5 Qz81 Qze1 Qze3 Qz18 Qz1.


Import Qz54 Qz1 Qz2ac Qz159.
Import Parameters.




Import Qz81.



Import Qz2ac Qz54.







Import Qze97.

Import Qzd60 Qz1e Qz54 Qz2ac.

Import Qz17c.






Import Qz1 Qz18 Qz81 Qz54 Qz5 Qz159.


Import Qz18 Qze1 Qz3 Qz5 Qz1.

Import Qz81 Qz1e Qze3 Qz54.

Import Qz173 Qz1c6.




Import Qz159.








Import Qz17c Qz173 Qz1c6.




Import list rich_list.

Import Qz81 Qz5 Qz3 Qz1.







Import Qz44f.

Import Qz3.

Import Qze3 Qz173.


Import Qz1.

Import Qz3 Qz5 Qz81 Qz44f Qz1e Qze3 Qz18.

Import Qz450.

Import Qz5d5.


Import Qz1c6 Qz3 Qz1 Qz18 Qz2ac Qz54 Qze1 Qz81 Qze3 Qz159 Qz173.
Import Qz5.








Import FunctionalExtensionality PropExtensionality.


Import Qz450.


Import Qz1e Qz3 Qz5 Qz81 Qze1 Qz2ac Qz18 Qz23 Qz450 Qz5d5 Qz1 Qz1da.





Import Qzcc1 Qzcb8.
Import Qzcc2 Qzcc3 Qz54.

Import Qzcca Qz8f2.

Import Qzd4f.


Import Qz5 Qz3 Qze3.

Import Qz5 Qz3 Qz1 Qz1c6 Qz18.

Import Qz159.

Import Qz1c6 Qz81 Qz1.

Import Qz173 Qz1e Qz81 Qze1 Qz2ac.


Import Qz8f2 Qzcca.



Import Qzd57 Qzd4f Qzd5d.



Import Qzcca Qz6ad Qz17c Qz1e Qze1 Qz81 Qz18 Qz3 Qz5 Qze3 Qz8f2 Qz6ac Qz450 Qz23 Qze97.

Import Qz6aa Qz8f2.

Import Qz3 Qz17c Qz6ad Qz18 Qze1 Qz81 Qze3 Qz5 Qz1e Qz6ac Qz159 Qz173.

Import Qze97.




Import Qz2d0f.

Import Qz2d0f.


Import Qzd60 Qzc08 Qz159 Qz1 Qz54.


Import Qz2d0f.




Import Qz2d79 Qz2d78.


Import Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzd60 Qzd5d Qz6aa Qzc08 Qz670 Qz8f2 Qz54 Qz1 Qz2ac.

Import Qz450 Qz3.

Import Qz31b.

Import Qz173.

Import Qz1623.

Import Qz1615 Qz1655.



Import Qz1454 Qz1c6.



Import Qz1652 Qz1393.

Import Qz17c Qz6ad Qz1615.

Import Qzcca.

Import Qzcc3 Qzcb8 Qz1656.









Import Qzcca.


Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qze1 Qz5d5 Qz31b Qz173 Qzcc3 Qz1c2 Qz1393 Qz159.

Import Qz54.

Import Qz1615 Qz1c6.

Import Qz1393 Qz173 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz159 Qz1c6.







Import Qz1393 Qz44f Qz159 Qz1e Qz81 Qze3 Qz31b Qz5d5 Qz1 Qz5 Qz3 Qz18 Qz23 Qze1 Qz2ac.








Import Qz1615 Qz1393 Qzd57.

Import Qz3 Qz5 Qz81 Qz1c2 Qz2ac Qz18 Qz5d5 Qz173 Qze3 Qz1e.

Import Qz31b Qz17c.



Import Qz173.


Import Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz173.

Import Qz1c2.

Import Qze3 Qz54 Qz31b.

Import Qz5d5 Qz1656 Qz1615 Qz1393.

Import Qz281d Qz1768.



Import Qz1768 Qz1c2 Qz174a.




Import Qz1656.

Import Qz1768 Qz1656 Qz174a Qz1c2 Qz1393.

Import Qz17c Qz6ad.



Import Qz173 Qz1393 Qz1c6 Qz5d5.





Import Qz1768 Qz174a Qz1c2.

Import Qz176e Qz1652.



Import Qz2df0.

Import Qz176f.




Import Qz1393 Qzd57 Qz1e Qzcc1 Qzcb8 Qzcc3 Qzcca Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2.

Import Qz1400.



Import Qz17c Qz1050 Qz1c2 Qz1e Qz18 Qz5 Qz3 Qz81 Qz31b Qz5d5 Qz2ac Qze3.

Import Qzcc1 Qzcc3 Qzcc2 Qze1.

Import Qz1c6.

Import Qzcb8.

Import Qz1400 Qz1050.

Import Qz281d.

Import Qzcc1 Qz281d.
Import Qz2dfe Qz2dff Qz176e.


Import Qz1400 Qz31b Qz1617.


Import Qz1393 Qz1652.


Import Qz1656 Qzc08 Qz6aa.
Import Qzcc1 Qzcc2 Qz54.

Import Qzcc3 Qz31b Qz5d5.


Import Qz1393 Qzd57.
Import Qz1652 Qz1655 Qz176a Qz2e00 Qz1617.





Import Qz1776.


Import Qz176a Qz2e00 Qz1617.


Import Qzcca Qz8f2.


Import Qz2df0.

Import Qz1776.

Import Qz176f Qz176a Qz1768.

Import Qz1768 Qz1776 Qz176f Qz1655 Qz81 Qze1 Qz1e Qz1 Qz5 Qz3 Qz18 Qz2ac Qze3 Qz23 Qz450 Qz1623 Qz8f2 Qz670 Qz159 Qz173 Qz5d5 Qz44f Qz8b1 Qz1c2 Qzcca.

Import Qz31b Qz174a.

Import Qzc08.
Import List.

Import Qz1768 Qz1393 Qz670 Qzc08 Qz159 Qz81 Qze1 Qz1e Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qz1c2 Qz54 Qz1615.

Import Qz176a Qzcc1 Qzcb8 Qz1656 Qz8f2 Qz1617 Qz5 Qz3.

Import Qz1050 Qz1617 Qz1400 Qz1e Qz31b.

Import Qzc08 Qzd60 Qzd5d Qz6aa Qz8f2 Qz1 Qz54 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz670.

Import Qz1c6.

Import Qzd5d Qzd60 Qzc08 Qze97 Qz6aa Qz159 Qz670 Qzd4f Qzd57 Qz3 Qz1 Qz81 Qz18 Qz23 Qz2ac.

Import Qzd5d Qzc08 Qz8f2 Qze97 Qz670.

Import Qze97.

Import Qz176f Qz1656.



Import Qz1e Qz81 Qze3 Qz1 Qz173 Qz1623 Qz44f Qz31b Qz5d5 Qz18 Qz5 Qz3 Qz450 Qz23 Qz2ac Qz159.


Import Qz31b Qz174a Qz1c2.

Import Qze1.



Import Qz2e5f Qzcca.

Import Qz176e Qz450 Qz23.


Import Qz17c Qz31b.



Import Qz6ad Qz17c Qze3 Qzcca.

Import Qz176f Qz1776.

Import Qz1c6 Qz2329 Qz17c Qz450 Qz232d Qz1776 Qz44f Qz23 Qz31b Qz6ad Qz18 Qz2ac Qz5d5 Qz81 Qz1050 Qze3 Qz1e Qz6ac Qz159 Qz173.

Import Qz176e.

Import Qz1c2.

Import Qz2e60.

Import Qz5 Qz3 Qz81 Qz18 Qz1e Qz2ac Qze3 Qz1050 Qz1c2.

Import Qz1400 Qzcc1 Qzcb8 Qz1768 Qz1656 Qz1615 Qz1617 Qz1393 Qz31b Qz5d5 Qz54 Qze3 Qze1 Qz159 Qz1c6.




Import Qz2ac Qz173.







Import Qz6ac.


Import Qz2ac.


Import Qz3 Qz5 Qz81 Qze1 Qz44f Qz159 Qz1e Qze3 Qz18 Qz1.

Import Qz17c.


Import Qz173.

Import Qz2ac.


Import Qz6ad Qz6ac Qz17c Qze1.

Import Qz1c6 Qz3 Qz18 Qz2ac Qze1 Qz81 Qz54 Qz5 Qz159 Qz173.


Import Qz6ad Qze3 Qz17c.





Import Qz176f.

Import Qz8ad Qz173.

Import Qz159 Qz1c2 Qz2ac Qz1.



Import Qz1050 Qz17c.


Import Qz1c2.

Import Qz1c6.

Import Qz1c2 Qz31b.


Import Qz8ad.


Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz6ad.



Import Qz5d5 Qz18 Qz2ac Qz31b Qz1 Qz159.

Import Qz17c.

Import Qze3 Qz1c6.


Import Qz1050.

Import Qz5 Qz3 Qz81 Qze1 Qz1e Qz18 Qz173 Qz8ad.

Import Qz1c6 Qz1c2 Qze3 Qz1 Qz23 Qz450 Qz44f Qz3 Qz5.

Import Qz1c6.


Import Qz3 Qz5 Qz159 Qz1c6 Qz18.


Import Qz81 Qz17c Qz173.

Import Qz8e8 Qz1e Qz173.

Import Qz8e9 Qze1.

Import Qz6ad Qze3 Qz81 Qze1 Qz1e Qz3 Qz5 Qz1.


Import Qz44f Qz159 Qz23.

Import Qzcca Qz17c Qz6ac Qz8e9 Qz8e8 Qz6ad.

Import Qz2e61 Qz2e60 Qz2329 Qz232d.

Import Qz2e62.

Import Qzd5d Qzd57 Qze97 Qzcc1 Qzcc3 Qzcc2 Qz8ad Qz5d5 Qz670.















Import Qze97.


Import Qze97.

Import Qze97.






Import Qz173 Qz1617 Qz54.

Import Qzcc3 Qzcc1 Qzcb8 Qz1da Qz1 Qz1c6 Qz54 Qz5d5 Qz23 Qz2ac Qze3 Qz1e Qz18 Qz5 Qz3 Qze1 Qz81.

Import Qz1393 Qz450.

Import Qz140e.




Import Qz8b1.


Import Qz176f Qz1656 Qzc08.

Import Qz81.


Import Qz1768.

Import Qzcc1 Qzcc3.
Import Qz2e63.

Import Qzcc3.
Import Qzcc1 Qz31b Qzcb8.
Import Qz1f4c.


Import Qz2e8d.

Import Qz8e9.


Import Qz10e0.

Import Qzd5d.

Import Qz670.
Import Qz2e64 Qz2e8e Qz2e8d.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

(* The gap entry read table at a guarded state: the account index table of the guard catalog, apart from the environment gap. *)
Lemma guard_entry_read_table_gap(first:state 64 HostMemory.HostMemory)bo arr pl rows n bs ws(s:state 64 HostMemory.HostMemory):
guarded_transaction_state first bo arr pl rows n bs ws s ->block_environment_rows s bs bo ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->
forall owner,heap_ptr_at s owner ->entry_system_read_table_gap s owner bo(block_key_address bs)(w2n bo-w2n(block_key_address bs)).
Proof.
intros(Ms & [O C] & Ptr & RowsR) Env K88 KBo owner H.
destruct(C ws eq_refl)as((BsG & _) & _ & Ix & _).
destruct Ix as(h & log & buf & items & r & Hh & _ & _ & _ & _ & _ & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-.
pose proof(Env owner items Bl(fun q In=>proj1(proj1 Gr q In)))as Apart.
destruct(row_binding_member s bs _ _ account_index_table Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(pre & r0 & post & -> & Slot & Width & Stride).
assert(In0:List.In r0(pre++r0::post))by(apply List.in_or_app;right;left;reflexivity).
destruct(proj1(seed_runtime_group _ _ _ _ Gr)r0 In0)as(Ready & Sep).
assert(OwnBs:buffer_block_regions bs pl rows n log bo arr buf bs 80)by(unfold buffer_block_regions,withdrawal_block_regions;tauto).
assert(OwnBo:buffer_block_regions bs pl rows n log bo arr buf bo 72)
by(unfold buffer_block_regions,withdrawal_block_regions,journal_output_regions,request_output_regions;tauto).
destruct(Bounds _ _ OwnBs)as(Lo & _ & Hi);destruct(Bounds _ _ OwnBo)as(BLo & _ & _).
exists bs,r0;split;[exact BsG|split;[exact Slot|split;[exact Lo|split;[exact Hi|split;[exact BLo|split;[exact Ready|split;[exact Stride|split]]]]]]].
- exact(proj1(apart_as_segments _ _)Sep bo 72 OwnBo).
- split;[exact K88|split;[lia|split;[lia|]]].
exact(proj1(apart_as_segments _ r0)(Apart r0 In0)_ _(conj eq_refl eq_refl)).
Qed.

(* The x floors on every state reached in a system body entered below exec_call. *)
Lemma located_floors(before sys:state 64 HostMemory.HostMemory)(x:word 64):
panSem.code before=guest_table ->reached exec_call before body sys ->environment_located before x ->
w2n sponge_frontier<=w2n x /\
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n x) /\
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x).
Proof.
intros CodeB Rs(Sp & _ & Nib & Sk & _).
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
split;[exact Sp|split].
- intros q u nib Ru Hn;pose proof(reached_trans _ _ _ _ _ _ Rs Ru)as Rq.
rewrite(proj2(reached_keeps_key _ _ CNib _ _ _ _ CodeB(eq_refl:keeps_key nibble_key after_mpt_calls exec_call=true)Rq))in Hn.
exact(Nib nib Hn).
- intros q u buf Ru Hb;pose proof(reached_trans _ _ _ _ _ _ Rs Ru)as Rq.
change(FLOOKUP(globals u)sk_key=Some(ValWord buf))in Hb.
rewrite(proj2(reached_keeps_key _ _ CSk _ _ _ _ CodeB(eq_refl:keeps_key sk_key after_init_name exec_call=true)Rq))in Hb.
pose proof(Sk buf Hb);lia.
Qed.

(* The writer facts of one system body run, without the prefix decomposition (now proved). *)





(* A completed system call preserves the joint invariant, given the writers of its body run. *)



(* bb60: the x prefix decomposition proved inside the call step. *)
End Qz2e8f.

Module Qz2e90.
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
Import extra.
Import asm.
Import SourceSemantics Parameters.
Import Qz5d5 Qz4a Qz5 Qz3 Qz81 Qze1 Qz17c Qz1 Qz1e Qz18 Qz23 Qzd4 Qzcb8 Qz54 Qz8f2 Qzfda Qz8cc Qz1768 Qz1617 Qz1da Qz140e Qz8b1 Qz176f Qz1778 Qz2aaf Qz2a92.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2b40.
Theorem joined_body_adapter input ctxt s0 k b sys fin rv(first:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz1e.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
88<=w2n bo ->w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->
guarded_transaction_state first bo arr pl rows n bs ws sys ->block_environment_rows sys bs bo ->memory sys x=memory first x ->
(* catalog writers *)
w2n(block_key_address bs)+52<=w2n x ->
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) ->
joined_incorporation sys fin rv bs pl rows n bo arr ws ->
(* the external tail callbacks for bo+24 and x, and the x prefix keep *)
pm_callbacks start sys lower(bo+n2w 24)%w ->pm_callbacks start sys lower x ->
(exists ready last,reached body sys system_ext_tail ready /\evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
memory ready(bo+n2w 24)%w=memory sys(bo+n2w 24)%w /\memory ready x=memory sys x) ->
guarded_transaction_state first bo arr pl rows n bs ws fin /\block_environment_rows fin bs bo /\memory fin x=memory first x.
Proof.
intros D start Pr Sv Rb Pl Sys Run Tfin BoLo KeyBo BoTop XBo WsBs G Gap W XKey Keep Inc CB24 CBx(ready & last & R & Tail & Frame & Clock & Prefix & PreX).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof G as(Ms & [O C] & Ptr & Rows).
destruct(joined_system_return input ctxt s0 k b sys fin rv lower bs pl rows n bo arr ws D Rb Pl Sys Run Tfin Pr Sv WsBs Keep Inc(C ws eq_refl))
as(Cz & Count & RowsF0 & IKeep).
pose proof(local_callbacks_of start sys lower _ (path_code _ _ (proj1 M) _ _ Sys) CB24(fun u v Ru Ev=>proj1(IKeep u v Ru Ev) 24 ltac:(lia)))as L24.
pose proof(local_callbacks_of start sys lower _ (path_code _ _ (proj1 M) _ _ Sys) CBx(fun u v Ru Ev=>proj2(IKeep u v Ru Ev)x XKey XBo))as Lx.
assert(Bo:FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo)).
{ destruct O as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _);exact N. }
assert(BoArr88:w2n bo+88<=w2n arr)by(destruct O as(h1 & buf1 & bs1 & tab1 & _ & _ & _ & BA & _);exact BA).
pose proof(path_code _ _(proj1 M)_ _ Sys)as Code.
assert(Name:FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(reached_keeps_key _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")outside_block_callers body=true)R));exact Bo).
assert(Tl:lower<=clock last)by lia.
pose proof(ext_tail_word_local input ctxt s0 k sys ready last lower bo(bo+n2w 24)%w rv D Pr Sv Sys R Tail Tl Name
ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt arr);change(dimword 64)with 18446744073709551616 in *;lia);lia)L24)as K24.
pose proof(ext_tail_word_local input ctxt s0 k sys ready last lower bo x rv D Pr Sv Sys R Tail Tl Name ltac:(lia)Lx)as Kx.
assert(F24:memory fin(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
{ change(memory(state_frame fin)(bo+n2w 24)%w=memory sys(bo+n2w 24)%w);rewrite Frame;change(memory last(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
rewrite K24;exact Prefix. }
assert(Fx:memory fin x=memory sys x).
{ change(memory(state_frame fin)x=memory sys x);rewrite Frame;change(memory last x=memory sys x).
rewrite Kx;exact PreX. }
destruct(system_rows_from_base_frame sys fin bs bo arr KeyBo BoTop (fun _=>RowsF0) Gap Rows)as(GapF & RowsF).
split;[|split;[exact GapF|rewrite Fx;exact W]].
split;[exact(mapped_preserved _ _ _ _ Run Ms)|split;[split|split]].
- exact(catalog_request_output_value fin bo arr pl rows n bs ws _ Cz(eq_trans Count(request_output_count_value sys bo arr _ O))).
- intros c ->;exact Cz.
- unfold gas_cell;rewrite F24;exact Ptr.
- exact RowsF.
Qed.
End Qz2e90.

Module Qz2e91.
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
Import Qz3 Qz17c Qz1 Qz1393 Qz44f Qz31b Qz18 Qz2ac Qz81 Qze3 Qz5 Qz670 Qz173 Qz1615.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import Qz1e Qz5d5 Qz17c Qz81 Qze1 Qz3 Qz5 Qz23 Qz450 Qz18 Qz1da Qz8b1 Qze3 Qz54 Qz60b Qz173 Qz2ac Qz31b Qz1 Qz1ecd Qz18b3 Qz44f Qz8f2 Qz6ac Qz1fe6 Qz1f3e Qz1c6 Qz1959 Qz8ad Qz1ff3 Qz1ff4 Qz1fc3 Qz1fbc Qz1fcd Qz1f7 Qz1f0 Qz1f1 Qz208 Qz19fb Qz1454 Qzcb8 Qz1c2 Qzcc1 Qz6ad Qzcca Qz670 Qzcc3 Qzcc2 Qz206a Qz207e Qz207a Qz2079 Qz2078 Qz1393 Qz2d05 Qz140e Qz2d0f Qz2d79 Qz2d78 Qz1615 Qz1655 Qz1652 Qz281d Qz1768 Qz174a Qz176e Qz2df0 Qz176f Qz1400 Qz1050 Qz1941 Qz2dfe Qz2dff Qz1617 Qz176a Qz2e00 Qz1776 Qz2e5f Qz2e60 Qz2e61 Qz2329 Qz232d Qz2e62 Qz2e63 Qz1f4c Qz2e8d Qz2e64 Qz2e8e Qz2e8f Qz2aaf.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2b40 Qz2e90.
Definition body_writers62(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(sys fin:state 64 HostMemory.HostMemory)(rv:panSem.v 64):Prop:=
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) /\
joined_incorporation sys fin rv bs pl rows n bo arr ws /\
pm_callbacks start sys lower(bo+n2w 24)%w /\
pm_callbacks start sys lower x.
Definition call_writers5(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(first u:state 64 HostMemory.HostMemory)args:Prop:=
forall ls rv z,let sys:=set_locals ls(dec_clock u) in
system_call_entry args u sys ->reached Qz1e.entry_call start body sys ->
guarded_transaction_state first bo arr pl rows n bs ws sys ->block_environment_rows sys bs bo ->memory sys x=memory first x ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
body_writers62 start lower bo arr pl rows n bs ws x sys z rv.

(* A completed system call preserves the joint invariant, given the writers of its body run. *)
Theorem system_call_step5 input ctxt s0 k b(u v first:state 64 HostMemory.HostMemory)args lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
88<=w2n bo ->w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->
reached Qz1e.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->panSem.code u=guest_table ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->lower<=clock v ->
call_writers5 start lower bo arr pl rows n bs ws x first u args ->
forall before:state 64 HostMemory.HostMemory,panSem.code before=guest_table ->
reached exec_call before(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->environment_located before x ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n(block_key_address bs)+52<=w2n x ->
guarded_transaction_state first bo arr pl rows n bs ws u /\block_environment_rows u bs bo /\memory u x=memory first x ->
guarded_transaction_state first bo arr pl rows n bs ws v /\block_environment_rows v bs bo /\memory v x=memory first x.
Proof.
intros D start U P Rb Pl BoLo KeyBo BoTop XBo WsBs Ru Code Run Tv CW before CodeB RuB Loc K88 KBo KX(G & Gap & Wx).
destruct(open_system_call2 u v args Code Run)as(ls & rv & z & Body & -> & Rs & Ent).
assert(Tz:lower<=clock z)by exact Tv.
assert(E1:state_frame(set_locals ls(dec_clock u))=state_frame u)by reflexivity.
pose proof(guarded_transaction_frame first bo arr pl rows n bs ws u _ E1 G)as Gs.
assert(Gaps:block_environment_rows(set_locals ls(dec_clock u))bs bo)by(change(block_environment_rows(state_frame(set_locals ls(dec_clock u)))bs bo);rewrite E1;exact Gap).
assert(Ws:memory(set_locals ls(dec_clock u))x=memory first x)by(change(memory(state_frame(set_locals ls(dec_clock u)))x=memory first x);rewrite E1;exact Wx).
destruct(CW ls rv z Ent(reached_trans _ _ _ _ _ _ Ru Rs)Gs Gaps Ws Body Tz)as(Keep & Inc & CB24 & CBx).
destruct(located_floors before _ x CodeB(reached_trans _ _ _ _ _ _ RuB Rs)Loc)as(XSp & XNib & XBuf).
assert(Bo:FLOOKUP(globals(set_locals ls(dec_clock u)))(strlit "bo")=Some(ValWord bo)).
{ pose proof Gs as(_ & [O _] & _);destruct O as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _);exact N. }
pose proof(entry_table_system_ownership_gap _ lower bo _ _(guard_entry_read_table_gap first bo arr pl rows n bs ws _ Gs Gaps K88 ltac:(lia)))as Own.
assert(XGap:contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))x)by(unfold contained_word;lia).
pose proof(system_code_from_block_read_x input ctxt s0 k _ z lower bo 24 rv _ _ x D(reached_trans _ _ _ _ _ _ Ru Rs)U P Tz Body Bo ltac:(lia)
Own XGap ltac:(lia) XBo XSp XNib XBuf)as Dec.
destruct(joined_body_adapter input ctxt s0 k b(set_locals ls(dec_clock u))z rv first lower bo arr pl rows n bs ws x D U P Rb Pl
(reached_trans _ _ _ _ _ _ Ru Rs)Body Tz BoLo KeyBo BoTop XBo WsBs Gs Gaps Ws KX Keep Inc CB24 CBx Dec)as(Gz & Gapz & Wz).
assert(E2:state_frame(set_locals(locals u)z)=state_frame z)by reflexivity.
split;[exact(guarded_transaction_frame first bo arr pl rows n bs ws z _ E2 Gz)|split].
- change(block_environment_rows(state_frame(set_locals(locals u)z))bs bo);rewrite E2;exact Gapz.
- change(memory(state_frame(set_locals(locals u)z))x=memory first x);rewrite E2;exact Wz.
Qed.

(* bb62: one concrete incorporation recovers the catalog, both words and both row invariants. *)
Definition timed_package_for62(eligible:word 64->Prop)(start:state 64 HostMemory.HostMemory)(lower:N):=
forall b bo arr pl rows n bs ws,reached Qz1e.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
prior_withdrawal_catalog b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->eligible ws ->
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
call_writers5 start lower bo arr pl rows n bs ws(be+n2w 32)%w b b beacon_args /\
forall h hargs,reached first_system_site b history_call_site h ->
history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
call_writers5 start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\
(forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->
block_environment_rows u bs bo ->(guard v /\block_environment_rows v bs bo) /\
forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter).



Theorem package_for62 input ctxt s0 k lower (eligible:word 64->Prop):
(forall cell,w2n sponge_frontier<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
timed_package_for62 eligible start(lower+1) ->invocation_warming_package start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(timed_beacon_system_at_invoke2 input ctxt s0 k sc(lower+1)D U P Site Time)
as(b & sys & bo & arr & pl & rows & n & bs & ws & Rb & Tb & Rsys & Tsys & Gsys & Msys & Ws & Pl & Sw & Low & Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(initialized_receipt_catalog_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(first_encoded_descriptor_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(beacon_initial_block_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase & Tables & KeyBo).
pose proof(first_receipt_vector_geometry input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0 & count0 & logs & logdata & stable & data & (_ & _ & _ & Fields) & _).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_ & _ & Zero).
pose proof(beacon_block_receipt_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub & rcs & count & _ & _ & _ & BsBo & BoR & RA & _).
pose proof Cat as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & floor & _ & _ & _ & _ & _ & KeyEnd & _).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Gb:guarded_transaction_state b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(catalog_request_output_value b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low (Eligible ws Sw))as(SysJ & BodyGap & Spans).
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(block_entry_word start b(lower+1)M B U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tbb.
destruct(environment_locations_cut input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be & hpE & Be & Hp & Room & Digit & Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst & BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
pose proof(proj2(reached_keeps_key _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true)ToB))as KBs.
pose proof Cat as((BsG0 & _) & _).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(block_key_address bs)+52<=w2n bo).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & (index & h & key & log & owner & tab & _ & Key & _ & _ & _ & KeyEnd2 & LogEnd & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-;rewrite Sk in Key;injection Key as <-;lia. }
assert(KeyX:w2n(block_key_address bs)+52<=w2n(be+n2w 32)%w).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-.
rewrite(proj2(reached_keeps_key _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key after_init_name exec_call=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(block_key_address bs))by lia.
assert(KBo24:w2n(block_key_address bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb & Ab).
destruct history_call_is_system as(hargs & Ah).
assert(BeaconJ:forall bret,evaluate(beacon_call,b)=(None,bret) ->lower+1<=clock bret ->
(guarded_transaction_state b bo arr pl rows n bs ws b /\block_environment_rows b bs bo /\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws bret /\block_environment_rows bret bs bo /\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(system_call_step5 input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
(reached_trans _ _ _ _ _ _ Rb CallAt)(path_code _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(path_code _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached first_system_site b history_call_site h ->evaluate(history_call,h)=(None,hret) ->lower+1<=clock hret ->
(guarded_transaction_state b bo arr pl rows n bs ws h /\block_environment_rows h bs bo /\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws hret /\block_environment_rows hret bs bo /\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached history_call_site h history_call h).
{ change(reached(Seq history_call after_history)h history_call h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(system_call_step5 input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(path_code _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)init ->lower+1<=clock init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo /\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(joint_prefix_actual input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(initial_environment_rows b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R)))).
assert(InitC:forall init,reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo)
by(intros init R;pose proof(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R))as(G0 & H0 & _);exact(conj G0 H0)).
assert(KW:kloop_word start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(unique_beacon_call_state start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as <-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached Qz1e.entry_call start tx_body x ->lower+1<=clock x ->
guarded_transaction_state b bo arr pl rows n bs ws x /\block_environment_rows x bs bo).
{ intros x Rx Tx.
exact(guarded_transaction_environment_rows start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->guarded_transaction_state b bo arr pl rows n bs ws u ->guarded_transaction_state b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:returning_environment_word start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia) Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached Qz1e.entry_call start tx_body pre ->lower+1+1<=clock pre ->
transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)pre ->block_environment_rows pre bs bo)
by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(guarded_warm_k input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)
Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
destruct(guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc & JB & Lk).
split;[|exact Lk].
exists bo,arr,pl,rows,n,bs,ws,bo;split;[exact Wc|split;[lia|exact JB]].
Qed.
End Qz2e91.

Module Qz2e92.
Import Qz2ab0.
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
Import Qz3 Qz17c Qz1 Qz1393 Qz44f Qz31b Qz18 Qz2ac Qz81 Qze3 Qz5 Qz670 Qz173 Qz1615.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import Qz1e Qz5d5 Qz17c Qz81 Qze1 Qz3 Qz5 Qz23 Qz450 Qz18 Qz1da Qz8b1 Qze3 Qz54 Qz60b Qz173 Qz2ac Qz31b Qz1 Qz1ecd Qz18b3 Qz44f Qz8f2 Qz6ac Qz1fe6 Qz1f3e Qz1c6 Qz1959 Qz8ad Qz1ff3 Qz1ff4 Qz1fc3 Qz1fbc Qz1fcd Qz1f7 Qz1f0 Qz1f1 Qz208 Qz19fb Qz1454 Qzcb8 Qz1c2 Qzcc1 Qz6ad Qzcca Qz670 Qzcc3 Qzcc2 Qz206a Qz207e Qz207a Qz2079 Qz2078 Qz1393 Qz2d05 Qz140e Qz2d0f Qz2d79 Qz2d78 Qz1615 Qz1655 Qz1652 Qz281d Qz1768 Qz174a Qz176e Qz2df0 Qz176f Qz1400 Qz1050 Qz1941 Qz2dfe Qz2dff Qz1617 Qz176a Qz2e00 Qz1776 Qz2e5f Qz2e60 Qz2e61 Qz2329 Qz232d Qz2e62 Qz2e63 Qz1f4c Qz2e8d Qz2e64 Qz2e8e Qz2e8f Qz2aaf.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2b40 Qz2e90.
Import Qz2e91 Qz2cfc.
Definition timed_package_residuals64(start:state 64 HostMemory.HostMemory)(lower:N):=
forall b bo arr pl rows n bs ws,reached Qz1e.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
prior_withdrawal_catalog b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n ws ->
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
forall h hargs,reached first_system_site b history_call_site h ->
history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
call_writers5 start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\
(forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->
block_environment_rows u bs bo ->(guard v /\block_environment_rows v bs bo) /\
forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter).

Import Qz2510 Qz2cef.
Theorem package_of_residuals64 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
timed_package_residuals64 start(lower+1) ->invocation_warming_package start(lower+1).
Proof.
intros D start U P Res.
refine(package_for62 input ctxt s0 k lower (fun ws=>w2n sponge_frontier<=w2n ws)
(fun _ H=>H) D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ & Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(beacon_env_room input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(beacon_env_band beacon_args sys input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(beacon_join_from_storage input ctxt s0 k b sys z (lower+1) bs pl rows n bo arr ws (be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>beacon_journal_band beacon_args sys j input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qz2e92.

Module Qz2e93.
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
Import Qz1f3e Qz2079 Qz207e Qz206a Qz2078 Qz207a Qz1959 Qz2e65 Qzcb8 Qz1fbc Qz1 Qz1f0 Qz1393 Qzcc3 Qz31b Qzcc2 Qz1454 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz1fc3 Qz1e Qz1ff3 Qz208 Qz2e92 Qz173 Qz1fbd.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* The beacon case follows from the same first-call theorem as the timed package. *)
Definition later_catalog_history {F}(start b:state 64 F):=
(forall bo arr pl rows n bs cell s t,reached Qz1e.entry_call start history_call_site s ->evaluate(history_call,s)=(None,t) ->returned_system_call Qz1e.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t rv,reached Qz1e.entry_call start tx_body s ->
evaluate(tx_body,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell).
End Qz2e93.

Module Qz2e94.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz2e74 Qz207b Qz2073 Qz2237 Qz2071 Qz2070 Qz2072 Qz206f Qz1f22 Qz1cc Qze97 Qz63 Qz1a9 Qz188a Qzf0c Qz1345 Qz4f ReachKey Qzf8a Qz54.
End Qz2e94.

Module Qz2e95.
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
Import Qz1f3e Qz2079 Qz207e Qz206a Qz2078 Qz207a Qz1959 Qz2e65 Qzcb8 Qz1fbc Qz1 Qz1f0 Qz1393 Qzcc3 Qz31b Qzcc2 Qz1454 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz1fc3 Qz1e Qz1ff3 Qz208 Qz2e92 Qz173 Qz1fbd.
Import Qz2e93 Qz2e94 Qz2c8 Qz31e Qz3 Qz54 Qz2069 Qz2074 Qz2008 Qz206d Qz1bee Qz479 Qz1a9 Qz2072 Qz206b Qz23 Qz872 Qz1cc Qz18 Qz2ac Qz207c Qz207f Qz2d79 Qz2dfe Qz2d0f Qz2d78.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qz1aac Qz1be2 Qz1310 Qz12fe Qz133c Qz24f3 Qze97 Qzf0c Qz1345 Qz1da Qzf46 Qzf Qz1b4 Qz1b3 Qz1f4d Qz10 Qzc Qz1b0 Qz1fc6 Qz1b9 BBCopy Qz8c Qz46f Qz188a Qzde.
Import ListNotations.

(* Both lookup writers use the same dispatch layout. *)
Definition active_lookup_handles(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=244 \/w2n op=250) ->
forall bs pl rows n bo arr tx log builder msg fence first,
active_warm_driver bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->
lookup_handles (dec_clock x) bs pl rows n bo arr tx log builder msg fence first.

Lemma initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->
lookup_handles a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Ix.
pose proof(proj1(proj1 Ix))as(hp & old & fresh & warm & _ & _ & Lim & Fit & Tx & Fence & Msg & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
exact(conj Floor(conj(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))Ix)).
Qed.
End Qz2e95.

Module Qz2e96.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz1f22 Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=masked_operand_name op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(masked_operand_name op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Lemma fixed_early_handler_seed input ctxt s0 k lower op (e x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(op=244 \/op=250) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body(launch_fn op)))e(setup_prefix op)z ->inner_read_setup (setup_prefix op)z P) ->
reached Qz1e.entry_call start(function_body(launch_fn op))e ->
reached(started_prefix(function_body(launch_fn op)))e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
calls_here site f args ->Qz81.entry_call x f args p ls rt ->fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
destruct Kind as[->| ->].
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (price_route op Op)
e x site (proj1 M) At Mark)as(s & Price & Tail).
destruct(setup_price_reached op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live & Ix & _) & Orig).
destruct(chain_reach price_site outside_price (masked_operand_name op) closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr (or_introl eq_refl)
_ _ e s _ false(cut_setup op Op)(proj1(price_scan op Op))M (proj1 J)(fun B=>False_ind _(Bool.diff_false_true B))Price eq_refl)
as(z & Rz & Rs & _).
refine(early_pricing_sites input ctxt s0 k lower op z s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op (path_mapped _ _ _ _ M Price) Fr Floor Order Live Ix Orig(Cb z Rz) Rs _ Tail Low Here En).
intros l ty Enter.
destruct(reached_cut_call started_mark _ _ _ _ _ _ (strlit "calculate_delegation_cost") [Var Local(masked_operand_name op)] Reach Price (conj eq_refl eq_refl))as(a & R & Call).
exact(reached_child _ _ _ _ _ _ R(call_site_child s a _ _ _ l ty Call Enter)).
- destruct(price_shapes op Op)as(Closed & Scan).
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)Scan At)as No.
assert(Shape:price_site site=true /\args=[Var Local(masked_operand_name op)]).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[wrong_price]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark & ->).
destruct(setup_price_reached op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J At Mark)as((_ & Ix & _) & Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & Args & Look & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists (ev+n2w 240)%w.
refine(conj Floor(conj Order(conj _(conj eq_refl(or_introl _))))).
{ lazymatch goal with |-lookup_indexes ?en _ _ _ _ _ _ _ _ _ _ _ _ =>exact(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) end. }
pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
Import Qzd4 Qz473.
Lemma early_handler_seed input ctxt s0 k lower op (e x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(op=244 \/op=250) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body(launch_fn op)))e(setup_prefix op)z ->inner_read_setup (setup_prefix op)z P) ->
reached Qz1e.entry_call start(function_body(launch_fn op))e ->
reached(started_prefix(function_body(launch_fn op)))e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
calls_here site f args ->Qz81.entry_call x f args p ls rt ->code_read_seed(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
exact(forget_read_seed _ bs pl rows n bo arr tx log builder msg fence first
(fixed_early_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fr Floor Order J Cb Reach At Low Kind Here En)).
Qed.
Lemma early_handler_target input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->launch_fn op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body f0))e(setup_prefix op)z ->inner_read_setup (setup_prefix op)z P) ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->calls_here site f args ->
forall x p ls rt r z,reached(started_prefix(function_body f0))e site x ->rjbL e ev rec x ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->rjbL e ev rec z /\gas_cell z ev 112=gas_cell x ev 112.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(handler_setup_writer f W Ne Nw)as Kind.
refine(light_read_anch_target input ctxt s0 k lower a u e e ev rec started_mark _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(early_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At _ Kind Here Enter).
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma early_handler_read input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->launch_fn op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body f0))e(setup_prefix op)z ->inner_read_setup (setup_prefix op)z P) ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl.
exact(proj1(early_handler_target input ctxt s0 k lower a u e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl)).
Qed.

Theorem early_handler_warm (s e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->launch_fn op=f0 ->
mapped e ->state_frame e=state_frame(dispatch_entry s(n2w op)) ->
frame_record ev ->executing_stack_state s ev rec ->guest_arenas s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body f0))e(setup_prefix op)z ->
inner_read_setup (setup_prefix op)z P) ->
forall site x args p ls rt,reached(started_prefix(function_body f0))e site x ->calls_here site(strlit "warm_address")args ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->
warm_seeds rec(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(setup_at_entry s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(chain_reach wcall wcx(masked_operand_name op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe (or_introl eq_refl)
_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(wcall_here _ _ _ Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(early_cost op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(early_at_marker op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe (or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(wcall_here _ _ _ Here eq_refl))as(Px & Kx).
assert(Word:exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr).
{ destruct(wmark(masked_operand_name op)site)eqn:Mk.
- apply wmark_shape in Mk;subst site;destruct Here as(_ & <-).
exists (ev+n2w 240)%w;exact(warm_actual_operand x _ _ p ls rt (path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(remaining_warm_site op e x site args Op M At Here Mk)as(-> & ->).
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (price_setup_route op Op)
z x delegated_warm (proj1 Mz) Rs eq_refl)as(mid & Price & Tail).
destruct(early_at_marker op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe (or_introl eq_refl)
CD Pz Kz price_site price_descendants price_spine_checked(early_price_check op Op) _ mid Price eq_refl)as(Pm & _).
destruct(early_priced_word op _ z mid x (masked_operand_name op) ev rec ev bs pl rows n bo arr tx log builder msg fence first
Op Mz Fe Fe (or_introl eq_refl)Code Price Pm Tail)as(key & Word).
exists key;exact(warm_actual_operand x _ key p ls rt (path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr & Addr).
pose proof Px as(_ & _ & (Ex & _) & _).
exact(warm_seeds_setup _ ev rec ev bs pl rows n bo arr tx log builder msg fence first addr
(message_setup_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px) Ex Addr(heap_limit_rec s ev rec Sx)).
Qed.
End Qz2e96.

Module Qz2e97.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Import Qz2e73.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz1f22 Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=masked_operand_name op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(masked_operand_name op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Lemma inner_dispatch_read input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->launch_fn op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
forall z,reached(started_prefix(function_body f0))e(setup_prefix op)z ->inner_read_setup (setup_prefix op)z P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P z Rz site x args ls rt R Here Enter en Pen pc l sh v y Ex Body.
subst f0.
pose proof(reached_trans _ _ _ _ _ _ Rz R)as At.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
destruct(price_shapes op Op)as(Closed & Scan).
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)Scan At)as No.
assert(Shape:price_site site=true /\args=[Var Local(masked_operand_name op)]).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[wrong_price]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark & ->).
destruct(setup_price_reached op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_ & IxX & _) & Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.

destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & Rq & Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(call_site_child x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached frame_dispatch_call a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:has_word en(strlit "addr")orig).
{ destruct Enter as(vs & Args & Look & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_ && _)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n heap_limit<=w2n orig /\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws & Arg & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx:code en=guest_table) Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=guest_table),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:has_word(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).

set(inner:=set_locals l(dec_clock en))in *.
exact(inner_ext_setup input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D
(reached_trans _ _ _ _ _ _ Site Rx) U Saved ltac:(lia) Floor Fe ltac:(lia)
(message_setup_same en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen)
(lookup_indexes_data x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl) Order Arg0 (proj1 Range)(proj2 Range) Body).
Qed.
End Qz2e97.

Module Qz2e98.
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
Import Qz1f3e Qz2079 Qz207e Qz206a Qz2078 Qz207a Qz1959 Qz2e65 Qzcb8 Qz1fbc Qz1 Qz1f0 Qz1393 Qzcc3 Qz31b Qzcc2 Qz1454 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz1fc3 Qz1e Qz1ff3 Qz208 Qz2e92 Qz173 Qz1fbd.
Import Qz2e93 Qz2e94 Qz2c8 Qz31e Qz3 Qz54 Qz2069 Qz2074 Qz2008 Qz206d Qz1bee Qz479 Qz1a9 Qz2072 Qz206b Qz23 Qz872 Qz1cc Qz18 Qz2ac Qz207c Qz207f Qz2d79 Qz2dfe Qz2d0f Qz2d78.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qz1aac Qz1be2 Qz1310 Qz12fe Qz133c Qz24f3 Qze97 Qzf0c Qz1345 Qz1da Qzf46 Qzf Qz1b4 Qz1b3 Qz1f4d Qz10 Qzc Qz1b0 Qz1fc6 Qz1b9 BBCopy Qz8c Qz46f Qz188a Qzde.
Import ListNotations.


Import Qz2e95 Qz2e96 Qz2e76 Qz207d Qz189a Qzf6f.

Import Qz2e97.

Import Qz127b Qz1bef Qz63 Qz188a Qzde.
(* A local rejection preserves the active frame and its suspended links.
   The bank and the key-stack arguments share the same handler proof. *)
Definition rejected_watch (start:state 64 HostMemory.HostMemory) lower (code:N->Prop)
(success:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->N->Prop):=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
guest_arenas(dec_clock x) ->code(w2n op) ->
~(exists z,success a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.

Theorem priced_read_dispatch_watch input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_lookup_handles start lower ->bb_aw_head start lower ->
rejected_watch start lower (fun v=>v=244 \/v=250) (launch_success_at).
Proof.
intros D start U P B AWH.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Lop NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz23.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM & Links & W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Lop
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call a(function_body f0)e ->
reached Qz1e.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w(w2n op))) ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(early_handler_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(warm_inv_anch input ctxt s0 k lower a u e e ev rec started_mark(function_body f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(early_handler_warm a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
destruct(disp_anch_244_250 start a u ev rec(w2n op)Lop(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e f0 Kind Rl Re Fe=>WWcb e f0 Kind Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;exact(NLz Bad)].
Qed.

Theorem priced_read_dispatch input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_lookup_handles start lower ->bb_aw_head start lower ->bb_disp_res5 start lower ->bb_disp_res4 start lower.
Proof.
intros D start U P B AWH Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena.
destruct(classic(w2n op=244 \/w2n op=250))as[Lop|NLop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(fun H=>False_ind _(NLop H))P2 Arena). }
destruct(classic(exists z,launch_success_at a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(fun _=>Lz)P2 Arena). }
apply(disp_observed_lift start x y u pc Bx Run Ey P2).
exact(priced_read_dispatch_watch input ctxt s0 k lower D U P B AWH head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Lop NLz).
Qed.
End Qz2e98.

Module Qz2e99.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Import Qz2e73.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Import Qz2386 Qz223b Qz1b56 Qz480.
Import Qzfc Qz2e77 Qz2385.
Lemma paid_after_price op (mid x:S) val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped mid ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
message_setup_state mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes mid bs pl rows n bo arr tx log builder msg fence first ->
priced_address mid ev val ->priced_lookup_key mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price(paid_tail op)) mid site x ->calls_here site(strlit "ext_code_of")args ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply bind_same. }
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & u & E & R)];[discriminate Mark|].
inversion E;subst.
- pose proof(excluded_reach _ _ ext_closed _ _ _ _ (proj1(M:mapped g)) gate_no_ext R)as No.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
- match goal with Run:evaluate(delegation_gate,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(mapped_preserved _ _ _ _ Gate (M:mapped g))as Mu.
destruct(only_binding _ _ _ _ (proj1(proj2(paid_route op Op))) Mu R Mark)as(-> & ->).
destruct(priced_gate_lookup_indexes g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr (or_introl eq_refl)
(message_setup_same mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(lookup_indexes_data mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(priced_lookup_key_data mid g _ _ _ Pr eq_refl eq_refl eq_refl)(priced_address_data mid g _ _ eq_refl Placed) Dl (Project 1) Gate)
as(Iu & (flag & key & fee & Form & Ku) & Loc).
destruct(proj2(proj2(paid_route op Op)))as(rest & Eq);rewrite Eq in Here;destruct Here as(_ & <-).
refine(fixed_read_seed_var u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold has_word;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma paid_pricing_sites input ctxt s0 k lower op z (s x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(masked_operand_name op)(ev+n2w 240)%w ->
inner_read_setup (funds_setup op)z P ->
reached(funds_setup op)z(paid_price op)s ->
(forall ls rt,Qz81.entry_call s(strlit "calculate_delegation_cost")[Var Local(masked_operand_name op)]cost_program ls rt ->
reached Qz1e.entry_call start cost_program(set_locals ls(dec_clock s))) ->
reached(paid_price op)s site x ->lower<=clock x ->
calls_here site(strlit "ext_code_of")args ->Qz81.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
fixed_read_seed(set_locals ls0(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
set(orig:=(ev+n2w 240)%w)in *.
assert(Range:w2n heap_limit<=w2n orig /\w2n orig+20<=dimword 64).
{ pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(reach_first _ _ _ _ R)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold paid_price,price_and_warm in Edge;inversion Edge;subst;
match goal with E:Qz81.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *;

assert(Aen:has_word en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(lookup_indexes_data s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(only_binding _ _ _ _ (proj1(binding_checks 244 (or_introl eq_refl))) (Ms:mapped en) Tail Mark)as(-> & ->).
destruct Here as(_ & <-).
exact(fixed_read_seed_var en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(cost_program,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x0 y E;apply(message_setup_same x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
pose proof(Code _ s _ ls _ At (conj eq_refl eq_refl) Enter (Same s en eq_refl Live))as Inner.


pose proof(path_clock_bound _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(delegation_returns_placed_address en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr (Same s en eq_refl Live)Call Inner)as Placed;
pose proof(delegation_from_code en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr (Same s en eq_refl Live)Call Inner)as Py;
destruct(local_price_indexes input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D (Real _ _ Enter) U Saved ltac:(lia) Floor Ien Order Aen (proj1 Range)(proj2 Range) Call)as(Iy & Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
refine(paid_after_price op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op (mapped_preserved _ _ _ _ Call Ms) Fr Floor Order (Same y mid eq_refl Py)
(lookup_indexes_data y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(priced_address_data y mid ev rv eq_refl Placed)(priced_lookup_key_data y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here Ex)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma fixed_paid_handler_seed input ctxt s0 k lower op (e x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
reached Qz1e.entry_call start(function_body(opcode_decl op))e ->
reached(funds_setup op)e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
calls_here site f args ->Qz81.entry_call x f args p ls rt ->fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
destruct Kind as[->| ->].
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (proj1(paid_route op Op))
e x site (proj1 M) At Mark)as(s & Price & Tail).
destruct(paid_price_reached op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live & Ix & _) & Orig).
refine(paid_pricing_sites input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op (path_mapped _ _ _ _ M Price) Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ (strlit "calculate_delegation_cost") [Var Local(masked_operand_name op)] Reach Price (conj eq_refl eq_refl))as(a & R & Call).
exact(reached_child _ _ _ _ _ _ R(call_site_child s a _ _ _ l ty Call Enter)).
- destruct(paid_shapes op Op)as(Closed & Scan).
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)Scan At)as No.
assert(Shape:price_site site=true /\args=[Var Local(masked_operand_name op)]).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[wrong_price]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark & ->).
destruct(paid_price_reached op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J At Mark)as((_ & Ix & _) & Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & Args & Look & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists (ev+n2w 240)%w.
refine(conj Floor(conj Order(conj _(conj eq_refl(or_introl _))))).
{ lazymatch goal with |-lookup_indexes ?en _ _ _ _ _ _ _ _ _ _ _ _ =>exact(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) end. }
pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma paid_handler_seed input ctxt s0 k lower op (e x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
reached Qz1e.entry_call start(function_body(opcode_decl op))e ->
reached(funds_setup op)e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
calls_here site f args ->Qz81.entry_call x f args p ls rt ->code_read_seed(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
exact(forget_read_seed _ bs pl rows n bo arr tx log builder msg fence first
(fixed_paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fr Floor Order J Cb Reach At Low Kind Here En)).
Qed.
Lemma paid_handler_read input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(handler_setup_writer f W Ne Nw)as Kind.
refine(light_read_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At _ Kind Here Enter).
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qz2e99.

Module Qz2e9a.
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
Import Qz1f3e Qz2079 Qz207e Qz206a Qz2078 Qz207a Qz1959 Qz2e65 Qzcb8 Qz1fbc Qz1 Qz1f0 Qz1393 Qzcc3 Qz31b Qzcc2 Qz1454 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz1fc3 Qz1e Qz1ff3 Qz208 Qz2e92 Qz173 Qz1fbd.
Import Qz2e93 Qz2e94 Qz2c8 Qz31e Qz3 Qz54 Qz2069 Qz2074 Qz2008 Qz206d Qz1bee Qz479 Qz1a9 Qz2072 Qz206b Qz23 Qz872 Qz1cc Qz18 Qz2ac Qz207c Qz207f Qz2d79 Qz2dfe Qz2d0f Qz2d78.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qz1aac Qz1be2 Qz1310 Qz12fe Qz133c Qz24f3 Qze97 Qzf0c Qz1345 Qz1da Qzf46 Qzf Qz1b4 Qz1b3 Qz1f4d Qz10 Qzc Qz1b0 Qz1fc6 Qz1b9 BBCopy Qz8c Qz46f Qz188a Qzde.
Import ListNotations.


Import Qz2e95 Qz2e96 Qz2e76 Qz207d Qz189a Qzf6f.

Import Qz2e97.

Import Qz2075 BBCall Qzfc Qz1b56 Qz2e98 Qz2e77 Qz2e99.
Definition call_lookup_handles(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->
forall bs pl rows n bo arr tx log builder msg fence first,
active_warm_driver bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->
lookup_handles (dec_clock x) bs pl rows n bo arr tx log builder msg fence first.


Lemma priced_handles start lower:call_lookup_handles start lower ->active_lookup_handles start lower.
Proof.
intros B head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Lop.
exact(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch (or_intror(or_intror Lop))).
Qed.

Definition alive_writer {F}(start:state 64 F) lower:=forall s u e ev rec,reached Qz1e.entry_call start frame_dispatch_call s ->evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->
reached frame_dispatch_call s(function_body guestFn_op_call)e ->reached Qz1e.entry_call start(function_body guestFn_op_call)e ->
state_frame e=state_frame(dispatch_entry s(n2w 241)) ->executing_stack_state s ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
forall site f args,f=strlit "is_account_alive" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body guestFn_op_call))e(rjbL e ev rec)site f args.



Theorem paid_call input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
call_lookup_handles start lower ->bb_aw_head start lower ->
bb_ww_callWS start lower ->bb_ww_callGS start lower ->alive_writer start lower ->bb_disp_res7 start lower ->bb_disp_res6 start lower.
Proof.
intros D start U P B AWH WS GS Alive Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz23.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,launch_success_call a z /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(disp_observed_lift start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM & Links & W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch (or_introl E241)
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match disp_anch_241 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
_ Body with or_introl ok=>ok | or_intror bad=>False_ind _ (NLz bad) end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(warm_inv_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>WS a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap z p ls rt site args R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(ga_inv_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>GS a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap z p ls rt site args R Here En)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;exact(Alive a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap site f args Al Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
assert(Op:241=241 \/241=242)by auto.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
exact(paid_handler_read input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.
End Qz2e9a.

Module Qz2e9b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz3 Qzf94 Qz318 Qz18 Qz2071 Qz31e Qz81 Qz1cc Qz5 Qzf73 Qz2072 Qz2070.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.

Import Qz2ac Qz1 Qzf97 ReachKey Qzf8a Qz872 Qzf6f Qzf8c Qz206f Qz1f22 Qz55 Qz54 Qzde Qz4f Qze3 Qze1.

Import Qz1c63 Qz4f5 Qzf75 Qzf71 Qzf6e Qz2c8.
Import Qz173 Qz871 Qz2e75 Qz223b Qz2385 Qz2e76 Qz17b Qzf70 Qzf74 Qz17a Qz479 Qzf90.
Example paid_warm_check op:(op=241 \/op=242) ->
rrk_check wcall wcx (before_price_leaf op) warm_prefix_allow (masked_operand_name op)(funds_rest op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity] end;reflexivity. Qed.


Theorem paid_gas_setup {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first site f args:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
(f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->
preserves_invocation(funds_rest op)s (fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first)site f args.
Proof.
intros M Fr Root Sep Kind u body ls rt r t At Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs & _ & Look & _).
set(en:=set_locals ls(dec_clock u))in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=expansion_cost \/body=function_body guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look).
- left;assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb [One;One;One;One]);(strlit "n1",Comb [One;One;One;One]);(strlit "s2",Comb [One;One;One;One]);(strlit "n2",Comb [One;One;One;One])],(expansion_cost,Comb [One;One])))by(vm_compute;reflexivity).
exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(message_setup_slot_frame u t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep (setup_helper_globals en t body r B (proj1 Mu) Run) Dom End);[|exact Live].
intros addr Away;assert(Safe:table_writes_separate body en addr).
{ destruct B as[->| ->].
- apply(expansion_cost_separates_address en ev addr (proj1 Mu) Ev);apply Away;cbn;auto.
- apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 Mu) Ev (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl).
intros i [<-|[<-|[]]];apply Away;cbn;auto. }
exact(run_memory_cell body en addr (proj1 Mu) Safe (body,en)(reached_root _ _) (Qz17b.checked_callee _ _ _ _ _ _ (proj1 Mu) Enter) r t Run).
Qed.

Lemma paid_warm_cost {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_rest op)s P ->
forall site args,calls_here site(strlit "calculate_delegation_cost")args ->
operand_invocation(funds_rest op)s P(masked_operand_name op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args.
Proof.
intros M Ev Root P Code site args Here x p ls rt rv t R Px _ Entry Run.
pose proof(path_mapped _ _ _ _ M R)as Mx.
set(en:=set_locals ls(dec_clock x))in *.
assert(Pen:P en)by(exact(message_setup_same x en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Px)).
pose proof Entry as(vs & _ & L & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fd L)as ->.
apply(delegation_from_code en t ev rec root bs pl rows n bo arr tx log builder msg fence first rv Mx Ev Root Pen Run).
exact(Code site x args ls rt R Here Entry Pen).
Qed.

Theorem paid_invocation {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in

forall site f args,early_allow f=true ->calls_here site f args ->returned_invocation(funds_rest op)s P site f args.
Proof.
intros M Fr Root Sep P site f args Check Here;unfold early_allow in Check;apply orb_true_iff in Check as[Effect|Pure].
+ apply orb_true_iff in Effect as[X|X];apply bool_decide_spec in X;intros x b ls rt rv t At Px Enter Run;
eapply(paid_gas_setup op s ev rec root bs pl rows n bo arr tx log builder msg fence first site f args M Fr Root Sep ltac:(intuition congruence) x b ls rt (Some(panSem.Return rv)) t At Px Enter Run Logic.I);intuition congruence.
+ intros x p ls rt rv t At Px Enter Run;destruct Enter as(vs & A & Look & _);pose proof(path_code _ _ (proj1 M) _ _ At)as C;rewrite C in Look.
pose proof(arithmetic_reader_sound 12 f Pure vs p ls rt Look (set_locals ls(dec_clock x)) t _ C Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(message_setup_same x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.

Theorem paid_at_marker {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in

(forall site args,calls_here site(strlit "calculate_delegation_cost")args ->
operand_invocation(funds_rest op)s P(masked_operand_name op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args) ->
P s ->has_word s(masked_operand_name op)(ev+n2w 240)%w ->
forall mark allow,forallb(excluded_entry mark allow)(functions guestAst)=true ->
rrk_check mark allow(before_price_leaf op)warm_prefix_allow(masked_operand_name op)(funds_rest op)=true ->
forall site t,reached(funds_rest op)s site t ->mark site=true ->P t /\has_word t(masked_operand_name op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Root Geo P CD Ps Key mark allow Closed Check site t R Mk.
assert(Tr:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y).
{ intros x y E;apply(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);
[exact(f_equal(@memory_globals _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(paid_invocation op s ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Geo)as Call.
assert(Leaves:forall q,before_price_leaf op q=true ->forall x y,reached(funds_rest op)s q x ->P x ->has_word x(masked_operand_name op)(ev+n2w 240)%w ->
evaluate(q,x)=(None,y) ->P y).
{ intros q L x y Rq Px Kx E;unfold before_price_leaf in L;apply orb_true_iff in L as[L|L].
- pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q L x y None (path_code _ _ (proj1 M) _ _ Rq) E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
- assert(Orig:q=original_warm(masked_operand_name op))by(destruct q;try discriminate;apply andb_true_iff in L as[_ Eq];now apply bool_decide_spec in Eq).
subst q.
exact(original_warm_returns x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M Rq)Fr Root Px Kx E). }
assert(Calls:forall site' f args,warm_prefix_allow f=true ->calls_here site' f args ->
operand_invocation(funds_rest op)s P(masked_operand_name op)(ev+n2w 240)%w site' f args).
{ intros site' f args A Here;unfold warm_prefix_allow in A;apply orb_true_iff in A as[A|A].
- intros x b ls' rt' rv y Rx Px _ En E;exact(Call site' f args A Here x b ls' rt' rv y Rx Px En E).
- apply bool_decide_spec in A;subst f;exact(CD site' args Here). }
destruct(rrk_sound mark allow(before_price_leaf op)warm_prefix_allow(masked_operand_name op)(funds_rest op)s P(ev+n2w 240)%w
Tr Leaves Calls Closed(funds_rest op)Check s site t(proj1 M)(reached_root _ _)Ps Key R Mk)as(Pt & Kt).
exact(conj Pt Kt).
Qed.
End Qz2e9b.

Module Qz2e9c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Import Qz2e73.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Import Qz2386 Qz223b Qz1b56 Qz480.
Import Qz2385 Qz2e9b.
Lemma paid_binding_word op (mid x:S) val ev:
(op=241 \/op=242) ->mapped mid ->priced_address mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price(paid_tail op)) mid delegated_warm x ->exists key,has_word x(strlit "code_address")key.
Proof.
intros Op M Placed Dl At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & u & E & R)];[discriminate Bad|].
inversion E;subst.
- refine(delegated_gate_word g x val ev M (priced_address_data mid g ev val eq_refl Placed) Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as <- end;apply bind_same.
- match goal with Run:evaluate(delegation_gate,g)=(None,u)|-_=>pose proof(mapped_preserved _ _ _ _ Run (M:mapped g))as Mu end.
destruct(only_binding _ _ _ _ (proj1(proj2(paid_route op Op))) Mu R eq_refl)as(Bad & _).
destruct Op as[->| ->];discriminate Bad.
Qed.
Lemma paid_priced_word op main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->
mapped start ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup main start P ->
reached main start(price_and_warm name(paid_tail op))s ->P s ->
reached(price_and_warm name(paid_tail op))s delegated_warm x ->
exists key,has_word x(strlit "code_address")key.
Proof.
intros Op M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;
match goal with E:Qz81.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *.
- destruct(only_binding _ _ _ _ (proj1(binding_checks 244 (or_introl eq_refl))) (Ms:mapped en) Tail eq_refl)as(Bad & _);discriminate Bad.
- match goal with R:evaluate(cost_program,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x0 y E;apply(message_setup_same x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
pose proof(Code _ s _ ls _ At (conj eq_refl eq_refl) Enter (Same s en eq_refl Live))as Inner.

match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>
pose proof(delegation_returns_placed_address en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root (Same s en eq_refl Live)Call Inner)as Placed;
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
refine(paid_binding_word op mid x rv ev Op (mapped_preserved _ _ _ _ Call Ms)(priced_address_data z mid ev rv eq_refl Placed) _ Tail)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem paid_handler_warm (s e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->opcode_decl op=f0 ->
mapped e ->state_frame e=state_frame(dispatch_entry s(n2w op)) ->
frame_record ev ->executing_stack_state s ev rec ->guest_arenas s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
inner_read_setup (funds_setup op)e P ->
forall site x args p ls rt,reached(funds_setup op)e site x ->calls_here site(strlit "warm_address")args ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->
warm_seeds rec(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(setup_at_entry s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(funds_scan op Op)as(Cut & Only & Scan & _).
destruct(chain_reach wcall wcx(masked_operand_name op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe (or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(wcall_here _ _ _ Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz Scan).
assert(Code:inner_read_setup (funds_rest op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh (reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(paid_warm_cost op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(paid_at_marker op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe (or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(wcall_here _ _ _ Here eq_refl))as(Px & Kx).
assert(Word:exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr).
{ destruct(wmark(masked_operand_name op)site)eqn:Mk.
- apply wmark_shape in Mk;subst site;destruct Here as(_ & <-).
exists (ev+n2w 240)%w;exact(warm_actual_operand x _ _ p ls rt (path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(funds_other_warm op e x site args Op M At Here Mk)as(-> & ->).
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (proj1(paid_route op Op))
e x delegated_warm (proj1 M) At eq_refl)as(mid & Price & Tail).
destruct(paid_price_reached op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm & _) & _).
destruct(paid_priced_word op _ e mid x (masked_operand_name op) ev rec ev bs pl rows n bo arr tx log builder msg fence first
Op M Fe Fe (or_introl eq_refl)Cb Price Pm Tail)as(key & Word).
exists key;exact(warm_actual_operand x _ key p ls rt (path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr & Addr).
pose proof Px as(_ & _ & (Ex & _) & _).
exact(warm_seeds_setup _ ev rec ev bs pl rows n bo arr tx log builder msg fence first addr
(message_setup_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px) Ex Addr(heap_limit_rec s ev rec Sx)).
Qed.

Lemma paid_warm_seeds input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
forall site x args p ls rt,reached(funds_setup op)e site x ->calls_here site(strlit "warm_address")args ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
exact(paid_handler_warm a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba (proj1 Ix) Links W1 W2 J Cb).
Qed.
End Qz2e9c.

Module Qz2e9d.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.

Import Qz2c8 Qz318 Qz2070 Qz2240 Qz223b Qz31e Qz173.
Import ListNotations.
Open Scope N_scope.

Definition nested_getter (q:prog 64):=negb(sender_site q) &&
match q with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "get_account")
|_=>false end.
Definition getter_bad:=Eval vm_compute in grow_bad nested_getter [] 20.
Definition getter_allow f:=negb(member_name getter_bad f) || bool_decide(f=strlit "ext_code_of") ||
bool_decide(f=strlit "calculate_delegation_cost").
Definition getter_safe:=excludes_site nested_getter getter_allow.
Definition getter_entry(item:funname*(list(varname*shape)*(prog 64*shape))):=
bool_decide(fst item=strlit "ext_code_of") || excluded_entry nested_getter getter_allow item.

Example getter_closed:forallb getter_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example getter_roots op:(op=241 \/op=242) ->getter_safe(funds_setup op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Lemma getter_table fs f ps body sh:
forallb getter_entry fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs) f=Some(ps,(body,sh)) ->
getter_allow f=true ->f=strlit "ext_code_of" \/getter_safe body=true.
Proof.
intros Closed D A;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _) as [v|] eqn:H;[|discriminate];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite forallb_forall in Closed;specialize(Closed _ H).
unfold getter_entry,excluded_entry in Closed;cbn [fst snd] in Closed;rewrite A in Closed.
apply orb_true_iff in Closed as[Yes|No];[left;now apply bool_decide_spec in Yes|right;exact No].
Qed.
Lemma getter_lookup f ps body sh:FLOOKUP guest_table f=Some(ps,(body,sh)) ->
getter_allow f=true ->f=strlit "ext_code_of" \/getter_safe body=true.
Proof. exact(getter_table (functions guestAst) f ps body sh getter_closed). Qed.
Local Opaque guestAst guest_table getter_bad.
Lemma getter_body {F} (s:state 64 F) f args b ls rt:
code s=guest_table ->entry_call s f args b ls rt ->getter_allow f=true ->f=strlit "ext_code_of" \/getter_safe b=true.
Proof.
intros C (vs & _ & L & _) A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [body sh]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(getter_lookup f ps body sh D A).
Qed.

Section Origin.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition from_ext (q:prog 64)(u:state 64 F):=exists site x args ls rt,
reached root start site x /\calls_here site(strlit "ext_code_of")args /\
entry_call x(strlit "ext_code_of")args q ls rt /\u=set_locals ls(dec_clock x).

Lemma getter_child p (s:state 64 F) q u:code s=guest_table ->
reached root start p s -> child_run p s q u ->getter_safe p=true ->
getter_safe q=true \/from_ext q u.
Proof.
intros C At Step;destruct Step;unfold getter_safe;cbn [excludes_site];intros Q;
try solve[left;exact Q];apply andb_true_iff in Q as [_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- assert(A:getter_allow f=true)by(destruct kind as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto).
destruct(getter_body _ _ _ _ _ _ C H A)as[->|Ok];[right;do 5 eexists;exact(conj At(conj(conj eq_refl eq_refl)(conj H eq_refl)))|left;exact Ok].
- apply andb_true_iff in Q as[A _].
destruct(getter_body _ _ _ _ _ _ C H A)as[->|Ok];[right;do 5 eexists;exact(conj At(conj(conj eq_refl eq_refl)(conj H eq_refl)))|left;exact Ok].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.

Lemma ext_children (x:state 64 F) args q ls rt u b:
code x=guest_table ->entry_call x(strlit "ext_code_of")args q ls rt ->
child_run q (set_locals ls(dec_clock x)) b u ->getter_safe b=true.
Proof.
intros C (vs & _ & L & _) E.
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fc L)as Eq;rewrite Eq in E.
assert(Sh:exists t,function_body guestFn_ext_code_of=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]t /\getter_safe t=true)by(eexists;split;[reflexivity|vm_compute;reflexivity]).
destruct Sh as(t & Sh & Safe).
rewrite Sh in E;inversion E;subst;try exact Safe.
match goal with En:entry_call _ _ _ _ _ _|-_=>
destruct(getter_body _ _ _ _ _ _ (C:code(set_locals ls(dec_clock x))=guest_table) En ltac:(vm_compute;reflexivity))as[Bad|Ok];[discriminate Bad|exact Ok] end.
Qed.
Theorem getter_origin q u:code start=guest_table ->getter_safe root=true ->
reached root start q u ->nested_getter q=true ->from_ext q u.
Proof.
intros C Safe R Mark.
assert(J:getter_safe q=true \/from_ext q u).
{ clear Mark;induction R;[now left|].
destruct IHR as[A|(site & x & args & ls & rt & At & Here & Enter & ->)].
- exact(getter_child _ _ _ _ (path_code _ _ C _ _ R) R H A).
- left;exact(ext_children _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Enter H). }
destruct J as[J|J];[|exact J].
unfold getter_safe in J;destruct q;cbn[excludes_site]in J;rewrite Mark in J;discriminate J.
Qed.
End Origin.
End Qz2e9d.

Module Qz2e9e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Import Qz2e73.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Import Qz2386 Qz223b Qz1b56 Qz480.
Import Qzfc Qz2e77 Qz2385.
Import Qz2e9d Qz2e99 Qz2240 Qz1c5b Qz128a Qz129a.

Lemma ext_getter_seed (x:S) args p ls rt:
mapped x ->code_read_seed x ->
calls_here (function_body guestFn_ext_code_of)(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->ga_rt(set_locals ls(dec_clock x)).
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & _ & _ & R & I & Addr & Target)
(_ & <-) (vs & Av & L & _).
change(extra.OPT_MMAP (eval x)[Var Local(strlit "addr")]=Some vs)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key.
match goal with |-runtime_message_tables ?en _ _ _ _ _ _ _ _ _ _ _ _ /\ _ =>
exact(conj(runtime_tables_data x en _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl)
(conj(proj1(key_facts_of_lookup en bs tx key (read_indexes_state_frame x en _ _ eq_refl I)
(lookup_key_data x en _ _ _ Target eq_refl eq_refl eq_refl)))eq_refl))
end.
Qed.
Lemma paid_nested_seed input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
calls_here site(strlit "get_account")args ->sender_site site=false ->
forall v b l ty,reached(funds_setup op)e site v ->
Qz81.entry_call v(strlit "get_account")args b l ty ->ga_rt(set_locals l(dec_clock v)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
assert(Mk:nested_getter site=true).
{ unfold nested_getter;rewrite No;destruct site;cbn[calls_here]in Here0;try contradiction;destruct Here0 as[-> _];reflexivity. }
destruct(getter_origin _ _ _ _ (proj1 M)(getter_roots op Op)Rv Mk)as(q0 & x & av & ls & rt & At & Here & Enter & ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fc Look)as Eq;subst site.
refine(ext_getter_seed _ _ _ _ _ (Mx:mapped(set_locals ls(dec_clock x))) _ Here0 Entry).
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0 (strlit "ext_code_of") av (function_body guestFn_ext_code_of) ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At _ (or_introl eq_refl) Here Enter).
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qz2e9e.

Module Qz2e9f.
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
Import Qz1f3e Qz2079 Qz207e Qz206a Qz2078 Qz207a Qz1959 Qz2e65 Qzcb8 Qz1fbc Qz1 Qz1f0 Qz1393 Qzcc3 Qz31b Qzcc2 Qz1454 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz1fc3 Qz1e Qz1ff3 Qz208 Qz2e92 Qz173 Qz1fbd.
Import Qz2e93 Qz2e94 Qz2c8 Qz31e Qz3 Qz54 Qz2069 Qz2074 Qz2008 Qz206d Qz1bee Qz479 Qz1a9 Qz2072 Qz206b Qz23 Qz872 Qz1cc Qz18 Qz2ac Qz207c Qz207f Qz2d79 Qz2dfe Qz2d0f Qz2d78.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qz1aac Qz1be2 Qz1310 Qz12fe Qz133c Qz24f3 Qze97 Qzf0c Qz1345 Qz1da Qzf46 Qzf Qz1b4 Qz1b3 Qz1f4d Qz10 Qzc Qz1b0 Qz1fc6 Qz1b9 BBCopy Qz8c Qz46f Qz188a Qzde.
Import ListNotations.


Import Qz2e95 Qz2e96 Qz2e76 Qz207d Qz189a Qzf6f.

Import Qz2e97.

Import Qz2075 BBCall Qzfc Qz1b56 Qz2e98 Qz2e77 Qz2e99.
Import Qz2e9a Qz2e9c.
Import Qz1f22 Qz2e9e Qz2240.
End Qz2e9f.

Module Qz2ea0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Import Qz2e73.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Import Qz2386 Qz223b Qz1b56 Qz480.
Import Qzfc Qz2e77 Qz2385.

Import Qz2e78 Qz2240 Qz2377.

Definition after_paid_code op:=match paid_tail op with DecCall _ _ _ _ t=>t|_=>panLang.Skip end.
Lemma paid_code_shape op:(op=241 \/op=242) ->
paid_tail op=actual_code_binding(after_paid_code op).
Proof. intros[->| ->];reflexivity. Qed.

Example alive_code_path:
route_to ext_marker alive_call alive_clear(funds_setup 241)=Some(paid_tail 241) /\
alive_clear(strlit "ext_code_of")=true.
Proof. split;vm_compute;reflexivity. Qed.
Example sender_code_path op:(op=241 \/op=242) ->
route_to ext_marker sender_site sender_clear(funds_setup op)=Some(paid_tail op) /\
sender_clear(strlit "ext_code_of")=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Lemma paid_code_success input ctxt s0 k lower op (e x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site mark allow:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
reached Qz1e.entry_call start(function_body(opcode_decl op))e ->
reached(funds_setup op)e site x ->lower<=clock x ->
forallb(excluded_entry mark allow)(functions guestAst)=true ->
route_to ext_marker mark allow(funds_setup op)=Some(paid_tail op) /\allow(strlit "ext_code_of")=true ->
mark site=true ->mark(paid_tail op)=false ->
exists z,reached(funds_setup op)e(after_paid_code op)z /\reached(after_paid_code op)z site x /\
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Closed (Route & Ok) Mark No.
destruct(route_to_sound ext_marker mark allow Closed _ _ Route e x site (proj1 M) At Mark)as(s & Price & Tail).
pose proof(path_mapped _ _ _ _ M Price)as Ms.
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & u & Edge & Rest)];[congruence|].
pose proof(reached_child _ _ _ _ _ _ Price Edge)as Child.
rewrite(paid_code_shape op Op)in Edge;unfold actual_code_binding in Edge;inversion Edge;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ Closed _ _ _ _ _ _ (proj1 Ms)H Ok)as Safe;
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
pose proof Enter as(vs & _ & L & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fc L)as ->.
assert(Here:calls_here(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(paid_code_shape op Op);split;reflexivity).
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Reach Price Here)as(a & R & Call).
pose proof(path_clock_bound _ _ _ _ Rest)as Bound.
pose proof(path_clock_bound _ _ _ _ (reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge) Rest))as T1.
destruct(exact_handler_seed input ctxt s0 k lower op e s ev rec bs pl rows n bo arr tx log builder msg fence first _ _ _ _ _
D U Saved Op M Fr Floor Order J Cb Reach Price ltac:(lia) Here Enter)as(Ix & key & Addr & Target).
eexists;split;[exact Child|split;[exact Rest|]].
lazymatch goal with B:evaluate(_,set_locals ?ls(dec_clock s))=(Some(panSem.Return ?rv),?y)|-_ =>
change(clock x<=clock y)in Bound;
pose proof(local_ext_indexes input ctxt s0 k _ y rv lower bs pl rows n bo arr tx log builder msg fence first key D
(reached_child _ _ _ _ _ _ R(call_site_child s a _ _ _ ls _ Call Enter)) U Saved ltac:(lia) Floor Ix Order Addr Target B)as Iy;
apply(lookup_indexes_frame y);[reflexivity|exact Iy]
end.
Qed.

Fixpoint alive_path (q:prog 64):bool:=
if alive_call q then
match q with
|DecCall _ _ f _ t=>alive_clear f && excludes_site alive_call alive_clear t
|_=>false end
else match q with
|Dec _ _ _ t=>alive_path t
|Seq p t=>alive_path p &&excludes_site alive_call alive_clear t
|If _ p t=>alive_path p &&alive_path t
|panLang.Skip=>true
|_=>false end.
Example paid_alive_path:alive_path(after_paid_code 241)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma alive_path_frame {F} p:alive_path p=true ->forall(s x:state 64 F)site,
code s=guest_table ->reached p s site x ->alive_call site=true ->state_frame x=state_frame s.
Proof.
induction p;intros Scan st0 st1 site C At Mk;cbn[alive_path alive_call]in Scan;try discriminate Scan;
try solve[match type of Scan with context[if ?b then _ else _]=>destruct b in Scan;discriminate Scan end];
destruct(reach_first _ _ _ _ At)as[(_ & <-)|(q & u & Edge & Tail)];try reflexivity;
pose proof(child_code _ _ _ _ C Edge)as Cu;inversion Edge;subst.
- exact(IHp Scan _ _ _ Cu Tail Mk).
- apply andb_true_iff in Scan;exact(IHp1(proj1 Scan) _ _ _ Cu Tail Mk).
- apply andb_true_iff in Scan;pose proof(excluded_reach _ _ alive_closed _ _ _ _ Cu (proj2 Scan) Tail);congruence.
- apply andb_true_iff in Scan;match type of Tail with reached(if ?b then _ else _)_ _ _=>destruct b end;
[exact(IHp1(proj1 Scan) _ _ _ Cu Tail Mk)|exact(IHp2(proj2 Scan) _ _ _ Cu Tail Mk)].
- match type of Scan with context[if ?b then _ else _]=>destruct b eqn:Cond in Scan end;[|discriminate Scan].
apply andb_true_iff in Scan.
match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ alive_closed _ _ _ _ _ _ C E (proj1 Scan))as Safe;
pose proof(excluded_reach _ _ alive_closed _ _ _ _ Cu Safe Tail);congruence end.
- match type of Scan with context[if ?b then _ else _]=>destruct b eqn:Cond in Scan end;[|discriminate Scan].
apply andb_true_iff in Scan;pose proof(excluded_reach _ _ alive_closed _ _ _ _ Cu (proj2 Scan) Tail);congruence.
Qed.
End Qz2ea0.

Module Qz2ea1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Import Qz2e73.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Import Qz2386 Qz223b Qz1b56 Qz480.
Import Qzfc Qz2e77 Qz2385.
Import Qz2e9d Qz2e99 Qz2240 Qz1c5b Qz128a Qz129a.

Import Qz24ff Qz2ea0 Qz2377 Qz206d.
Lemma paid_alive_writer input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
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
preserves_invocation(before_mark funds_mark(function_body f0))e(rjbL e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
refine(alive_inv_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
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
pose proof(lookup_indexes_frame z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM & _ & Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(funds_alive_operand 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) M Fe (proj1 J) site x args p ls rt At Here Enter).
Qed.
End Qz2ea1.

Module Qz2ea2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Import Qz2e73.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Import Qz2386 Qz223b Qz1b56 Qz480.
Import Qzfc Qz2e77 Qz2385.

Import Qz2e78 Qz2240 Qz2377.

Import Qz159 Qzdde Qze99 Qz1302 Qz50 Qz51 Qz1c19 Qz498 Qzf74 Qz17b Qz17a Qz1b51 Qz4f5 Qzf6e.
Import Qz2e79 Qz2ea0 Qz239f Qz2862 Qz2e9 Qz15ea Qzfa1 Qz7 Qz221b Qz24fe.

Definition sender_before op:=before_mark paid_expand_mark(after_paid_code op).
Definition sender_tail op:=match route_to paid_expand_mark sender_site sender_clear(after_paid_code op)with
|Some(Seq _ tail)=>tail|_=>panLang.Skip end.
Definition sender_expansion op:=Seq(discard "extend_memory"[quote_arg])(sender_tail op).
Definition sender_leaf q:=launch_store q ||arithmetic_read_only(arithmetic_reader 12)q.
Definition sender_allow f:=arithmetic_reader 12 f ||bool_decide(f=strlit "charge_gas") ||
bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "is_account_alive").

Lemma sender_route op:op=241 \/op=242 ->
route_to paid_expand_mark sender_site sender_clear(after_paid_code op)=Some(sender_expansion op) /\
checked_sequence_spine paid_expand_mark expansion_clear(after_paid_code op)=true /\
checked_binding_spine sender_site sender_clear(sender_tail op)=true /\
fallthrough_check sender_leaf sender_allow(sender_before op)=true /\
fallthrough_check sender_leaf (fun _=>false)(before_mark sender_site(sender_tail op))=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Section Contexts.
Context {F:Type}(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:=(fun x:state 64 F=>sender_indexes x ev bs pl rows n bo arr tx log builder msg fence first).
Lemma sender_flow main(s t:state 64 F) allow:
frame_record ev ->mapped s ->P s ->fallthrough_check sender_leaf allow main=true ->
(forall site f args,allow f=true ->calls_here site f args ->returned_invocation main s P site f args) ->
evaluate(main,s)=(None,t) ->P t.
Proof.
intros Fe M I Check Calls Run.
refine(fallthrough_check_sound main s P (sender_index_frame ev bs pl rows n bo arr tx log builder msg fence first)
sender_leaf allow _ Calls main Check s t(reached_root _ _) I Run).
intros q Pass x y R J E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;exact(sender_store_step ev bs pl rows n bo arr tx log builder msg fence first Fe x y _ _ Store J E).
- pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) q Read x y None (path_code _ _ (proj1 M) _ _ R) E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);destruct J as(V & Ix).
split;[rewrite(f_equal snd Data:globals y=globals x);exact V|].
exact(lookup_indexes_data x y _ _ _ _ _ _ _ _ _ _ _ _ Ix Data D B).
Qed.
End Contexts.
End Qz2ea2.

Module Qz2ea3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Import Qz2e73.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Import Qz2386 Qz223b Qz1b56 Qz480.
Import Qzfc Qz2e77 Qz2385.

Import Qz2e78 Qz2240 Qz2377.

Import Qz159 Qzdde Qze99 Qz1302 Qz50 Qz51 Qz1c19 Qz498 Qzf74 Qz17b Qz17a Qz1b51 Qz4f5 Qzf6e.
Import Qz2e79 Qz2ea0 Qz239f Qz2862 Qz2e9 Qz15ea Qzfa1 Qz7 Qz221b Qz24fe.

Import Qz2ea2 Qz3e4 Qz17c Qz7ca.

Example paid_keeps_active op:(op=241 \/op=242) ->keeps_key(strlit "ev")leaves_active(funds_setup op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
End Qz2ea3.

Module Qz2ea4.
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

Import Qz4f5 Qz1a8 Qz223b Qz2240 Qz2862 Qz2e9 Qz496 Qz1af7 Qz1ac0 Qzd4 Qz3 Qz2b5 Qzfcc Qz1197 Qz189e Qzd7b Qz4a Qzde Qz2c8 Qzfc Qz17b Qz127b Qz1c19 Qz1bec Qz477 Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qz2c Qze6a Qz2ac Qz239f Qz498 Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz491 Qz5 Qz12c1 Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Qz1c29.
Import ListNotations.
Definition prior_expand op:=before_mark paid_expand_mark(funds_setup op).
Definition prior_bnd f:=no_getter f &&negb(bool_decide(f=strlit "extend_memory")).
Lemma prior_check op:op=241 \/op=242 ->
checked_extra_effects launch_store(effect_function prior_bnd 5)(prior_expand op)=true /\
checked_sequence_spine paid_expand_mark expansion_clear(funds_setup op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Theorem prior_expand_light {F} op(e y o:state 64 F) ev rec r:
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(funds_setup op)e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(prior_expand op,e)=(r,y) ->launch_flow r ->
rjbL o ev rec y.
Proof.
intros Op M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
pose proof(proj1(prior_check op Op))as Check.
refine(checked_extra_effects_sound _ e Q T _(checked_function_invocation _ _ Q T prior_bnd _ M 5)M launch_store _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
destruct(reached_cut_call paid_expand_mark _ _ _ _ _ _ _ _ (reached_root (funds_setup op)e) At Here)as(q0 & R0 & Call0).
unfold prior_bnd,no_getter in B;repeat rewrite andb_true_iff in B;destruct B as((B & Ng) & Ne).
apply Bool.negb_true_iff in Ne;assert(Nex:f<>strlit "extend_memory")by(intro Eq;subst f;discriminate Ne).
unfold call_bnd,cc_bnd,launch_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Ia]|Cg].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ exact(Writers q0 f args ltac:(rewrite Wr;reflexivity) Nex Call0 x p ls rt r0 z R0 Ix Enter Body Fl).
+ apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ rewrite Ga in Ng;discriminate Ng.
+ exact(Writers q0 f args ltac:(apply orb_true_iff;right;exact Ia) Nex Call0 x p ls rt r0 z R0 Ix Enter Body Fl).
+ apply bool_decide_spec in Cg;subst f.
exact(charge_inv_light _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(light_launch_store_keep x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Lemma expansion_bank_at {F} op(e x o:state 64 F) ev rec site:
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(funds_setup op)e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->reached(funds_setup op)e site x ->paid_expand_mark site=true ->rjbL o ev rec x.
Proof.
intros Op M Fe Gap Wr Ie At Mk.
destruct(before_mark_state _ _ _ _ _ (sequence_spine_path paid_expand_mark expansion_clear expansion_closed _
(proj2(prior_check op Op)) e x site (proj1 M) At Mk))as(y & Run & Same).
exact(rjbL_data o y x ev rec (eq_sym Same)(prior_expand_light op e y o ev rec None Op M Fe Gap Wr Ie Run Logic.I)).
Qed.
End Qz2ea4.

Module Qz2ea5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Import Qz2e73.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Import Qz2386 Qz223b Qz1b56 Qz480.
Import Qzfc Qz2e77 Qz2385.

Import Qz2e78 Qz2240 Qz2377.

Import Qz159 Qzdde Qze99 Qz1302 Qz50 Qz51 Qz1c19 Qz498 Qzf74 Qz17b Qz17a Qz1b51 Qz4f5 Qzf6e.
Import Qz2e79 Qz2ea0 Qz239f Qz2862 Qz2e9 Qz15ea Qzfa1 Qz7 Qz221b Qz24fe.

Import Qz2ea2 Qz3e4 Qz17c Qz7ca.

Import Qzf98 Qz1b1e Qz1abc Qz2ea3 Qz2ea4.
Example sender_skip_expansion:excludes_site sender_site sender_clear(discard "extend_memory"[quote_arg])=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sender_after_indexes op(start e m x o:S) ev rec bs pl rows n bo arr tx log builder msg fence first site:
code start=guest_table ->reached Qz1e.entry_call start(function_body(opcode_decl op))e ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
reached(funds_setup op)e(sender_expansion op)m ->rjbL o ev rec m ->
sender_indexes m ev bs pl rows n bo arr tx log builder msg fence first ->
reached(sender_expansion op)m site x ->sender_site site=true ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Reach Op M Fe Gap At ((Sx & _) & Bf & Ba) P Tail Mk.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold sender_expansion in Tail,At.
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & u & Edge & Rest)];[discriminate Mk|].
pose proof(child_code _ _ _ _ (proj1 Mm) Edge)as Cu.
inversion Edge;subst.
- pose proof(excluded_reach _ _ sender_closed _ _ _ _ Cu sender_skip_expansion Rest);congruence.
- match goal with Run:evaluate(_,m)=(None,u)|-_=>rename Run into E end.
destruct(returning_local_call m u None (strlit "extend_memory")[quote_arg] E)as(b & ls & rt & rv & y & Enter & Body & Frame & _).
pose proof Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Found)as ->.
set(en:=set_locals ls(dec_clock m))in *.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Rc.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ (strlit "extend_memory")[quote_arg] Reach Rc (conj eq_refl eq_refl))as(q & Rq & Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(call_site_child m q _ _ _ ls rt Hq Enter))as Hit.
destruct(initialized_expansion_request start en C Hit)as(amount & Arg & Small).
destruct(expand_facts en y ev rec amount rv Mm Fe Gap Ba Bf Sx Arg Small Body)as(_ & _ & _ & Keys & _ & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Py:sender_indexes y ev bs pl rows n bo arr tx log builder msg fence first).
{ apply(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first m y P);try solve[exact D|exact B|exact Low].
- intros k In;apply Keys;cbn in In|-*;tauto.
- apply Keys;cbn;tauto. }
pose proof(sender_index_frame ev bs pl rows n bo arr tx log builder msg fence first y u Frame Py)as Pu.
destruct(sender_route op Op)as(_ & _ & Spine & _ & Check).
destruct(before_mark_state _ _ _ _ _ (Qz15ea.binding_spine_path sender_site sender_clear sender_closed _
Spine u x site Cu Rest Mk))as(t & Run & Same).
pose proof(mapped_preserved _ _ _ _ E Mm)as Mu.
destruct(sender_flow ev bs pl rows n bo arr tx log builder msg fence first _ u t _ Fe Mu Pu Check ltac:(intros ? ? ? Bad;discriminate Bad) Run)as(_ & It).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_indexes_data t x _ _ _ _ _ _ _ _ _ _ _ _ It (eq_sym Same)).
+ rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+ rewrite Byte;exact(Qz7ca.reached_byte_order _ _ _ _ Rest).
Qed.
End Qz2ea5.

Module Qz2ea6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Import Qz2e73.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Import Qz2386 Qz223b Qz1b56 Qz480.
Import Qzfc Qz2e77 Qz2385.

Import Qz2e78 Qz2240 Qz2377.

Import Qz159 Qzdde Qze99 Qz1302 Qz50 Qz51 Qz1c19 Qz498 Qzf74 Qz17b Qz17a Qz1b51 Qz4f5 Qzf6e.
Import Qz2e79 Qz2ea0 Qz239f Qz2862 Qz2e9 Qz15ea Qzfa1 Qz7 Qz221b Qz24fe.

Import Qz2ea2 Qz3e4 Qz17c Qz7ca.

Import Qzf98 Qz1b1e Qz1abc Qz2ea3 Qz2ea4.
Import Qz127b Qz2e99 Qz2ea5 Qz2ea1 Qz2e9c Qz206d Qz12c1.
Example cc_no_alive:excludes_site alive_call alive_clear(funds_setup 242)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz2ea6.

Module Qz2ea7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Import Qz2e73.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Import Qz2386 Qz223b Qz1b56 Qz480.
Import Qzfc Qz2e77 Qz2385.

Import Qz2e78 Qz2240 Qz2377.

Import Qz159 Qzdde Qze99 Qz1302 Qz50 Qz51 Qz1c19 Qz498 Qzf74 Qz17b Qz17a Qz1b51 Qz4f5 Qzf6e.
Import Qz2e79 Qz2ea0 Qz239f Qz2862 Qz2e9 Qz15ea Qzfa1 Qz7 Qz221b Qz24fe.

Import Qz2ea2 Qz3e4 Qz17c Qz7ca.

Import Qzf98 Qz1b1e Qz1abc Qz2ea3 Qz2ea4.
Import Qz127b Qz2e99 Qz2ea5 Qz2ea1 Qz2e9c Qz206d Qz12c1.
Import Qz2ea6 Qz2381 Qz2380 Qz1f3c Qzd4 Qz1f3b Qz8b1 Qz1300 Qz1299 Qz1c57 Qz1c5b Qz128a.

Definition sender_location (op:N)(h x:S)ev(bs:word 64)tx:=
exists pm addr,gas_cell h ev 112=panSem.Word pm /\
(if op=?241 then gas_cell x pm 32=panSem.Word addr
else operand_safe ev(pm+n2w 32)%w /\gas_cell h pm 32=panSem.Word addr) /\
(w2n addr+20<=w2n bs \/ (w2n heap_limit<=w2n addr /\w2n addr+20<=dimword 64) \/heap_account_read true x tx addr).

Lemma sender_runtime op (h x:S) ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
reached(funds_setup op)h site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
sender_location op h x ev bs tx ->ga_rt(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Ev At Site Here (vs & Av & Look & _) Ix (pm & addr & Ptr & Cell & Key).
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
change(gas_cell x pm 32=panSem.Word addr)in Cell;unfold gas_cell in Cell;rewrite Cell in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as <-.
change(operand_safe ev(pm+n2w 32)%w /\gas_cell h pm 32=panSem.Word addr)in Cell;destruct Cell as(Safe & Old).
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as <-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs.
assert(Phase:account_key_phase true x tx addr).
{ destruct Key as[Low|[High|Heap]].
- exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Ix))(low_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Heap. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(runtime_tables_data x en _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ix) eq_refl eq_refl eq_refl)|].
split;[exact(account_key_phase_frame true x en tx addr eq_refl Phase)|].
unfold en.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
End Qz2ea7.

Module Qz2ea8.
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
Import Qzd65 Qz1c6 Qz21bc Qz21c2 Qzd4 Qz3 Qz1b0b Qzf6f Qz1 Qzf11 Qzf94 Qzf93 Qzd7b Qz4a Qzde Qz18 Qzdf2 Qzf8b Qz1c4d Qz2e7a Qzf92 Qz3d2 Qzf15 Qz54 Qz55 Qzf01 Qz6f5 Qzf86 Qz679 Qze99 Qzf84 Qzf0d Qz5 Qz670 Qzc08 Qz6a5 Qz149 Qzd3 Qzf83 Qz159 Qz173 Qz4f.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import HostMemory.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition sender_pass (s t:S)ev bs tx msg fence first:=
target_cells s t ev msg /\preserves_regions s t bs tx msg fence first.
Lemma pass_trans (s t u:S)ev bs tx msg fence first:
sender_pass s t ev bs tx msg fence first ->sender_pass t u ev bs tx msg fence first ->
sender_pass s u ev bs tx msg fence first.
Proof.
intros(C & R)(D & T);exact(conj(target_trans s t u ev msg C D)(regions_compose s t u bs tx msg fence first R T)).
Qed.
Lemma pass_frame (s t:S)ev bs tx msg fence first:
state_frame t=state_frame s ->sender_pass s t ev bs tx msg fence first.
Proof.
intros E;split.
- split;[unfold gas_cell|intros a H];now rewrite(f_equal (@memory _ _) E:memory t=memory s).
- intros owns R;exists owns;split;[exact(owning_state_frame s t _ _ _ _ _ _ E R)|auto].
Qed.
Theorem relative_set_pass (s t:S) ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
frame_record ev ->frame_record root ->mapped s ->
let tab:=load_table(memory s)ev 168 in
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
warm_relative_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
sender_pass s t ev bs tx msg fence first.
Proof.
intros EvFr Fr M tab ((hp0 & fp & top & (Hp0 & Fp & Top) & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & (A & B)) (start & Start & Rel) Tab K V Run.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:table_address a=tab)by(unfold tab;congruence).
assert(Field:gas_cell s msg 152=panSem.Word(table_address a))by(rewrite Addr;unfold tab;rewrite Av;apply load_cell_word).
rewrite <-Addr in Tab,Rel;unfold heap_ptr_at in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & End & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold load_table in Rel;unfold gas_cell in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.
destruct(supported_query_separation s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep & Fit).
pose proof(public_separated_key_frame s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
destruct(runtime_supported_set s t bs pl rows n bo arr tx log builder msg fence first warm_fields (Build_record_table 152 20 24 4) a hp key value ret Tables (or_introl eq_refl) Field Ra H Al Limit Rel M Tab K V Run)as(stop & tgt & Hp & Span & _ & _ & _ & New & Regions).
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n heap_limit<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold contained_word;lia].
apply(proj1(apart_as_segments(fun base len=>base=addr /\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width [-> ->] Seg;right;destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide c width Seg)as(_ & _ & Roof);lia. }
assert(Word:forall child,frame_record child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor & Roof & _) i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & Floor & MsgEnd & _).
apply(Regions fence (w2n first-w2n fence));[right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia]. }
split.
- split;[exact(Msg 32 ltac:(lia))|intros addr Big;apply High;change(w2n heap_limit)with scratchStart;pose proof(proj1 EvFr);lia].
- intros owns Rt.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(owning_supported_set s t bs pl rows n bo arr tx log builder msg fence first O warm_fields
(Build_record_table 152 20 24 4) a hp key value ret RO BsR TxR MsgR (or_introl eq_refl) Field Ra H Al Limit Rel M Tab K V Run)
as(_ & _ & _ & _ & _ & _ & _ & Post & _).
exists O;split;[exact Post|intros q len I;now left].
Qed.
Theorem relative_address_pass (s t:S)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:
frame_record child ->frame_record root ->mapped s ->message_setup_state s child rec root bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->warm_relative_key s (load_table(memory s)child 168) addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
sender_pass s t child bs tx msg fence first.
Proof.
intros Fr Root M Live Addr Rel Run.
set(tab:=load_table(memory s)child 168)in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(scalar_frame_access s child 168 M Fr);[lia|reflexivity]).
pose proof(load_cell_word s child 168)as Slot.
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(At:message_setup_state en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(message_setup_same s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_ & _ & _ & (Av & Sv) & a & b & Tables & Rest).
assert(Field:gas_cell en msg 152=Word tab)by(change(gas_cell s msg 152=Word tab);change(load_table(memory s)child 168=load_table(memory s)msg 152)in Av;unfold tab;rewrite Av;apply load_cell_word).
unfold has_word in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
refine(pass_trans s en t child bs tx msg fence first (pass_frame s en child bs tx msg fence first eq_refl) _).
refine(pass_trans en fin t child bs tx msg fence first _ (pass_frame _ _ _ _ _ _ _ _ FrT)).
exact(relative_set_pass en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr (n2w 1) rv Fr Root M
(message_setup_same s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live) Rel eq_refl eq_refl eq_refl SetCall).
Qed.

Lemma delegated_warm_pass (s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->has_word s(strlit "code_address")key ->warm_relative_key s(load_table(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->sender_pass s t ev bs tx msg fence first.
Proof.
intros M Fr Root P Live Word Key E;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(warm_actual_operand s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
refine(pass_trans s en t ev bs tx msg fence first (pass_frame s en ev bs tx msg fence first eq_refl) _).
refine(pass_trans en z t ev bs tx msg fence first _ (pass_frame z t ev bs tx msg fence first Frame)).
exact(relative_address_pass en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M
(message_setup_same s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live) Addr Key Run).
Qed.
Theorem priced_gate_pass (s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->priced_address s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word s(strlit "code_address")key) ->
evaluate(delegation_gate,s)=(None,t) ->sender_pass s t ev bs tx msg fence first.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E.
change(evaluate(If (Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm) panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other & ->)|(key & fee & R & Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;apply pass_frame;reflexivity.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(delegation_charge_key s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm & At & L).
apply(pass_trans s mid t ev bs tx msg fence first).
{ destruct(returning_local_call s mid None _ _ C)as(pc & ls & rt & rv & z & Enter & Body & Frame & _).
destruct Live as(_ & _ & (Ev & _) & _ & a & b & RM & _).
exact(outer_effect s mid ev bs pl rows n bo arr tx log builder msg fence first RM
(outer_trans s z mid ev (outer_charge ev Fr s z _ _ pc ls rt rv (or_introl eq_refl) M Ev Enter Body)
(outer_data z mid ev (f_equal (@memory_globals _) Frame)(f_equal memaddrs Frame)(f_equal be Frame)))). }
refine(delegated_warm_pass mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key (mapped_preserved _ _ _ _ C M) Fr Root Pm _ At E).
unfold has_word;now rewrite L.
Qed.
End Qz2ea8.

Module Qz2ea9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz4f5 Qz223b Qz2385 Qz235b Qz2e9 Qz15ea Qzf97 Qzd4 Qz3 Qzf6f Qz1 Qz4a Qzde Qz2c8 Qz12fd Qz17b Qz7ca Qz18 Qz871 Qzf8a Qzf8b Qz1c62 Qz2ac Qz2ea8 Qz2e7a Qz1c63 Qze1 Qz81 Qz54 Qz55 Qz679 Qz5 Qzf74 Qzf73 Qz173 Qz17a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma original_warm_pass (s t:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->price_entry_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
has_word s name(ev+n2w 240)%w ->evaluate(original_warm name,s)=(None,t) ->sender_pass s t ev bs tx msg fence first.
Proof.
intros M Fr Root (Live & Ix & Handles) Word E.
pose proof(original_warm_returns s t name ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Live Word E)as Pt.
destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(warm_actual_operand s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Pen:message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first)by exact(message_setup_same s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
refine(pass_trans s en t ev bs tx msg fence first (pass_frame s en ev bs tx msg fence first eq_refl) _).
refine(pass_trans en z t ev bs tx msg fence first _ (pass_frame z t ev bs tx msg fence first Frame)).
refine(relative_address_pass en z ev rec root bs pl rows n bo arr tx log builder msg fence first _ rv Fr Root M Pen Addr _ Run).
destruct Live as((hp & fp & top & (Hp & _) & _) & _).
exists hp;split;[exact Hp|right].
destruct Fr as(Floor & Roof & _).
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem gas_price_pass (u t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt r:
mapped u ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
(f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->
price_entry_state u ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Qz81.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->
sender_pass u t ev bs tx msg fence first.
Proof.
intros Mu Fr Root Sep Kind (Live & Ix & Handles) Enter Run;pose proof Enter as(vs & _ & Look & _).
set(en:=set_locals ls(dec_clock u))in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=expansion_cost \/body=function_body guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look).
- left;assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb [One;One;One;One]);(strlit "n1",Comb [One;One;One;One]);(strlit "s2",Comb [One;One;One;One]);(strlit "n2",Comb [One;One;One;One])],(expansion_cost,Comb [One;One])))by(vm_compute;reflexivity).
exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
assert(W:forall addr,(forall i,List.In i [32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory u addr).
{ intros addr Away;assert(Safe:table_writes_separate body en addr).
{ destruct B as[->| ->].
- apply(expansion_cost_separates_address en ev addr (proj1 Mu) Ev);apply Away;cbn;auto.
- apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 Mu) Ev (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl).
intros i [<-|[<-|[]]];apply Away;cbn;auto. }
exact(run_memory_cell body en addr (proj1 Mu) Safe (body,en)(reached_root _ _) (Qz17b.checked_callee _ _ _ _ _ _ (proj1 Mu) Enter) r t Run).
}
pose proof(setup_helper_globals en t body r B (proj1 Mu)Run)as G.
apply(outer_effect u t ev bs pl rows n bo arr tx log builder msg fence first (proj1 Ix)).
refine(conj Dom(conj End(conj _ _))).
- intros k In;now rewrite G.
- intros addr Range;apply W;intros i In;apply(outer_disjoint ev Fr addr i Range);cbn in In;intuition lia.
Qed.

Lemma data_pass (x y:S)ev bs tx msg fence first:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
sender_pass x y ev bs tx msg fence first.
Proof.
intros E D B;split.
- split;[unfold gas_cell|intros a H];now rewrite(f_equal fst E:memory y=memory x).
- intros owns R;exists owns;split;[|auto].
apply(outer_tables x y bs tx msg fence first owns R D B).
+ intros;now rewrite(f_equal snd E:globals y=globals x).
+ intros;now rewrite(f_equal fst E:memory y=memory x).
Qed.
Theorem paid_before_pass op(s t:S) ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let J:=fun x=>price_entry_state x ev rec root bs pl rows n bo arr tx log builder msg fence first in
J s ->has_word s(masked_operand_name op)(ev+n2w 240)%w ->evaluate(paid_before op,s)=(None,t) ->sender_pass s t ev bs tx msg fence first.
Proof.
intros Op M Fr Root Geo J Js Word Run.
set(P:=fun x=>J x /\sender_pass s x ev bs tx msg fence first).
assert(Same:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x y E (Jx & H);split;[exact(price_entry_data x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal (@memory_globals _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E) Jx)|exact(pass_trans s x y ev bs tx msg fence first H(pass_frame x y ev bs tx msg fence first E))]. }
cut(P t);[intros H;exact(proj2 H)|].
destruct(paid_spine op Op)as(_ & Checked & Keeps).
refine(operand_leaf_check_sound (paid_before op)s P (masked_operand_name op)(ev+n2w 240)%w Same (before_price_leaf op)before_price_allow _ _ _ Checked Keeps s t(reached_root _ _) (conj Js(pass_frame s s ev bs tx msg fence first eq_refl)) Word Run).
- intros q Q x y At (Px & W) Key E;apply orb_true_iff in Q as[Read|Warm].
+ pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Read x y None (path_code _ _ (proj1 M) _ _ At) E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);split;[exact(price_entry_data x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px)|exact(pass_trans s x y ev bs tx msg fence first W(data_pass x y ev bs tx msg fence first Data D B))].
+ assert(Orig:q=original_warm(masked_operand_name op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;split;[exact(original_warm_price_entry x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first (path_mapped _ _ _ _ M At) Fr Root Px Key E)|exact(pass_trans s x y ev bs tx msg fence first W(original_warm_pass x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first (path_mapped _ _ _ _ M At) Fr Root Px Key E))].
- intros site f args Q Here x body ls rt rv y At (Px & W) Key Enter E.
unfold before_price_allow in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+ destruct Enter as(vs & _ & Look & _);pose proof(path_code _ _ (proj1 M) _ _ At)as C;rewrite C in Look.
pose proof(arithmetic_reader_sound 12 f Pure vs body ls rt Look (set_locals ls(dec_clock x)) y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);split;[exact(price_entry_data x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px)|exact(pass_trans s x y ev bs tx msg fence first W(data_pass x y ev bs tx msg fence first Data D B))].
+ apply bool_decide_spec in Charge;split;[|exact(pass_trans s x y ev bs tx msg fence first W(gas_price_pass x y ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt _ (path_mapped _ _ _ _ M At) Fr Root Geo (or_introl Charge) Px Enter E))];eapply gas_price_entry;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+ apply bool_decide_spec in Cost;split;[|exact(pass_trans s x y ev bs tx msg fence first W(gas_price_pass x y ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt _ (path_mapped _ _ _ _ M At) Fr Root Geo (or_intror Cost) Px Enter E))];eapply gas_price_entry;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
Theorem reached_paid_pass op(s x:S) goal ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
price_entry_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->has_word s(masked_operand_name op)(ev+n2w 240)%w ->
reached(funds_rest op)s goal x ->price_site goal=true ->sender_pass s x ev bs tx msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site outside_price closed_price _ (proj1(paid_spine op Op)) s x goal (proj1 M) At Mark)as Path.
destruct(before_mark_state _ _ _ _ _ Path)as(t & Run & Mem).
pose proof(paid_before_pass op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(pass_trans s t x ev bs tx msg fence first Jt);apply(data_pass t x ev bs tx msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(Qz7ca.reached_byte_order _ _ _ _ At)].
Qed.
End Qz2ea9.

Module Qz2eaa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2386 Qz223b Qz2385 Qz235c Qz235d Qz1b56 Qz3 Qzf6f Qz1 Qz1197 Qzf94 Qzf90 Qz150 Qz2e76 Qz318 Qz12c7 Qz44f Qz4a Qzde Qz12fd Qz480 Qz31b Qz12bc Qz12e9 Qz44a Qz24eb Qz24f0 Qz24ef Qz1f22 Qz12de Qz18 Qzdf7 Qz2ac Qz2ea0 Qz2e78 Qz5d5 Qzf92 Qzf96 Qz1c63 Qz12e7 Qz31e Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qzf73 Qz173 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Definition scratch_below (s:S)(rec:word 64):=
exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n sp<=w2n rec.

Lemma setup_scratch (s:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->scratch_below s rec.
Proof.
intros(_ & (fp & sp & _ & G & _ & H) & _);exists sp;auto.
Qed.
Lemma exact_after_price_scratch op (mid x:S) val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped mid ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
message_setup_state mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes mid bs pl rows n bo arr tx log builder msg fence first ->
priced_address mid ev val ->priced_lookup_key mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price(paid_tail op)) mid site x ->calls_here site(strlit "ext_code_of")args ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec /\exact_code_seed bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply bind_same. }
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & u & E & R)];[discriminate Mark|].
inversion E;subst.
- pose proof(excluded_reach _ _ ext_closed _ _ _ _ (proj1(M:mapped g)) gate_no_ext R)as No.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
- match goal with Run:evaluate(delegation_gate,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(mapped_preserved _ _ _ _ Gate (M:mapped g))as Mu.
destruct(only_binding _ _ _ _ (proj1(proj2(paid_route op Op))) Mu R Mark)as(-> & ->).
destruct(priced_gate_lookup_indexes g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr (or_introl eq_refl)
(message_setup_same mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(lookup_indexes_data mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(priced_lookup_key_data mid g _ _ _ Pr eq_refl eq_refl eq_refl)(priced_address_data mid g _ _ eq_refl Placed) Dl (Project 1) Gate)
as(Iu & (flag & key & fee & Form & Ku) & Loc).
destruct(proj2(proj2(paid_route op Op)))as(rest & Eq);rewrite Eq in Here;destruct Here as(_ & <-).
split.
{ apply(setup_scratch u ev rec bs pl rows n bo arr tx log builder msg fence first).
exact(priced_gate_setup g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr (or_introl eq_refl)
(message_setup_same mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(priced_address_data mid g _ _ eq_refl Placed) Dl (Project 1) Gate). }
refine(exact_seed_var u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold has_word;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma exact_pricing_sites_scratch input ctxt s0 k lower op z (s x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(masked_operand_name op)(ev+n2w 240)%w ->
inner_read_setup (funds_setup op)z P ->
reached(funds_setup op)z(paid_price op)s ->
(forall ls rt,Qz81.entry_call s(strlit "calculate_delegation_cost")[Var Local(masked_operand_name op)]cost_program ls rt ->
reached Qz1e.entry_call start cost_program(set_locals ls(dec_clock s))) ->
reached(paid_price op)s site x ->lower<=clock x ->
calls_here site(strlit "ext_code_of")args ->Qz81.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
scratch_below x rec /\exact_code_seed bs pl rows n bo arr tx log builder msg fence first(set_locals ls0(dec_clock x)).
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
set(orig:=(ev+n2w 240)%w)in *.
assert(Range:w2n heap_limit<=w2n orig /\w2n orig+20<=dimword 64).
{ pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(reach_first _ _ _ _ R)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold paid_price,price_and_warm in Edge;inversion Edge;subst;
match goal with E:Qz81.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *;

assert(Aen:has_word en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(lookup_indexes_data s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(only_binding _ _ _ _ (proj1(binding_checks 244 (or_introl eq_refl))) (Ms:mapped en) Tail Mark)as(-> & ->).
destruct Here as(_ & <-).
split;[exact(setup_scratch s ev rec bs pl rows n bo arr tx log builder msg fence first Live)|].
exact(exact_seed_var en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(cost_program,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x0 y E;apply(message_setup_same x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
pose proof(Code _ s _ ls _ At (conj eq_refl eq_refl) Enter (Same s en eq_refl Live))as Inner.

pose proof(path_clock_bound _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(delegation_returns_placed_address en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr (Same s en eq_refl Live)Call Inner)as Placed;
pose proof(delegation_from_code en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr (Same s en eq_refl Live)Call Inner)as Py;
destruct(local_price_indexes input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D (Real _ _ Enter) U Saved ltac:(lia) Floor Ien Order Aen (proj1 Range)(proj2 Range) Call)as(Iy & Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
refine(exact_after_price_scratch op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op (mapped_preserved _ _ _ _ Call Ms) Fr Floor Order (Same y mid eq_refl Py)
(lookup_indexes_data y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(priced_address_data y mid ev rv eq_refl Placed)(priced_lookup_key_data y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here Ex)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma exact_handler_seed_scratch input ctxt s0 k lower op (e x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
reached Qz1e.entry_call start(function_body(opcode_decl op))e ->
reached(funds_setup op)e site x ->lower<=clock x ->
calls_here site(strlit "ext_code_of")args ->Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec /\exact_code_seed bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Here En.
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (proj1(paid_route op Op))
e x site (proj1 M) At Mark)as(s & Price & Tail).
destruct(paid_price_reached op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live & Ix & _) & Orig).
refine(exact_pricing_sites_scratch input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op (path_mapped _ _ _ _ M Price) Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ (strlit "calculate_delegation_cost") [Var Local(masked_operand_name op)] Reach Price (conj eq_refl eq_refl))as(a & R & Call).
exact(reached_child _ _ _ _ _ _ R(call_site_child s a _ _ _ l ty Call Enter)).
Qed.
End Qz2eaa.

Module Qz2eab.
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
Import Qz1c5b Qz8c3 Qzd65 Qzdef Qz4f5 Qz1c6 Qz1cfc Qz221a Qz21bc Qz21be Qz21de Qz22b7 Qz220d Qz2221 Qz21c2 Qz8b7 Qz3 Qz1b0b Qz1 Qz150 Qz1d04 Qz1d01 Qz16a Qz44f Qze50 Qz23 Qzcdf Qz12bc Qz24eb Qz127e Qz12de Qz18 Qz186f Qz3b5 Qzdf7 Qz67 Qz185f Qz185e Qz1c4d Qz2ac Qz5d5 Qzef Qz81 Qz54 Qz55 Qzdee Qz906 Qzcde Qze3 Qz12c2 Qze97 Qzf0d Qz5 Qz1e Qz8f2 Qz6a5 Qz173 Qz8c5 Qz1c58 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Import extra.
Theorem code_order_regions {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
preserves_regions s t bs tx msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt Prefix).
exists O;split;[|intros q len I;now left].
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(owning_data_same s t _ _ _ _ _ _ RO Data D B).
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
pose proof(proj1(owning_linked_transaction_read_mark u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h (owning_state_frame z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia) Mu Key Write))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(owning_data_same mid t _ _ _ _ _ _ Imid All D B).
Qed.
Theorem account_regions_only input ctxt initial k en z ret lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true en tx key ->account_block_key en bs key ->has_word en(strlit "addr")key ->
preserves_regions en z bs tx msg fence first.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
intros owns Rt.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning en bs tx msg fence first O)by exact(combine_runtime_regions en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(function_body guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka
(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)
as(RMz & ROz & Fz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.
Theorem ext_sender_regions input ctxt s0 k ex ef v lower (ev sp:word 64) bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->scratchStart<=w2n ev ->
target_cells ex ef ev msg /\preserves_regions ex ef bs tx msg fence first.
Proof.
intros D start At U P Time Sponge Ready Order Addr Target Run Sp Bound Floor.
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

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(lookup_indexes_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as (Rm & Cache & Idx).
pose proof(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia) Sponge Rm Cache Idx Order eq_refl
(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl) Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(lookup_indexes_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.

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
pose proof(lookup_indexes_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as (RM2 & C2 & I2).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(Qze3.reached_trans _ _ _ _ _ _ At In)as Hit.
destruct(key_facts_of_lookup en bs tx target Idx (lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl))as(Kp & Kb).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
pose proof(eq_trans Ft1 (eq_trans Ft2 (direct_return_frame _ _ _ _ Tail2)):state_frame ef=state_frame z2)as Final.
split.
- split.
+ destruct(account_records_effect input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P Body ltac:(lia) Sponge target Kp Kb eq_refl Rm)as(_ & Cell & _).
destruct(get_code_records en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Cell2 & _).
exact(eq_trans (proj1(call_records_frame z2 ef tx msg Final)) (eq_trans Cell2 Cell)).
+ intros a H;rewrite(f_equal (@memory _ _) Final:memory ef=memory z2).
rewrite(runtime_get_code_high en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 a ltac:(change(w2n heap_limit)with scratchStart;lia)).
exact(get_account_high_k input ctxt s0 k en z v1 a sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Rm target Kp eq_refl Sp ltac:(lia) ltac:(lia) U P Body ltac:(lia)).
- apply(regions_frame ex z2 ef bs tx msg fence first Final).
apply(regions_compose ex en2 z2 bs tx msg fence first).
+ apply(regions_frame ex z en2 bs tx msg fence first eq_refl).
apply(regions_compose ex en z bs tx msg fence first).
* apply(regions_frame ex ex en bs tx msg fence first eq_refl);intros owns R;exists owns;auto.
* exact(account_regions_only input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Body ltac:(lia) Rm Sponge target Kp Kb eq_refl).
+ exact(code_order_regions en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2).
Qed.
End Qz2eab.

Module Qz2eac.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qz4f5 Qz223b Qz2240 Qz2e9 Qz15ea Qz1b56 Qz3 Qz1197 Qz318 Qzf98 Qzf6e Qzde Qz51 Qz480 Qzfa1 Qz1abc Qz44a Qz7ca Qz4f9 Qz1bee Qz1f22 Qz18 Qz1b1e Qz2ac Qz2e7a Qz2ea5 Qz2ea2 Qz2e79 Qze1 Qz81 Qz54 Qz55 Qz679 Qz5 Qz1e Qz173.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Section Tail.
Context (o:S)(ev:word 64).
Local Abbreviation P:=(fun x:S=>FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\outer_frame o x ev).
Lemma outer_active_frame (s t:S):state_frame t=state_frame s ->P s ->P t.
Proof.
intros E (V & W);split;[rewrite(f_equal (@globals _ _) E:globals t=globals s);exact V|].
exact(outer_trans o s t ev W(outer_data s t ev (f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E))).
Qed.

Lemma outer_tail main(s t:S):
frame_record ev ->mapped s ->P s ->fallthrough_check sender_leaf (fun _=>false) main=true ->
evaluate(main,s)=(None,t) ->P t.
Proof.
intros Fe M I Check Run.
refine(fallthrough_check_sound main s P outer_active_frame sender_leaf (fun _=>false)
_ ltac:(intros ? ? ? Bad;discriminate Bad) main Check s t(reached_root _ _) I Run).
intros q Pass x y R (V & J) E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;split;[rewrite(proj2(store_keeps_bindings _ _ _ _ E));exact V|].
exact(outer_trans o x y ev J(outer_store ev Fe x y _ _ Store V E)).
- pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) q Read x y None (path_code _ _ (proj1 M) _ _ R) E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
split;[rewrite(f_equal snd Data:globals y=globals x);exact V|].
exact(outer_trans o x y ev J(outer_data x y ev Data D B)).
Qed.
End Tail.
Theorem sender_after_outer op(start e m x o:S) ev rec bs pl rows n bo arr tx log builder msg fence first site:
code start=guest_table ->reached Qz1e.entry_call start(function_body(opcode_decl op))e ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
reached(funds_setup op)e(sender_expansion op)m ->rjbL o ev rec m ->
sender_indexes m ev bs pl rows n bo arr tx log builder msg fence first ->
reached(sender_expansion op)m site x ->sender_site site=true ->
outer_frame m x ev.
Proof.
intros C Reach Op M Fe Gap At ((Sx & _) & Bf & Ba) P Tail Mk.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold sender_expansion in Tail,At.
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & u & Edge & Rest)];[discriminate Mk|].
pose proof(child_code _ _ _ _ (proj1 Mm) Edge)as Cu.
inversion Edge;subst.
- pose proof(excluded_reach _ _ sender_closed _ _ _ _ Cu sender_skip_expansion Rest);congruence.
- match goal with Run:evaluate(_,m)=(None,u)|-_=>rename Run into E end.
destruct(returning_local_call m u None (strlit "extend_memory")[quote_arg] E)as(b & ls & rt & rv & y & Enter & Body & Frame & _).
pose proof Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Found)as ->.
set(en:=set_locals ls(dec_clock m))in *.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Rc.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ (strlit "extend_memory")[quote_arg] Reach Rc (conj eq_refl eq_refl))as(q & Rq & Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(call_site_child m q _ _ _ ls rt Hq Enter))as Hit.
destruct(initialized_expansion_request start en C Hit)as(amount & Arg & Small).
destruct(expand_facts en y ev rec amount rv Mm Fe Gap Ba Bf Sx Arg Small Body)as(_ & _ & _ & Keys & High & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Y:outer_frame m y ev).
{ refine(conj D(conj B(conj _ _))).
- intros k In;apply Keys;cbn in In|-*;tauto.
- intros a [L|H];[exact(Low a L)|].
apply High;[lia|apply above_field_disjoint;lia|apply above_field_disjoint;lia]. }
assert(V:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact(proj1 P)).
pose proof(outer_active_frame m ev y u Frame(conj V Y))as Pu.
destruct(sender_route op Op)as(_ & _ & Spine & _ & Check).
destruct(before_mark_state _ _ _ _ _ (Qz15ea.binding_spine_path sender_site sender_clear sender_closed _
Spine u x site Cu Rest Mk))as(t & Run & Same).
pose proof(mapped_preserved _ _ _ _ E Mm)as Mu.
destruct(outer_tail m ev _ u t Fe Mu Pu Check Run)as(_ & W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(outer_trans m t x ev W);apply(outer_data t x ev (eq_sym Same)).
+ rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+ rewrite Byte;exact(Qz7ca.reached_byte_order _ _ _ _ Rest).
Qed.
End Qz2eac.

Module Qz2ead.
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
Import Qz1c5b Qzd65 Qz4f5 Qz21bc Qz221b Qz21c2 Qz8b7 Qz3 Qz1b0b Qz1 Qz1d00 Qz44f Qz1c59 Qz23 Qz12bc Qz1c50 Qz18 Qz186f Qzdf7 Qz185f Qz185e Qz1c4f Qz1c53 Qz2ac Qz2e7a Qz5d5 Qz81 Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz1e Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Lemma optional_witness_dual input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first owns).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm & Ro) Read.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
exact(owning_block_heap_frame en last bs tx msg fence first owns hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep).
Qed.

Lemma optional_regions input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true en tx key ->account_block_key en bs key ->has_word en(strlit "addr")key ->
preserves_regions en z bs tx msg fence first.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
intros owns Rt.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning en bs tx msg fence first O)by exact(combine_runtime_regions en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(dual_optional_account_tables (function_body guestFn_get_account_optional)en en z key ret
bs pl rows n bo arr tx log builder msg fence first O (path_mapped _ _ _ _ M At)
(reached_root _ _) RM RO BsR TxR MsgR Kp Kb Ka
(optional_witness_dual input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O D At U P Run Low Sponge P88)Run)
as(_ & ROz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.

Theorem alive_sender_effect input ctxt initial k en t ret lower (ev sp:word 64) bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,storage_key_order bs tx ->w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
has_word en(strlit "addr")key ->lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n ev ->w2n sp<=w2n ev ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first /\
target_cells en t ev msg /\preserves_regions en t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Order Hi Fit Addr RM Sp Floor Bound.
destruct(key_facts_of_lookup en bs tx key (proj2(proj2 RM))(or_introl(conj Hi Fit)))as(Kp & Kb).
pose proof(alive_records_effect input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Addr (proj1 RM))as(_ & Cell & _).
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
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)as(R & Cache & I).
pose proof(scoped_optional_high input ctxt initial k x y _ key lower bs pl rows n bo arr tx log builder msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ Visit At) U P ltac:(lia) Sponge R Cache I Order eq_refl Hi Fit B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split;[apply(lookup_indexes_data y);assumption|].
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit At)as Hit.
destruct(key_facts_of_lookup x bs tx key I (or_introl(conj Hi Fit)))as(Kx & Bx).
split.
- split;[exact Cell|].
intros a A;change(memory last a=memory en a).
rewrite(f_equal fst Data:memory last=memory u).
exact(optional_high_ga input ctxt initial k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
Hit R Kx eq_refl Sp ltac:(lia) ltac:(lia) U P B ltac:(lia)).
- apply(regions_compose en y _ bs tx msg fence first).
+ apply(regions_compose en x y bs tx msg fence first).
* exact(proj2(outer_effect en x ev bs pl rows n bo arr tx log builder msg fence first (proj1 RM)
(outer_data en x ev eq_refl eq_refl eq_refl))).
* exact(optional_regions input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P B ltac:(lia) R Sponge key Kx Bx eq_refl).
+ intros owns R0;exists owns;split;[|auto].
lazymatch goal with |-runtime_tables_owning ?fin _ _ _ _ _ _=>apply(outer_tables y fin bs tx msg fence first owns R0 Dom Byte)end.
* intros k0 _;change(FLOOKUP(globals last)k0=FLOOKUP(globals y)k0);rewrite(f_equal snd Data:globals last=globals u);reflexivity.
* intros a _;exact(f_equal(fun d=>fst d a)Data).
Qed.
End Qz2ead.

Module Qz2eae.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz24fe Qz4f5 Qz21bc Qz2377 Qz223b Qz21c2 Qz2862 Qz2e9 Qz8b7 Qz1b56 Qz3 Qz17c Qzf6f Qz1197 Qz318 Qzf6e Qz3e4 Qz44f Qz1a9 Qz4a Qzde Qz480 Qz12bc Qz7ca Qz24eb Qz1f22 Qz18 Qzdf7 Qz2ac Qz2ead Qz2eaa Qz2ea0 Qz239f Qz2e7a Qz2ea3 Qz2ea2 Qz2e79 Qz2ea6 Qz5d5 Qze1 Qz31e Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qz173 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Example paid_keeps_active op:(op=241 \/op=242) ->keeps_key(strlit "ev")leaves_active(funds_setup op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Section Transit.
Context (o:S)(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Definition sender_transit (x:S):=
sender_indexes x ev bs pl rows n bo arr tx log builder msg fence first /\
target_cells o x ev msg /\preserves_regions o x bs tx msg fence first.

Lemma transit_step (x y:S):sender_transit x ->
sender_indexes y ev bs pl rows n bo arr tx log builder msg fence first ->
target_cells x y ev msg ->preserves_regions x y bs tx msg fence first ->sender_transit y.
Proof.
intros(_ & C & R) I C' R';exact(conj I(conj(target_trans o x y ev msg C C')(regions_compose o x y bs tx msg fence first R R'))).
Qed.

Lemma transit_outer (x y:S):sender_transit x ->
sender_indexes y ev bs pl rows n bo arr tx log builder msg fence first ->
outer_frame x y ev ->sender_transit y.
Proof.
intros J Y W;destruct(outer_effect x y ev bs pl rows n bo arr tx log builder msg fence first (proj1(proj2(proj1 J)))W)as(C & R).
exact(transit_step x y J Y C R).
Qed.

Lemma transit_data (x y:S):sender_transit x ->memory_globals y=memory_globals x ->
memaddrs y=memaddrs x ->be y=be x ->sender_transit y.
Proof.
intros J E D B;apply(transit_outer x y J);[|exact(outer_data x y ev E D B)].
destruct(proj1 J)as(V & I);split;[rewrite(f_equal snd E:globals y=globals x);exact V|].
exact(lookup_indexes_data x y _ _ _ _ _ _ _ _ _ _ _ _ I E D B).
Qed.
Lemma transit_frame (x y:S):state_frame y=state_frame x ->sender_transit x ->sender_transit y.
Proof.
intros E J;exact(transit_data x y J(f_equal (@memory_globals _) E)(f_equal memaddrs E)(f_equal be E)).
Qed.
Lemma transit_flow main(s t:S) allow:
frame_record ev ->mapped s ->sender_transit s ->fallthrough_check sender_leaf allow main=true ->
(forall site f args,allow f=true ->calls_here site f args ->returned_invocation main s sender_transit site f args) ->
evaluate(main,s)=(None,t) ->sender_transit t.
Proof.
intros Fe M I Check Calls Run.
refine(fallthrough_check_sound main s sender_transit transit_frame sender_leaf allow _ Calls main Check s t(reached_root _ _) I Run).
intros q Pass x y R J E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;apply(transit_outer x y J).
+ exact(sender_store_step ev bs pl rows n bo arr tx log builder msg fence first Fe x y _ _ Store (proj1 J) E).
+ exact(outer_store ev Fe x y _ _ Store (proj1(proj1 J)) E).
- pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) q Read x y None (path_code _ _ (proj1 M) _ _ R) E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(transit_data x y J Data D B).
Qed.

Lemma transit_charge x y f args p ls rt rv:
(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->
frame_record ev ->mapped x ->sender_transit x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->sender_transit y.
Proof.
intros K Fe M I Enter Run;apply(transit_outer x y I).
- exact(sender_charge_step ev bs pl rows n bo arr tx log builder msg fence first Fe x y f args p ls rt rv K M (proj1 I) Enter Run).
- exact(outer_charge ev Fe x y f args p ls rt rv K M (proj1(proj1 I)) Enter Run).
Qed.
End Transit.

Theorem sender_before_transit input ctxt s0 k lower op (a u e z m:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
message_setup_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
reached(funds_setup op)e(after_paid_code op)z ->
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first ->
scratch_below z rec ->w2n rec+104<=w2n ev ->reached(after_paid_code op)z(sender_expansion op)m ->
sender_transit z ev bs pl rows n bo arr tx log builder msg fence first m.
Proof.
intros D start U Saved Site Rd DRun Low Op M Fe Floor Order Pe At Iz (sp & Sp & Bound) Gap Rm.
pose proof(path_mapped _ _ _ _ M At)as Mz.
assert(Vz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M)(paid_keeps_active op Op)At)).
exact(proj1(proj1(proj2(proj2 Pe)))). }
destruct(sender_route op Op)as(_ & Spine & _ & Check & _).
destruct(before_mark_state _ _ _ _ _ (Qz2862.sequence_spine_path paid_expand_mark expansion_clear expansion_closed _
Spine z m _ (proj1 Mz) Rm eq_refl))as(t & Run & Same).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Initial:sender_transit z ev bs pl rows n bo arr tx log builder msg fence first z).
{ split;[exact(conj Vz Iz)|split;[split;[reflexivity|exact(fun a H=>eq_refl)]|intros owns Rt;exists owns;auto]]. }
assert(T:sender_transit z ev bs pl rows n bo arr tx log builder msg fence first t).
{ refine(transit_flow z ev bs pl rows n bo arr tx log builder msg fence first _ z t _ Fe Mz Initial Check _ Run).
intros q f args Allow Here x p ls rt rv y R J Enter Body.
destruct(proj1 J)as(V & I).
destruct(reached_cut_call paid_expand_mark _ _ _ _ _ _ _ _ At R Here)as(site & Rx & Call).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
unfold sender_allow in Allow;repeat rewrite orb_true_iff in Allow;destruct Allow as[[[Read|Charge]|State]|Alive].
- destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(arithmetic_reader_sound 12 f Read vs p ls rt Look (set_locals ls(dec_clock x)) y _ (proj1 Mx) Body)as Data.
destruct(evaluate_invariants _ _ _ _ Body)as(Dy & _ & By & _).
exact(transit_data z ev bs pl rows n bo arr tx log builder msg fence first x y J Data Dy By).
- apply bool_decide_spec in Charge;exact(transit_charge z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv (or_introl Charge) Fe Mx J Enter Body).
- apply bool_decide_spec in State;exact(transit_charge z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv (or_intror State) Fe Mx J Enter Body).
- apply bool_decide_spec in Alive;subst f.
pose proof(funds_alive_operand op e ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe Pe site x args p ls rt Rx Call Enter)as Addr.
destruct(cut_invocation_anchor a u e x y funds_mark _ site _ args p ls rt _ lower Rd DRun Low Rx Call Enter Body)as(Ty & Hit).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(F:state_frame x=state_frame z).
{ destruct Op as[->| ->].
- destruct(reached_cut_call paid_expand_mark _ _ _ _ _ _ _ _ (reached_root (after_paid_code 241) z) R Here)as(w & Q & H).
apply(alive_path_frame _ paid_alive_path _ _ _ (proj1 Mz) Q).
destruct w;cbn[calls_here]in H;try contradiction;destruct H as[-> _];reflexivity.
- pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 M)cc_no_alive Rx)as No.
destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];discriminate No. }
assert(Spx:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp));rewrite(f_equal (@globals _ _)F:globals x=globals z);exact Sp. }
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
assert(Offset:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(alive_sender_effect input ctxt s0 k en y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Site Hit) U Saved Body Ty Floor (ev+n2w 240)%w Order
ltac:(change(w2n heap_limit)with scratchStart;lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Addr
(lookup_indexes_frame x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I) Spx L ltac:(lia))as(Iy & C & Reg).
refine(transit_step z ev bs pl rows n bo arr tx log builder msg fence first en y
(transit_frame z ev bs pl rows n bo arr tx log builder msg fence first x en eq_refl J) _ C Reg).
split;[rewrite(is_account_alive_frame_keys en y _ (proj1 Mx) Body _ (or_introl eq_refl));exact V|exact Iy]. }
apply(transit_data z ev bs pl rows n bo arr tx log builder msg fence first t m T (eq_sym Same)).
- rewrite Dom,(proj2(path_mapped _ _ _ _ Mz Rm)),(proj2 Mz);reflexivity.
- rewrite Byte;exact(Qz7ca.reached_byte_order _ _ _ _ Rm).
Qed.
End Qz2eae.

Module Qz2eaf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz21be Qz2377 Qz223b Qz2385 Qz21c2 Qz235c Qz2240 Qz1b56 Qzf0c Qz3 Qzf6f Qz1197 Qz2e76 Qz318 Qz188a Qz12c7 Qz44f Qz1a9 Qzde Qz12fd Qz480 Qz127b Qz31b Qz12bc Qz12e9 Qz44a Qz206d Qz24eb Qz24f3 Qz24f0 Qz1bee Qz1f22 Qz18 Qz186f Qzdf7 Qz1c4d Qz2ac Qz2ea1 Qz2eaa Qz2ea0 Qz2ea4 Qz239f Qz2eab Qz2e99 Qz2e9c Qz2e7a Qz2eac Qz2ea5 Qz2ea2 Qz2ea6 Qz2eae Qz5d5 Qze1 Qz31e Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qz12c1 Qz173 Qz207b Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma paid_code_success_pass input ctxt s0 k lower op (e x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site mark allow:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
reached Qz1e.entry_call start(function_body(opcode_decl op))e ->
reached(funds_setup op)e site x ->lower<=clock x ->
forallb(excluded_entry mark allow)(functions guestAst)=true ->
route_to ext_marker mark allow(funds_setup op)=Some(paid_tail op) /\allow(strlit "ext_code_of")=true ->
mark site=true ->mark(paid_tail op)=false ->w2n rec<=w2n ev ->
exists z,reached(funds_setup op)e(after_paid_code op)z /\reached(after_paid_code op)z site x /\
scratch_below z rec /\lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
exists prior,reached(funds_setup op)e(paid_tail op)prior /\lower<=clock prior /\
lookup_indexes prior bs pl rows n bo arr tx log builder msg fence first /\
target_cells prior z ev msg /\preserves_regions prior z bs tx msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Closed (Route & Ok) Mark No Gap.
destruct(route_to_sound ext_marker mark allow Closed _ _ Route e x site (proj1 M) At Mark)as(s & Price & Tail).
pose proof(path_mapped _ _ _ _ M Price)as Ms.
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & u & Edge & Rest)];[congruence|].
pose proof(reached_child _ _ _ _ _ _ Price Edge)as Child.
rewrite(paid_code_shape op Op)in Edge;unfold actual_code_binding in Edge;inversion Edge;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ Closed _ _ _ _ _ _ (proj1 Ms)H Ok)as Safe;
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
pose proof Enter as(vs & _ & L & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fc L)as ->.
assert(Here:calls_here(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(paid_code_shape op Op);split;reflexivity).
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Reach Price Here)as(a & R & Call).
pose proof(path_clock_bound _ _ _ _ Rest)as Bound.
pose proof(path_clock_bound _ _ _ _ (reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge) Rest))as T1.
destruct(exact_handler_seed_scratch input ctxt s0 k lower op e s ev rec bs pl rows n bo arr tx log builder msg fence first _ _ _ _ _
D U Saved Op M Fr Floor Order J Cb Reach Price ltac:(lia) Here Enter)as((sp & Sp & BoundSp) & Ix & key & Addr & Target).
eexists;split;[exact Child|split;[exact Rest|]].
lazymatch goal with B:evaluate(_,set_locals ?ls(dec_clock s))=(Some(panSem.Return ?rv),?y)|-_ =>
change(clock x<=clock y)in Bound;
pose proof(local_ext_indexes input ctxt s0 k _ y rv lower bs pl rows n bo arr tx log builder msg fence first key D
(reached_child _ _ _ _ _ _ R(call_site_child s a _ _ _ ls _ Call Enter)) U Saved ltac:(lia) Floor Ix Order Addr Target B)as Iy;
split;[exists sp;split;[exact(ext_returns_scratch (set_locals ls(dec_clock s)) y sp rv Ms Sp B)|exact BoundSp]|];
split;[apply(lookup_indexes_frame y);[reflexivity|exact Iy]|];
exists s;split;[exact Price|split;[lia|split;[exact(lookup_indexes_frame (set_locals ls(dec_clock s)) s _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)|]]];
pose proof Fr as(FloorEv & _);
destruct(ext_sender_regions input ctxt s0 k _ y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first key D
(reached_child _ _ _ _ _ _ R(call_site_child s a _ _ _ ls _ Call Enter)) U Saved ltac:(lia) Floor Ix Order Addr Target B Sp ltac:(lia) FloorEv)as(Cells & Reg);
split;[exact Cells|];
lazymatch goal with |-preserves_regions _ ?fin _ _ _ _ _=>
apply(regions_frame s y fin bs tx msg fence first eq_refl)
end;
intros owns Rt;exact(Reg owns(owning_state_frame s (set_locals ls(dec_clock s)) _ _ _ _ _ _ eq_refl Rt))
end.
Qed.
Lemma paid_from_binding input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
placed_frame_buffer a ev ->reached(funds_setup op)e site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
exists z,reached(funds_setup op)e(paid_tail op)z /\lower<=clock z /\
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
target_cells z x ev msg /\preserves_regions z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor & Order & Ix & Handles).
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
destruct(paid_code_success_pass input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site sender_site sender_clear
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx sender_closed (sender_code_path op Op) Mk
ltac:(rewrite(paid_code_shape op Op);reflexivity) ltac:(lia))as(z & Rz & Tail & Scratch & Iz & prior & Rp & Tp & Ip & Cp & Reg).
destruct(route_to_sound paid_expand_mark sender_site sender_clear sender_closed _ _ (proj1(sender_route op Op))
z x site (path_code _ _ (proj1 M) _ _ Rz) Tail Mk)as(m & Rm & Rest).
pose proof(sender_before_transit input ctxt s0 k lower op a u e z m ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op M Fe Floor Order (proj1 J) Rz Iz Scratch Gap Rm)as(Im & C1 & R1).
pose proof(reached_trans _ _ _ _ _ _ Rz Rm)as Am.

assert(Bank:rjbL e ev rec m).
{
refine(expansion_bank_at op e m e ev rec _ Op M Fe Gap _ _ Am eq_refl).
2:{ pose proof(f_equal (@memory_globals _) En:memory_globals e=memory_globals a)as E.
split;[exact(conj(executing_stack_data a e ev rec E Sx)(fun _ _=>eq_refl))|].
split;[exact(buffer_data_transfer a e ev E Pb)|exact(proj1(proj1 J))]. }
intros q f av W Ne Call.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(warm_inv_anch input ctxt s0 k lower a u e e ev rec funds_mark _ q av D U Saved Site Rd DRun Low Fe Gap Call
(fun y b ls rt R Enter=>paid_warm_seeds input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb q y av b ls rt R Call Enter)). }
apply orb_true_iff in W as[W|Al].
- exact(paid_handler_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first q f av
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Call).
- apply bool_decide_spec in Al;subst f;destruct Op as[->| ->].
+ exact(paid_alive_writer input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first q av
D U Saved Site Rd DRun Low eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Call).
+ intros y b ls rt r t R;pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 M)cc_no_alive R)as No.
destruct q;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];discriminate No.
}
split.
- exact(sender_after_indexes op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site (evaluate_decls_functions _ guestAst s0 D)
(reached_trans _ _ _ _ _ _ Site Rd) Op M Fe Gap Am Bank Im Rest Mk).
- exists prior;split;[exact Rp|split;[exact Tp|split;[exact Ip|]]].
pose proof(sender_after_outer op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site (evaluate_decls_functions _ guestAst s0 D)
(reached_trans _ _ _ _ _ _ Site Rd) Op M Fe Gap Am Bank Im Rest Mk)as W.
destruct(outer_effect m x ev bs pl rows n bo arr tx log builder msg fence first (proj1(proj2 Im)) W)as(C2 & R2).
exact(conj(target_trans prior z x ev msg Cp (target_trans z m x ev msg C1 C2))
(regions_compose prior z x bs tx msg fence first Reg (regions_compose z m x bs tx msg fence first R1 R2))).
Qed.
End Qz2eaf.

Module Qz2eb0.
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
Import Qzf8f Qz4f5 Qz1c6 Qzd4 Qzf6f Qz1 Qzf90 Qz150 Qz4a Qzde Qzf8d Qz18 Qz67 Qz1c51 Qz2ac Qz2ea8 Qz2e7a Qz81 Qz54 Qz55 Qz159 Qz175 Qz4f.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import HostMemory.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Theorem returning_copy_pass (s t:St)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists hp stop u last,heap_ptr_at s hp /\ aligned 3 hp /\w2n hp+24<=w2n stop /\heap_ptr_at u stop /\
sender_pass s u ev bs tx msg fence first /\P u /\reached(alloc_copy_twenty name src rest)s rest u /\
evaluate(rest,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M Ev Root P Live Run;pose proof Live as((hp & fp & top & (Ptr & _) & Ord) & _).
pose proof Ord as(_ & Ceiling & _ & _ & _ & Al & _).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Body & Exit).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 24) val (proj1 M) eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(heap_ptr_at s p)in H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(heap_next hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
destruct(returning_sequence (copy_twenty name src) rest before last ret eq_refl Body)as(u & Copy & Tail).
assert(Mb:mapped before)by exact(mapped_preserved _ _ _ _ Alloc M).
assert(K:has_word before name hp)by apply bind_same.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Copy)as(Names & Globals & Kept).
set(stop:=heap_next hp(n2w 24))in *.
assert(BG:globals u=globals s |+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:heap_ptr_at u stop)by(unfold heap_ptr_at;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1 & _ & B1 & _);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2 & _ & B2 & _).
assert(Fresh:P u).
{ apply(fresh_heap_setup s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Root);[constructor|exact Keys| |exact Live].
- exact Ptr.
- exact S.
- unfold stop,heap_next;apply aligned_align.
- lia.
- apply Keys;discriminate.
- apply Keys;discriminate.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem).
- intros q B;rewrite(Kept q)by(right;change(w2n stop<=scratchStart)in Limit;lia);exact(f_equal(fun m=>m q)Mem). }

exists hp,stop,u,last;split;[exact Ptr|split;[exact Al|split;[exact Room|split;[exact S|]]]].
split.
- assert(Old:forall q,w2n q+8<=w2n hp ->memory u q=memory s q).
{ intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem). }
split.
+ split.
* destruct Live as(_ & _ & _ & _ & a & b & (h & _ & _ & _ & H & _ & _ & _ & _ & _ & Msg & Fit & _) & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* intros q B;rewrite(Kept q);[exact(f_equal(fun m=>m q)Mem)|right].
change(w2n stop<=scratchStart)in Limit;pose proof(proj1 Ev);lia.
+ intros owns R;exists owns;split;[|auto].
apply(owning_heap_frame s u bs tx msg fence first owns hp stop R).
constructor;[exact Ptr|exact S|unfold stop,heap_next;apply aligned_align|lia|apply Keys;discriminate|apply Keys;discriminate|exact(eq_trans D2 D1)|exact(eq_trans B2 B1)|exact Old].
- split;[exact Fresh|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]].
Qed.
Theorem delegation_pass (s t:St)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,Qz81.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z /\sender_pass s z ev bs tx msg fence first) ->sender_pass s t ev bs tx msg fence first.
Proof.
intros M Ev Root P Live Run Code.
set(Q:=fun x=>P x /\sender_pass s x ev bs tx msg fence first).
assert(Same:forall x y:St,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y E (Px & W);split;[|exact(pass_trans s x y ev bs tx msg fence first W(pass_frame x y ev bs tx msg fence first E))];apply(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)|exact Px]. }
assert(Read:forall p x y r,mapped x ->Q x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->Q y).
{ intros p x y r Mx (Px & W) Check E. pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) p Check x y r (proj1 Mx) E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);split;[exact(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px)|].
destruct Px as(_ & _ & _ & _ & a & b & R & _).
exact(pass_trans s x y ev bs tx msg fence first W(outer_effect x y ev bs pl rows n bo arr tx log builder msg fence first R(outer_data x y ev G D B))). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate,s)=(Some(panSem.Return ret),t))in Run.
pose proof(returned_bind_has_clock _ _ _ _ _ _ _ _ Run)as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
assert(Pz:Q z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
cut(Q t);[intros H;exact(proj2 H)|].
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]cost_decision,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(arithmetic_reader_sound 12 _ (proj1 delegation_readers) ws pc l ty L (set_locals l(dec_clock mid)) y _ (proj1 Mm) Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D & _ & B & _).
destruct(Same z mid eq_refl Pz)as(Pmid & Wmid).
assert(Py:Q y).
{ split;[exact(message_setup_same mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B Pmid)|].
destruct Pmid as(_ & _ & _ & _ & a & b0 & R & _).
exact(pass_trans s mid y ev bs tx msg fence first Wmid(outer_effect mid y ev bs pl rows n bo arr tx log builder msg fence first R(outer_data mid y ev Ec D B))). }
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(mapped_preserved _ _ _ _ Validate Mm).
assert(Pg:Q gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq cost_guard cost_buffer,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(cost_guard,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read cost_guard gate after _ Mg Pg (proj1(proj2 delegation_readers)) Guard).
- pose proof(Read cost_guard gate after _ Mg Pg (proj1(proj2 delegation_readers)) Guard)as Pa.
assert(Ma:mapped after)by exact(mapped_preserved _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(returning_copy_pass after fin (strlit "da")cost_src cost_query ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root (proj1 Pa) Decision)
as(hp & stop & u & out & _ & _ & _ & _ & Wu & Pu & R & RunQ & Eq).
apply(Same out fin Eq);exact(Read cost_query u out _ (path_mapped _ _ _ _ Ma R) (conj Pu(pass_trans s after u ev bs tx msg fence first (proj2 Pa) Wu)) (proj2(proj2 delegation_readers)) RunQ).
Qed.
End Qz2eb0.

Module Qz2eb1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz2386 Qz223b Qz2385 Qz21c2 Qz235c Qz235d Qz2240 Qz1b56 Qzf0c Qz3 Qzf6f Qz1 Qz1197 Qzf94 Qzf90 Qz150 Qz2e76 Qz318 Qz188a Qz44f Qz1a9 Qz4a Qzde Qz12fd Qz480 Qz127b Qz31b Qz12bc Qz44a Qz24f3 Qz24f0 Qz24ef Qz1f22 Qz12de Qz18 Qz186f Qzdf7 Qz2ac Qz2eaf Qz2eaa Qz2ea0 Qz2e78 Qz2eab Qz2ea8 Qz2eb0 Qz5d5 Qzf92 Qzf96 Qz1c63 Qz31e Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qzf73 Qz173 Qz207b Qz1345 Qz63 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma price_gate_transit op (mid x:S) val ev rec bs pl rows n bo arr tx log builder msg fence first site args:
(op=241 \/op=242) ->mapped mid ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
message_setup_state mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes mid bs pl rows n bo arr tx log builder msg fence first ->
priced_address mid ev val ->priced_lookup_key mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price(paid_tail op)) mid site x ->calls_here site(strlit "ext_code_of")args ->
sender_pass mid x ev bs tx msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply bind_same. }
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & u & E & R)];[discriminate Mark|].
inversion E;subst.
- pose proof(excluded_reach _ _ ext_closed _ _ _ _ (proj1(M:mapped g)) gate_no_ext R)as No.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
- match goal with Run:evaluate(delegation_gate,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(mapped_preserved _ _ _ _ Gate (M:mapped g))as Mu.
destruct(only_binding _ _ _ _ (proj1(proj2(paid_route op Op))) Mu R Mark)as(-> & ->).
apply(pass_trans mid g u ev bs tx msg fence first (pass_frame mid g ev bs tx msg fence first eq_refl)).
exact(priced_gate_pass g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr (or_introl eq_refl)
(message_setup_same mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(priced_address_data mid g _ _ eq_refl Placed) Dl (Project 1) Gate).
Qed.

Lemma inner_cost_pass input ctxt s0 k lower (en y:S) ev rec bs pl rows n bo arr tx log builder msg fence first orig rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start cost_program en ->lower<=clock y ->mapped en ->frame_record ev ->w2n rec<=w2n ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P en ->lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")orig ->lookup_key en bs tx orig ->
evaluate(cost_program,en)=(Some(panSem.Return rv),y) ->
(forall b ls rt val z,Qz81.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->P z) ->
sender_pass en y ev bs tx msg fence first.
Proof.
intros D start U Saved Root Low M Fr Gap Floor Order P Live Ix A Key Call Inner.
refine(delegation_pass en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv M Fr Fr Live Call _).
intros b ls rt val z Enter Run;split;[exact(Inner b ls rt val z Enter Run)|].
pose proof Enter as(vs & _ & Found & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M) Fc Found)as ->.
set(v:=set_locals ls(dec_clock en))in *.
assert(Path:reached cost_program en (function_body guestFn_ext_code_of)v).
{ eapply reached_child;[apply reached_root|unfold cost_program; econstructor;exact Enter]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Path Call Run)as Time.
destruct(exact_seed_var en bs pl rows n bo arr tx log builder msg fence first _ orig _ ls rt M Floor Order Ix A Key Enter)as(Rt & target & Addr & Loc).
destruct(setup_scratch en ev rec bs pl rows n bo arr tx log builder msg fence first Live)as(sp & Sp & Bound).
exact(pass_trans en v z ev bs tx msg fence first (pass_frame en v ev bs tx msg fence first eq_refl)
(ext_sender_regions input ctxt s0 k v z val lower ev sp bs pl rows n bo arr tx log builder msg fence first target D
(reached_trans _ _ _ _ _ _ Root Path) U Saved ltac:(lia) Floor Rt Order Addr Loc Run Sp ltac:(lia) (proj1 Fr))).
Qed.
Lemma paid_pricing_transit input ctxt s0 k lower op z (s x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(masked_operand_name op)(ev+n2w 240)%w ->
inner_read_setup (funds_setup op)z P ->
reached(funds_setup op)z(paid_price op)s ->
(forall ls rt,Qz81.entry_call s(strlit "calculate_delegation_cost")[Var Local(masked_operand_name op)]cost_program ls rt ->
reached Qz1e.entry_call start cost_program(set_locals ls(dec_clock s))) ->
reached(paid_price op)s site x ->lower<=clock x ->
calls_here site(strlit "ext_code_of")[Var Local(strlit "code_address")] ->w2n rec<=w2n ev ->
sender_pass s x ev bs tx msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Gap.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
set(orig:=(ev+n2w 240)%w)in *.
assert(Range:w2n heap_limit<=w2n orig /\w2n orig+20<=dimword 64).
{ pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(reach_first _ _ _ _ R)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold paid_price,price_and_warm in Edge;inversion Edge;subst;
match goal with E:Qz81.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *;

assert(Aen:has_word en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(lookup_indexes_data s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(only_binding _ _ _ _ (proj1(binding_checks 244 (or_introl eq_refl))) (Ms:mapped en) Tail Mark)as(-> & ->).
destruct Here as(_ & Bad);discriminate Bad.
- match goal with R:evaluate(cost_program,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x0 y E;apply(message_setup_same x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
pose proof(Code _ s _ ls _ At (conj eq_refl eq_refl) Enter (Same s en eq_refl Live))as Inner.

pose proof(path_clock_bound _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(delegation_returns_placed_address en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr (Same s en eq_refl Live)Call Inner)as Placed;
pose proof(delegation_from_code en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr (Same s en eq_refl Live)Call Inner)as Py;
destruct(local_price_indexes input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D (Real _ _ Enter) U Saved ltac:(lia) Floor Ien Order Aen (proj1 Range)(proj2 Range) Call)as(Iy & Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
pose proof(inner_cost_pass input ctxt s0 k lower en y ev rec bs pl rows n bo arr tx log builder msg fence first orig rv D U Saved
(Real _ _ Enter) ltac:(lia) Ms Fr Gap Floor Order (Same s en eq_refl Live) Ien Aen (or_introl Range) Call Inner)as Pass;
refine(pass_trans s en x ev bs tx msg fence first (pass_frame s en ev bs tx msg fence first eq_refl)
(pass_trans en y x ev bs tx msg fence first Pass (pass_trans y mid x ev bs tx msg fence first
(pass_frame y mid ev bs tx msg fence first eq_refl) _)));
refine(price_gate_transit op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site [Var Local(strlit "code_address")]
Op (mapped_preserved _ _ _ _ Call Ms) Fr Floor Order (Same y mid eq_refl Py)
(lookup_indexes_data y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(priced_address_data y mid ev rv eq_refl Placed)(priced_lookup_key_data y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma paid_from_price input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
placed_frame_buffer a ev ->reached(funds_setup op)e site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
exists z,reached(funds_setup op)e(paid_price op)z /\lower<=clock z /\
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
target_cells z x ev msg /\preserves_regions z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor & Order & Ix & Handles).
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

destruct(paid_from_binding input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)
as(Result & mid & Path & Time & Im & Pass).
split;[exact Result|].
assert(Call:calls_here(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(paid_code_shape op Op);split;reflexivity).
assert(Mark:price_leaf(paid_tail op)=true)by(rewrite(paid_code_shape op Op);reflexivity).
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (proj1(paid_route op Op))
e mid _ (proj1 M) Path Mark)as(s & Price & Tail).
destruct(paid_price_reached op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Live & Is & _) & Orig).
exists s;split;[exact Price|split;[pose proof(path_clock_bound _ _ _ _ Tail);lia|split;[exact Is|]]].
refine(pass_trans s mid x ev bs tx msg fence first _ Pass).
refine(paid_pricing_transit input ctxt s0 k lower op e s mid ev rec bs pl rows n bo arr tx log builder msg fence first _
D U Saved Op (path_mapped _ _ _ _ M Price) Fe Floor Order Live Is Orig Cb Price _ Tail Time Call ltac:(lia)).
intros l ty Enter.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ (strlit "calculate_delegation_cost") [Var Local(masked_operand_name op)] Rd Price (conj eq_refl eq_refl))as(q & R & H).
exact(reached_trans _ _ _ _ _ _ Site (reached_child _ _ _ _ _ _ R(call_site_child s q _ _ _ l ty H Enter))).
Qed.
End Qz2eb1.

Module Qz2eb2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1a8 Qz2386 Qz223b Qz235b Qz2240 Qz2073 Qzf0c Qz3 Qzf6f Qz1 Qz2e76 Qz318 Qz188a Qz1a9 Qzde Qz12fd Qz8b1 Qz480 Qz127b Qz12bc Qz44a Qz24f3 Qz18 Qz701 Qz12fe Qz2071 Qz2ea8 Qz2ea9 Qz2e7a Qz2eb1 Qz5d5 Qz1c63 Qz185 Qz31e Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qz190 Qzf73 Qz173 Qz207b Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma binding_outer (s t:S) key f args ev cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->active_child s ev ->
binding_reaches s t key f args ->outer_frame s t ev.
Proof.
intros Price M Fr Ev Bind.
destruct Bind as(vs & p & ls & sh & val & z & Args & Look & Run & ->).
set(en:=set_locals ls(dec_clock s))in *.
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as High;change(w2n ev+280<=2965299200)in High.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).

assert(Frame:globals z=globals s /\forall a,w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->memory z a=memory s a).
{ unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(active_frame_read en ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp val Ev Read Run)as(Gl & _ & Mem).
split;[exact Gl|intros a A;apply Mem;exact(outer_disjoint ev Fr a 16 A ltac:(lia))].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(to_address_masked_writes en z ev val (proj1 M) Ev ltac:(lia) Run)as(Gl & Mem).
split;[exact Gl|intros a A;apply Mem;destruct A;[left;lia|right;lia]]. }
destruct Frame as(G & Keep);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
refine(conj Dom(conj End(conj _ Keep))).
intros k In;change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);now rewrite G.
Qed.

Section PriceReach.
Variables (m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(excluded_entry m ax)(functions guestAst)=true.
(* Carry the setup invariant and the masked key along the actual reach path through nn priced operand bindings. *)
Lemma price_chain_pass ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
forall p cut(s u:S) q bound,
nsuffix nn p=Some cut ->donly m ax nn p=true ->mapped s ->
price_entry_state s ev rec root bs pl rows n0 bo arr tx log builder msg fence first ->
(bound=true ->has_word s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->
exists z,reached p s cut z /\reached cut z q u /\mapped z /\
price_entry_state z ev rec root bs pl rows n0 bo arr tx log builder msg fence first /\
sender_pass s z ev bs tx msg fence first /\
(scanned_to key nn p bound=true ->has_word z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as <-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
split;[apply pass_frame;reflexivity|cbn[scanned_to];exact Prev].
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(reach_first _ _ _ _ At)as[(<- & _)|(a & en & Edge & More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(operand_binding_price _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=guest_table)by exact C.
pose proof(excluded_reach m ax closed _ _ _ _ Ce Off More);congruence.
+ lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>
lazymatch goal with E:Qz81.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>
assert(Bind:binding_reaches s(set_var k val(set_locals(locals s)z0))k f args)
by(destruct E as(vs & A & L & _);exists vs,b,ls,rt,val,z0;auto);
pose proof(mapped_preserved _ _ _ _ B M)as Mu;
pose proof(ready_binding s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place (proj1 Ps) Bind)as Pm;
pose proof(operand_binding_lookup_handles s _ k f args ev cost bs pl rows n0 bo arr tx log builder msg fence first Price M Fe (proj1(proj1(proj2(proj2(proj1 Ps))))) Bind (proj2 Ps))as Im;
pose proof(proj1 Ps)as(_ & _ & Stack & _);
pose proof(binding_tracks_to key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;
destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(tracks_to key bound k f)Cut Dn Mu (conj Pm Im) Km More Mark)as(z & Path & Last & Mz & Pz & PassZ & Kz);
exists z;split;[exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];
split;[|cbn[scanned_to];rewrite Price;exact Kz];
exact(pass_trans s (set_var k val(set_locals(locals s)z0)) z ev bs tx msg fence first
(outer_effect s _ ev bs pl rows n0 bo arr tx log builder msg fence first (proj1(proj1(proj2 Ps)))
(binding_outer s _ k f args ev cost Price M Fe (proj1 Stack) Bind)) PassZ)
end end.
Qed.
End PriceReach.
Theorem paid_price_pass op(e x:S)goal ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->frame_record ev ->
let J:=fun u=>price_entry_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J e ->reached(funds_setup op)e goal x ->price_site goal=true ->
sender_pass e x ev bs tx msg fence first.
Proof.
intros Op M Fr J Entry At Mk.
destruct(funds_scan op Op)as(Cut & _ & Sc & _).
destruct(paid_price_scan op Op)as(Scan & Check).
destruct(price_chain_pass price_site outside_price (masked_operand_name op) closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr (or_introl eq_refl)
_ _ e x goal false Cut Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & PassZ & Kz).
apply(pass_trans e z x ev bs tx msg fence first PassZ).
exact(reached_paid_pass op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr (or_introl eq_refl) Pz (Kz Sc) Rs Mk).
Qed.

Lemma paid_handler_pass input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
placed_frame_buffer a ev ->reached(funds_setup op)e site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
sender_pass a x ev bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor & Order & Ix & Handles).
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

destruct(paid_from_price input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)
as(Result & mid & Path & Time & Im & Pass).
split;[exact Result|].
apply(pass_trans a e x ev bs tx msg fence first (pass_frame a e ev bs tx msg fence first En)).
exact(pass_trans e mid x ev bs tx msg fence first
(paid_price_pass op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Path eq_refl) Pass).
Qed.
End Qz2eb2.

Module Qz2eb3.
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
Import Qz1f3e Qz2079 Qz207e Qz206a Qz2078 Qz207a Qz1959 Qz2e65 Qzcb8 Qz1fbc Qz1 Qz1f0 Qz1393 Qzcc3 Qz31b Qzcc2 Qz1454 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz1fc3 Qz1e Qz1ff3 Qz208 Qz2e92 Qz173 Qz1fbd.
Import Qz2e93 Qz2e94 Qz2c8 Qz31e Qz3 Qz54 Qz2069 Qz2074 Qz2008 Qz206d Qz1bee Qz479 Qz1a9 Qz2072 Qz206b Qz23 Qz872 Qz1cc Qz18 Qz2ac Qz207c Qz207f Qz2d79 Qz2dfe Qz2d0f Qz2d78.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qz1aac Qz1be2 Qz1310 Qz12fe Qz133c Qz24f3 Qze97 Qzf0c Qz1345 Qz1da Qzf46 Qzf Qz1b4 Qz1b3 Qz1f4d Qz10 Qzc Qz1b0 Qz1fc6 Qz1b9 BBCopy Qz8c Qz46f Qz188a Qzde.
Import ListNotations.


Import Qz2e95 Qz2e96 Qz2e76 Qz207d Qz189a Qzf6f.

Import Qz2e97.

Import Qz2075 BBCall Qzfc Qz1b56 Qz2e98 Qz2e77 Qz2e99.
Import Qz2e9a Qz2e9c.
Import Qz1f22 Qz2e9e Qz2240.
Import Qz2e9f Qz2ea1.
Import Qz2ea7 Qz2ea6 Qz223b Qz480 Qz8b1 Qz12bc.
Import Qz24f9 Qz2e7e Qz21c2 Qz22eb Qzd4 Qzf19.
Import Qz2eb2 Qz2ea8 Qz21bc.

Import Qz248f.
(* The current block and transaction globals determine all three lookup
   indexes. The message and the builder may have different witnesses. *)
Definition call_lookup_core(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->
live_lookup_core (dec_clock x).

Lemma core_handles start lower:call_lookup_core start lower ->call_lookup_handles start lower.
Proof.
intros Core head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op
bs pl rows n bo arr tx log builder msg fence first
(ev & rec & r & t & Fr & Lo & Gap & Stack & RM & Rows & Links).
exact(handles_from_core (dec_clock x) bs pl rows n bo arr tx log builder msg fence first RM
(Core head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op)).
Qed.

(* Select a message that describes the actual caller. The active warm
   driver's rows can be reused for every message linked to this frame. *)
Lemma selected_warm_links (s:state 64 HostMemory.HostMemory) ev rec msg bs pl rows n bo arr tx log builder other fence first:
active_warm_driver bs pl rows n bo arr tx log builder other fence first s ->
executing_stack_state s ev rec ->child_message_links s ev msg ->
warm_link_at s msg 152 /\warm_link_at s msg 160.
Proof.
intros(e & r & a & b & Fr & Lo & Gap & Stack & _ & (hp & Rows) & _) Ex L.
pose proof(proj1 Stack)as E;pose proof(proj1(proj1 Ex))as E2;unfold active_child in E,E2;rewrite E2 in E;injection E as <-.
exact(warm_links_from_rows s hp ev a b msg Rows L).
Qed.

Definition selected_paid_targets(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first /\
child_message_links a ev msg /\readable_target bs tx msg fence first x ev.

Import Qz2e98.
Theorem selected_cc_watch input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
call_lookup_core start lower ->bb_aw_head start lower ->
selected_paid_targets start lower ->
rejected_watch start lower (fun v=>v=242) (fun a z _=>launch_success_cc a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz23.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch
(or_intror E242) ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ).
destruct(selected_warm_links a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch (or_intror(or_introl E242)))as Core.
pose proof(handles_from_core (dec_clock x) bs pl rows n bo arr tx log builder msg fence first
(runtime_msg_state_frame a (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Core)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match disp_anch_242 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
_ Body with or_introl ok=>ok | or_intror bad=>False_ind _ (NLz bad) end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(warm_inv_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>paid_warm_seeds input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(readable_inv_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec (sender_site site) true with
|left Yes=>
let Facts:=paid_handler_pass input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
sender_readable_runtime 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))) R Yes Here En (proj1 Facts)
(ltac:(destruct(pass_trans x a z ev bs tx msg fence first (pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep & Reg);
exact(runtime_readable_sender 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe (runtime_msg_state_frame a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first x z addr Reg Key))))
|right No=>readable_rt_old _ (paid_nested_seed input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here (proj1(Bool.not_true_iff_false _)No) z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(paid_handler_read input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.

Theorem selected_cc input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
call_lookup_core start lower ->bb_aw_head start lower ->
selected_paid_targets start lower ->bb_disp_res6 start lower ->bb_disp_res5 start lower.
Proof.
intros D start U P B AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 P2 Arena.
destruct(N.eq_dec(w2n op)242)as[E242|N242].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun H=>False_ind _(N242 H))P2 Arena). }
destruct(classic(exists z,launch_success_cc a z /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun _=>Lz)P2 Arena). }
apply(disp_observed_lift start x y u pc Bx Run Ey P2).
exact(selected_cc_watch input ctxt s0 k lower D U P B AWH GS head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz).
Qed.

Theorem selected_call_watch input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
call_lookup_core start lower ->bb_aw_head start lower ->
selected_paid_targets start lower ->
rejected_watch start lower (fun v=>v=241) (fun a z _=>launch_success_call a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz23.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch
(or_introl E241) ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ).
destruct(selected_warm_links a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch (or_introl E241))as Core.
pose proof(handles_from_core (dec_clock x) bs pl rows n bo arr tx log builder msg fence first
(runtime_msg_state_frame a (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Core)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match disp_anch_241 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
_ Body with or_introl ok=>ok | or_intror bad=>False_ind _ (NLz bad) end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(warm_inv_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>paid_warm_seeds input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(readable_inv_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec (sender_site site) true with
|left Yes=>
let Facts:=paid_handler_pass input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
sender_readable_runtime 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))) R Yes Here En (proj1 Facts)
(ltac:(destruct(pass_trans x a z ev bs tx msg fence first (pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep & Reg);
exact(runtime_readable_sender 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe (runtime_msg_state_frame a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first x z addr Reg Key))))
|right No=>readable_rt_old _ (paid_nested_seed input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here (proj1(Bool.not_true_iff_false _)No) z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(paid_alive_writer input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(paid_handler_read input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.

Theorem selected_call input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
call_lookup_core start lower ->bb_aw_head start lower ->
selected_paid_targets start lower ->bb_disp_res7 start lower ->bb_disp_res6 start lower.
Proof.
intros D start U P B AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,launch_success_call a z /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(disp_observed_lift start x y u pc Bx Run Ey P2).
exact(selected_call_watch input ctxt s0 k lower D U P B AWH GS head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz).
Qed.
End Qz2eb3.

Module Qz2eb4.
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
Import ffi.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.



Import words alignment.
Import option.
Import ZArith.
Import Classical.

Import ListNotations.
Import Qz2ef Qz165e Qz3 Qz318 Qzde Qz2c8 Qz1c23 Qzfc Qz1c2d Qz1b26 Qz1c1d Qz1bee Qz1b27 Qz18 Qz872 Qz67 Qz2ac Qz31e Qz81 Qz479 Qz5 Qz2070 Qz4f.
Open Scope N_scope.
Definition creation_setup f:=member_name setup_writers f ||bool_decide(f=strlit "get_account").
Definition creation_bad (q:prog 64):=match q with
|panLang.Call _ f _|DecCall _ _ f _ _=>creation_setup f && negb(bool_decide(f=strlit "extend_memory")) && negb(bool_decide(f=strlit "get_account"))
|_=>false end.
Definition creation_forbidden:=Eval vm_compute in grow_bad creation_bad [] 20.




Definition creation_prefix (double:bool):=before_mark create_mark(function_body(if double then guestFn_op_create2 else guestFn_op_create)).


Local Opaque guest_table guestAst evaluate creation_forbidden.
End Qz2eb4.

Module Qz2eb5.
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
Import Qz1f3e Qz2079 Qz207e Qz206a Qz2078 Qz207a Qz1959 Qz2e65 Qzcb8 Qz1fbc Qz1 Qz1f0 Qz1393 Qzcc3 Qz31b Qzcc2 Qz1454 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz1fc3 Qz1e Qz1ff3 Qz208 Qz2e92 Qz173 Qz1fbd.
Import Qz2e93 Qz2e94 Qz2c8 Qz31e Qz3 Qz54 Qz2069 Qz2074 Qz2008 Qz206d Qz1bee Qz479 Qz1a9 Qz2072 Qz206b Qz23 Qz872 Qz1cc Qz18 Qz2ac Qz207c Qz207f Qz2d79 Qz2dfe Qz2d0f Qz2d78.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qz1aac Qz1be2 Qz1310 Qz12fe Qz133c Qz24f3 Qze97 Qzf0c Qz1345 Qz1da Qzf46 Qzf Qz1b4 Qz1b3 Qz1f4d Qz10 Qzc Qz1b0 Qz1fc6 Qz1b9 BBCopy Qz8c Qz46f Qz188a Qzde.
Import ListNotations.


Import Qz2e95 Qz2e96 Qz2e76 Qz207d Qz189a Qzf6f.

Import Qz2e97.

Import Qz2075 BBCall Qzfc Qz1b56 Qz2e98 Qz2e77 Qz2e99.
Import Qz2e9a Qz2e9c.
Import Qz1f22 Qz2e9e Qz2240.
Import Qz2e9f Qz2ea1.
Import Qz2ea7 Qz2ea6 Qz223b Qz480 Qz8b1 Qz12bc.
Import Qz24f9 Qz2e7e Qz21c2 Qz22eb Qzd4 Qzf19.
Import Qz2eb2 Qz2ea8 Qz21bc.

Import Qz248f.
(* The current block and transaction globals determine all three lookup
   indexes. The message and the builder may have different witnesses. *)

Import Qz2eb3 Qz2eb4 Qz1c1f Qz1c1e Qz1c22 Qz1c1d Qz188a Qz1bef Qz1c2b Qz18.
Definition creation_handler (d:bool):=function_body(if d then guestFn_op_create2 else guestFn_op_create).
Definition creation_writers (d:bool) {F}(e:state 64 F) ev rec:=
(d=false ->forall site args,calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix d)e(rjbL e ev rec)site(strlit "get_account")args) /\
(forall site f args,(if d then create2_wr f else create_wr f)=true ->f<>strlit "alloc" ->calls_here site f args ->
preserves_invocation(creation_prefix d)e(rjbL e ev rec)site f args) /\
(forall en,reached(creation_handler d)e gc_body en ->gc_writers_at e ev rec en) /\
(forall u2 last2 exn,reached(creation_handler d)e gc_rest2 u2 ->qbb e ev rec u2 ->
evaluate(gc_rest2,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End Qz2eb5.

Module Qz2eb6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2375 Qz1649 Qz15ea Qz1c1f Qz318 Qz2c8 Qzfc Qz31f Qz2c Qz31e Qz81 Qz54 Qz5 Qz2eb5 Qz2070.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Definition generic_head(q:prog 64):=match q with
|Seq (If _ (Raise _ _) panLang.Skip) (Dec k _ _ _) =>bool_decide(k=strlit "call_data")
|_=>false end.
Definition generic_name f:=bool_decide(f=strlit "generic_create").
Definition generic_site(q:prog 64):=match q with
|DecCall _ _ f _ _|panLang.Call _ f _=>generic_name f
|_=>false end.
Definition generic_bad:=Eval vm_compute in grow_bad generic_site [] 20.
Definition generic_allowed f:=negb(member_name generic_bad f).

Example generic_origin_tables:
forallb(declaration_origin generic_head generic_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent generic_head(fun _=>false))(fun _=>true))(functions guestAst)=true /\
forallb(excluded_entry generic_site generic_allowed)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example generic_op_shape d:
excludes_site(disallowed_parent generic_head(fun _=>false))(fun _=>true)(creation_handler d)=true /\
generic_head(creation_handler d)=false /\
checked_binding_spine generic_site generic_allowed (creation_handler d)=true /\
before_mark generic_site(creation_handler d)=Qz2375.creation_prefix d.
Proof. destruct d;vm_compute;repeat split;reflexivity. Qed.

Lemma generic_entry_prefix d(e en:S):
code e=guest_table ->reached(creation_handler d)e gc_body en ->
exists pre,evaluate(Qz2375.creation_prefix d,e)=(None,pre) /\state_frame en=state_frame pre.
Proof.
intros C R.
destruct generic_origin_tables as(D & Par & Closed).
destruct(generic_op_shape d)as(Safe & Off & Spine & Cut).
destruct(reached_incoming generic_head (fun _=>false)generic_name D Par
(creation_handler d)e en gc_body C Safe Off R eq_refl)as(q & x & At & Edge & [Bad|(f & args & ls & rt & N & Here & Enter & ->)]).
{ discriminate Bad. }
assert(Mark:generic_site q=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact N. }
pose proof(binding_spine_path generic_site generic_allowed Closed _ Spine e x q C At Mark)as Path.
destruct(before_mark_frame _ _ _ _ _ Path)as(pre & Run & Frame).
rewrite Cut in Run;exists pre;split;[exact Run|exact(eq_sym Frame)].
Qed.
End Qz2eb6.

Module Qz2eb7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2375 Qz1649 Qz15ea Qz1c1f Qz318 Qz2c8 Qzfc Qz31f Qz2c Qz31e Qz81 Qz54 Qz5 Qz2eb5 Qz2070.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.


Import Qz2eb6 Qz2376 Qz1c1d Qze0 Qz19ce Qz23f2 Qz23f3 Qz2389 Qz1 Qz159 Qz4f Qz2ac Qz18.
Import ListNotations.

Lemma generic_as_create target (u:S) p s:
caller_path generic_site target u p s ->create_mark target=true ->
caller_path create_mark target u p s.
Proof.
intros P On.
assert(Off:forall q,generic_site q=false ->create_mark q=false)by(intros q;destruct q;cbn;auto).
induction P as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH].
- apply at_mark;exact On.
- eapply after_dec;[exact(Off _ Mk)|exact Ev|exact Sh|exact IH].
- eapply after_seq;[exact(Off _ Mk)|exact Ev|exact IH].
- eapply after_bind;first[exact(Off _ Mk)|eassumption|reflexivity].
Qed.

Lemma allocation_origin d(e en:S):
mapped e ->reached(creation_handler d)e gc_body en ->
exists u prior ca,caller_path create_mark(creation_binding d)u(creation_body d)e /\
evaluate(creation_cut true d,e)=(None,prior) /\heap_ptr_at prior ca /\
(w2n ca<=w2n heap_limit ->w2n ca+24<=w2n(heap_next ca(n2w 24))) /\
has_word en(strlit "contract_address")ca.
Proof.
intros M R;pose proof(proj1 M)as C.
destruct generic_origin_tables as(D & Par & Closed).
destruct(generic_op_shape d)as(Safe & Off & Spine & Cut).
destruct(reached_incoming generic_head (fun _=>false)generic_name D Par
(creation_handler d)e en gc_body C Safe Off R eq_refl)as(q & x & At & Edge & [Bad|(f & args & ls & rt & N & Here & Enter & ->)]).
{ discriminate Bad. }
assert(Mark:generic_site q=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact N. }
pose proof(binding_spine_path generic_site generic_allowed Closed _ Spine e x q C At Mark)as Path.

assert(First:first_mark generic_site(creation_handler d)=Some(creation_binding d))by(destruct d;vm_compute;reflexivity).
pose proof(caller_path_first _ _ _ _ _ Path)as Fst;rewrite First in Fst;injection Fst as <-.
destruct Here as[Ef Ea];subst f args.
pose proof(generic_as_create _ _ _ _ Path eq_refl)as P.
destruct(ca_origin e x d M P)as(y & z & ca & To & Hp & _ & _ & Room & Limit & _ & LocalKey & _).
destruct(before_mark_frame _ _ _ _ _ To)as(prior & E & Frame).
rewrite ca_cut_shape in E.
exists x,prior,ca;refine(conj P(conj E(conj _(conj Room _)))).
- unfold heap_ptr_at;rewrite(f_equal globals Frame:globals prior=globals y);exact Hp.
- exact(contract_formal x d ls rt ca (proj1(path_mapped _ _ _ _ M At)) LocalKey Enter).
Qed.
End Qz2eb7.

Module Qz2eb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2375 Qz2376 Qz23f6 Qz241e Qz2389 Qz19d2 Qz1386 Qz44f Qz41a Qz1c1d Qze0 Qz1c74 Qz1323 Qz1321 Qz18 Qz2c Qz12fe Qzf0d Qz5 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).


Import alignment.




Import Qz81 Qz2eb7 Qz2eb6 Qz229a Qz1 Qze97 Qz1c1f Qz2eb5 Qz182f Qz54.
Theorem allocated_contract_address (h en:S) second bs pl rows n bo arr tx log builder msg fence first:
mapped h ->Scratch h ->reached(creation_handler second)h gc_body en ->
w2n sponge_frontier<=w2n bs ->
(forall early prior,evaluate(creation_cut early second,h)=(None,prior) ->
runtime_message_tables prior bs pl rows n bo arr tx log builder msg fence first) ->
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca.
Proof.
intros M ScratchH At Floor Tables.
destruct(allocation_origin second h en M At)as(u & prior & ca & Path & Cut & Hp & Room & Arg).
destruct(generic_entry_prefix second h en(proj1 M)At)as(pre & Exec & Entry).
pose proof(Tables false pre Exec)as Now.
pose proof(Tables true prior Cut)as(hp & old & fresh & warm & L).
pose proof(heap_fold prior ca hp Hp(proj1 L))as Eq;subst hp.
pose proof L as(_ & Al & Limit & BT & Th & Fm & Msg & Top & FH & _).
specialize(Room Limit).
destruct(allocation_writer_frame h u prior pre ca second M ScratchH Path Cut Exec Hp ltac:(lia) Limit)as(New & Low & High).
destruct(evaluate_invariants _ _ _ _ Cut)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Exec)as(D' & _ & B' & _).
pose proof Now as(endp & os & fs & ws & Pend & _ & Cap & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(heap_fold pre _ _ New Pend)as Eq;subst endp.
pose proof L as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory pre a=memory prior a).
{ intros a C.
exact(Low a (N.le_trans _ _ _ Floor(lookup_layout_above_block prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C))
(lookup_layout_below prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)). }
pose proof(runtime_lookup_layout_frame prior pre bs pl rows n bo arr tx log builder msg fence first ca
(heap_next ca(n2w 24)) old fresh warm L New (aligned_heap_next ca _) ltac:(lia)
(eq_trans Bs(eq_sym Bs0))(eq_trans Ts(eq_sym Ts0))(eq_trans D'(eq_sym D))(eq_trans B'(eq_sym B)) Keep)as After.

destruct(reserve_after_layout prior pre bs pl rows n bo arr tx log builder msg fence first ca
(heap_next ca(n2w 24)) old fresh warm ca 24 L After (N.le_refl _) (N.le_refl _) Room)as(Bot & Region).
exists ca;split;[exact Arg|].
exact(created_key_keep pre en bs tx msg fence first ca (preserve_reservations_frame pre en _ _ _ _ _ Entry)
(conj Al(conj Bot Region))).
Qed.
End Qz2eb8.

Module Qz2eb9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz238f Qz238a Qz238d Qz2382 Qz15ea Qz1b3c Qz1c1f Qz1b57 Qz4a Qzde Qzfc Qze0 Qz2c Qz2e7a Qz31e Qz81 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Local Abbreviation cut_body:=(before_mark gc_m1 gc_body).
Example sender_spine:checked_binding_spine account_mark account_clear cut_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma creation_sender_path (en x:S) site args:
code en=guest_table ->reached cut_body en site x ->calls_here site(strlit "get_account")args ->
caller_path account_mark sender_site x gc_body en /\args=sender_args.
Proof.
intros C At Here.
assert(Mark:account_mark site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(binding_spine_path account_mark account_clear account_closed _ sender_spine en x site C At Mark)as Path.
change(caller_path account_mark site x (before_mark gc_m1 gc_body) en)in Path.
rewrite sender_shape in Path|-*.
cbn[before_mark gc_m1 gc_mark sender_read size_guard]in Path.
destruct(Qz1b57.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & E1 & S1 & P1).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & E2 & S2 & P2).
destruct(Qz1b57.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ P3 eq_refl)as(m & E3 & S3 & P4).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ P4 eq_refl)as(v & E4 & S4 & Last).
assert(Ends:forall q z,caller_path account_mark site x q z ->account_mark q=true ->site=q /\x=z).
{ intros q z H On;inversion H;subst;try congruence;split;reflexivity. }
destruct(Ends _ _ Last eq_refl)as(-> & ->).
split.
- eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
apply at_mark;reflexivity.
- exact(eq_sym(proj2 Here)).
Qed.

Lemma clear_outer(s t:S) ev:frame_record ev ->clear_step s t ev ->outer_frame s t ev.
Proof.
intros (Lo & Hi & _) (G & D & B & W).
refine(conj D(conj B(conj _ _))).
- intros k In;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz2eb9.

Module Qz2eba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23f4 Qz238f Qz238a Qz238d Qz2382 Qz23a3 Qz1623 Qz1b3c Qz1c1f Qz318 Qz1b57 Qz2c8 Qze0 Qz18 Qz2c Qz2ac Qz81 Qz54 Qz5 Qz2070.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Import ListNotations.
Definition warming_head (p:prog 64):bool:=
match p with Seq(panLang.Call _ f [Var Local k])_ =>
bool_decide(f=strlit "warm_address") && bool_decide(k=strlit "contract_address")
| _=>false end.
Definition warming_bad:=Eval vm_compute in grow_bad warming_head [] 20.
Definition warming_clear f:=negb(member_name warming_bad f).
Example warming_closed:forallb(excluded_entry warming_head warming_clear)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example warming_spine:checked_sequence_spine warming_head warming_clear gc_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma warming_bind (s w:S) k sh f args b:
caller_path warming_head gc_rest1 w(DecCall k sh f args b)s ->
exists pc ls rt v mid,Qz81.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
caller_path warming_head gc_rest1 w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;eassumption]. Qed.

Lemma warming_origin (en w:S):
mapped en ->reached gc_body en gc_rest1 w ->
exists x p ls rt rv z,caller_path account_mark sender_site x gc_body en /\
Qz81.entry_call x(strlit "get_account")sender_args p ls rt /\
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\state_frame w=state_frame z /\
FLOOKUP(locals w)(strlit "sender_address")=FLOOKUP(locals x)(strlit "sender_address").
Proof.
intros M At.
pose proof(sequence_spine_path warming_head warming_clear warming_closed gc_body warming_spine en w gc_rest1 (proj1 M) At eq_refl)as Path.
rewrite sender_shape in Path.
destruct(Qz1b57.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & E1 & S1 & P1).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & E2 & S2 & P2).
destruct(Qz1b57.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ P3 eq_refl)as(m & E3 & S3 & P4).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ P4 eq_refl)as(v & E4 & S4 & Last).

set(x:=set_var(strlit "sender_address")v(set_var(strlit "msg")m y))in *.
assert(AtX:caller_path account_mark sender_site x gc_body en).
{ rewrite sender_shape;unfold x.
eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
apply at_mark;reflexivity.

}
rewrite sender_binding in Last.
destruct(warming_bind _ _ _ _ _ _ _ Last)as(p & ls & rt & rv & z & Enter & Run & Next).
exists x,p,ls,rt,rv,z;refine(conj AtX(conj Enter(conj Run _))).
rewrite compare_shape in Next.
destruct(warming_bind _ _ _ _ _ _ _ Next)as(b & l & ty & val & t & E & Call & Tail).
assert(Cx:code x=guest_table)by exact(proj1(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ AtX))).
assert(Cz:code z=guest_table).
{ destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & _ & _ & _ & _ & Code & _).
rewrite Code;exact Cx. }
set(post:=set_var(strlit "sender")rv(set_locals(locals x)z))in *.
pose proof(compare_frame post t _ _ _ _ Cz E Call)as Frame.
rewrite(proj2 gc_cut1)in Tail.
destruct(Qz1b57.path_seq _ _ _ _ _ _ Tail eq_refl)as(q & Branch & End).
pose proof(Qz1b57.path_at _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(rejected_creation_stops _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as <-;split;[exact Frame|].
unfold post;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2eba.

Module Qz2ebb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz2ef Qz238f Qz252a Qz22eb Qz182f Qz1623 Qzd4 Qz3 Qz1c1f Qz2e84 Qz2eb9 Qz2eba Qz2e6e Qz44f Qz1a9 Qz4a Qz2c2 Qzde Qz8b1 Qz12bc Qz24eb Qz18 Qz186f Qzdf7 Qz2ac Qz2e7a Qz2e7e Qz24f9 Qz2e79 Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz68.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import Qz1 Qz1c5a Qz19d2 Qz23a3 Qz2e82 Qz229a Qz2e6f Qz16fc.
Definition warm_sender (h:S) ev:=exists bs pl rows n bo arr tx log builder msg fence first sp,
frame_record ev /\active_child h ev /\empty_word h /\
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first h ev /\
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\w2n sp<=w2n ev /\
gas_cell h ev 168=gas_cell h msg 152.

Definition named_sender (h:S) ev bs tx msg fence first:=exists pl rows n bo arr log builder sp,
frame_record ev /\active_child h ev /\empty_word h /\
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first h ev /\
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\w2n sp<=w2n ev /\
gas_cell h ev 168=gas_cell h msg 152.

Definition creation_named_reads (s:S) ev bs tx msg fence first ca:=exists pl rows n bo arr log builder,
frame_record ev /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
gas_cell s ev 168=gas_cell s msg 152 /\linked_slot s msg 152 /\
has_word s(strlit "contract_address")ca /\created_key s bs tx msg fence first ca /\
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
has_word s(strlit "sender_address")sender /\readable_key bs tx msg fence first s sender.

Theorem named_reads_from_sender input ctxt s0 k lower(a u h w:S) ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped h ->named_sender h ev bs tx msg fence first ->reached gc_body h gc_rest1 w ->
creation_warm_row w ev /\
(forall ca,has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->
linked_slot h msg 152 ->creation_named_reads w ev bs tx msg fence first ca).
Proof.
intros Decl start U P Site Rd DRun Cut M
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & LoSp & Le & Link) Rw.
destruct(warming_origin h w M Rw)as(x & p & ls & rt & rv & z & Path & Enter & Body & Frame & LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity) D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
assert(Phase:readable_phase true x tx addr).
{ destruct(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Ix))(band_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(lookup_indexes_frame x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:readable_key bs tx msg fence first c addr).
{ refine(readable_key_regions bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(preserve_reservations_frame x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(creator_getter_cells input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move & Post & Cells & Linked).
pose proof(lookup_indexes_frame z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:gas_cell w ev 168=gas_cell w msg 152).
{ split;[exact(creation_runtime_row w ev bs pl rows n bo arr tx log builder msg fence first (proj1 Iw) W)|].
intros ca Ca Created Init.
assert(Tr:linked_slot w msg 152).
{ apply(warm_link_data z w msg Frame);apply Linked;apply(warm_link_data x c msg eq_refl).
refine(warm_link_below h x bs pl rows n bo arr tx log builder msg fence first hp (proj1 Idx)(proj1 Ix) Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists pl,rows,n,bo,arr,log,builder.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(get_account_frame_keys c z _ (proj1 Mc)Body _ (or_introl eq_refl)).
change(active_child x ev);unfold active_child;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path warming_head warming_clear warming_closed gc_body warming_spine h w gc_rest1 (proj1 M) Rw eq_refl)as Route.
unfold has_word;rewrite(caller_path_keeps (strlit "contract_address") _ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(created_key_keep z w bs tx msg fence first ca(preserve_reservations_frame z w _ _ _ _ _ Frame)
(created_key_keep c z bs tx msg fence first ca Move
(created_key_keep x c bs tx msg fence first ca(preserve_reservations_frame x c _ _ _ _ _ eq_refl)
(created_key_regions h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+ rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(get_account_returns_scratch c z sp rv (path_mapped _ _ _ _ M Child) Spx Body).
+ split;[exact LoSp|split].
* unfold has_word;rewrite LocalSender;exact KeyAt.
* refine(readable_key_regions bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(preserve_reservations_frame z w _ _ _ _ _ Frame X(Move X R)). }
change(gas_cell(state_frame w)ev 168=gas_cell(state_frame w)msg 152);rewrite Frame.
change(gas_cell z ev 168=gas_cell z msg 152);rewrite(Cells 152 ltac:(lia)).
change(gas_cell z ev 168=gas_cell x msg 152).
assert(MsgX:gas_cell x msg 152=gas_cell h msg 152).
{ unfold gas_cell;apply Writes;left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G & _ & _ & Keep).
transitivity(gas_cell x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo & Roof & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
exact(readable_account_high input ctxt s0 k c z rv (ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into (proj1 Ic) addr (readable_frame true x c tx addr eq_refl Phase) Addr Spx ltac:(lia) ltac:(lia) U P Body ltac:(lia)).
- unfold gas_cell;apply Keep;intros i In E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in In;lia.
Qed.

Theorem reads_from_sender input ctxt s0 k lower(a u h w:S) ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped h ->named_sender h ev bs tx msg fence first ->reached gc_body h gc_rest1 w ->
creation_warm_row w ev /\
(forall ca,has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->
linked_slot h msg 152 ->creation_read_entry w ev).
Proof.
intros D start U P Site Rd Run Low M Sender Reach.
destruct(named_reads_from_sender input ctxt s0 k lower a u h w ev bs tx msg fence first
D U P Site Rd Run Low M Sender Reach)as(Row & Reads).
split;[exact Row|].
intros ca K C Tr.
destruct(Reads ca K C Tr)as(pl & rows & n & bo & arr & log & builder & Facts).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca;exact Facts.
Qed.
End Qz2ebb.

Module Qz2ebc.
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
Import Qz4f5 Qz1a8 Qz2388 Qz2375 Qz1af7 Qz1ac0 Qz3 Qzfcc Qz2e87 Qz1c1e Qz1197 Qz44f Qzd7b Qz4a Qzde Qz2c8 Qz41a Qz1c1d Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qz2c Qze6a Qz2ac Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz491 Qz5 Qz1e Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem pair_prefix_light (start e:S) ev rec (second:bool):
panSem.code start=guest_table ->
reached Qz1e.entry_call start(function_body(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
(second=false ->forall site args,calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix second)e(rjbL e ev rec)site(strlit "get_account")args) ->
preserves_phrase(creation_prefix second)e(rjbL e ev rec)(creation_prefix second).
Proof.
intros Cs Root M Fe Gap Layout Writers.
pose proof(creation_pair_light e ev rec second M Layout Fe Gap)as Pair.
set(o:=e).
set(Q:=rjbL o ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).

enough(Scan:forall n q,checked_extra_effects(pair_store second n)(effect_function(pair_boundary second)5)q=true ->
preserves_phrase(creation_prefix second)e Q q)by exact(Scan _ _ (pairs_checked second)).
intros n;induction n using lt_wf_ind.
intros stmt Check.
refine(checked_extra_effects_sound (creation_prefix second) e Q T _(checked_function_invocation _ _ Q T (pair_boundary second) _ M 5)M (pair_store second n) _ _ Check).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.

unfold pair_boundary in B;rewrite !orb_true_iff in B;destruct B as[[Core|Cr]|[Ex|Ga]].
4:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
exact(Writers Off site args Here x p ls rt r0 z At Ix Enter Body Fl). }
3:{ apply bool_decide_spec in Ex;subst f.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
exact(light_extend start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl). }
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold create_rd in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }

apply andb_true_iff in Core as[B Disabled];apply Bool.negb_true_iff in Disabled.
unfold launch_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
6:congruence.
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].

- intros q Sp.
destruct(launch_store q)eqn:L.
+ intros x r0 z At Ix Body Fl;destruct q;try discriminate L.
exact(light_launch_store_keep x z o ev rec _ _ r0 L Fe Gap Ix Body Fl).
+ destruct(pair_store_inv _ _ _ Sp L)as(fuel & k & size & f & args & tail & E & -> & Fill & Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End Qz2ebc.

Module Qz2ebd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz2ef Qz238f Qz252a Qz22eb Qz3 Qz1c1f Qz2500 Qz2eb9 Qz2c2 Qzde Qzfc Qz8b1 Qz12bc Qz18 Qz2ac Qz2e7a Qz2e7e Qz24f9 Qz2e79 Qz128a Qz5 Qz1010.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Definition sender_source (h:S):=exists ev bs pl rows n bo arr tx log builder msg fence first,
frame_record ev /\active_child h ev /\empty_word h /\
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first h ev.

Lemma sender_runtime (h:S):mapped h ->sender_source h ->
direct_seed (before_mark gc_m1 gc_body) h(strlit "get_account") readable_rt.
Proof.
intros M (ev & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Fr & Ev & Emp & Idx & Target)
site args x p ls rt Here Route Enter.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(creation_sender_path h x site args (proj1 M) At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity) D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
assert(Phase:readable_phase true x tx addr).
{ destruct(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Ix))(band_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(runtime_tables_data x en _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ix) eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Addr.
Qed.
End Qz2ebd.

Module Qz2ebe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2375 Qz3 Qz2e81 Qz1c1f Qz2e8b Qz1 Qz229a Qz2389 Qz2eb8 Qz1cf9 Qz2ebb Qzd4 Qz54 Qz2eb6 Qz2ebc Qz2e85 Qz2ebd Qz2e8a Qz44f Qz1a9 Qzde Qz41a Qz1c1d Qz1bee Qz18 Qzdf7 Qz24f9 Qz5d5 Qz81 Qz479 Qz55 Qze3 Qz5 Qz1e Qz2eb5.
Import Qz2e82.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma handler_sender_warm input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
preserves_phrase(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\
forall en,reached(creation_handler d)e gc_body en ->sender_source en /\
(gas_cell e ev 168=gas_cell e msg 152 ->named_sender en ev bs tx msg fence first) /\
warm_link e en msg /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(pair_prefix_light start e ev rec d C Root M Fr Gap Scratch _).
intros -> site args Here.
refine(readable_inv_anch input ctxt s0 k lower a u e e ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I & (Idx & Target) & _).
exact(creation_runtime start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(generic_entry_prefix d e en (proj1 M) At)as(pre & Run & Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(sender_scan_prefix e ev rec bs pl rows n bo arr tx log msg fence first builder start d early
C Root M Floor Fr Gap Scratch _ e None prior (reached_root _ _) Seed RunCut Logic.I).
intros -> site args Here.
exact(creation_getter_scan input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
pose proof(Scan false pre Run)as Post.
destruct Post as(I & Live & Slot & Msg & Links).
pose proof(rjbL_data e pre en ev rec(f_equal (@memory_globals HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev & _ & Emp & _).
pose proof(sender_live_frame ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+ exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+ split.
2:{ split;[exact(fun H=>warm_link_data pre en msg Frame (Links H))|]. refine(allocated_contract_address e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))). }
intros Link.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & LoSp & Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
change(gas_cell(state_frame en)ev 168=gas_cell(state_frame en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End Qz2ebe.

Module Qz2ebf.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz81 Qze0 Qz4f9 Qz32b Qz318 Qz5 Qz3 Qz36f Qz44a.
Import words.
Import Qz239f Qzfc Qz2e9 Qz2070 Qz2c8 Qze3 Qzf7 Qz480 Qz1cc Qz2c Qz55.
Local Opaque evaluate guest_table guestAst.
Import Qz1c1f.
Section Cut.
Variables (stop target:prog 64->bool) (allowed:funname->bool).
(* Return the enclosing statement if every path to a target runs
   through the same point on the sequence of bindings. *)
Fixpoint enclosing_cut(p:prog 64):option(prog 64):=
if stop p then Some p else if target p then None else
match p with
|Seq a b=>if excludes_site target allowed a then enclosing_cut b else None
|Dec _ _ _ b=>enclosing_cut b
|DecCall _ _ f _ b=>if allowed f then enclosing_cut b else None
|_=>None end.
Hypothesis closed:forallb(excluded_entry target allowed)(functions guestAst)=true.
Lemma enclosing_cut_sound {F} p:forall cut,enclosing_cut p=Some cut ->forall(s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->target goal=true ->
exists u,reached p s cut u /\reached cut u goal t.
Proof.
induction p;intros cut Q st last goal C Reach Mark;
cbn[enclosing_cut]in Q;destruct(stop _)eqn:Off in Q.
all: try solve[injection Q as <-;exists st;exact(conj(reached_root _ _) Reach)].
all: destruct(target _)eqn:No in Q;try discriminate Q.
all: destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];[congruence|];
pose proof(child_code _ _ _ _ C Edge)as Cu.
- inversion Edge;subst.
destruct(IHp _ Q _ _ _ Cu Tail Mark)as(v & R & T).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
- destruct(excludes_site _ _ _)eqn:L in Q;[|discriminate Q].
inversion Edge;subst.
+ pose proof(excluded_reach target allowed closed _ _ _ _ Cu L Tail);congruence.
+ destruct(IHp2 _ Q _ _ _ Cu Tail Mark)as(v & R & T).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
- destruct(allowed _)eqn:A in Q;[|discriminate Q].
inversion Edge;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body target allowed closed _ _ _ _ _ _ C E A)as Bad end.
pose proof(excluded_reach target allowed closed _ _ _ _ Cu Bad Tail);congruence.
+ destruct(IHp _ Q _ _ _ Cu Tail Mark)as(v & R & T).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
Qed.
End Cut.

Import string.
Import ListNotations.
Definition nonce_branch(p:prog 64):bool:=
match p with
|Seq(panLang.Call _ f _)(Seq(panLang.Store _ _)_)=>bool_decide(f=strlit "increment_nonce")
|Dec k One _ _=>bool_decide(k=strlit "reservoir")
|_=>false end.
Definition nonce_blocked:=Eval vm_compute in grow_bad nonce_branch [] 20.
Definition nonce_safe f:=negb(member_name nonce_blocked f).
Example nonce_safe_closed:forallb(excluded_entry nonce_branch nonce_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example nonce_common_cut:enclosing_cut gc_m2 nonce_branch nonce_safe gc_body=Some gc_t2.
Proof. vm_compute;reflexivity. Qed.

Lemma nonce_cut_reached {F}(en u:state 64 F) branch:
code en=guest_table ->reached gc_body en branch u ->
(branch=gc_col \/branch=gc_rest2) ->
exists v,reached gc_body en gc_t2 v /\reached gc_t2 v branch u.
Proof.
intros C At Arms.
refine(enclosing_cut_sound gc_m2 nonce_branch nonce_safe nonce_safe_closed _ _ nonce_common_cut en u branch C At _).
destruct Arms as[->| ->];reflexivity.
Qed.

Import Qz2421 Qz330 Qze1.
Local Definition no_nonce_inside(p:prog 64):=
match p with
|Seq a b=>excludes_site nonce_branch nonce_safe a &&excludes_site nonce_branch nonce_safe b
|Dec _ _ _ b=>excludes_site nonce_branch nonce_safe b
|panLang.Skip=>true
|_=>false end.
Local Lemma nonce_shallow {F}(s t:state 64 F) p q:
no_nonce_inside p=true ->code s=guest_table ->reached p s q t ->nonce_branch q=true ->t=s.
Proof.
intros Check C At Mark.
destruct(reach_first _ _ _ _ At)as[[_ E]|(a & u & Edge & Within)];[symmetry;exact E|].
pose proof(child_code _ _ _ _ C Edge)as Cu.
destruct p;try discriminate Check;cbn[no_nonce_inside]in Check;inversion Edge;subst;
try apply andb_true_iff in Check as[H1 H2];exfalso;
match goal with H:excludes_site _ _ ?p=true,R:reached ?p _ _ _ |- _ =>
pose proof(excluded_reach nonce_branch nonce_safe nonce_safe_closed _ _ _ _ Cu H R);congruence end.
Qed.

Local Lemma nonce_if {F} g a b (s y:state 64 F) p:
child_run(If g a b)s p y ->y=s /\(p=a \/p=b).
Proof.
intro Edge;inversion Edge;subst;split;[reflexivity|].
match goal with |- (if ?cond then _ else _)=_ \/_=>destruct cond;auto end.
Qed.
Lemma nonce_branch_entry (en u:state 64 HostMemory.HostMemory) branch:
code en=guest_table ->reached gc_body en branch u ->
(branch=gc_col \/branch=gc_rest2) ->reached gc_body en gc_t2 u.
Proof.
intros C At Arms.
destruct(nonce_cut_reached en u branch C At Arms)as(v & R & Tail).
assert(Mark:nonce_branch branch=true)by(destruct Arms as[->| ->];reflexivity).
pose proof(path_code _ _ C _ _ R)as Cv.
enough(u=v)by(now subst u).
rewrite(proj2 gc_cut2)in Tail.
destruct(reach_first _ _ _ _ Tail)as[[_ Eq]|(q & x & Edge & Within)];[symmetry;exact Eq|].
pose proof(child_code _ _ _ _ Cv Edge)as Cx.
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Run)].
- destruct(reach_first _ _ _ _ Within)as[[_ Eq]|(p & y & Choose & More)];[symmetry;exact Eq|].
destruct(nonce_if _ _ _ _ _ _ Choose)as(-> & [->| ->]).
+ exact(nonce_shallow _ _ gc_col _ eq_refl Cv More Mark).
+ exact(nonce_shallow _ _ panLang.Skip _ eq_refl Cv More Mark).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval v gc_c2)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;[exact(False_rect _(collision_stops v x Run))|].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-.
exact(nonce_shallow _ _ gc_rest2 _ eq_refl Cv Within Mark).
Qed.

Import Qz2eba Qz23a3.
Definition collision_blocked:=Eval vm_compute in grow_bad gc_m2 [] 20.
Definition collision_safe f:=negb(member_name collision_blocked f).
Example collision_safe_closed:forallb(excluded_entry gc_m2 collision_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example before_collision:enclosing_cut warming_head gc_m2 collision_safe gc_body=Some gc_rest1.
Proof. vm_compute;reflexivity. Qed.
Example collision_spine:checked_sequence_spine gc_m2 collision_safe gc_rest1=true.
Proof. vm_compute;reflexivity. Qed.

Theorem nonce_branch_path (en u:state 64 HostMemory.HostMemory) branch:
code en=guest_table ->reached gc_body en branch u ->
(branch=gc_col \/branch=gc_rest2) ->
exists w,reached gc_body en gc_rest1 w /\caller_path gc_m2 gc_t2 u gc_rest1 w.
Proof.
intros C At Arms.
pose proof(nonce_branch_entry en u branch C At Arms)as Hit.
destruct(enclosing_cut_sound warming_head gc_m2 collision_safe collision_safe_closed _ _ before_collision
en u gc_t2 C Hit eq_refl)as(w & Enter & Path).
exists w;exact(conj Enter(sequence_spine_path gc_m2 collision_safe collision_safe_closed _ collision_spine
w u gc_t2 (path_code _ _ C _ _ Enter)Path eq_refl)).
Qed.
End Qz2ebf.

Module Qz2ec0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2375 Qz1649 Qz15ea Qz1c1f Qz318 Qz2c8 Qzfc Qz31f Qz2c Qz31e Qz81 Qz54 Qz5 Qz2eb5 Qz2070.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Import Qz2eb6 Qz2ebf Qz2376 Qz1b4b Qz1c1d Qz173 Qze1 Qze3 Qz4f9 Qz44a.

Example handler_nonce_cut d:
enclosing_cut generic_site nonce_branch nonce_safe(creation_handler d)=Some(creation_binding d).
Proof. destruct d;vm_compute;reflexivity. Qed.

Example after_start_clear:excludes_site nonce_branch nonce_safe Qz1b4b.after_started=true.
Proof. vm_compute;reflexivity. Qed.

Lemma handler_nonce_origin d (e t:S):
code e=guest_table ->reached(creation_handler d)e gc_rest2 t ->
exists en,reached(creation_handler d)e gc_body en /\reached gc_body en gc_rest2 t.
Proof.
intros C At.
destruct(enclosing_cut_sound generic_site nonce_branch nonce_safe nonce_safe_closed _ _ (handler_nonce_cut d)
e t gc_rest2 C At eq_refl)as(x & Enter & Path).
pose proof(path_code _ _ C _ _ Enter)as Cx.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(b & y & Edge & Within)];[discriminate Bad|].
pose proof(child_code _ _ _ _ Cx Edge)as Cy.
pose proof(reached_child _ _ _ _ _ _ Enter Edge)as R.
unfold creation_binding in Edge;inversion Edge;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx create_lookup Lookup)as Body;subst b end.
eexists;exact(conj R Within).
- exfalso;pose proof(excluded_reach nonce_branch nonce_safe nonce_safe_closed _ _ _ _ Cy after_start_clear Within)as Bad.
discriminate Bad.
Qed.
End Qz2ec0.

Module Qz2ec1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23b0 Qz22eb Qz182f Qzd4 Qz2e7f Qz1386 Qz44f Qz4a Qzde Qz8b1 Qz12bc Qz1322 Qz24eb Qz1c74 Qz1321 Qz2e7a Qz2e79 Qz54 Qz5 Qz670.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import Qz2416.
Lemma window_indexes (x z:S) bs pl rows n bo arr tx log builder msg fence first hp stop rec:
window_output x z hp stop bs rec ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
preserves_reservations x z bs tx msg fence first.
Proof.
intros Out (RM & Cache & Idx).
destruct RM as(h & old & fresh & warm & L).
pose proof(heap_fold x hp h(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory z a=memory x a).
{ intros a Cell;exact(window_low _ _ _ _ _ _ Out a
(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs") ltac:(unfold window_keys;cbn[List.map List.In];tauto))as BG.
pose proof(G(strlit "ts") ltac:(unfold window_keys;cbn[List.map List.In];tauto))as TG.
split.
- split.
+ exists stop,old,fresh,warm;exact(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
+ exact(layout_message_indexes x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P (proj1 Span) Cache Idx D B Keep).
- pose proof(layout_reservations x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Pass.
exact Pass.
Qed.
End Qz2ec1.

Module Qz2ec2.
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
Import Qz76 Qz2415 Qz2416 Qz2f2 Qz3 Qz2b5 Qz450 Qz12c7 Qz44f Qz334 Qz23 Qz197 Qz455 Qz18 Qz8e9 Qz2ac Qz5d5 Qz36e Qze1 Qz31e Qz81 Qzc54 Qz12c5 Qz5 Qz1e Qz17e9 Qz159 Qz4f.

Import Qz2417 Qz2e67 Qz241b Qz240c Qz185d Qz1c55 Qzf79 Qze97 Qz1c2d Qz1c23 Qz1c2b Qz1bef Qz1cf9 Qze3 Qz54 Qzde Qz1f22 Qz1 Qz186f Qzf19 Qz479 Qzcc9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Import Qz2ec1 Qz12bc Qz2412 Qz240f Qz182f Qz22eb Qzf0d Qzd65 Qz24eb Qz203d Qz8b1 Qz21bc Qz2e7a.

Import Qz1c52 Qz2416 Qzd4 Qz4a Qz670.
Theorem checks_post input ctxt s0 k (s t:S) ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deploy_checks s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
active_child s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->table_resident_key_at s bs 72 20 key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
gas_cell t msg 32=gas_cell s msg 32 /\
active_child t ev /\lookup_indexes t bs pl rows n bo arr tx log builder msg fence first /\
preserves_regions s t bs tx msg fence first.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Ms) Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ split;[exact(f_equal(fun z=>gas_cell z msg 32)Eq)|].
split;[unfold active_child;rewrite(f_equal globals Eq:globals t=globals s);exact Act|].
split;[exact(lookup_indexes_frame s t _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)|].
intros X R;exists X;exact(conj(preserve_reservations_frame s t _ _ _ _ _ Eq X R)(fun _ _ H=>H)). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(runtime_msg_state_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(block_read_mark_layout x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(table_resident_key_frame s x bs 72 20 key Ex Bk)as Bx.
pose proof(deploy_mark_indexes x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(lookup_indexes_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(create_root_nibble input ctxt s0 k a D Root)as(owner & nib & Bs & Nib & Nlo).
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name setter_layout_keys ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite (Ka _ (or_introl eq_refl)),BG in Bs;injection Bs as <-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold setter_layout_keys;cbn[List.map List.In];tauto]. }
assert(Ha:heap_ptr_at a hp)by(change(heap_ptr_at(state_frame a)hp);rewrite Ea;exact H).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2 & os & fs & ws & HH & Align & Hi & BT & TF & FM & MF & Fh & _).
unfold heap_ptr_at in H,HH;rewrite H in HH;injection HH as <-.
destruct(root_window input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia) Ha Align ltac:(lia)
Sponge Nib Nlo Read Floor (N.le_refl _) Spa)as(stop & Out).
destruct(window_indexes a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out
(lookup_indexes_frame y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy))as(Ib & Pass).
split.
{ assert(E:gas_cell y msg 32=gas_cell x msg 32).
{ unfold gas_cell;refine(block_read_mark_owned x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark
fence (w2n first-w2n fence) _ (or_intror(conj eq_refl eq_refl)) _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
unfold gas_cell in *;rewrite(f_equal memory Et:memory t=memory b),
(window_low _ _ _ _ _ _ Out (msg+n2w 32)%w),
(f_equal memory Ea:memory a=memory y),E,(f_equal memory Ex:memory x=memory s);[reflexivity| |];
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
split.
- unfold active_child;rewrite(f_equal globals Et:globals t=globals b).
rewrite(window_globals _ _ _ _ _ _ Out _ (or_introl eq_refl)),Ka by(unfold setter_layout_keys;cbn[List.map List.In];tauto).
rewrite(f_equal globals Ex:globals x=globals s);exact Act.
- split;[exact(lookup_indexes_frame b t _ _ _ _ _ _ _ _ _ _ _ _ Et Ib)|].
intros X Old.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(join_reservations x bs tx msg fence first O X R
(preserve_reservations_frame s x _ _ _ _ _ Ex X Old))as Joined.
assert(Y:runtime_tables_owning y bs tx msg fence first Both).
{ refine(proj1(deploy_mark_layout x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined _ _ _)).
- left;left;left;left;split;reflexivity.
- left;left;right;split;reflexivity.
- left;right;split;reflexivity. }
exists Both;split;[|intros;now right].
exact(preserve_reservations_frame b t _ _ _ _ _ Et Both
(Pass Both(preserve_reservations_frame y a _ _ _ _ _ Ea Both Y))).
Qed.
End Qz2ec2.

Module Qz2ec3.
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
Import Qz1c5b Qz8c3 Qz2ef Qz1c6 Qz3 Qz1 Qze05 Qzde Qz1c5a Qz1c59 Qz1c23 Qzfc Qz23 Qz1c2d Qz206d Qz1c2b Qz1bee Qz18 Qz186f Qz2c Qz12bf Qze1c Qze7 Qz2ac Qz5d5 Qze1 Qz31e Qze3e Qz81 Qzf19 Qz54 Qz679 Qz906 Qz203d Qze3 Qze97 Qz5 Qz1cf9 Qzab5 Qzf79 Qz1e Qz6a5 Qz173 Qz1288 Qz12be.

Import Qz24ff Qz24f9 Qz1f22 Qz1c2c Qz1bef Qz1a9 Qz1010 Qz1483 Qz473 Qz479.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz2500 Qz2e68 Qz2e69 Qz240c Qze89 Qzbfc Qz186f Qzf19 Qze3 Qz203d Qz44f Qze97 Qz1 Qz1c2b.
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.


Import Qz2ec2 Qz2e84 Qz12bc Qz229a Qz22eb Qz2299 Qz21bc Qz182f Qz1c5a Qz8b1 Qz24eb Qzdf7.

Import Qzd4.
Theorem deploy_post_word input ctxt s0 k (en z:S) ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
active_child en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
gas_cell z msg 32=gas_cell en msg 32 /\
active_child z ev /\lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
preserves_regions en z bs tx msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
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
assert(Ax:active_child x ev).
{ change(active_child mid ev);unfold active_child;rewrite(get_account_frame_keys e mid _ Ce Get _ (or_introl eq_refl));exact Act. }
pose proof(get_account_returns_scratch e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(checks_post input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Post) U P Tail ltac:(lia) Ax Sx Floor Sponge Key
(table_resident_key_frame mid x _ _ _ _ eq_refl Bk) Ixx)as(MsgKeep & ActL & IL & Move).
split.
{ unfold gas_cell;rewrite(f_equal memory Frame:memory z=memory last).
exact(eq_trans MsgKeep(Cells 32 ltac:(lia))). }
split;[unfold active_child;rewrite(f_equal globals Frame:globals z=globals last);exact ActL|].
split;[exact(lookup_indexes_frame last z _ _ _ _ _ _ _ _ _ _ _ _ Frame IL)|].
intros X R.
pose proof(Pass X(preserve_reservations_frame en e _ _ _ _ _ eq_refl X R))as Rm.
destruct(Move X(preserve_reservations_frame mid x _ _ _ _ _ eq_refl X Rm))as(Y & Ry & Keep).
exists Y;exact(conj(preserve_reservations_frame last z _ _ _ _ _ Frame Y Ry)Keep).
Qed.

Theorem deploy_post input ctxt s0 k (en z:S) ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
active_child en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
active_child z ev /\lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
preserves_regions en z bs tx msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
exact(proj2(deploy_post_word input ctxt s0 k en z ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix)).
Qed.
End Qz2ec3.

Module Qz2ec4.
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
Import Qz23fa Qz23f9 Qz3 Qz2e7b Qz1c1f Qz2e6a Qz2e6b Qz2500 Qz2e7c Qz2e6f Qz2e6e Qz1a9 Qzfc Qz18 Qz186f Qz2ac Qz5d5 Qz11fd Qz81 Qz11fb Qze3 Qz5 Qz1010 Qz1e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Import Qz2421 Qz238f Qz2406 Qz2407 Qz8b1 Qz1c2a Qz31e Qz1011 Qz1 Qz54.

Definition nonce_part(hit:bool):=if hit then gc_col else before_mark sc_mark gc_rest2.

(* Collision goes straight to the nonce call. The other branch first
   saves the reservoir and clears its word in the active frame. *)
Lemma nonce_site (s x:S) ev hit q args:
mapped s ->active_child s ev ->
lreach (nonce_part hit) s q x ->calls_here q(strlit "increment_nonce")args ->
gas_step s x ev /\gas_locals s x /\args=sender_args.
Proof.
intros M A R Here.
assert(Head:forall tail u,lreach(Seq nonce_call tail)u q x ->
hasc(strlit "increment_nonce")tail=false ->u=x /\args=sender_args).
{ intros tail u Path Clear.
destruct(lreach_seq_inv _ _ _ _ _ Path)as[[-> _]|[N|(z & _ & Z)]].
- contradiction.
- destruct(lreach_plain2 _ _ _ _ _ _ N)as(-> & ->);exact(conj eq_refl(eq_sym(proj2 Here))).
- exfalso;exact(no_call_reach _ _ _ _ _ _ Z Here Clear). }
destruct hit.
- change(lreach(Seq nonce_call(nonce_tail true))s q x)in R.
pose proof(Head _ _ R ltac:(vm_compute;reflexivity))as(-> & ->);repeat split;intros;reflexivity.
- set(slot:=match gc_rest2 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end).
set(store:=match gc_rest2 with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end).
set(tail:=before_mark sc_mark(nonce_tail false)).
change(lreach(Dec(strlit "reservoir")One slot (Seq store(Seq nonce_call tail)))s q x)in R.
destruct(lreach_dec_inv _ _ _ _ _ _ _ R)as[[-> _]|(v & _ & _ & Path)];[contradiction|].
destruct(lreach_seq_inv _ _ _ _ _ Path)as[[-> _]|[N|(u & Write & Z)]].
+ contradiction.
+ exfalso;exact(no_call_reach _ _ _ _ _ _ N Here ltac:(vm_compute;reflexivity)).
+ pose proof(Head _ _ Z ltac:(vm_compute;reflexivity))as(-> & ->).
assert(G:gas_phrase ev store)by(apply gas_write;vm_compute;reflexivity).
destruct(G (set_var(strlit "reservoir")v s) x None M A (or_introl eq_refl)Write)as(Step & Loc).
split;[exact Step|split;[|reflexivity]].
intros k I;rewrite(Loc eq_refl k I);unfold set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity.
Qed.
End Qz2ec4.

Module Qz2ec5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz2ef Qz238f Qz252a Qz22eb Qz182f Qz1623 Qzd4 Qz3 Qz1c1f Qz2e84 Qz2eb9 Qz2eba Qz2e6e Qz44f Qz1a9 Qz4a Qz2c2 Qzde Qz8b1 Qz12bc Qz24eb Qz18 Qz186f Qzdf7 Qz2ac Qz2e7a Qz2e7e Qz24f9 Qz2e79 Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz68.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import Qz1 Qz1c5a Qz19d2 Qz23a3 Qz2e82 Qz229a Qz2e6f Qz16fc.
Import Qz2ec4 Qz1010 Qz1f22 Qz2406 Qz2407 Qz2503 Qz2500 Qz31e Qz1483 Qze97 Qz1ecc Qzd52 Qz8f2.

Definition nonce_sender(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr ev,
frame_record ev /\active_child s ev /\
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\
has_word s(strlit "sender_address")addr /\readable_key bs tx msg fence first s addr.

Lemma nonce_read (s:S) hit:
mapped s ->nonce_sender s ->
direct_seed (nonce_part hit) s(strlit "increment_nonce")nonce_commits ->
direct_seed (nonce_part hit) s(strlit "increment_nonce")nonce_seed.
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & addr & ev & Fr & Act & Ix & Sender & Key0)
Edits site args x p ls rt Here Route Enter.
destruct(nonce_site s x ev hit site args M Act Route Here)as((G & D & B & W) & Names & ->).
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Edits site _ x p ls rt Here Route Enter)as Edit.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->).
assert(KeyAt:has_word x(strlit "sender_address")addr)by(unfold has_word;rewrite Names by(right;reflexivity);exact Sender).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct Edit as[Edit|Indexed];[left|now right].
split;[|exact Edit].
assert(Outer:outer_frame s x ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(outer_effect s x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first s x
(conj Act Ix)(proj1(proj2(proj2 Outer))) ltac:(rewrite G;reflexivity) D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A))))as Read.
pose proof(readable_key_regions bs tx msg fence first s x addr Pass Key0)as Key.
assert(Phase:readable_phase true x tx addr).
{ destruct(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Read)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Read))(band_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Read Low))).
- left;left;exact(conj(proj1(proj2(proj2 Read)))High).
- right;exact Res. }


set(c:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj(proj1(lookup_indexes_frame x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Read))
(conj(readable_frame true x c tx addr eq_refl Phase)Addr)).
Qed.
End Qz2ec5.

Module Qz2ec6.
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
Import Qz24fe Qz2ef Qz2406 Qz23f9 Qz229a Qz2407 Qz182f Qz3 Qz1 Qz2e66 Qz2e6f Qz4a Qz8b1 Qz24eb Qz18 Qz2e7a Qz2e79 Qz5d5 Qz81 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Import Qz2ec3 Qz2ec5 Qz22eb Qzdf7 Qz44f Qz12bc Qzde.

Definition deploy_sender(s:S):=exists bs pl rows n bo arr tx log builder msg fence first ca sender ev sp,
w2n sponge_frontier<=w2n bs /\lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\
created_key s bs tx msg fence first ca /\has_word s(strlit "contract_address")ca /\
storage_key_order bs tx /\frame_record ev /\active_child s ev /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
has_word s(strlit "sender_address")sender /\readable_key bs tx msg fence first s sender.

Lemma deploy_pass input ctxt s0 k lower (s z:S) b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->deploy_sender s ->
Qz81.entry_call s(strlit "account_deployable")Qz23f9.warm_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
nonce_sender(set_var(strlit "deployable")val(set_locals(locals s)z)).
Proof.
intros D start U P At M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key) (vs & Args & Look & _) Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz23f9.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(preserve_reservations_frame s en bs tx msg fence first eq_refl)as Enter.
destruct(deploy_post input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr (created_key_keep s en bs tx msg fence first ca Enter Created)
(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az & Post & Move).
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ev.
refine(conj Fr(conj Az(conj(lookup_indexes_frame z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)(conj _ _)))).
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(readable_key_regions bs tx msg fence first s q sender _ Key).
intros X R;destruct(Move X(Enter X R))as(Y & Ry & Keep).
exists Y;exact(conj(preserve_reservations_frame z q _ _ _ _ _ eq_refl Y Ry)Keep).
Qed.

Lemma gas_sender (s t:S) ev:
deploy_sender s ->active_child s ev ->gas_step s t ev ->gas_locals s t ->deploy_sender t.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & child & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key) Act (G & D & B & W) Names.
unfold active_child in Act,Ev;rewrite Act in Ev;injection Ev as <-.
assert(Outer:outer_frame s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(outer_effect s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(created_key_regions s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first s t
(conj Act Ix)(proj1(proj2(proj2 Outer))) ltac:(rewrite G;reflexivity) D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold has_word;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _ _))))).
+ unfold active_child;rewrite G;exact Act.
+ rewrite G;exact Sp.
+ unfold has_word;rewrite Names by(right;reflexivity);exact Sender.
+ exact(readable_key_regions bs tx msg fence first s t sender Pass Key).
Qed.
End Qz2ec6.

Module Qz2ec7.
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
Import Qz24fe Qz2ef Qz2406 Qz23f9 Qz229a Qz2407 Qz182f Qz3 Qz1 Qz2e66 Qz2e6f Qz4a Qz8b1 Qz24eb Qz18 Qz2e7a Qz2e79 Qz5d5 Qz81 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Import Qz2ec6 Qz22eb Qzdf7 Qz44f Qz12bc Qzde.
Lemma alive_sender input ctxt s0 k lower (s z:S) b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->deploy_sender s ->
Qz81.entry_call s(strlit "is_account_alive")Qz23f9.warm_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
deploy_sender(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key) (vs & Args & Look & _) Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz23f9.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
destruct(created_alive_post input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post & Pass & Scratch).
pose proof(created_key_keep en z bs tx msg fence first ca Pass
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(lookup_indexes_frame z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(created_key_keep z q bs tx msg fence first ca(preserve_reservations_frame z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order(conj Fr(conj _(conj (Scratch sp Sp)(conj Low(conj _ _)))))))))).
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(active_child z ev);unfold active_child.
rewrite(is_account_alive_frame_keys en z _ (proj1 M) Run _ (or_introl eq_refl));exact Ev.
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(readable_key_regions bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(preserve_reservations_frame z q _ _ _ _ _ eq_refl X(Pass X(preserve_reservations_frame s en _ _ _ _ _ eq_refl X R))).
Qed.
End Qz2ec7.

Module Qz2ec8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2406 Qz23f9 Qz2407 Qz2e6f Qz8b1 Qz18 Qz2c Qz11fd Qz31e Qz11fb Qz5 Qz1010.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.

Import Qz23fa Qz2ebf Qz1c1f Qz81 Qze3 Qzfc Qz1b3c Qz1b57 Qz1623 Qze0.
Definition gas_to_deploy ev (p:prog 64):=forall (s u:S),
mapped s ->active_child s ev ->caller_path gc_m2 gc_t2 u p s ->
exists x,reached p s deploy_site x /\gas_step s x ev /\gas_locals s x /\
caller_path gc_m2 gc_t2 u deploy_site x.

Lemma nonce_decl ev k sh e q:~gas_name k ->gas_to_deploy ev q ->gas_to_deploy ev(Dec k sh e q).
Proof.
intros Ne Q s u M Act Route.
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ Route eq_refl)as(v & E & Shape & Rest).
destruct(Q (set_var k v s) u M Act Rest)as(x & At & G & L & A).
exists x;split.
- eapply reached_trans;[eapply reached_child;[apply reached_root|apply dec_run;[exact E|exact Shape]]|exact At].
- split;[exact G|split;[|exact A]].
intros name I;rewrite L by exact I;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.

Lemma nonce_before ev p q:gas_phrase ev p ->gc_m2(Seq p q)=false ->
gas_to_deploy ev q ->gas_to_deploy ev(Seq p q).
Proof.
intros Gas Off Q s u M Act Route.
destruct(Qz1b57.path_seq _ _ _ _ _ _ Route Off)as(z & Run & Rest).
destruct(Gas s z None M Act (or_introl eq_refl)Run)as(G & Loc).
assert(Az:active_child z ev)by(unfold active_child;rewrite(proj1 G);exact Act).
destruct(Q z u (mapped_preserved _ _ _ _ Run M) Az Rest)as(x & At & H & L & A).
exists x;split.
- exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _)(seq_right_run _ _ _ _ Run))At).
- exact(conj(gas_chain _ _ _ ev G H)(conj(fun k I=>eq_trans(L k I)(Loc eq_refl k I))A)).
Qed.

Theorem nonce_after_alive ev:gas_to_deploy ev after_alive.
Proof.
apply nonce_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply nonce_before.
- apply gas_if,gas_seq;[apply gas_assign;unfold gas_name;intros [H|H];discriminate H|apply gas_charge].
- reflexivity.
- apply nonce_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply nonce_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply nonce_before;[apply gas_write;vm_compute;reflexivity|reflexivity|].
change(gas_to_deploy ev deploy_site).
intros s u M A R;exists s;split;[apply reached_root|split;[repeat split;intros;reflexivity|]].
split;[unfold gas_locals;intros;reflexivity|exact R].
Qed.

Import Qz2ec7 Qz2ec5 Qz2ec6 Qz1a9 Qz1e Qz186f Qz5d5 Qz2ac.
Lemma nonce_bind (s w:S) k sh f args b:
caller_path gc_m2 gc_t2 w(DecCall k sh f args b)s ->
exists pc ls rt v mid,Qz81.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
shape_of v=sh /\shape_of v=rt /\
caller_path gc_m2 gc_t2 w b(set_var k v(set_locals(locals s)mid)).
Proof.
intros Path;inversion Path;subst;do 5 eexists;repeat split;first[eassumption|reflexivity].
Qed.

Theorem nonce_path_sender input ctxt s0 k lower (a u en t:S) branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body en ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped en ->reached gc_body en branch t ->(branch=gc_col \/branch=gc_rest2) ->
(forall w s,reached gc_body en gc_rest1 w ->evaluate(warm_call,w)=(None,s) ->deploy_sender s) ->
nonce_sender t.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(nonce_branch_path en t branch (proj1 M) At Arms)as(w & Enter & Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite warm_shape,alive_shape in E,Path.
destruct(Qz1b57.path_seq _ _ _ _ _ _ Path eq_refl)as(s & Warm & Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(mapped_preserved _ _ _ _ Warm Mw)as Ms.
destruct(nonce_bind _ _ _ _ _ _ _ Tail)as(b & ls & rt & v & z & Call & Body & Sh & Ty & Rest).
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(alive_sender input ctxt s0 k lower s z b ls rt v D U P
(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in *.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Body Ms).
pose proof Post as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
_ & _ & _ & _ & _ & _ & Active & _).
destruct(nonce_after_alive ev q t Mq Active Rest)as(x & Reach & Gas & Names & PathX).
pose proof(gas_sender q x ev Post Active Gas Names)as X.
unfold deploy_site in PathX,Reach.
destruct(nonce_bind _ _ _ _ _ _ _ PathX)as(p & l & ty & val & last & Inp & Check & _ & _ & End).
pose proof(Qz1b57.path_at _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Run Check)as Time.
exact(deploy_pass input ctxt s0 k lower x last p l ty val D U P
(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach) X Inp Check ltac:(lia)).
Qed.
End Qz2ec8.

Module Qz2ec9.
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
Import Qz2ef Qz23f9 Qz229a Qz182f Qzd4 Qz3 Qz1 Qz1c1f Qz2e6b Qz2500 Qz2e6d Qz2e6e Qz16fc Qz44f Qzd7b Qzde Qzfc Qz8b1 Qz12bc Qz24eb Qz1f22 Qz18 Qz2ac Qz24f9 Qz3d2 Qz11fd Qz81 Qz54 Qz6f5 Qz11fb Qz5 Qz1010 Qz8f2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Import Qzdf7 Qz22eb.
Import Qz2e6f Qz2ec6 Qz1c23.
Lemma warmed_sender (s t:S) ev:mapped s ->creation_read_entry s ev ->
evaluate(warm_call,s)=(None,t) ->deploy_sender t.
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Fr & Ev & Link & Tr & K & Key & I & Floor & Order & sp & sender & Sp & Low & Name & Read) Run.
destruct(creation_warm_lookup s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names & KeyT & It & Move).
destruct(creation_setter_view s t ev (load_table(memory s)ev 168) ca M K Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Run)
as(en & fin & rv & Entry & Exit & _ & _ & _ & _ & Call).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _
(readable_key_regions bs tx msg fence first s t sender Move Read))))))))))).
- unfold has_word;rewrite Names;exact K.
- unfold active_child;rewrite(f_equal globals Exit:globals t=globals fin),
(htab_set_frame_keys en fin _ (proj1 Me) Call _ (or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin),
(htab_set_frame_keys en fin _ (proj1 Me) Call (strlit "scratch_ptr") ltac:(unfold frame_keys;cbn[List.map List.In];tauto)),
(f_equal globals Entry:globals en=globals s);exact Sp.
- unfold has_word;rewrite Names;exact Name.
Qed.
End Qz2ec9.

Module Qz2eca.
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
Import SourceSemantics Parameters.
Import Qz2375 Qz2e9 Qz12d2 Qzd7f Qz3 Qz1 Qz1c22 Qz1c1f Qz1c20 Qz1c2a Qz188a Qzde Qz127b Qz1b4b Qz1bed Qz1c1d Qz1bef Qz1c2b Qz1bee Qze0 Qz18 Qz2c Qz2ac Qz81 Qz479 Qz54 Qze3 Qz5 Qz1e Qz1b4c Qz63.
Import Qz1c2c.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem create_op_light_pair {F}(start e t:state 64 F) ev rec ret:
panSem.code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn_op_create)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
preserves_phrase(creation_prefix false)e(rjbL e ev rec)(creation_prefix false) ->
(forall en,reached(function_body guestFn_op_create)e gc_body en ->direct_writers e ev rec en) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body guestFn_op_create,e)=(Some(panSem.Return ret),t) ->
qbb e ev rec t \/
(exists u2 last2,reached(function_body guestFn_op_create)e gc_rest2 u2 /\qbb e ev rec u2 /\
evaluate(gc_rest2,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\state_frame t=state_frame last2).
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(checked_prefix_path _ _ _ _ create_cut _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z0 & v & w' & En & Body & Sh1 & Sh2 & TailRun & SFw).
pose proof(create_entry u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(qbb_data e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:state_frame t=state_frame w')by(rewrite Exit;exact SFw).
destruct(direct_return_light en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in *.
assert(Ip:qbb e ev rec post)by exact(qbb_frame e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp & Pp).
pose proof(light_checked_stack_keep post w' e ev rec Qz1b4b.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(buffered_phrase Qz1b4b.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(qbb_frame e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(gc_rest2_one u2 last2 v Rest)as ->.
assert(Hs:has_word(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Qz1b4b.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(reached_trans _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.

Theorem create_throw_light_pair {F}(start e t:state 64 F) ev rec ex:
panSem.code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn_op_create)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
preserves_phrase(creation_prefix false)e(rjbL e ev rec)(creation_prefix false) ->
(forall en,reached(function_body guestFn_op_create)e gc_body en ->direct_writers e ev rec en) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
(forall u2 last2 exn,reached(function_body guestFn_op_create)e gc_rest2 u2 ->qbb e ev rec u2 ->
evaluate(gc_rest2,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->
evaluate(function_body guestFn_op_create,e)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(throwing_prefix_path _ _ _ create_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u & last & Path & Site & Bind)].
{ destruct(Prefix e _ t(reached_root _ _)Ie Early eq_refl)as(Bt & Pt & _);exact(conj Bt Pt). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z0 & En & Cases).
pose proof(create_entry u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(qbb_data e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body & SFw)|(v & w' & Body & Sh1 & Sh2 & TailRun & SFw)].
- assert(SFt:state_frame t=state_frame z0)by(rewrite Exit;exact SFw).
destruct(direct_throw_light en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
+ exact(qbb_frame e z0 t ev rec SFt Iz).
+ assert(SF3:state_frame t=state_frame last2)by(rewrite SFt;exact SF2).
exact(qbb_frame e last2 t ev rec SF3(CX u2 last2 ex(reached_trans _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:state_frame t=state_frame w')by(rewrite Exit;exact SFw).
destruct(direct_return_light en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
+ set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in *.
assert(Ip:qbb e ev rec post)by exact(qbb_frame e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp & Pp).
pose proof(light_checked_stack_keep post w' e ev rec Qz1b4b.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(buffered_phrase Qz1b4b.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(qbb_frame e w' t ev rec SFt(conj Bw(proj2 Pw))).
+ pose proof(gc_rest2_one u2 last2 v Rest)as ->.
assert(Hs:has_word(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return _ _ _ Hs TailRun)as(v' & Bad);discriminate Bad.
Qed.

Theorem create2_op_light_pair {F}(start e t:state 64 F) ev rec ret:
panSem.code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn_op_create2)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
preserves_phrase(creation_prefix true)e(rjbL e ev rec)(creation_prefix true) ->
(forall en,reached(function_body guestFn_op_create2)e gc_body en ->direct_writers e ev rec en) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body guestFn_op_create2,e)=(Some(panSem.Return ret),t) ->
qbb e ev rec t \/
(exists u2 last2,reached(function_body guestFn_op_create2)e gc_rest2 u2 /\qbb e ev rec u2 /\
evaluate(gc_rest2,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\state_frame t=state_frame last2).
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(checked_prefix_path _ _ _ _ create2_cut _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z0 & v & w' & En & Body & Sh1 & Sh2 & TailRun & SFw).
pose proof(create2_entry u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(qbb_data e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:state_frame t=state_frame w')by(rewrite Exit;exact SFw).
destruct(direct_return_light en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in *.
assert(Ip:qbb e ev rec post)by exact(qbb_frame e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp & Pp).
pose proof(light_checked_stack_keep post w' e ev rec Qz1b4b.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(buffered_phrase Qz1b4b.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(qbb_frame e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(gc_rest2_one u2 last2 v Rest)as ->.
assert(Hs:has_word(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Qz1b4b.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(reached_trans _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.

Theorem create2_throw_light_pair {F}(start e t:state 64 F) ev rec ex:
panSem.code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn_op_create2)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
preserves_phrase(creation_prefix true)e(rjbL e ev rec)(creation_prefix true) ->
(forall en,reached(function_body guestFn_op_create2)e gc_body en ->direct_writers e ev rec en) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
(forall u2 last2 exn,reached(function_body guestFn_op_create2)e gc_rest2 u2 ->qbb e ev rec u2 ->
evaluate(gc_rest2,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->
evaluate(function_body guestFn_op_create2,e)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(throwing_prefix_path _ _ _ create2_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u & last & Path & Site & Bind)].
{ destruct(Prefix e _ t(reached_root _ _)Ie Early eq_refl)as(Bt & Pt & _);exact(conj Bt Pt). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z0 & En & Cases).
pose proof(create2_entry u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(qbb_data e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body & SFw)|(v & w' & Body & Sh1 & Sh2 & TailRun & SFw)].
- assert(SFt:state_frame t=state_frame z0)by(rewrite Exit;exact SFw).
destruct(direct_throw_light en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
+ exact(qbb_frame e z0 t ev rec SFt Iz).
+ assert(SF3:state_frame t=state_frame last2)by(rewrite SFt;exact SF2).
exact(qbb_frame e last2 t ev rec SF3(CX u2 last2 ex(reached_trans _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:state_frame t=state_frame w')by(rewrite Exit;exact SFw).
destruct(direct_return_light en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
+ set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in *.
assert(Ip:qbb e ev rec post)by exact(qbb_frame e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp & Pp).
pose proof(light_checked_stack_keep post w' e ev rec Qz1b4b.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(buffered_phrase Qz1b4b.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(qbb_frame e w' t ev rec SFt(conj Bw(proj2 Pw))).
+ pose proof(gc_rest2_one u2 last2 v Rest)as ->.
assert(Hs:has_word(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return _ _ _ Hs TailRun)as(v' & Bad);discriminate Bad.
Qed.
End Qz2eca.

Module Qz2ecb.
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

Import BBCall Qz2078 Qz2008 Qz2375 Qz12d2 Qz3 Qz1 Qz1c1f Qz1c21 Qz2eca Qz1d11 Qz189e Qz188a Qz1a9 Qzde Qz480 Qz127b Qz23 Qz1bef Qz1c2b Qz1bee Qz18 Qz2c Qz2ac Qz81 Qz479 Qz54 Qz55 Qz165f Qze3 Qz5 Qz1e Qz12c1 Qz2eb5 Qz63.
Import Qz1c2c.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Definition pair_ready (d:bool) {F}(e:state 64 F) ev rec:=
preserves_phrase(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\
(forall en,reached(creation_handler d)e gc_body en ->direct_writers e ev rec en) /\
(forall u2 last2 exn,reached(creation_handler d)e gc_rest2 u2 ->qbb e ev rec u2 ->
evaluate(gc_rest2,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).

Theorem pair_anch_240 {F}(start s t:state 64 F) ev rec:
panSem.code start=guest_table ->reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 240)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
(forall e,reached frame_dispatch_call s(function_body guestFn_op_create)e ->reached Qz1e.entry_call start(function_body guestFn_op_create)e ->state_frame e=state_frame(dispatch_entry s(n2w 240)) ->
pair_ready false e ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(bank_words s t ev rec /\placed_frame_buffer t ev) \/(exists z,launch_success_create s z 240 /\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(reached_dispatch_entry frame_dispatch_call s s t(n2w 240)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w 240))(strlit "op")(n2w 240)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(dispatch_entry s(n2w 240))=guest_table)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(frame_call_split s t ev rec(n2w 240)(fun z=>launch_success_create s z 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,state_frame h=state_frame(dispatch_entry s(n2w 240)) ->
memory_globals h=memory_globals s /\mapped h /\executing_stack_state h ev rec /\placed_frame_buffer h ev /\guest_arenas h).
{ intros h En.
assert(MGh:memory_globals h=memory_globals s)by exact(f_equal(@memory_globals F)En).
split;[exact MGh|split;[change(mapped(state_frame h));rewrite En;exact M|split;[exact(executing_stack_data s h ev rec MGh Sx)|split;[exact(buffer_data_transfer s h ev MGh Bf)|]]]].
unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',memory_globals h=memory_globals s ->state_frame z=state_frame t' ->qbb h ev rec t' ->
bank_words s z ev rec /\buffered_stack z ev rec).
{ intros h t' MGh HEnd(Bw & Pt).
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals F)HEnd).
pose proof(executing_stack_data t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(buffer_data_transfer t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(create_handler_return _ s _ z 240 rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
change(opcode_decl 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
destruct(create_op_light_pair start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2 & last2 & At2 & _ & Rest & SF2)].
+ left;exact(Done h t' MGh HEnd Q).
+ right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(create_handler_exception _ s _ z 240 exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
change(opcode_decl 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
left;exact(Done h t' MGh HEnd(create_throw_light_pair start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.

Theorem pair_anch_245 {F}(start s t:state 64 F) ev rec:
panSem.code start=guest_table ->reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 245)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
(forall e,reached frame_dispatch_call s(function_body guestFn_op_create2)e ->reached Qz1e.entry_call start(function_body guestFn_op_create2)e ->state_frame e=state_frame(dispatch_entry s(n2w 245)) ->
pair_ready true e ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(bank_words s t ev rec /\placed_frame_buffer t ev) \/(exists z,launch_success_create s z 245 /\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(reached_dispatch_entry frame_dispatch_call s s t(n2w 245)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w 245))(strlit "op")(n2w 245)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(dispatch_entry s(n2w 245))=guest_table)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(frame_call_split s t ev rec(n2w 245)(fun z=>launch_success_create s z 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,state_frame h=state_frame(dispatch_entry s(n2w 245)) ->
memory_globals h=memory_globals s /\mapped h /\executing_stack_state h ev rec /\placed_frame_buffer h ev /\guest_arenas h).
{ intros h En.
assert(MGh:memory_globals h=memory_globals s)by exact(f_equal(@memory_globals F)En).
split;[exact MGh|split;[change(mapped(state_frame h));rewrite En;exact M|split;[exact(executing_stack_data s h ev rec MGh Sx)|split;[exact(buffer_data_transfer s h ev MGh Bf)|]]]].
unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',memory_globals h=memory_globals s ->state_frame z=state_frame t' ->qbb h ev rec t' ->
bank_words s z ev rec /\buffered_stack z ev rec).
{ intros h t' MGh HEnd(Bw & Pt).
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals F)HEnd).
pose proof(executing_stack_data t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(buffer_data_transfer t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(create_handler_return _ s _ z 245 rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
change(opcode_decl 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
destruct(create2_op_light_pair start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2 & last2 & At2 & _ & Rest & SF2)].
+ left;exact(Done h t' MGh HEnd Q).
+ right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(create_handler_exception _ s _ z 245 exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
change(opcode_decl 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
left;exact(Done h t' MGh HEnd(create2_throw_light_pair start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.

(* Writer obligations anchored at the actual dispatch run (cutoff lower<=clock u, local handler reach). *)






(* Certificate inputs with the writer obligations anchored at the actual dispatch run. *)
End Qz2ecb.

Module Qz2ecc.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz8c3 Qzd65 Qz1c6 Qzd4 Qz3 Qz1 Qz184 Qz18 Qz67 Qzc0c Qz54 Qz55 Qz81 Qze98 Qzefe Qz56 Qze97 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5.

Import Qz5.

Import Qzeff Qz1c23 Qz36e Qz334 Qz2b5 Qze89 Qz1ecc Qz1c2c Qzf3.
Import Parameters.
Open Scope N_scope.

Local Abbreviation mark_created:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:mark_created=Seq created_mark marked_return.
Proof. reflexivity. Qed.
End Qz2ecc.

Module Qz2ecd.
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
Import Qz12ab Qz2e9 Qzd7f Qz3 Qz1c1f Qz1c2c Qz2500 Qz2505 Qz2502 Qz2503 Qz1c2a Qz1a9 Qzde Qzfc Qz23 Qz1b26 Qz1bef Qz1c2b Qz1f22 Qz18 Qze89 Qz2ac Qz5d5 Qz31e Qz81 Qz1483 Qze3 Qz5 Qz1010 Qz1e Qz1b4c Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz1 Qz2ecc Qz250e Qzf3 Qz1ecc Qze97 Qz8f2 Qzd52 Qz2ef Qz1c2d Qz1cf9 Qz1c23 Qz36e Qz2b5.
End Qz2ecd.

Module Qz2ece.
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
Import Qz1f3e Qz2079 Qz207e Qz206a Qz2078 Qz207a Qz1959 Qz2e65 Qzcb8 Qz1fbc Qz1 Qz1f0 Qz1393 Qzcc3 Qz31b Qzcc2 Qz1454 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz1fc3 Qz1e Qz1ff3 Qz208 Qz2e92 Qz173 Qz1fbd.
Import Qz2e93 Qz2e94 Qz2c8 Qz31e Qz3 Qz54 Qz2069 Qz2074 Qz2008 Qz206d Qz1bee Qz479 Qz1a9 Qz2072 Qz206b Qz23 Qz872 Qz1cc Qz18 Qz2ac Qz207c Qz207f Qz2d79 Qz2dfe Qz2d0f Qz2d78.
Import Qz1c2c.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qz1aac Qz1be2 Qz1310 Qz12fe Qz133c Qz24f3 Qze97 Qzf0c Qz1345 Qz1da Qzf46 Qzf Qz1b4 Qz1b3 Qz1f4d Qz10 Qzc Qz1b0 Qz1fc6 Qz1b9 BBCopy Qz8c Qz46f Qz188a Qzde.
Import ListNotations.


Import Qz2e95 Qz2e96 Qz2e76 Qz207d Qz189a Qzf6f.

Import Qz2e97.

Import Qz2075 BBCall Qzfc Qz1b56 Qz2e98 Qz2e77 Qz2e99.
Import Qz2e9a Qz2e9c.
Import Qz1f22 Qz2e9e Qz2240.
Import Qz2e9f Qz2ea1.
Import Qz2ea7 Qz2ea6 Qz223b Qz480 Qz8b1 Qz12bc.
Import Qz24f9 Qz2e7e Qz21c2 Qz22eb Qzd4 Qzf19.
Import Qz2eb2 Qz2ea8 Qz21bc.

Import Qz248f.
(* The current block and transaction globals determine all three lookup
   indexes. The message and the builder may have different witnesses. *)

Import Qz2eb3 Qz2eb4 Qz1c1f Qz1c1e Qz1c22 Qz1c1d Qz188a Qz1bef Qz1c2b Qz18.

Import Qz2eb5 Qz2375 Qz2ebc Qz2ecb Qz1be1 Qz44e Qz17c Qz450 Qz41a Qz44f.
End Qz2ece.

Module Qz2ecf.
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
Import Qz1f3e Qz2079 Qz207e Qz206a Qz2078 Qz207a Qz1959 Qz2e65 Qzcb8 Qz1fbc Qz1 Qz1f0 Qz1393 Qzcc3 Qz31b Qzcc2 Qz1454 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz1fc3 Qz1e Qz1ff3 Qz208 Qz2e92 Qz173 Qz1fbd.
Import Qz2e93 Qz2e94 Qz2c8 Qz31e Qz3 Qz54 Qz2069 Qz2074 Qz2008 Qz206d Qz1bee Qz479 Qz1a9 Qz2072 Qz206b Qz23 Qz872 Qz1cc Qz18 Qz2ac Qz207c Qz207f Qz2d79 Qz2dfe Qz2d0f Qz2d78.
Import Qz1c2c.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qz1aac Qz1be2 Qz1310 Qz12fe Qz133c Qz24f3 Qze97 Qzf0c Qz1345 Qz1da Qzf46 Qzf Qz1b4 Qz1b3 Qz1f4d Qz10 Qzc Qz1b0 Qz1fc6 Qz1b9 BBCopy Qz8c Qz46f Qz188a Qzde.
Import ListNotations.


Import Qz2e95 Qz2e96 Qz2e76 Qz207d Qz189a Qzf6f.

Import Qz2e97.

Import Qz2075 BBCall Qzfc Qz1b56 Qz2e98 Qz2e77 Qz2e99.
Import Qz2e9a Qz2e9c.
Import Qz1f22 Qz2e9e Qz2240.
Import Qz2e9f Qz2ea1.
Import Qz2ea7 Qz2ea6 Qz223b Qz480 Qz8b1 Qz12bc.
Import Qz24f9 Qz2e7e Qz21c2 Qzd4 Qzf19.
Import Qz2eb2 Qz2ea8 Qz21bc.

Import Qz248f.
(* The current block and transaction globals determine all three lookup
   indexes. The message and the builder may have different witnesses. *)

Import Qz2eb3 Qz2eb4 Qz1c1f Qz1c1e Qz1c22 Qz1c1d Qz188a Qz1bef Qz1c2b Qz18.

Import Qz2eb5 Qz2375 Qz2ebc Qz2ecb Qz1be1 Qz44e Qz17c Qz450 Qz41a Qz44f.

Import Qz2ece Qz55 Qz2e81 Qz12c1 Qz24eb Qz63 Qz127b Qz1b9 Qz2008 Qz22eb.



Definition generic_inputs (d:bool) {F}(e:state 64 F) ev rec:=
(forall en,reached(creation_handler d)e gc_body en ->direct_writers e ev rec en) /\
(forall u2 last2 exn,reached(creation_handler d)e gc_rest2 u2 ->qbb e ev rec u2 ->
evaluate(gc_rest2,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End Qz2ecf.

Module Qz2ed0.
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
Import Qz1f3e Qz2079 Qz207e Qz206a Qz2078 Qz207a Qz1959 Qz2e65 Qzcb8 Qz1fbc Qz1 Qz1f0 Qz1393 Qzcc3 Qz31b Qzcc2 Qz1454 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz1fc3 Qz1e Qz1ff3 Qz208 Qz2e92 Qz173 Qz1fbd.
Import Qz2e93 Qz2e94 Qz2c8 Qz31e Qz3 Qz54 Qz2069 Qz2074 Qz2008 Qz206d Qz1bee Qz479 Qz1a9 Qz2072 Qz206b Qz23 Qz872 Qz1cc Qz18 Qz2ac Qz207c Qz207f Qz2d79 Qz2dfe Qz2d0f Qz2d78.
Import Qz1c2c.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qz1aac Qz1be2 Qz1310 Qz12fe Qz133c Qz24f3 Qze97 Qzf0c Qz1345 Qz1da Qzf46 Qzf Qz1b4 Qz1b3 Qz1f4d Qz10 Qzc Qz1b0 Qz1fc6 Qz1b9 BBCopy Qz8c Qz46f Qz188a Qzde.
Import ListNotations.


Import Qz2e95 Qz2e96 Qz2e76 Qz207d Qz189a Qzf6f.

Import Qz2e97.

Import Qz2075 BBCall Qzfc Qz1b56 Qz2e98 Qz2e77 Qz2e99.
Import Qz2e9a Qz2e9c.
Import Qz1f22 Qz2e9e Qz2240.
Import Qz2e9f Qz2ea1.
Import Qz2ea7 Qz2ea6 Qz223b Qz480 Qz8b1 Qz12bc.
Import Qz24f9 Qz2e7e Qz21c2 Qzd4 Qzf19.
Import Qz2eb2 Qz2ea8 Qz21bc.

Import Qz248f.
(* The current block and transaction globals determine all three lookup
   indexes. The message and the builder may have different witnesses. *)

Import Qz2eb3 Qz2eb4 Qz1c1f Qz1c1e Qz1c22 Qz1c1d Qz188a Qz1bef Qz1c2b Qz18.

Import Qz2eb5 Qz2375 Qz2ebc Qz2ecb Qz1be1 Qz44e Qz17c Qz450 Qz41a Qz44f.

Import Qz2ece Qz55 Qz2e81 Qz12c1 Qz24eb Qz63 Qz127b Qz1b9 Qz2008 Qz22eb.

Import Qz2ecf Qze3 Qz2500 Qz1483 Qz24ff.
Import Qz2e6a Qz2e6b Qz2503 Qz2508.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qz2ed0.

Module Qz2ed1.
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
Import Qz250f Qz2508.
Import Qz1f3e Qz2079 Qz207e Qz206a Qz2078 Qz207a Qz1959 Qz2e65 Qzcb8 Qz1fbc Qz1 Qz1f0 Qz1393 Qzcc3 Qz31b Qzcc2 Qz1454 Qz8ad Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz1fcd Qz1f7 Qz60b Qz5 Qz2d05 Qz1fc3 Qz1e Qz1ff3 Qz208 Qz2e92 Qz173 Qz1fbd.
Import Qz2e93 Qz2e94 Qz2c8 Qz31e Qz3 Qz54 Qz2069 Qz2074 Qz2008 Qz206d Qz1bee Qz479 Qz1a9 Qz2072 Qz206b Qz23 Qz872 Qz1cc Qz18 Qz2ac Qz207c Qz207f Qz2d79 Qz2dfe Qz2d0f Qz2d78.
Import Qz1c2c.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qz1aac Qz1be2 Qz1310 Qz12fe Qz133c Qz24f3 Qze97 Qzf0c Qz1345 Qz1da Qzf46 Qzf Qz1b4 Qz1b3 Qz1f4d Qz10 Qzc Qz1b0 Qz1fc6 Qz1b9 BBCopy Qz8c Qz46f Qz188a Qzde.
Import ListNotations.


Import Qz2e95 Qz2e96 Qz2e76 Qz207d Qz189a Qzf6f.

Import Qz2e97.

Import Qz2075 BBCall Qzfc Qz1b56 Qz2e98 Qz2e77 Qz2e99.
Import Qz2e9a Qz2e9c.
Import Qz1f22 Qz2e9e Qz2240.
Import Qz2e9f Qz2ea1.
Import Qz2ea7 Qz2ea6 Qz223b Qz480 Qz8b1 Qz12bc.
Import Qz24f9 Qz2e7e Qz21c2 Qzd4 Qzf19.
Import Qz2eb2 Qz2ea8 Qz21bc.

Import Qz248f.
(* The current block and transaction globals determine all three lookup
   indexes. The message and the builder may have different witnesses. *)

Import Qz2eb3 Qz2eb4 Qz1c1f Qz1c1e Qz1c22 Qz1c1d Qz188a Qz1bef Qz1c2b Qz18.

Import Qz2eb5 Qz2375 Qz2ebc Qz2ecb Qz1be1 Qz44e Qz17c Qz450 Qz41a Qz44f.

Import Qz2ece Qz55 Qz2e81 Qz12c1 Qz24eb Qz63 Qz127b Qz1b9 Qz2008 Qz22eb.

Import Qz2ecf Qze3 Qz2500 Qz1483 Qz24ff.
Import Qz2e6a Qz2e6b Qz2503 Qz2508.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz2ed0 Qz2ecd Qz1c2a Qzf3.
End Qz2ed1.

Module Qz2ed2.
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
Import Qz250f.
Import Qz1f3e BBCall Qz206a BBCopy Qz2078 Qz2008 Qz1959 Qz22eb Qz2e65 Qzcb8 Qz1f4d Qz1fbc Qz1c1f Qz2e6a Qz1c2c Qz2e6b Qz2500 Qz2ebe Qz2503 Qz2ecb Qz2ecd Qz2ebd Qz2508 Qz2e6e Qz1f0 Qz450 Qz188a Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qzfc Qz23 Qz31b Qz12bc Qz2d79 Qz2d0f Qz1be1 Qz41a Qz1454 Qz24eb Qz1bee Qzf46 Qz8ad Qzf Qz18 Qz1da Qzdf7 Qz46f Qz19fb Qz2ac Qz24f9 Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz54 Qz55 Qz1fcd Qz1f7 Qz60b Qze3 Qz5 Qz2d78 Qz2d05 Qz2dfe Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2e92 Qz2e93 Qz2e98 Qz2e9a Qz2eb3 Qz2eb5 Qz2ecf Qz2ed1 Qz207f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition creation_sources92 ev (en:RunState):=
direct_seed (before_mark gc_m1 gc_body) en(strlit "get_account") readable_rt /\
(forall s,reached gc_body en gc_col s ->direct_seed gc_col s(strlit "increment_nonce")nonce_seed) /\
(forall s,reached gc_body en gc_rest1 s ->let root:=before_mark gc_m2 gc_rest1 in
creation_warm_row s ev /\
direct_seed root s(strlit "is_account_alive")readable_rt /\
direct_seed root s(strlit "account_deployable")deploy_seed).

Definition inputs92 (d:bool) (e:RunState) ev rec:=
(forall en,reached(creation_handler d)e gc_body en ->creation_sources92 ev en) /\
(forall u2,reached(creation_handler d)e gc_rest2 u2 ->tail_sites e ev rec u2).

Lemma generic_inputs_of_92 input ctxt s0 k lower (a u e:RunState) ev rec d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->reached frame_dispatch_call a(creation_handler d)e ->
inputs92 d e ev rec ->generic_inputs d e ev rec.
Proof.
intros D start U P Site Body Low Fr Gap Rd (G & T).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz23.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
split.
2:{ intros u2 last2 exn At I Run.
exact(tail_throw_light input ctxt s0 k lower a u u2 last2 e ev rec exn
D U P Site (reached_trans _ _ _ _ _ _ Rd At) Body Low Fr Gap (T u2 At) I Run). }
intros en At.
destruct(G en At)as(Get & Inc & Others).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as R.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site R))as Me.
split;[|split].
- intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
exact(direct_get_account input ctxt s0 k lower a u en e ev rec gc_m1 gc_body site args
D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold create_inc in Name;apply bool_decide_spec in Name;subst f.
exact(direct_increment_nonce input ctxt s0 k lower a u s e ev rec gc_col site args
D U P Site (reached_trans _ _ _ _ _ _ R Rs) Body Low (path_mapped _ _ _ _ Me Rs) Fr Gap Here(Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm & Alive & Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+ apply bool_decide_spec in W;subst f.
exact(creation_warm_invocation s e ev rec site args Ms Fr Gap Warm Here).
+ apply bool_decide_spec in A;subst f.
exact(direct_alive_readable input ctxt s0 k lower a u s e ev rec gc_m2 gc_rest1 site args
D U P Site (reached_trans _ _ _ _ _ _ R Rs) Body Low Ms Fr Gap Here Alive).
+ apply bool_decide_spec in B;subst f.
exact(direct_account_deployable input ctxt s0 k lower a u s e ev rec gc_m2 gc_rest1 site args
D U P Site (reached_trans _ _ _ _ _ _ R Rs) Body Low Ms Fr Gap Here Deploy).
Qed.
End Qz2ed2.

Module Qz2ed3.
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
Import Qz250f.
Import Qz1f3e BBCall Qz206a BBCopy Qz2078 Qz2008 Qz1959 Qz22eb Qz2e65 Qzcb8 Qz1f4d Qz1fbc Qz1c1f Qz2e6a Qz1c2c Qz2e6b Qz2500 Qz2ebe Qz2503 Qz2ecb Qz2ecd Qz2ebd Qz2508 Qz2e6e Qz1f0 Qz450 Qz188a Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qzfc Qz23 Qz31b Qz12bc Qz2d79 Qz2d0f Qz1be1 Qz41a Qz1454 Qz24eb Qz1bee Qzf46 Qz8ad Qzf Qz18 Qz1da Qzdf7 Qz46f Qz19fb Qz2ac Qz24f9 Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz54 Qz55 Qz1fcd Qz1f7 Qz60b Qze3 Qz5 Qz2d78 Qz2d05 Qz2dfe Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2e92 Qz2e93 Qz2e98 Qz2e9a Qz2eb3 Qz2eb5 Qz2ecf Qz2ed1 Qz207f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qz2ed2 Qz2ebb Qzd4.
Import Qz2e82 Qz2e6f Qz2e7d Qz16fc Qz229a Qz1.
End Qz2ed3.

Module Qz2ed4.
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
Import Qz250f.
Import Qz1f3e BBCall Qz206a BBCopy Qz2078 Qz2008 Qz1959 Qz22eb Qz2e65 Qzcb8 Qz1f4d Qz1fbc Qz1c1f Qz2e6a Qz1c2c Qz2e6b Qz2500 Qz2ebe Qz2503 Qz2ecb Qz2ecd Qz2ebd Qz2508 Qz2e6e Qz1f0 Qz450 Qz188a Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qzfc Qz23 Qz31b Qz12bc Qz2d79 Qz2d0f Qz1be1 Qz41a Qz1454 Qz24eb Qz1bee Qzf46 Qz8ad Qzf Qz18 Qz1da Qzdf7 Qz46f Qz19fb Qz2ac Qz24f9 Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz54 Qz55 Qz1fcd Qz1f7 Qz60b Qze3 Qz5 Qz2d78 Qz2d05 Qz2dfe Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2e92 Qz2e93 Qz2e98 Qz2e9a Qz2eb3 Qz2eb5 Qz2ecf Qz2ed1 Qz207f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qz2ed2 Qz2ebb Qzd4.
Import Qz2e82 Qz2e6f Qz2e7d Qz16fc Qz229a Qz1.

Import Qz2ed3 Qz133c Qz207d Qz189a Qz25c4 Qzd7b Qzf0c Qz8b1 Qz207e.

(* The selected message may use a different witness from the driver.
   Identity of the active child suffices to recover the same address row. *)
Lemma creation_active_slot (s:RunState) ev rec msg bs pl rows n bo arr tx log builder other fence first:
active_warm_driver bs pl rows n bo arr tx log builder other fence first s ->
executing_stack_state s ev rec ->gas_cell s ev 168=gas_cell s msg 152 ->
linked_slot s msg 152.
Proof.
intros(e & r & a & b & Fr & Lo & Gap & Stack & Mem) Ex L.
pose proof(proj1 Stack)as E;pose proof(proj1(proj1 Ex))as E2;unfold active_child in E,E2;rewrite E2 in E;injection E as <-.
destruct(linked_message_rows s bs pl rows n bo arr tx log builder other fence first ev a b Mem)as(_ & _ & A & _).
destruct Mem as(_ & _ & Link & _).
intros hp P;destruct(A hp P)as(q & H & R).
exists q;split;[|exact R].
rewrite <-L,<-H,!load_cell_word,Link;reflexivity.
Qed.
End Qz2ed4.

Module Qz2ed5.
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
Import Qz250f.
Import Qz1f3e BBCall Qz206a BBCopy Qz2078 Qz2008 Qz1959 Qz22eb Qz2e65 Qzcb8 Qz1f4d Qz1fbc Qz1c1f Qz2e6a Qz1c2c Qz2e6b Qz2500 Qz2ebe Qz2503 Qz2ecb Qz2ecd Qz2ebd Qz2508 Qz2e6e Qz1f0 Qz450 Qz188a Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qzfc Qz23 Qz31b Qz12bc Qz2d79 Qz2d0f Qz1be1 Qz41a Qz1454 Qz24eb Qz1bee Qzf46 Qz8ad Qzf Qz18 Qz1da Qzdf7 Qz46f Qz19fb Qz2ac Qz24f9 Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz54 Qz55 Qz1fcd Qz1f7 Qz60b Qze3 Qz5 Qz2d78 Qz2d05 Qz2dfe Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2e92 Qz2e93 Qz2e98 Qz2e9a Qz2eb3 Qz2eb5 Qz2ecf Qz2ed1 Qz207f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qz2ed2 Qz2ebb Qzd4.
Import Qz2e82 Qz2e6f Qz2e7d Qz16fc Qz229a Qz1.

Import Qz2ed3 Qz133c Qz207d Qz189a Qz25c4 Qzd7b Qzf0c Qz8b1 Qz207e.

Import Qz2ed4 Qz2ec4 Qz2ec5 Qz2ec8 Qz2ec0 Qz2ec9 Qz1c2a Qzf3.
Definition handler_sites96 (d:bool)(e:RunState):=
(forall en,reached(creation_handler d)e gc_body en ->
forall s,reached gc_body en gc_col s ->direct_seed gc_col s(strlit "increment_nonce")nonce_commits) /\
(forall u2,reached(creation_handler d)e gc_rest2 u2 ->
direct_seed (before_mark sc_mark gc_rest2) u2(strlit "increment_nonce")nonce_commits /\
forall w last ex,tail_active u2 ->reached gc_rest2 u2 sc_call w ->evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->indexed_start w).
End Qz2ed5.

Module Qz2ed6.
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
Import Qz2e9 Qzd7f Qz3 Qz1c1f Qz1c2c Qz2500 Qz2505 Qz2502 Qz2503 Qz1c2a Qz1a9 Qzde Qzfc Qz23 Qz1b26 Qz1bef Qz1c2b Qz1f22 Qz18 Qze89 Qz2ac Qz5d5 Qz31e Qz81 Qz1483 Qze3 Qz5 Qz1010 Qz1e Qz1b4c Qz173.
Import Qze0 Qz54 Qz1c6 Qz2508 Qz906.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).
Lemma tail_return_light input ctxt s0 k lower (a u h last o:S) ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest2 h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->direct_seed prefix h(strlit "increment_nonce")nonce_seed ->qbb o ev rec h ->
evaluate(gc_rest2,h)=(Some(panSem.Return v),last) ->
exists w mid,reached gc_rest2 h sc_call w /\qbb o ev rec w /\
evaluate(sc_call,w)=(None,mid) /\state_frame last=state_frame mid.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
assert(W:direct_gc o ev rec prefix h tail_effect).
{ intros site f args Name Here;unfold tail_effect,create_inc in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(tail_increment_nonce input ctxt s0 k lower a u h o ev rec site args D U P Root Rd DRun Cut M Fe Gap Here Seed).
- exact(direct_child_message input ctxt s0 k lower a u h o ev rec sc_mark gc_rest2 site args D U P Root Rd DRun Cut Fe Gap Here). }
destruct(checked_prefix_path _ _ _ _ sc_cut _ _ _ _ _ (reached_root gc_rest2 h)Run)as(w & lst & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(gc_direct_keep h pre o ev rec _ None tail_effect tail_covered M Fe Gap W I Exec Logic.I)as Ipre.
pose proof(qbb_data o pre w ev rec(eq_sym Data)Ipre)as Iw.
destruct(returning_sequence sc_call _ _ _ _ eq_refl Bind)as(m & Sc & Ret).
exists w,m;exact(conj(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))(conj Iw(conj Sc(eq_trans Exit(direct_return_frame _ _ _ _ Ret))))).
Qed.
End Qz2ed6.

Module Qz2ed7.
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
Import Qz250f Qz2508.
Import Qz133c Qz207d Qz1f3e Qz207e BBCall Qz206a BBCopy Qz2078 Qz2008 Qz1959 Qz22eb Qz2e65 Qzcb8 Qz1f4d Qz1fbc Qzd4 Qz1c1f Qz2e7d Qz2ebe Qz2e82 Qz2ec0 Qz2ec8 Qz2ec5 Qz2ec9 Qz2ecb Qz2ecd Qz2ebd Qz2e6f Qz2ebb Qz2e6e Qz1f0 Qz450 Qz188a Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz23 Qz31b Qz189a Qz1aac Qz12bc Qz2d79 Qz2d0f Qz1be1 Qz1be2 Qz41a Qz1454 Qz24eb Qz1bee Qzf46 Qz8ad Qzf Qz18 Qz1da Qz46f Qz19fb Qz2ac Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz54 Qz55 Qz1fcd Qz1f7 Qz60b Qze3 Qz5 Qz2d78 Qz2d05 Qz2dfe Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2e92 Qz2e93 Qz2e98 Qz2e9a Qz2eb3 Qz2eb5 Qz2ed2 Qz2ed4 Qz2ed5 Qz207f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition selected_creation97(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,launch_success_create a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first x ev /\
gas_cell a ev 168=gas_cell a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->handler_sites96 d e.

Import Qz2e98.
Theorem creation_residuals13_watch input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start lower ->selected_creation97 start lower ->
rejected_watch start lower (fun v=>v=240 \/v=245) (launch_success_create).
Proof.
intros D start U P AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Eop NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz23.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.

assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.

destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Site)as(block & B & Floor).
fold a in Bs;rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(creation_active_slot a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Link)as Init.
assert(Ready:forall d e,w2n op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->
reached Qz1e.entry_call start(creation_handler d)e ->
state_frame e=state_frame a ->pair_ready d e ev rec).
{ intros d e Op Handler Root Ea.
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(handler_sender_warm input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix & Sender).
split;[exact Prefix|].
destruct(Sites d e Op Handler Ea)as(G & T).
assert(Le:gas_cell e ev 168=gas_cell e msg 152).
{ change(gas_cell(state_frame e)ev 168=gas_cell(state_frame e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(creation_handler d)e gc_body en ->reached gc_body en gc_rest1 w ->
creation_warm_row w ev /\creation_read_entry w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(Src & Warm & Transport & ca & Arg & Owned).
destruct(reads_from_sender input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(reached_trans _ _ _ _ _ _ Handler AtG) Body Low (path_mapped _ _ _ _ Me AtG) (Warm Le) Rw)as(Row & Make).
exact(conj Row(Make ca Arg Owned (Transport(warm_link_data a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(creation_handler d)e gc_body en ->reached gc_body en branch t ->
(branch=gc_col \/branch=gc_rest2) ->nonce_sender t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(nonce_path_sender input ctxt s0 k lower a u en t branch D U P Site
(reached_trans _ _ _ _ _ _ Handler AtG) Body Low Men AtB Arms _).
intros w s Rw RunW;exact(warmed_sender w s ev (path_mapped _ _ _ _ Men Rw)
(proj2(Reads en w AtG Rw))RunW). }
apply(generic_inputs_of_92 input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler).
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men (proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true (path_mapped _ _ _ _ Men Hit)
(Nonce en t gc_col AtG Hit (or_introl eq_refl))(G en AtG t Hit)). }
intros w Rw.
pose proof(reached_trans _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row & Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(creation_alive_seed w ev Mw Seed)|]].
exact(creation_deploy_seed input ctxt s0 k lower a u w ev D U P Site
(reached_trans _ _ _ _ _ _ RG Rw) Body Low Mw Seed).
- intros h AtH;destruct(T h AtH)as(Inc & Seeds);split.
{ destruct(handler_nonce_origin d e h (proj1 Me)AtH)as(en & AtG & Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH)
(Nonce en h gc_rest2 AtG Hit (or_intror eq_refl))Inc). }
intros w last ex ActiveTail R Iw Fault.
exact(indexed_start_throw input ctxt s0 k lower a u w last e ev rec ex
D U P Site (reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ AtH R))
Body Low Fr Gap (Seeds w last ex ActiveTail R Fault) Iw Fault). }
destruct Eop as[E|E].
- assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(pair_anch_240 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>Ready false e E Rl Re Fe) Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
- assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(pair_anch_245 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>Ready true e E Rl Re Fe) Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
Qed.

Theorem creation_residuals13 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start lower ->selected_creation97 start lower ->bb_disp_res8 start lower ->bb_disp_res7 start lower.
Proof.
intros D start U P AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 P2 Arena.
destruct(classic(w2n op=240 \/w2n op=245))as[Eop|Nop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun H=>False_ind _(Nop H))P2 Arena). }
destruct(classic(exists z,launch_success_create a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun _=>Lz)P2 Arena). }
apply(disp_observed_lift start x y u pc Bx Run Ey P2).
exact(creation_residuals13_watch input ctxt s0 k lower D U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Eop NLz).
Qed.
End Qz2ed7.

Module Qz2ed8.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz81 Qze0 Qz4f9 Qz32b Qz318 Qz5 Qz3 Qz36f Qz44a.
Import string.
Import Qz242a Qz1c1f Qz1c2a Qzd7f.
Import Qzae5 Qz1941.
Import ListNotations.
Definition start_mark(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "start_child")|_=>false end.
Definition outside_child_start f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"generic_call";"generic_create";"main";"op_call";"op_callcode";"op_create";"op_create2";
"op_delegatecall";"op_dispatch";"op_staticcall";"process_checked_system_transaction";"process_create_message";
"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";
"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"])).
Example start_excluded:forallb(excluded_entry start_mark outside_child_start)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst evaluate.
Inductive start_spine:prog 64->Prop:=
| start_here:start_spine creation_begin
| start_dec k sh e b:start_spine b ->start_spine(Dec k sh e b)
| start_seq a b:sc_mark(Seq a b)=false ->excludes_site start_mark outside_child_start a=true ->start_spine b ->start_spine(Seq a b)
| start_bind k sh f args b:outside_child_start f=true ->start_spine b ->start_spine(DecCall k sh f args b).
Example start_spine_checked:start_spine gc_rest2.
Proof.
repeat first[apply start_here|apply start_dec|apply start_seq;[reflexivity|vm_compute;reflexivity|]|apply start_bind;[vm_compute;reflexivity|]].
Qed.

Lemma no_start_body {F} s f args b ls rt w:
code s=guest_table ->Qz81.entry_call s f args b ls rt ->outside_child_start f=true ->
reached b (set_locals ls(dec_clock s))sc_call (w:state 64 F) ->False.
Proof.
intros C Ent A R.
pose proof(excluded_body start_mark outside_child_start start_excluded _ _ _ _ _ _ C Ent A)as No.
pose proof(excluded_reach start_mark outside_child_start start_excluded b (set_locals ls(dec_clock s)) _ _ C No R)as Bad.
change(true=false)in Bad;discriminate Bad.
Qed.

Lemma start_caller_path {F} p(s w:state 64 F):
start_spine p ->code s=guest_table ->reached p s sc_call w ->caller_path sc_mark creation_begin w p s.
Proof.
intros Sp;revert s;induction Sp;intros s C Reach;
destruct(reach_first _ _ _ _ Reach)as[(Bad & _)|(q & u & Edge & Tail)];try discriminate Bad;
pose proof(child_code _ _ _ _ C Edge)as Cu.
- unfold creation_begin in Edge;inversion Edge;subst.
+ destruct(reach_first _ _ _ _ Tail)as[(_ & ->)|(b & v & Enter & Next)];[apply at_mark;reflexivity|].
unfold sc_call in Enter;inversion Enter;subst;exfalso.
eapply no_start_body;[exact C|eassumption|vm_compute;reflexivity|exact Next].
+ destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(b & v & Enter & Next)];[discriminate Bad|inversion Enter].
- inversion Edge;subst;eapply after_dec;[reflexivity|eassumption|reflexivity|eapply IHSp;eassumption].
- inversion Edge;subst.
+ pose proof(excluded_reach start_mark outside_child_start start_excluded _ _ _ _ Cu H0 Tail)as Bad.
change(true=false)in Bad;discriminate Bad.
+ eapply after_seq;[exact H|eassumption|eapply IHSp;eassumption].
- inversion Edge;subst.
+ exfalso;eapply no_start_body;[exact C|eassumption|exact H|exact Tail].
+ eapply after_bind;first[reflexivity|eassumption|eapply IHSp;eassumption].
Qed.

Example begin_excluded:forallb(excluded_entry sc_mark outside_child_start)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example begin_spine:checked_spine sc_mark outside_child_start gc_rest2=true.
Proof. vm_compute;reflexivity. Qed.
Lemma start_identify {F}(s w t:state 64 F):
code s=guest_table ->reached gc_rest2 s sc_call w ->reached gc_rest2 s creation_begin t ->w=t.
Proof.
intros C At Other.
exact(spine_site_unique sc_mark outside_child_start begin_excluded gc_rest2 s w t creation_begin begin_spine C
eq_refl (cut_path_reaches _ _ _ _ _ (start_caller_path _ _ _ start_spine_checked C At)) Other).
Qed.
Lemma start_error_tail {F}(s w last:state 64 F) ex:
code s=guest_table ->reached gc_rest2 s sc_call w ->
evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
exists t,evaluate(gc_rest2,s)=(Some(Exception(strlit "EvmErr")ex),t).
Proof.
intros C At Run.
assert(B:evaluate(creation_begin,w)=(Some(Exception(strlit "EvmErr")ex),last)).
{ unfold creation_begin;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run;reflexivity. }
destruct(caller_path_exit_frame _ _ _ _ _ (start_caller_path _ _ _ start_spine_checked C At) _ _ B)as(t & Done & _).
now exists t.
Qed.
End Qz2ed8.

Module Qz2ed9.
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
Import Qz2406 Qz229a Qz242a Qz2407 Qz2421 Qz22eb Qz1 Qz1c1f Qz44f Qz4a Qzde Qz8b1 Qz12a0 Qz1b26 Qz18 Qz2e7a Qz81 Qz5 Qz12ab Qz159 Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Definition contract_index(s:S) ev:=exists bs pl rows n bo arr tx log builder msg fence first ca sender,
frame_record ev /\active_child s ev /\
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
has_word s(strlit "sender_address")sender /\readable_key bs tx msg fence first s sender /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n sponge_frontier<=w2n bs /\
has_word s(strlit "contract_address")ca /\created_key s bs tx msg fence first ca.

Lemma contract_gas_index (s t:S) ev:
contract_index s ev ->gas_step s t ev ->gas_locals s t ->contract_index t ev.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender &
Fr & Act & Ix & Sender & Key & J & Floor & K & Created) (G & D & B & W) Names.
assert(Outer:outer_frame s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(outer_effect s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(readable_key_regions bs tx msg fence first s t sender Pass Key)
(conj _(conj Floor(conj _(created_key_regions s t bs tx msg fence first ca Pass Created))))))))).
- unfold active_child;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp & old & fresh & warm & Ptr & Align & Lim & _).
destruct Ix as(R & Reads & Fields & Links).
refine(indexed_table_heap_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold heap_ptr_at;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply (proj2(proj2(proj2 Outer)));left.
assert(H:w2n heap_limit<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold has_word;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold has_word;rewrite Names by(left;reflexivity);exact K.
Qed.

Lemma contract_nonce_arm (s t:S) ev r:
mapped s ->active_child s ev ->create_flow r ->evaluate(gc_rest2,s)=(r,t) ->
exists u last,reached gc_rest2 s (nonce_arm false)u /\gas_step s u ev /\gas_locals s u /\
evaluate(nonce_arm false,u)=(r,last).
Proof.
intros M A F Run.
set(slot:=match gc_rest2 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end).
set(store:=match gc_rest2 with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot (Seq store(nonce_arm false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(nonce_arm false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached gc_rest2 s (Seq store(nonce_arm false))x).
{ eapply reached_child;[apply reached_root|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:gas_phrase ev store)by(apply gas_write;vm_compute;reflexivity).
assert(L:gas_locals s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u & Write & Tail)|(Bad & Write)].
- destruct(G x u None M A (or_introl eq_refl)Write)as(Step & Loc).
exists u,last;refine(conj (reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(Tail)))).
intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try (destruct F as[(v0 & ->)|(v0 & ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0 & ->)|(v0 & ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.
End Qz2ed9.

Module Qz2eda.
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
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem indexed_commit_reserved input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_modify_state_commit) en ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "addr")addr ->readable_key bs tx msg fence first en addr ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\
preserves_reservations en t bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path (R & Ix & Fields & Links) J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(dispatch_table_bounds input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order & K & Before & After & Cap).
destruct Key as[Sep|Created].
- assert(Range:separated_account_commit_key tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
destruct(commit_with_message en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New & Index & Floor & All & High & Msg).
pose proof(covered_account_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as Step.
exact(conj(conj New(conj Index(conj Floor All)))(conj (fun X H=>proj1(proj2 Step X H)) Msg)).
- destruct(creation_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New & Index & Floor & All & Keep & High & Msg).
exact(conj(conj New(conj Index(conj Floor All)))(conj Keep Msg)).
Qed.
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).

Theorem indexed_nonce_words input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached Qz1e.entry_call boot frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall a,contained_word msg 176 a ->memory t a=memory s a) /\
Tables t /\preserves_reservations s t bs tx msg fence first.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\preserves_reservations s z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory s a)).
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
- split;[|intros a C;rewrite (Words a C),(f_equal memory E:memory g=memory s);reflexivity].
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
destruct(indexed_commit_reserved input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as(Final & Keep & Wlast).
split.
{ intros a C;rewrite(f_equal memory End:memory t=memory last),(Wlast a C).
rewrite(table_older_words _ _ _ _ Frame a);[exact(Wz a C)|].
destruct Live as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Msg & Fit & _).
pose proof(table_heap_before _ _ _ _ Frame)as Old.
unfold heap_ptr_at in Ptr,Old;rewrite Old in Ptr;injection Ptr as <-.
unfold contained_word in C;lia. }
split;[exact(indexed_transfer_tables_same_data last t _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals End)(f_equal memaddrs End)(f_equal be End)Final)|].
refine(preserve_reservations_trans s z t _ _ _ _ _ Rz _).
refine(preserve_reservations_trans z u t _ _ _ _ _ (fun X H=>proj1(relocation_heap z u _ _ _ _ _ hp top Frame X H)) _).
exact(preserve_reservations_trans u last t _ _ _ _ _ Keep (preserve_reservations_frame last t _ _ _ _ _ End)).
Qed.

Theorem indexed_nonce_reserved input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached Qz1e.entry_call boot frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t /\preserves_reservations s t bs tx msg fence first.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
exact(proj2(indexed_nonce_words input ctxt initial k d s t ca lower bs pl rows n bo arr tx log builder msg fence first ret
D Root Rd U P M I Addr K J Floor Call Time)).
Qed.
End Qz2eda.

Module Qz2edb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz229a Qz242e Qz242a Qz243b Qz243f Qz2421 Qzd4 Qz1 Qz1c1f Qz250f Qz2ed8 Qz1c2a Qz188a Qz44f Qzde Qze50 Qz8b1 Qz18 Qz2ac Qz81 Qze3 Qz1828 Qz5 Qz12ab Qz1c7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem start_from_after (s w a stop:S) bs pl rows n bo arr tx log builder msg fence first ev rec ca sender ex:
mapped s ->reached gc_rest2 s sc_call w ->reached gc_rest2 s (nonce_tail false)a ->
evaluate(nonce_tail false,a)=(Some(Exception(strlit "EvmErr")ex),stop) ->
frame_record ev ->executing_stack_state s ev rec ->creation_keys s a ->
indexed_transfer_tables a bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word a(strlit "contract_address")ca ->has_word a(strlit "sender_address")sender ->
created_key a bs tx msg fence first ca ->indexed_start w.
Proof.
intros M Sc Path Run Fr Stack Keys Tables J Floor Ca Sender New.
assert(Flow:create_flow(Some(Exception(strlit "EvmErr")ex)))by(right;now exists ex).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
unfold active_child in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(creation_marks a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(creation_message_run x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)
ltac:(rewrite G;exact Sa) ltac:(rewrite G;exact Fa) Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold gas_cell in A,B;rewrite W in A,B,Outside.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Site.
pose proof(start_identify s w site (proj1 M) Sc Site)as ->.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
refine(conj(creation_tables a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To _))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(created_key_keep a site bs tx msg fence first ca _ New).
intros owns R.
refine(runtime_tables_heap_frame a site bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Qz2edb.

Module Qz2edc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz229a Qz242e Qz242a Qz243b Qz243f Qz2421 Qzd4 Qz1 Qz1c1f Qz250f Qz2ed8 Qz1c2a Qz188a Qz44f Qzde Qze50 Qz8b1 Qz18 Qz2ac Qz81 Qze3 Qz1828 Qz5 Qz12ab Qz1c7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz182f Qz22eb.
Definition launch_index(s:S):=
exists bs pl rows n bo arr tx log builder msg fence first m ca sender sp fp,
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n sponge_frontier<=w2n bs /\
has_word s(strlit "cm")m /\
gas_cell s m 32=panSem.Word ca /\created_key s bs tx msg fence first ca /\
gas_cell s m 16=panSem.Word sender /\readable_key bs tx msg fence first s sender /\
has_word s(strlit "child_mark")sp /\has_word s(strlit "child_mem_mark")fp /\
w2n m+176<=w2n sp /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).

Definition marked_launch (s w:S):=
launch_index w /\exists a,reached gc_rest2 s (nonce_tail false)a /\
FLOOKUP(globals a)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr").

Theorem normal_start_after (s w a stop:S) bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:
mapped s ->reached gc_rest2 s sc_call w ->reached gc_rest2 s (nonce_tail false)a ->
evaluate(nonce_tail false,a)=(Some(panSem.Return v),stop) ->
frame_record ev ->executing_stack_state s ev rec ->creation_keys s a ->
indexed_transfer_tables a bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word a(strlit "contract_address")ca ->has_word a(strlit "sender_address")sender ->
created_key a bs tx msg fence first ca ->readable_key bs tx msg fence first a sender ->marked_launch s w.
Proof.
intros M Sc Path Run Fr Stack Keys Tables J Floor Ca Sender New Read.
assert(Flow:create_flow(Some(panSem.Return v)))by(left;now exists v).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
unfold active_child in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(creation_marks a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(creation_message_run x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)
ltac:(rewrite G;exact Sa) ltac:(rewrite G;exact Fa) Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold gas_cell in A,B;rewrite W in A,B,Outside.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Site.
pose proof(start_identify s w site (proj1 M) Sc Site)as ->.
split.
2:{ exists a;split;[exact Path|rewrite Gl,FLOOKUP_UPDATE;reflexivity]. }
assert(Keep:preserves_reservations a site bs tx msg fence first).
{ intros owns R.
refine(runtime_tables_heap_frame a site bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
refine(conj(creation_tables a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To(conj(created_key_keep a site _ _ _ _ _ _ Keep New)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Read as[Sep|R];[now left|right;exact(created_key_keep a site _ _ _ _ _ _ Keep R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.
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
Import Qz229a Qz2437 Qz242a Qz2421 Qz22eb Qz182f Qzd54 Qz1 Qz1c1f Qz2ed9 Qz250d Qz250f Qz2502 Qz2eda Qz2edb Qz2ed8 Qz1c2a Qz188a Qz1a9 Qz23 Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1cf9 Qz1e.

Import ListNotations.


Theorem normal_contract_start input ctxt s0 k lower (d u s w last:S) ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d gc_rest2 s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
contract_index s ev ->executing_stack_state s ev rec ->
reached gc_rest2 s sc_call w ->evaluate(gc_rest2,s)=(Some(panSem.Return v),last) ->
marked_launch s w.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.

assert(Flow:create_flow(Some(panSem.Return v)))by(left;now exists v).
destruct(contract_nonce_arm s last ev _ M (proj1(proj1 Stack)) Flow Run)as(x & y & Path & Gas & Names & Body).
destruct(contract_gas_index s x ev I Gas Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender &
Fr & Act & T & Addr & Key & J & Floor & Ca & New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(nonce_run x y false sender _ Mx Addr Flow Body)as(en & fin & rv & after & Site & Init & Arg & Nonce & Out & Loc & Next & Tail).
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(prelude_frame_tables x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te & Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:readable_key bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(created_key_keep x en _ _ _ _ _ _ (preserve_reservations_frame x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(indexed_nonce_reserved input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf & Keep).
destruct(prelude_frame_tables fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(created_key_keep en fin _ _ _ _ _ _ Keep Ke))as(Ta & Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
refine(normal_start_after s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v
M Sc Pa Tail Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(executing_scratch_ptr s ev rec Stack)as(sp & Sp & _).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(nonce_keys_keep en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root (reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit (proj1 journal_globals_fixed));exact Je.
- unfold has_word;rewrite Loc;exact Ca.
- unfold has_word;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(created_key_keep fin after _ _ _ _ _ _ (preserve_reservations_frame fin after _ _ _ _ _ Out)
(created_key_keep en fin _ _ _ _ _ _ Keep R)).
Qed.
End Qz2edc.

Module Qz2edd.
Import Base.
Import words.
Import panSem.
Import Qzd65 Qzd4 Qzef0 Qz4a Qz184 Qzed2 Qze99 Qze97 Qz129c Qz670 Qzc08 Qz6a5 Qz159 Qz129d Qz8c5 Qzeed Qzebc.

Import Qz2416 Qz129f Qzd5d.
Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem window_linked_rows {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp stop rec:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
window_output s t hp stop bs rec ->
transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
Proof.
intros Tables [Ptr Stop Al (Span & Limit) G Domain Byte Keep High] Floor Rows.
assert(Owned:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof Tables as(cap & old & fresh & warm & Heap & _ & _ & Before & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(RecordCell:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
{ apply(transaction_field_floor_frame s t tx Floor);intros spec Member;exact(RecordCell _ (transaction_field_fits spec Member)). }
intros spec Member;destruct(Rows spec Member)as(cap & row & H & Slot & Linked).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
spec (table_address row)Tables Member Slot)as(h & actual & Hp & _ & Address & _ & Actual & Apart).
assert(Eq:actual=row)by(exact(reusable_address_unique s h hp actual row Actual (proj1 Linked) Address)).
subst actual.
exists stop,row;split;[exact Stop|split;[rewrite RecordCell by(exact(transaction_field_fits spec Member));exact Slot|]].
apply(widen_truncate_row t hp stop row Span).
apply(truncate_row_segments s t hp row Linked Domain Byte).
intros b len a Seg Cell.
destruct(proj1 Linked)as(Low & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Low Wide b len Seg)as(Min & Len & Top).
specialize(Apart _ _ b len Owned Seg).
unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
unfold contained_word in Cell;apply Keep;lia.
Qed.
End Qz2edd.

Module Qz2ede.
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
Import Qz76 Qz2415 Qz2416 Qz2f2 Qz3 Qz2b5 Qz450 Qz12c7 Qz44f Qz334 Qz23 Qz197 Qz455 Qz18 Qz8e9 Qz2ac Qz5d5 Qz36e Qze1 Qz31e Qz81 Qzc54 Qz12c5 Qz5 Qz1e Qz17e9 Qz159 Qz4f.

Import Qz2417 Qz2e67 Qz241b Qz240c Qz185d Qz1c55 Qzf79 Qze97 Qz1c2d Qz1c23 Qz1c2b Qz1bef Qz1cf9 Qze3 Qz54 Qzde Qz1f22 Qz1 Qz186f Qzf19 Qz479 Qzcc9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Import Qz2ec1 Qz12bc Qz2412 Qz240f Qz182f Qz22eb Qzf0d Qzd65 Qz24eb Qz203d Qz8b1 Qz21bc Qz2e7a.

Import Qz2432 Qz2433 Qz12ab Qz55 Qz2edd.
Theorem checks_indexed input ctxt s0 k (s t:S) ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deploy_checks s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
active_child s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->table_resident_key_at s bs 72 20 key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Look Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Ms) Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ exact(indexed_transfer_tables_same_data s t _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(runtime_msg_state_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(block_read_mark_layout x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(table_resident_key_frame s x bs 72 20 key Ex Bk)as Bx.
pose proof(indexed_transfer_tables_same_data s x _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals Ex)(f_equal memaddrs Ex)(f_equal be Ex)Ix)as Ixx.
destruct(resident_block_mark_frame x y bs pl rows n bo arr tx log builder msg fence first key r
Mx Ixx Kx (fun hp row=>resident_from_slot x bs 72 20 key hp row Bx) Mark)as(Iy & _).
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(create_root_nibble input ctxt s0 k a D Root)as(owner & nib & Bs & Nib & Nlo).
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name setter_layout_keys ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite (Ka _ (or_introl eq_refl)),BG in Bs;injection Bs as <-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold setter_layout_keys;cbn[List.map List.In];tauto]. }
assert(Ha:heap_ptr_at a hp)by(change(heap_ptr_at(state_frame a)hp);rewrite Ea;exact H).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2 & os & fs & ws & HH & Align & Hi & BT & TF & FM & MF & Fh & _).
unfold heap_ptr_at in H,HH;rewrite H in HH;injection HH as <-.
destruct(root_window input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia) Ha Align ltac:(lia)
Sponge Nib Nlo Read Floor (N.le_refl _) Spa)as(stop & Out).
destruct(indexed_transfer_tables_same_data y a _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals Ea)(f_equal memaddrs Ea)(f_equal be Ea)Iy)as(Layout & Ind & Fields & Links).
pose proof(window_linked_rows a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Layout Out Fields Links)as(Tf & Tl).
pose proof(deploy_mark_indexes x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(lookup_indexes_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Look))as Ly.
destruct(window_indexes a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out
(lookup_indexes_frame y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Ly))as((Rb & _ & Ib) & _).
exact(indexed_transfer_tables_same_data b t bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Et)(f_equal memaddrs Et)(f_equal be Et)(conj Rb(conj Ib(conj Tf Tl)))).
Qed.
End Qz2ede.

Module Qz2edf.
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
Import Qz1c5b Qz8c3 Qz2ef Qz1c6 Qz3 Qz1 Qze05 Qzde Qz1c5a Qz1c59 Qz1c23 Qzfc Qz23 Qz1c2d Qz206d Qz1c2b Qz1bee Qz18 Qz186f Qz2c Qz12bf Qze1c Qze7 Qz2ac Qz5d5 Qze1 Qz31e Qze3e Qz81 Qzf19 Qz54 Qz679 Qz906 Qz203d Qze3 Qze97 Qz5 Qz1cf9 Qzab5 Qzf79 Qz1e Qz6a5 Qz173 Qz1288 Qz12be.

Import Qz24ff Qz24f9 Qz1f22 Qz1c2c Qz1bef Qz1a9 Qz1010 Qz1483 Qz473 Qz479.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz2500 Qz2e68 Qz2e69 Qz240c Qze89 Qzbfc Qz186f Qzf19 Qze3 Qz203d Qz44f Qze97 Qz1 Qz1c2b.
Import Qz2ede Qz2434 Qz12ab Qz55.
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.


Import Qz2ec2 Qz2e84 Qz12bc Qz229a Qz22eb Qz2299 Qz21bc Qz182f Qz1c5a Qz8b1 Qz24eb Qzdf7.

Theorem deploy_indexed input ctxt s0 k (en z:S) ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
active_child en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix Tables.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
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
pose proof(created_key_keep en e bs tx msg fence first target
(preserve_reservations_frame en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(creator_getter_cells input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P (lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl (or_intror CeKey) Sponge Order Get ltac:(lia))as(Pass & Im & _).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:has_word x(strlit "addr")target)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(lookup_indexes_frame mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(created_key_keep e mid bs tx msg fence first target Pass CeKey)as(Al & _ & Owned).
pose proof(proj2(address_queries mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:active_child x ev).
{ change(active_child mid ev);unfold active_child;rewrite(get_account_frame_keys e mid _ Ce Get _ (or_introl eq_refl));exact Act. }
pose proof(get_account_returns_scratch e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(creation_account input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P (indexed_transfer_tables_same_data en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)
eq_refl CeKey Sponge Get ltac:(lia))as(Mid & _).
pose proof(checks_indexed input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Post) U P Tail ltac:(lia) Ax Sx Floor Sponge Key
(table_resident_key_frame mid x _ _ _ _ eq_refl Bk) Ixx
(indexed_transfer_tables_same_data mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Mid))as Final.
exact(indexed_transfer_tables_same_data last z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame)Final).
Qed.
End Qz2edf.

Module Qz2ee0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz2ef Qz238f Qz252a Qz22eb Qz182f Qz1623 Qzd4 Qz3 Qz1c1f Qz2e84 Qz2eb9 Qz2eba Qz2e6e Qz44f Qz1a9 Qz4a Qz2c2 Qzde Qz8b1 Qz12bc Qz24eb Qz18 Qz186f Qzdf7 Qz2ac Qz2e7a Qz2e7e Qz24f9 Qz2e79 Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz68.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import Qz1 Qz1c5a Qz19d2 Qz23a3 Qz2e82 Qz229a Qz2e6f Qz16fc.
Import Qz2ec4 Qz1010 Qz1f22 Qz2406 Qz2407 Qz2503 Qz2500 Qz31e Qz1483 Qze97 Qz1ecc Qzd52 Qz8f2.

Import Qz12a0 Qzddd Qz12ab Qz220e Qz4f Qz55 Qz159.

Definition indexed_sender(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr ev,
frame_record ev /\active_child s ev /\
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
has_word s(strlit "sender_address")addr /\readable_key bs tx msg fence first s addr /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n sponge_frontier<=w2n bs.

Lemma indexed_sender_commits (s:S) hit:
mapped s ->indexed_sender s ->
direct_seed (nonce_part hit) s(strlit "increment_nonce")nonce_commits.
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & addr & ev & Fr & Act & Ix & Sender & Key0 & J & Floor)
site args x p ls rt Here Route Enter.
destruct(nonce_site s x ev hit site args M Act Route Here)as((G & D & B & W) & Names & ->).
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->).
assert(KeyAt:has_word x(strlit "sender_address")addr)by(unfold has_word;rewrite Names by(right;reflexivity);exact Sender).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
set(c:=set_locals ls(dec_clock x)).
pose proof(proj1 Ix)as(hp & old & fresh & warm & Ptr & Align & Lim & _).
assert(F:table_heap_frame s c hp hp).
{ constructor.
- exact Ptr.
- change(heap_ptr_at x hp);unfold heap_ptr_at;rewrite G;exact Ptr.
- exact Align.
- split;[apply N.le_refl|exact Lim].
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))G).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))G).
- exact D.
- exact B.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia).
assert(H:w2n heap_limit<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia. }
destruct Ix as(R & Reads & Fields & Links).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
refine(conj(indexed_table_heap_frame s c bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links F)
(conj Addr(conj _(conj _ Floor)))).
- destruct Key0 as[Sep|Created];[now left|right].
exact(created_key_keep s c _ _ _ _ _ _ (fun X H=>proj1(relocation_heap s c _ _ _ _ _ hp hp F X H)) Created).
- change(FLOOKUP(globals x)(strlit "journal")=Some(ValWord log));rewrite G;exact J.
Qed.
End Qz2ee0.

Module Qz2ee1.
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
Import Qz24fe Qz2ef Qz2406 Qz23f9 Qz229a Qz2407 Qz182f Qz3 Qz1 Qz2e66 Qz2e6f Qz4a Qz8b1 Qz24eb Qz18 Qz2e7a Qz2e79 Qz5d5 Qz81 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Import Qz2ec3 Qz2ec5 Qz22eb Qzdf7 Qz44f Qz12bc Qzde.

Import Qz2edf Qz2ee0 Qz12ab Qz12a0 Qzddd Qz159 Qz4f.

Definition deploy_index(d s:S):=exists bs pl rows n bo arr tx log builder msg fence first ca sender ev sp,
w2n sponge_frontier<=w2n bs /\lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\
created_key s bs tx msg fence first ca /\has_word s(strlit "contract_address")ca /\
storage_key_order bs tx /\frame_record ev /\active_child s ev /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
has_word s(strlit "sender_address")sender /\readable_key bs tx msg fence first s sender /\
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).

Lemma deploy_index_pass input ctxt s0 k lower (d s z:S) b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->deploy_index d s ->
Qz81.entry_call s(strlit "account_deployable")Qz23f9.warm_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->
indexed_sender(set_var(strlit "deployable")val(set_locals(locals s)z)).
Proof.
intros D start U P At M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) (vs & Args & Look & _) Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz23f9.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(preserve_reservations_frame s en bs tx msg fence first eq_refl)as Enter.
destruct(deploy_post input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr (created_key_keep s en bs tx msg fence first ca Enter Created)
(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az & Post & Move).
pose proof(deploy_indexed input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr (created_key_keep s en bs tx msg fence first ca Enter Created)
(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(indexed_transfer_tables_same_data s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ev.
refine(conj Fr(conj Az(conj(indexed_transfer_tables_same_data z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj (eq_trans Jz J)Floor)))))).
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(readable_key_regions bs tx msg fence first s q sender _ Key).
intros X R;destruct(Move X(Enter X R))as(Y & Ry & Keep).
exists Y;exact(conj(preserve_reservations_frame z q _ _ _ _ _ eq_refl Y Ry)Keep).
Qed.

Lemma gas_index (d s t:S) ev:
deploy_index d s ->active_child s ev ->gas_step s t ev ->gas_locals s t ->deploy_index d t.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & child & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) Act (G & D & B & W) Names.
unfold active_child in Act,Ev;rewrite Act in Ev;injection Ev as <-.
assert(Outer:outer_frame s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(outer_effect s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(created_key_regions s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first s t
(conj Act Ix)(proj1(proj2(proj2 Outer))) ltac:(rewrite G;reflexivity) D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold has_word;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _(conj _(conj _ J))))))).
+ unfold active_child;rewrite G;exact Act.
+ rewrite G;exact Sp.
+ unfold has_word;rewrite Names by(right;reflexivity);exact Sender.
+ exact(readable_key_regions bs tx msg fence first s t sender Pass Key).

+ pose proof(proj1 I)as(hp & old & fresh & warm & Ptr & Align & Lim & _).
destruct I as(R & Reads & Fields & Links).
refine(indexed_table_heap_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold heap_ptr_at;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply (proj2(proj2(proj2 Outer)));left.
assert(H:w2n heap_limit<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
Qed.
End Qz2ee1.

Module Qz2ee2.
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
Import Qz4f5 Qz220d Qz229a Qz182f Qz24c6 Qz22f6 Qz3 Qz1 Qz44f Qz23 Qz12bc Qz24eb Qz18 Qz186f Qz2c Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz8f2.
Import Qz24fe.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Import alignment.

Import Qz2433 Qz12ab Qz2ee1 Qz55 Qz23f9 Qz2e66 Qz24fe Qz1010 Qz2ef Qz22eb Qz8b1 Qz24eb Qzde Qzdf7.
Theorem indexed_alive_post input ctxt s0 k(en z:state 64 HostMemory.HostMemory) ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n(block_key_address bs) ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first key ->has_word en(strlit "addr")key ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At0 U P Run Low Floor Order Ix Created Ka Tables.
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

lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> Out.
assert(Ez:state_frame z=state_frame last)by(rewrite <-Out;reflexivity).
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.

pose proof(reached_trans _ _ _ _ _ _ At0 At)as Site.
pose proof(lookup_indexes_frame en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep en x bs tx msg fence first key (preserve_reservations_frame en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(created_key_reads x bs tx msg fence first key Cx(proj2(proj2 Index)))as(Tx & Bl).
assert(Arg:has_word x(strlit "addr")key)by reflexivity.
destruct(resident_indexed_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first key
D Site U P ltac:(lia) (indexed_transfer_tables_same_data en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)
Floor Arg Tx Bl B)as(Post & _).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
exact(indexed_transfer_tables_same_data last z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals Ez)(f_equal memaddrs Ez)(f_equal be Ez)
(indexed_transfer_tables_same_data y last _ _ _ _ _ _ _ _ _ _ _ _ Data Dom Byte Post)).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma alive_index input ctxt s0 k lower (d s z:S) b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->deploy_index d s ->
Qz81.entry_call s(strlit "is_account_alive")Qz23f9.warm_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
deploy_index d (set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) (vs & Args & Look & _) Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz23f9.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
destruct(created_alive_post input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post & Pass & Scratch).
pose proof(created_key_keep en z bs tx msg fence first ca Pass
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(lookup_indexes_frame z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(created_key_keep z q bs tx msg fence first ca(preserve_reservations_frame z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order(conj Fr(conj _(conj (Scratch sp Sp)(conj Low(conj _(conj _(conj _ J)))))))))))).
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(active_child z ev);unfold active_child.
rewrite(is_account_alive_frame_keys en z _ (proj1 M) Run _ (or_introl eq_refl));exact Ev.
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(readable_key_regions bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(preserve_reservations_frame z q _ _ _ _ _ eq_refl X(Pass X(preserve_reservations_frame s en _ _ _ _ _ eq_refl X R))).
- refine(indexed_transfer_tables_same_data z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl _).
exact(indexed_alive_post input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created)Addr
(indexed_transfer_tables_same_data s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I)).
Qed.
End Qz2ee2.

Module Qz2ee3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2406 Qz23f9 Qz2407 Qz2e6f Qz8b1 Qz18 Qz2c Qz11fd Qz31e Qz11fb Qz5 Qz1010.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.

Import Qz23fa Qz2ebf Qz1c1f Qz81 Qze3 Qzfc Qz1b3c Qz1b57 Qz1623 Qze0.
Import Qz2ec7 Qz2ec5 Qz2ec6 Qz1a9 Qz1e Qz186f Qz5d5 Qz2ac.
Import Qz2ec8 Qz2ee2 Qz2ee1 Qz2ee0 Qz2437 Qzd54.
Theorem nonce_path_indexed input ctxt s0 k lower (a u en t:S) branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body en ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped en ->reached gc_body en branch t ->(branch=gc_col \/branch=gc_rest2) ->
(forall w s,reached gc_body en gc_rest1 w ->evaluate(warm_call,w)=(None,s) ->deploy_index a s) ->
indexed_sender t.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(nonce_branch_path en t branch (proj1 M) At Arms)as(w & Enter & Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite warm_shape,alive_shape in E,Path.
destruct(Qz1b57.path_seq _ _ _ _ _ _ Path eq_refl)as(s & Warm & Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(mapped_preserved _ _ _ _ Warm Mw)as Ms.
destruct(nonce_bind _ _ _ _ _ _ _ Tail)as(b & ls & rt & v & z & Call & Body & Sh & Ty & Rest).
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(alive_index input ctxt s0 k lower a s z b ls rt v D U P
(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in *.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Body Ms).
pose proof Post as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
_ & _ & _ & _ & _ & _ & Active & _).
destruct(nonce_after_alive ev q t Mq Active Rest)as(x & Reach & Gas & Names & PathX).
pose proof(gas_index a q x ev Post Active Gas Names)as X.
unfold deploy_site in PathX,Reach.
destruct(nonce_bind _ _ _ _ _ _ _ PathX)as(p & l & ty & val & last & Inp & Check & Shape & Ty2 & End).
pose proof(Qz1b57.path_at _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(deploy_index_pass input ctxt s0 k lower a x last p l ty val D U P
(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach) X Inp Check ltac:(lia) _).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After (proj1 journal_globals_fixed)).
Qed.
End Qz2ee3.

Module Qz2ee4.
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
Import Qz250f Qz2508.
Import Qz1f3e Qz206a BBCopy Qz2078 Qz1959 Qz22eb Qzcb8 Qz1f4d Qz1fbc Qzf3 Qzd4 Qz1c1f Qz2ee0 Qz2ecd Qz1c2a Qz1f0 Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz23 Qz12bc Qz1454 Qzf46 Qz8ad Qzf Qz18 Qz1da Qz46f Qz19fb Qz2ac Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz54 Qz1fcd Qz1f7 Qz60b Qze3 Qz5 Qz2d05 Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2e92 Qz2e93 Qz2eb3 Qz2eb5 Qz2ed7.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition handler_sites98 (d:bool)(e:RunState):=
(forall en,reached(creation_handler d)e gc_body en ->
forall s,reached gc_body en gc_col s ->indexed_sender s) /\
(forall u2,reached(creation_handler d)e gc_rest2 u2 ->
indexed_sender u2 /\
forall w last ex,tail_active u2 ->reached gc_rest2 u2 sc_call w ->evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->indexed_start w).

Definition selected_creation98(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,launch_success_create a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first x ev /\
gas_cell a ev 168=gas_cell a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->handler_sites98 d e.

Lemma selections_of_index start lower:mapped start ->selected_creation98 start lower ->selected_creation97 start lower.
Proof.
intros M S98 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S98 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G & T);split.
- intros en V s Hit.
exact(indexed_sender_commits s true (path_mapped _ _ _ _ Me (reached_trans _ _ _ _ _ _ V Hit))(G en V s Hit)).
- intros h V;destruct(T h V)as(I & Rest).
exact(conj(indexed_sender_commits h false (path_mapped _ _ _ _ Me V)I)Rest).
Qed.
End Qz2ee4.

Module Qz2ee5.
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
Import Qz250f Qz2508.
Import Qz1f3e Qz206a BBCopy Qz2078 Qz1959 Qz23f9 Qz22eb Qzcb8 Qz1f4d Qz1fbc Qzf3 Qzd4 Qz1c1f Qz2ee1 Qz2ee3 Qz2ee0 Qz2ec0 Qz2ecd Qz1c2a Qz1f0 Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz23 Qz12bc Qz1454 Qzf46 Qz8ad Qzf Qz18 Qz1da Qz46f Qz19fb Qz2ac Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz54 Qz1fcd Qz1f7 Qz60b Qze3 Qz5 Qz2d05 Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2e92 Qz2e93 Qz2eb3 Qz2eb5 Qz2ee4.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition handler_sites99 (a:RunState)(d:bool)(e:RunState):=
(forall en,reached(creation_handler d)e gc_body en ->
forall w s,reached gc_body en gc_rest1 w ->evaluate(warm_call,w)=(None,s) ->deploy_index a s) /\
(forall u2,reached(creation_handler d)e gc_rest2 u2 ->
forall w last ex,tail_active u2 ->reached gc_rest2 u2 sc_call w ->evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->indexed_start w).

Definition selected_creation99(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,launch_success_create a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first x ev /\
gas_cell a ev 168=gas_cell a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->handler_sites99 a d e.

Lemma selections_of_warm input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
selected_creation99 start lower ->selected_creation98 start lower.
Proof.
intros D start M U P S99 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S99 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G & T).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Get:forall en branch t,reached(creation_handler d)e gc_body en ->
reached gc_body en branch t ->(branch=gc_col \/branch=gc_rest2) ->indexed_sender t).
{ intros en branch t V R Arms.
exact(nonce_path_indexed input ctxt s0 k lower a u en t branch D U P Site
(reached_trans _ _ _ _ _ _ Handler V) Body Low (path_mapped _ _ _ _ Me V) R Arms (G en V)). }
split.
- intros en V s Hit;exact(Get en _ _ V Hit (or_introl eq_refl)).
- intros h V;split;[|exact(T h V)].
destruct(handler_nonce_origin d e h (proj1 Me)V)as(en & AtG & Hit).
exact(Get en _ _ AtG Hit (or_intror eq_refl)).
Qed.
End Qz2ee5.

Module Qz2ee6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz23f9 Qz229a Qzd4 Qzef0 Qz3 Qz1 Qz2e6d Qz16fc Qz4a Qzde Qz12bc Qz24eb Qz18 Qz3d2 Qz54 Qz55 Qzed2 Qzeff Qzefe Qze99 Qze97 Qz5 Qz670 Qz12ab Qzc08 Qzf79 Qz6a5 Qz159 Qz129f Qzd60 Qz129d Qz8c5 Qzeed Qzebc.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Lemma indexed_warm_fields {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record s tx ->(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->gas_cell s msg 152=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32 /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
transaction_fields_after_record t tx /\(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
Proof.
intros Tables Order Links Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_ & Cell) & _);change(gas_cell s msg 152=Word(table_address r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(reusable_set_segment s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,message_table_regions bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->gas_cell t base off=gas_cell s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold gas_cell.
apply(W base len _ L Le End (proj1(apart_as_segments _ _)Away base len Own));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L & Le & End).
unfold gas_cell;apply(W _ _ _ L Le End (proj1(apart_as_segments _ _)Away _ _ Own)).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(reusable_set_high s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(transaction_field_floor_frame s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec Member (cap & q & P & Slot & Row).
unfold heap_ptr_at in P,H;rewrite H in P;injection P as <-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(widen_truncate_row t hp stop q (proj1 Span)).
apply(truncate_row_segments s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(row_binding_member s tx tx_rows fresh spec Tx Member)as(p & actual & z & Eq & ((_ & Sc) & _ & _)).
assert(I:List.In actual(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));congruence).
subst actual;rename I into Iq;clear Eq.
assert(Ne:table_address r<>table_address q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2 (map table_address(old++fresh))(map table_address siblings)(table_address r) ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(L & N & End).
exact(W b len a L N End (proj1(apart_as_segments _ _)(proj2 Group r q Ir (in_or_app _ _ _(or_introl Iq)) Ne)b len Seg)C).
}
intros spec I;exact(Keep spec I(Links spec I)).
Qed.

Theorem creation_warm_indexed {F}(s t:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first ca:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(warm_call,s)=(None,t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Link Tr K Created I Tables Run.
destruct(proj1 I)as(hp & old & fresh & warm & Ptr & _).
destruct(Tr hp Ptr)as(r & Slot & Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
destruct(creation_setter_view s t ev (table_address r) ca M K Ev (conj D(eq_trans Link Slot)) Run)
as(en & fin & rv & Entry & Exit & Names & Tab & Key & V & SetCall).
pose proof(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm & Cache & Idx).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en msg 152=Word(table_address r))by(rewrite(f_equal(fun x=>gas_cell x msg 152)Entry:gas_cell en msg 152=gas_cell s msg 152);exact Slot).
assert(H:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
pose proof(truncate_row_data s en hp r (f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry) Row)as Re.
destruct(indexed_transfer_tables_same_data s en _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals Entry)(f_equal memaddrs Entry)(f_equal be Entry)Tables)as(_ & _ & TF & Links).
destruct(indexed_warm_fields en fin bs pl rows n bo arr tx log builder msg fence first (table_address r) ca (n2w 1) rv
Rm TF Links SlotE Me Tab Key V SetCall)as(_ & _ & Tfin & Lfin).
destruct(creation_warm_lookup s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run)
as(_ & _ & It & _).
destruct(lookup_indexes_frame t fin _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Exit)It)as(Rf & _ & Read).
exact(indexed_transfer_tables_same_data fin t bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Exit)(f_equal memaddrs Exit)(f_equal be Exit)(conj Rf(conj Read(conj Tfin Lfin)))).
Qed.
End Qz2ee6.

Module Qz2ee7.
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
Import Qz2ef Qz23f9 Qz229a Qz182f Qzd4 Qz3 Qz1 Qz1c1f Qz2e6b Qz2500 Qz2e6d Qz2e6e Qz16fc Qz44f Qzd7b Qzde Qzfc Qz8b1 Qz12bc Qz24eb Qz1f22 Qz18 Qz2ac Qz24f9 Qz3d2 Qz11fd Qz81 Qz54 Qz6f5 Qz11fb Qz5 Qz1010 Qz8f2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Import Qzdf7 Qz22eb.
Import Qz2e6f Qz2ec6 Qz1c23.
Import Qz2ee6 Qz2ee1 Qz12ab.
Definition creation_index_entry (a s:S) ev:=exists bs pl rows n bo arr tx log builder msg fence first ca,
frame_record ev /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
gas_cell s ev 168=gas_cell s msg 152 /\linked_slot s msg 152 /\
has_word s(strlit "contract_address")ca /\created_key s bs tx msg fence first ca /\
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
has_word s(strlit "sender_address")sender /\readable_key bs tx msg fence first s sender /\
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).

Lemma warmed_index (a s t:S) ev:mapped s ->creation_index_entry a s ev ->
evaluate(warm_call,s)=(None,t) ->deploy_index a t.
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Fr & Ev & Link & Tr & K & Key & I & Floor & Order & sp & sender & Sp & Low & Name & Read & Fields & J) Run.
destruct(creation_warm_lookup s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names & KeyT & It & Move).
destruct(creation_setter_view s t ev (load_table(memory s)ev 168) ca M K Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Run)
as(en & fin & rv & Entry & Exit & _ & _ & _ & _ & Call).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
pose proof(creation_warm_indexed s t ev bs pl rows n bo arr tx log builder msg fence first ca
M Fr Ev Link Tr K Key I Fields Run)as Post.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _
(conj (readable_key_regions bs tx msg fence first s t sender Move Read)(conj Post J)))))))))))).
- unfold has_word;rewrite Names;exact K.
- unfold active_child;rewrite(f_equal globals Exit:globals t=globals fin),
(htab_set_frame_keys en fin _ (proj1 Me) Call _ (or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin),
(htab_set_frame_keys en fin _ (proj1 Me) Call (strlit "scratch_ptr") ltac:(unfold frame_keys;cbn[List.map List.In];tauto)),
(f_equal globals Entry:globals en=globals s);exact Sp.
- unfold has_word;rewrite Names;exact Name.
Qed.
End Qz2ee7.

Module Qz2ee8.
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
Import Qz250f Qz2508.
Import Qz1f3e Qz206a BBCopy Qz2078 Qz1959 Qz23f9 Qz22eb Qzcb8 Qz1f4d Qz1fbc Qzf3 Qzd4 Qz1c1f Qz2ee1 Qz2ee3 Qz2ee0 Qz2ec0 Qz2ecd Qz1c2a Qz1f0 Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz23 Qz12bc Qz1454 Qzf46 Qz8ad Qzf Qz18 Qz1da Qz46f Qz19fb Qz2ac Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz54 Qz1fcd Qz1f7 Qz60b Qze3 Qz5 Qz2d05 Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2e92 Qz2e93 Qz2eb3 Qz2eb5 Qz2ee4.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qz2ee5 Qz2ee7.
Definition handler_sites100 (a:RunState)(d:bool)(e:RunState):=
(forall en,reached(creation_handler d)e gc_body en ->
forall w,reached gc_body en gc_rest1 w ->exists child,creation_index_entry a w child) /\
(forall u2,reached(creation_handler d)e gc_rest2 u2 ->
forall w last ex,tail_active u2 ->reached gc_rest2 u2 sc_call w ->evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->indexed_start w).

Definition selected_creation100(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,launch_success_create a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first x ev /\
gas_cell a ev 168=gas_cell a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->handler_sites100 a d e.

Lemma selected_before_warm start lower:mapped start ->selected_creation100 start lower ->selected_creation99 start lower.
Proof.
intros M S100 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G & T).
split;[|exact T].
intros en V w s R Warm.
destruct(G en V w R)as(child & Ready).
exact(warmed_index a w s child (path_mapped _ _ _ _ Me (reached_trans _ _ _ _ _ _ V R))Ready Warm).
Qed.
End Qz2ee8.

Module Qz2ee9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz2ef Qz238f Qz252a Qz22eb Qz182f Qz1623 Qzd4 Qz3 Qz1c1f Qz2e84 Qz2eb9 Qz2eba Qz2e6e Qz44f Qz1a9 Qz4a Qz2c2 Qzde Qz8b1 Qz12bc Qz24eb Qz18 Qz186f Qzdf7 Qz2ac Qz2e7a Qz2e7e Qz24f9 Qz2e79 Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz68.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import Qz1 Qz1c5a Qz19d2 Qz23a3 Qz2e82 Qz229a Qz2e6f Qz16fc.
Import Qz2ee7 Qz24fa Qz2434 Qz12ab Qz12a0 Qzddd Qz159 Qz55.
Definition named_indexed_sender (a h:S) ev bs tx msg fence first:=exists pl rows n bo arr log builder sp,
frame_record ev /\active_child h ev /\empty_word h /\
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first h ev /\
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\w2n sp<=w2n ev /\
gas_cell h ev 168=gas_cell h msg 152 /\
indexed_transfer_tables h bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).

Theorem index_from_sender input ctxt s0 k lower(a u h w:S) ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped h ->named_indexed_sender a h ev bs tx msg fence first ->reached gc_body h gc_rest1 w ->
creation_warm_row w ev /\
(forall ca,has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->
linked_slot h msg 152 ->creation_index_entry a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & LoSp & Le & Link & Tables & J) Rw.
destruct(warming_origin h w M Rw)as(x & p & ls & rt & rv & z & Path & Enter & Body & Frame & LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity) D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
assert(Phase:readable_phase true x tx addr).
{ destruct(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Ix))(band_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(lookup_indexes_frame x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:readable_key bs tx msg fence first c addr).
{ refine(readable_key_regions bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(preserve_reservations_frame x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(creator_getter_cells input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move & Post & Cells & Linked).
pose proof(lookup_indexes_frame z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:gas_cell w ev 168=gas_cell w msg 152).
{ split;[exact(creation_runtime_row w ev bs pl rows n bo arr tx log builder msg fence first (proj1 Iw) W)|].
intros ca Ca Created Init.
assert(Tr:linked_slot w msg 152).
{ apply(warm_link_data z w msg Frame);apply Linked;apply(warm_link_data x c msg eq_refl).
refine(warm_link_below h x bs pl rows n bo arr tx log builder msg fence first hp (proj1 Idx)(proj1 Ix) Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(get_account_frame_keys c z _ (proj1 Mc)Body _ (or_introl eq_refl)).
change(active_child x ev);unfold active_child;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path warming_head warming_clear warming_closed gc_body warming_spine h w gc_rest1 (proj1 M) Rw eq_refl)as Route.
unfold has_word;rewrite(caller_path_keeps (strlit "contract_address") _ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(created_key_keep z w bs tx msg fence first ca(preserve_reservations_frame z w _ _ _ _ _ Frame)
(created_key_keep c z bs tx msg fence first ca Move
(created_key_keep x c bs tx msg fence first ca(preserve_reservations_frame x c _ _ _ _ _ eq_refl)
(created_key_regions h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+ rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(get_account_returns_scratch c z sp rv (path_mapped _ _ _ _ M Child) Spx Body).
+ split;[exact LoSp|]. split;[|split;[|split;[|exact J]]].
* unfold has_word;rewrite LocalSender;exact KeyAt.
* refine(readable_key_regions bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(preserve_reservations_frame z w _ _ _ _ _ Frame X(Move X R)).
* assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(heap_ptr_at x hp);unfold heap_ptr_at;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia. }
destruct Tables as(Rm & Reads & Fields & Links).
pose proof(indexed_table_heap_frame h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(indexed_transfer_tables_same_data z w _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame) _).
destruct Kc as[Sep|Contract].
-- exact(indexed_getter_separated input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(creation_account input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Contract Floor Body ltac:(lia))). }
change(gas_cell(state_frame w)ev 168=gas_cell(state_frame w)msg 152);rewrite Frame.
change(gas_cell z ev 168=gas_cell z msg 152);rewrite(Cells 152 ltac:(lia)).
change(gas_cell z ev 168=gas_cell x msg 152).
assert(MsgX:gas_cell x msg 152=gas_cell h msg 152).
{ unfold gas_cell;apply Writes;left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G & _ & _ & Keep).
transitivity(gas_cell x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo & Roof & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
exact(readable_account_high input ctxt s0 k c z rv (ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into (proj1 Ic) addr (readable_frame true x c tx addr eq_refl Phase) Addr Spx ltac:(lia) ltac:(lia) U P Body ltac:(lia)).
- unfold gas_cell;apply Keep;intros i In E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in In;lia.
Qed.
End Qz2ee9.

Module Qz2eea.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2375 Qz3 Qz2e81 Qz1c1f Qz2e8b Qz1 Qz229a Qz2389 Qz2eb8 Qz1cf9 Qz2ebb Qzd4 Qz54 Qz2eb6 Qz2ebc Qz2e85 Qz2ebd Qz2e8a Qz44f Qz1a9 Qzde Qz41a Qz1c1d Qz1bee Qz18 Qzdf7 Qz24f9 Qz5d5 Qz81 Qz479 Qz55 Qze3 Qz5 Qz1e Qz2eb5.
Import Qz2e82.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz2ee9 Qz129f Qz129d Qz8c5 Qz12bc.
Lemma handler_sender_indexed input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall en,reached(creation_handler d)e gc_body en ->transaction_fields_after_record en tx /\
forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
preserves_phrase(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\
forall en,reached(creation_handler d)e gc_body en ->sender_source en /\
(gas_cell e ev 168=gas_cell e msg 152 ->named_indexed_sender a en ev bs tx msg fence first) /\
warm_link e en msg /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Journal Fields.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(pair_prefix_light start e ev rec d C Root M Fr Gap Scratch _).
intros -> site args Here.
refine(readable_inv_anch input ctxt s0 k lower a u e e ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I & (Idx & Target) & _).
exact(creation_runtime start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(generic_entry_prefix d e en (proj1 M) At)as(pre & Run & Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(sender_scan_prefix e ev rec bs pl rows n bo arr tx log msg fence first builder start d early
C Root M Floor Fr Gap Scratch _ e None prior (reached_root _ _) Seed RunCut Logic.I).
intros -> site args Here.
exact(creation_getter_scan input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
pose proof(Scan false pre Run)as Post.
destruct Post as(I & Live & Slot & Msg & Links).
pose proof(rjbL_data e pre en ev rec(f_equal (@memory_globals HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev & _ & Emp & _).
pose proof(sender_live_frame ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+ exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+ split.
2:{ split;[exact(fun H=>warm_link_data pre en msg Frame (Links H))|]. refine(allocated_contract_address e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))). }
intros Link.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & LoSp & Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
split.
2:{ destruct(Fields en At)as(F & L).
exact(conj(conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj F L)))Journal). }
change(gas_cell(state_frame en)ev 168=gas_cell(state_frame en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End Qz2eea.

Module Qz2eeb.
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
Import Qz23b8 Qz2375 Qz2891 Qz23b0 Qz23b2 Qz23b1 Qz2389 Qz1af7 Qz1ac0 Qzd4 Qz3 Qz2e7f Qz2e80 Qz2e87 Qz2e85 Qz2e88 Qz1197 Qz44f Qzde Qz41a Qz1c1d Qz1bee Qz1b27 Qz18 Qze6a Qz2ac Qz2e7a Qz31e Qz81 Qz479 Qz55 Qz5 Qz4a Qz1386 Qz2e89 Qz1e Qz159 Qz4f.
Import Qz2e82.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz2e8a Qz2edd Qz2416 Qz12ab Qzdde Qz12a0 Qzddd Qz2e79.
Section Scan.
Context (e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).

Definition indexed_scan builder (x:S):=rjbL e ev rec x /\(sender_live ev bs pl rows n bo arr tx log msg fence first builder x /\
gas_cell x ev 168=gas_cell e ev 168 /\gas_cell x msg 152=gas_cell e msg 152 /\warm_link e x msg) /\
indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first.
Lemma indexed_cells builder (x z:S):
indexed_scan builder x ->rjbL e ev rec z ->creation_cells x z ev ->gas_cell z ev 168=gas_cell x ev 168 ->indexed_scan builder z.
Proof.
intros (Ix & L & R & Reads & Fields & Links) Iz C W.
pose proof(cells_scan e ev rec bs pl rows n bo arr tx log msg fence first builder x z (conj Ix L) Iz C W)as Post.
refine(conj Iz(conj(proj2 Post)_)).
pose proof R as(hp & old & fresh & warm & Ptr & Align & Lim & _).
destruct C as((D & B & G & Keep) & _).
refine(indexed_table_heap_frame x z bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr| |exact Align|lia| | |exact D|exact B|].
- unfold heap_ptr_at;rewrite G by(unfold table_global_keys;cbn[List.map List.In];tauto);exact Ptr.
- apply G;unfold table_global_keys;cbn[List.map List.In];tauto.
- apply G;unfold table_global_keys;cbn[List.map List.In];tauto.
- intros a Lo;apply Keep;left;change(w2n hp<=scratchStart)in Lim;lia.
Qed.
Lemma indexed_pair_rule builder second early:
mapped e ->keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->w2n sponge_frontier<=w2n bs ->frame_record ev ->w2n rec+104<=w2n ev ->
pair_rule(creation_cut early second)e(indexed_scan builder).
Proof.
intros M Layout Floor Fe Gap.
apply pair_from_output;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(heap_next hp size)).
{ destruct (proj1 I) as(_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(heap_next hp size)).
{ destruct I as(Ix & (Live & A & B0 & Link) & R & Reads & Fields & Links).
assert(Window:window_output x z hp (heap_next hp size) bs (n2w scratchStart)).
{ destruct Out as[Old New Al Span Glob Dom Byte Keep High].
constructor;try assumption.
- intros name In;apply Glob;unfold window_keys in In;cbn[List.map List.In]in In.
repeat destruct In as[<-|In];try discriminate;contradiction.
- intros q Lo End;apply Keep;lia.
}
destruct(window_linked_rows x z bs pl rows n bo arr tx log builder msg fence first hp _ _ R Window Fields Links)as(Tf & Tl).
pose proof(sender_live_fresh ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Final.
refine(conj(fresh_output_light x z e ev rec hp _ Fe Gap Out Ix)
(conj (conj Final _) (conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj Tf Tl))))).
destruct(proj1(proj1 Live))as(h & old & fresh & warm & H & _ & _ & BT & TF & FM & Top & Fit & _).
pose proof(heap_fold x hp h P H)as ->.
refine(conj(eq_trans _ A)(conj(eq_trans _ B0)_)).
3:{ intros Init.
pose proof(sender_live_fresh ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Post.
refine(warm_link_below x z bs pl rows n bo arr tx log builder msg fence first hp (proj1(proj1 Live))(proj1(proj1 Post)) P
(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out) _ (Link Init)).
intros q L U;apply(fresh_low _ _ _ _ Out);lia. }
all: unfold gas_cell.
- apply(fresh_high _ _ _ _ Out);destruct Fe as(L & Roof & _).
change(w2n ev+280<=2965299200)in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);exact(N.le_trans _ _ _ L(N.le_add_r _ _)).
- apply(fresh_low _ _ _ _ Out);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(creation_scratch e en second _ M Layout (cut_discard_origin early second e en f args Visit))as ScratchE.
destruct(writer_destination en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(entry:=set_locals ls(dec_clock en))in *.
refine(writer_fresh x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:heap_ptr_at entry(heap_next hp size)).
{ change(heap_ptr_at en(heap_next hp size));unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(salt_cells entry z hp val (proj1 Me) Dest _ Run).
change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
change(w2n heap_limit)with scratchStart in Cap;lia.
- exact(create_output_frame entry z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
- exact(create2_output_frame entry z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
Qed.
Theorem indexed_scan_prefix builder (start:S) (second early:bool):
panSem.code start=guest_table ->
reached Qz1e.entry_call start(function_body(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->
w2n sponge_frontier<=w2n bs ->frame_record ev ->w2n rec+104<=w2n ev ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
(second=false ->forall site args,calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix second)e(indexed_scan builder)site(strlit "get_account")args) ->
preserves_phrase(creation_cut early second)e(indexed_scan builder)(creation_cut early second).
Proof.
intros Cs Root M Floor Fe Gap Layout Writers.
pose proof(indexed_pair_rule builder second early M Layout Floor Fe Gap)as Pair.
set(o:=e).
set(Q:=indexed_scan builder).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E D B I;apply(indexed_cells builder x z I);[exact(rjbL_data o x z ev rec E(proj1 I))|split;[exact(outer_data x z ev E D B)|unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x)]|unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x)]).

assert(CheckCut:checked_extra_effects(sender_pair second 2)(effect_function(sender_boundary second)5)(creation_cut early second)=true)
by(destruct early,second;vm_compute;reflexivity).
enough(Scan:forall depth q,checked_extra_effects(sender_pair second depth)(effect_function(sender_boundary second)5)q=true ->
preserves_phrase(creation_cut early second)e Q q)by exact(Scan _ _ CheckCut).
intros depth;induction depth using lt_wf_ind.
intros stmt Check.
refine(checked_extra_effects_sound (creation_cut early second) e Q T _(checked_function_invocation _ _ Q T (sender_boundary second) _ M 5)M (sender_pair second depth) _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix & Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ga].
2:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
destruct(sender_cut_origin e early second site x _ _ At Here)as(w & V & Hw).
exact(Writers Off w args Hw x p ls rt r0 z V (conj Ix Len) Enter Body Fl). }
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(sender_cut_origin e early second site x _ _ At Here)as(orig & Ro & Co).
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Root Ro Co)as(w & V & Hw).
refine(indexed_cells builder x z (conj Ix Len) (light_extend start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl) _ _).
2:exact(proj2(expand_warming_cells start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)).
exact(expand_cells start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl). }
unfold initial_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+ exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At (conj Ix Len) Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
refine(indexed_cells builder x z (conj Ix Len)(conj Bz0(conj Bz Az)) _ _).
* exact(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
* exact(proj2(warming_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+ apply bool_decide_spec in Pop;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
refine(indexed_cells builder x z (conj Ix Len)(conj Bz0(conj Bz Az)) _ _).
* exact(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
* exact(proj2(warming_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros q Sp.
destruct(sender_pair_inv _ _ _ Sp)as(fuel & k & size & f & args & tail & E & -> & Fill & Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End Scan.
End Qz2eeb.

Module Qz2eec.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2375 Qz22eb Qzd4 Qz3 Qz2e81 Qz2e84 Qz2e85 Qz2e86 Qz2e8a Qze05 Qz44f Qz1a9 Qz4a Qzde Qz1c1d Qz1bee Qz1f22 Qz18 Qzdf7 Qz2ac Qz24f9 Qz5d5 Qz31e Qz81 Qz479 Qze3 Qz5 Qz1cf9 Qz1e Qz173.
Import Qz2e82.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz2e8b Qz2eeb Qz12ab Qz2434 Qz24fa.
Lemma indexed_getter_scan input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(function_body guestFn_op_create)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix false)e(indexed_scan e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At (Ix & Live & Tables) Enter Body Fl.
pose proof(creation_getter_scan input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args
D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At (conj Ix Live) Enter Body Fl)as(Iz & Post).
refine(conj Iz(conj Post _)).
destruct Seed as(Ie & (Idx & Target) & _).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(cut_invocation_anchor a u e x z create_mark (function_body guestFn_op_create) site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time & Rp).
destruct(creation_sender_key start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key & Addr & Key & Phase).
destruct Enter as(vs & _ & L & _);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(indexed_transfer_tables_same_data x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)as Tc.
destruct Key as[Sep|Created].
- exact(indexed_getter_separated input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Tc Addr Sep Floor Body Time).
- exact(proj1(creation_account input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Tc Addr Created Floor Body Time)).
Qed.
End Qz2eec.

Module Qz2eed.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2375 Qz3 Qz2e81 Qz1c1f Qz2e8b Qz1 Qz229a Qz2389 Qz2eb8 Qz1cf9 Qz2ebb Qzd4 Qz54 Qz2eb6 Qz2ebc Qz2e85 Qz2ebd Qz2e8a Qz44f Qz1a9 Qzde Qz41a Qz1c1d Qz1bee Qz18 Qzdf7 Qz24f9 Qz5d5 Qz81 Qz479 Qz55 Qze3 Qz5 Qz1e Qz2eb5.
Import Qz2e82.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz2ee9 Qz129f Qz129d Qz8c5 Qz12bc.
Import Qz2eeb Qz2eec Qz12ab.
Lemma handler_indexed_fields input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
transaction_fields_after_record e tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field e tx spec) ->
forall en,reached(creation_handler d)e gc_body en ->transaction_fields_after_record en tx /\
forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Fields Links en At.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
destruct(generic_entry_prefix d e en (proj1 M) At)as(pre & Run & Frame).
pose proof(proj1(proj2 Seed))as(Ix & _).
assert(Initial:indexed_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj(proj1 Seed)(conj(proj2 Seed)(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))). }
assert(Post:indexed_scan e ev rec bs pl rows n bo arr tx log msg fence first builder pre).
{ refine(indexed_scan_prefix e ev rec bs pl rows n bo arr tx log msg fence first builder start d false
C Root M Floor Fr Gap Scratch _ e None pre (reached_root _ _) Initial Run Logic.I).
intros -> site args Here.
exact(indexed_getter_scan input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
exact(proj2(proj2(indexed_transfer_tables_same_data pre en bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame)(proj2(proj2 Post))))).
Qed.
End Qz2eed.

Module Qz2eee.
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
Import Qz2ef Qz21bc Qz23fa Qz23f9 Qz229a Qz2437 Qz2407 Qz22eb Qz182f Qzd54 Qz3 Qz1 Qz1c1f Qz2ed9 Qz2ec3 Qz2ee2 Qz2edf Qz2ee1 Qz2ebf Qz2ec8 Qz1b57 Qz1a9 Qz24eb Qz18 Qz186f Qz2c Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz12ab Qz1e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Local Opaque evaluate guest_table dispatcher guestAst.

Import extra.

Import ListNotations.

Lemma deploy_contract_pass input ctxt s0 k lower (d s z:S) b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->deploy_index d s ->
Qz81.entry_call s(strlit "account_deployable")Qz23f9.warm_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->
exists child,contract_index(set_var(strlit "deployable")val(set_locals(locals s)z))child.
Proof.
intros D start U P At M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) (vs & Args & Look & _) Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz23f9.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(preserve_reservations_frame s en bs tx msg fence first eq_refl)as Enter.
destruct(deploy_post input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr (created_key_keep s en bs tx msg fence first ca Enter Created)
(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az & Post & Move).
pose proof(deploy_indexed input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr (created_key_keep s en bs tx msg fence first ca Enter Created)
(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(indexed_transfer_tables_same_data s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
assert(MoveQ:Qz21bc.preserves_regions s q bs tx msg fence first).
{ intros X R;destruct(Move X(Enter X R))as(Y & Ry & Keep).
exists Y;exact(conj(preserve_reservations_frame z q _ _ _ _ _ eq_refl Y Ry)Keep). }
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(indexed_transfer_tables_same_data z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj (eq_trans Jz J)(conj Floor(conj _(created_key_regions s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(readable_key_regions bs tx msg fence first s q sender MoveQ Key).
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.

Theorem nonce_path_contract input ctxt s0 k lower (a u en t:S) branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body en ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped en ->reached gc_body en branch t ->(branch=gc_col \/branch=gc_rest2) ->
(forall w s,reached gc_body en gc_rest1 w ->evaluate(warm_call,w)=(None,s) ->deploy_index a s) ->
exists child,contract_index t child.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(nonce_branch_path en t branch (proj1 M) At Arms)as(w & Enter & Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite warm_shape,alive_shape in E,Path.
destruct(Qz1b57.path_seq _ _ _ _ _ _ Path eq_refl)as(s & Warm & Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(mapped_preserved _ _ _ _ Warm Mw)as Ms.
destruct(nonce_bind _ _ _ _ _ _ _ Tail)as(b & ls & rt & v & z & Call & Body & Sh & Ty & Rest).
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(alive_index input ctxt s0 k lower a s z b ls rt v D U P
(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in *.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Body Ms).
pose proof Post as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
_ & _ & _ & _ & _ & _ & Active & _).
destruct(nonce_after_alive ev q t Mq Active Rest)as(x & Reach & Gas & Names & PathX).
pose proof(gas_index a q x ev Post Active Gas Names)as X.
unfold deploy_site in PathX,Reach.
destruct(nonce_bind _ _ _ _ _ _ _ PathX)as(p & l & ty & val & last & Inp & Check & Shape & Ty2 & End).
pose proof(Qz1b57.path_at _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(deploy_contract_pass input ctxt s0 k lower a x last p l ty val D U P
(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach) X Inp Check ltac:(lia) _).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After (proj1 journal_globals_fixed)).
Qed.
End Qz2eee.

Module Qz2eef.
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
Import Qz229a Qz2437 Qz242a Qz2421 Qz22eb Qz182f Qzd54 Qz1 Qz1c1f Qz2ed9 Qz250d Qz250f Qz2502 Qz2eda Qz2edb Qz2ed8 Qz1c2a Qz188a Qz1a9 Qz23 Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1cf9 Qz1e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Theorem contract_start input ctxt s0 k lower (d u s w last:S) ev rec ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d gc_rest2 s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
contract_index s ev ->executing_stack_state s ev rec ->
reached gc_rest2 s sc_call w ->evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
indexed_start w.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Fault.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
destruct(start_error_tail s w last ex (proj1 M) Sc Fault)as(t & Run).
assert(Flow:create_flow(Some(Exception(strlit "EvmErr")ex)))by(right;now exists ex).
destruct(contract_nonce_arm s t ev _ M (proj1(proj1 Stack)) Flow Run)as(x & y & Path & Gas & Names & Body).
destruct(contract_gas_index s x ev I Gas Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender &
Fr & Act & T & Addr & Key & J & Floor & Ca & New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(nonce_run x y false sender _ Mx Addr Flow Body)as(en & fin & rv & after & Site & Init & Arg & Nonce & Out & Loc & Next & Tail).
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(prelude_frame_tables x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te & Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:readable_key bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(created_key_keep x en _ _ _ _ _ _ (preserve_reservations_frame x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(indexed_nonce_reserved input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf & Keep).
destruct(prelude_frame_tables fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(created_key_keep en fin _ _ _ _ _ _ Keep Ke))as(Ta & Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
refine(start_from_after s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender ex
M Sc Pa Tail Fr Stack _ Ta _ Floor _ _ Ka).
- destruct(executing_scratch_ptr s ev rec Stack)as(sp & Sp & _).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(nonce_keys_keep en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root (reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit (proj1 journal_globals_fixed));exact Je.
- unfold has_word;rewrite Loc;exact Ca.
- unfold has_word;rewrite Loc;exact Addr.
Qed.
End Qz2eef.

Module Qz2ef0.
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
Import Qz250f Qz2508.
Import Qz133c Qz207d Qz1f3e Qz207e BBCall Qz206a BBCopy Qz2078 Qz2008 Qz1959 Qz22eb Qz2e65 Qzcb8 Qz1f4d Qz1fbc Qzd4 Qz1c1f Qz2e7d Qz2ebe Qz2e82 Qz2ec0 Qz2ec8 Qz2ec5 Qz2ec9 Qz2ecb Qz2ecd Qz2ebd Qz2e6f Qz2ebb Qz2e6e Qz1f0 Qz450 Qz188a Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz23 Qz31b Qz189a Qz1aac Qz12bc Qz2d79 Qz2d0f Qz1be1 Qz1be2 Qz41a Qz1454 Qz24eb Qz1bee Qzf46 Qz8ad Qzf Qz18 Qz1da Qz46f Qz19fb Qz2ac Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz54 Qz55 Qz1fcd Qz1f7 Qz60b Qze3 Qz5 Qz2d78 Qz2d05 Qz2dfe Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2e92 Qz2e93 Qz2e98 Qz2e9a Qz2eb3 Qz2eb5 Qz2ed2 Qz2ed4 Qz2ed5 Qz207f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qz2ee8 Qz2eea Qz2ee9 Qz2ee7 Qz129f Qz129d Qz8c5 Qzf3 Qz1c2a Qz5f7 Qz127b Qz8b1.
Import Qz2eed Qz12ab.
Import Qz2ee1 Qz23f9 Qz2eee Qz2eef Qz2ec0 Qz1c1f.
Definition selected_creation103(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,launch_success_create a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first x ev /\
gas_cell a ev 168=gas_cell a msg 152 /\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\
transaction_fields_after_record a tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec).

Lemma selected_from_head_fields input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start lower ->selected_creation103 start lower ->selected_creation100 start lower.
Proof.
intros D start M U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.

destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Journal & Fields & Links).
pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Site)as(block & B & Floor).
fold a in Bs;rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(creation_active_slot a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
pose proof(consumer_arenas start x frame_loop lower M Base U P eq_refl
(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))Tx)as Arena.
assert(Pb:placed_frame_buffer a ev).
{ destruct Bx as(child & r & tail & root & stack & Stack & _ & _ & _ & _ & Placed & _).
pose proof(proj1(proj1 Stack))as Ev;pose proof(proj1(proj1 Ex))as Act.
change(active_child x ev)in Act;unfold active_child in Act,Ev;rewrite Act in Ev;injection Ev as <-;exact Placed. }
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(indexed_transfer_tables_same_data a e bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(handler_indexed_fields input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(handler_sender_indexed input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) Journal G)as(Prefix & Sender).
assert(Le:gas_cell e ev 168=gas_cell e msg 152).
{ change(gas_cell(state_frame e)ev 168=gas_cell(state_frame e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(creation_handler d)e gc_body en ->
forall w,reached gc_body en gc_rest1 w ->creation_index_entry a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src & Warm & Transport & ca & Arg & Owned).
destruct(index_from_sender input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(reached_trans _ _ _ _ _ _ Handler AtG) Body Low (path_mapped _ _ _ _ Me AtG) (Warm Le) Rw)as(_ & Make).
exact(Make ca Arg Owned (Transport(warm_link_data a e msg Ea Init))). }
split;[intros en V w R;exists ev;exact(Ready en V w R)|].
intros h V w last ex (child & r & Stack) Sc Fault.
destruct(handler_nonce_origin d e h (proj1 Me)V)as(en & AtG & Hit).
assert(Warm:forall b s,reached gc_body en gc_rest1 b ->evaluate(warm_call,b)=(None,s) ->deploy_index a s).
{ intros b s R RunW;exact(warmed_index a b s ev (path_mapped _ _ _ _ Me (reached_trans _ _ _ _ _ _ AtG R))
(Ready en AtG b R) RunW). }
destruct(nonce_path_contract input ctxt s0 k lower a u en h gc_rest2 D U P Site
(reached_trans _ _ _ _ _ _ Handler AtG) Body Low (path_mapped _ _ _ _ Me AtG) Hit (or_intror eq_refl) Warm)
as(actual & Contract).
pose proof Contract as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Active & _).
pose proof(proj1(proj1 Stack))as Ev;unfold active_child in Active,Ev;rewrite Active in Ev;injection Ev as <-.
exact(contract_start input ctxt s0 k lower a u h w last actual r ex D U P Site
(reached_trans _ _ _ _ _ _ Handler V) Body Low Contract Stack Sc Fault).
Qed.
End Qz2ef0.

Module Qz2ef1.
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
Import Qz250f Qz2508.
Import Qz133c Qz207d Qz1f3e Qz207e BBCall Qz206a BBCopy Qz2078 Qz2008 Qz1959 Qz22eb Qz2e65 Qzcb8 Qz1f4d Qz1fbc Qzd4 Qz1c1f Qz2e7d Qz2ebe Qz2e82 Qz2ec0 Qz2ec8 Qz2ec5 Qz2ec9 Qz2ecb Qz2ecd Qz2ebd Qz2e6f Qz2ebb Qz2e6e Qz1f0 Qz450 Qz188a Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz23 Qz31b Qz189a Qz1aac Qz12bc Qz2d79 Qz2d0f Qz1be1 Qz1be2 Qz41a Qz1454 Qz24eb Qz1bee Qzf46 Qz8ad Qzf Qz18 Qz1da Qz46f Qz19fb Qz2ac Qz5d5 Qz10 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz54 Qz55 Qz1fcd Qz1f7 Qz60b Qze3 Qz5 Qz2d78 Qz2d05 Qz2dfe Qz1fc3 Qz1fc6 Qz1e Qzc Qz1ff3 Qz208 Qz2e92 Qz2e93 Qz2e98 Qz2e9a Qz2eb3 Qz2eb5 Qz2ed2 Qz2ed4 Qz2ed5 Qz207f.
Import Qz2edc Qz2ee3 Qz2ee0 Qz2ef0 Qz2ed7 Qz2ee4 Qz2ee5 Qz2ee8.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qz2ee8 Qz2eea Qz2ee9 Qz2ee7 Qz129f Qz129d Qz8c5 Qzf3 Qz1c2a Qz5f7 Qz127b Qz8b1.
Import Qz2eed Qz12ab.
Import Qz2ee1 Qz23f9 Qz2eee Qz2eef Qz2ec0 Qz1c1f.
Definition all_creation97(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first x ev /\
gas_cell a ev 168=gas_cell a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->handler_sites96 d e.

Definition all_creation98(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first x ev /\
gas_cell a ev 168=gas_cell a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->handler_sites98 d e.

Lemma all_selections_of_index start lower:mapped start ->all_creation98 start lower ->all_creation97 start lower.
Proof.
intros M S98 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S98 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G & T);split.
- intros en V s Hit.
exact(indexed_sender_commits s true (path_mapped _ _ _ _ Me (reached_trans _ _ _ _ _ _ V Hit))(G en V s Hit)).
- intros h V;destruct(T h V)as(I & Rest).
exact(conj(indexed_sender_commits h false (path_mapped _ _ _ _ Me V)I)Rest).
Qed.

Definition all_creation99(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first x ev /\
gas_cell a ev 168=gas_cell a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->handler_sites99 a d e.

Lemma all_selections_of_warm input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
all_creation99 start lower ->all_creation98 start lower.
Proof.
intros D start M U P S99 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S99 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G & T).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Get:forall en branch t,reached(creation_handler d)e gc_body en ->
reached gc_body en branch t ->(branch=gc_col \/branch=gc_rest2) ->indexed_sender t).
{ intros en branch t V R Arms.
exact(nonce_path_indexed input ctxt s0 k lower a u en t branch D U P Site
(reached_trans _ _ _ _ _ _ Handler V) Body Low (path_mapped _ _ _ _ Me V) R Arms (G en V)). }
split.
- intros en V s Hit;exact(Get en _ _ V Hit (or_introl eq_refl)).
- intros h V;split;[|exact(T h V)].
destruct(handler_nonce_origin d e h (proj1 Me)V)as(en & AtG & Hit).
exact(Get en _ _ AtG Hit (or_intror eq_refl)).
Qed.

Definition all_creation100(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first x ev /\
gas_cell a ev 168=gas_cell a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->handler_sites100 a d e /\
forall h,reached(creation_handler d)e gc_rest2 h ->tail_active h ->
forall w last v,reached gc_rest2 h sc_call w ->evaluate(gc_rest2,h)=(Some(panSem.Return v),last) ->marked_launch h w.

Lemma all_selected_before_warm start lower:mapped start ->all_creation100 start lower ->all_creation99 start lower.
Proof.
intros M S100 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as((G & T) & _).
split;[|exact T].
intros en V w s R Warm.
destruct(G en V w R)as(child & Ready).
exact(warmed_index a w s child (path_mapped _ _ _ _ Me (reached_trans _ _ _ _ _ _ V R))Ready Warm).
Qed.

Definition all_creation103(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first /\
readable_target bs tx msg fence first x ev /\
gas_cell a ev 168=gas_cell a msg 152 /\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\
transaction_fields_after_record a tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec).

Lemma all_selected_from_head_fields input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start lower ->all_creation103 start lower ->all_creation100 start lower.
Proof.
intros D start M U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.

destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Journal & Fields & Links).
pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Site)as(block & B & Floor).
fold a in Bs;rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(creation_active_slot a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
pose proof(consumer_arenas start x frame_loop lower M Base U P eq_refl
(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))Tx)as Arena.
assert(Pb:placed_frame_buffer a ev).
{ destruct Bx as(child & r & tail & root & stack & Stack & _ & _ & _ & _ & Placed & _).
pose proof(proj1(proj1 Stack))as Ev;pose proof(proj1(proj1 Ex))as Act.
change(active_child x ev)in Act;unfold active_child in Act,Ev;rewrite Act in Ev;injection Ev as <-;exact Placed. }
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(indexed_transfer_tables_same_data a e bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(handler_indexed_fields input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(handler_sender_indexed input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) Journal G)as(Prefix & Sender).
assert(Le:gas_cell e ev 168=gas_cell e msg 152).
{ change(gas_cell(state_frame e)ev 168=gas_cell(state_frame e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(creation_handler d)e gc_body en ->
forall w,reached gc_body en gc_rest1 w ->creation_index_entry a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src & Warm & Transport & ca & Arg & Owned).
destruct(index_from_sender input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(reached_trans _ _ _ _ _ _ Handler AtG) Body Low (path_mapped _ _ _ _ Me AtG) (Warm Le) Rw)as(_ & Make).
exact(Make ca Arg Owned (Transport(warm_link_data a e msg Ea Init))). }
assert(Both:forall h,reached(creation_handler d)e gc_rest2 h ->tail_active h ->
forall w last v (failed:bool),reached gc_rest2 h sc_call w ->
(if failed then evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")v),last) else
evaluate(gc_rest2,h)=(Some(panSem.Return v),last)) ->if failed then indexed_start w else marked_launch h w).
{ intros h V (child & r & Stack) w last ex failed Sc Fault.
destruct(handler_nonce_origin d e h (proj1 Me)V)as(en & AtG & Hit).
assert(Warm:forall b s,reached gc_body en gc_rest1 b ->evaluate(warm_call,b)=(None,s) ->deploy_index a s).
{ intros b s R RunW;exact(warmed_index a b s ev (path_mapped _ _ _ _ Me (reached_trans _ _ _ _ _ _ AtG R))
(Ready en AtG b R) RunW). }
destruct(nonce_path_contract input ctxt s0 k lower a u en h gc_rest2 D U P Site
(reached_trans _ _ _ _ _ _ Handler AtG) Body Low (path_mapped _ _ _ _ Me AtG) Hit (or_intror eq_refl) Warm)
as(actual & Contract).
pose proof Contract as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Active & _).
pose proof(proj1(proj1 Stack))as Ev;unfold active_child in Active,Ev;rewrite Active in Ev;injection Ev as <-.
destruct failed.
- exact(contract_start input ctxt s0 k lower a u h w last actual r ex D U P Site
(reached_trans _ _ _ _ _ _ Handler V) Body Low Contract Stack Sc Fault).
- exact(normal_contract_start input ctxt s0 k lower a u h w last actual r ex D U P Site
(reached_trans _ _ _ _ _ _ Handler V) Body Low Contract Stack Sc Fault). }
split.
- split;[intros en V w R;exists ev;exact(Ready en V w R)|].
intros h V w last ex Act Sc Fault;exact(Both h V Act w last ex true Sc Fault).
- intros h V Act w last v Sc Done;exact(Both h V Act w last v false Sc Done).
Qed.


Lemma nonlaunch_creation start lower:all_creation103 start lower ->selected_creation103 start lower.
Proof.
intros All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop _.
exact(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop).
Qed.
End Qz2ef1.

Module Qz2ef2.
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

Import BBCall Qz2078 Qz2008 Qz2375 Qz12d2 Qz3 Qz1 Qz1c21 Qz2eca Qz1d11 Qz189e Qz188a Qz1a9 Qzde Qz480 Qz127b Qz23 Qz1bef Qz1c2b Qz1bee Qz18 Qz2c Qz2ac Qz81 Qz479 Qz54 Qz55 Qz165f Qze3 Qz5 Qz1e Qz12c1 Qz2eb5 Qz63.
Import Qz1c2c.
Import Qz2ecb Qz1c1f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Definition reached_creation {F}(s z:state 64 F) ev rec op:=
exists h value t u last,
reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\
evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return value),t) /\
state_frame z=state_frame t /\reached(function_body(opcode_decl op))h gc_rest2 u /\
qbb s ev rec u /\
evaluate(gc_rest2,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\state_frame t=state_frame last.

Theorem reached_pair_240 {F}(start s t:state 64 F) ev rec:
panSem.code start=guest_table ->reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 240)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
(forall e,reached frame_dispatch_call s(function_body guestFn_op_create)e ->reached Qz1e.entry_call start(function_body guestFn_op_create)e ->state_frame e=state_frame(dispatch_entry s(n2w 240)) ->
pair_ready false e ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(bank_words s t ev rec /\placed_frame_buffer t ev) \/(exists z,reached_creation s z ev rec 240 /\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(reached_dispatch_entry frame_dispatch_call s s t(n2w 240)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w 240))(strlit "op")(n2w 240)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(dispatch_entry s(n2w 240))=guest_table)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(frame_call_split s t ev rec(n2w 240)(fun z=>reached_creation s z ev rec 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,state_frame h=state_frame(dispatch_entry s(n2w 240)) ->
memory_globals h=memory_globals s /\mapped h /\executing_stack_state h ev rec /\placed_frame_buffer h ev /\guest_arenas h).
{ intros h En.
assert(MGh:memory_globals h=memory_globals s)by exact(f_equal(@memory_globals F)En).
split;[exact MGh|split;[change(mapped(state_frame h));rewrite En;exact M|split;[exact(executing_stack_data s h ev rec MGh Sx)|split;[exact(buffer_data_transfer s h ev MGh Bf)|]]]].
unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',memory_globals h=memory_globals s ->state_frame z=state_frame t' ->qbb h ev rec t' ->
bank_words s z ev rec /\buffered_stack z ev rec).
{ intros h t' MGh HEnd(Bw & Pt).
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals F)HEnd).
pose proof(executing_stack_data t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(buffer_data_transfer t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(create_handler_return _ s _ z 240 rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
change(opcode_decl 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
destruct(create_op_light_pair start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2 & last2 & At2 & Q2 & Rest & SF2)].
+ left;exact(Done h t' MGh HEnd Q).
+ right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact AtH|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[|exact(conj Rest SF2)]]]]]].
destruct Q2 as((St & Obs) & Buf);split;[split;[exact St|]|exact Buf].
intros a A;rewrite(Obs a A),(f_equal fst MGh:memory h=memory s);reflexivity.
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(create_handler_exception _ s _ z 240 exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
change(opcode_decl 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
left;exact(Done h t' MGh HEnd(create_throw_light_pair start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.

Theorem reached_pair_245 {F}(start s t:state 64 F) ev rec:
panSem.code start=guest_table ->reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 245)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
(forall e,reached frame_dispatch_call s(function_body guestFn_op_create2)e ->reached Qz1e.entry_call start(function_body guestFn_op_create2)e ->state_frame e=state_frame(dispatch_entry s(n2w 245)) ->
pair_ready true e ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(bank_words s t ev rec /\placed_frame_buffer t ev) \/(exists z,reached_creation s z ev rec 245 /\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(reached_dispatch_entry frame_dispatch_call s s t(n2w 245)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w 245))(strlit "op")(n2w 245)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(dispatch_entry s(n2w 245))=guest_table)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(frame_call_split s t ev rec(n2w 245)(fun z=>reached_creation s z ev rec 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,state_frame h=state_frame(dispatch_entry s(n2w 245)) ->
memory_globals h=memory_globals s /\mapped h /\executing_stack_state h ev rec /\placed_frame_buffer h ev /\guest_arenas h).
{ intros h En.
assert(MGh:memory_globals h=memory_globals s)by exact(f_equal(@memory_globals F)En).
split;[exact MGh|split;[change(mapped(state_frame h));rewrite En;exact M|split;[exact(executing_stack_data s h ev rec MGh Sx)|split;[exact(buffer_data_transfer s h ev MGh Bf)|]]]].
unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',memory_globals h=memory_globals s ->state_frame z=state_frame t' ->qbb h ev rec t' ->
bank_words s z ev rec /\buffered_stack z ev rec).
{ intros h t' MGh HEnd(Bw & Pt).
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals F)HEnd).
pose proof(executing_stack_data t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(buffer_data_transfer t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(create_handler_return _ s _ z 245 rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
change(opcode_decl 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
destruct(create2_op_light_pair start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2 & last2 & At2 & Q2 & Rest & SF2)].
+ left;exact(Done h t' MGh HEnd Q).
+ right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact AtH|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[|exact(conj Rest SF2)]]]]]].
destruct Q2 as((St & Obs) & Buf);split;[split;[exact St|]|exact Buf].
intros a A;rewrite(Obs a A),(f_equal fst MGh:memory h=memory s);reflexivity.
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(create_handler_exception _ s _ z 245 exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
change(opcode_decl 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
left;exact(Done h t' MGh HEnd(create2_throw_light_pair start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.

(* Writer obligations anchored at the actual dispatch run (cutoff lower<=clock u, local handler reach). *)
End Qz2ef2.

Module Qz2ef3.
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
Import Qz1959 Qz2a11 Qz2a10 Qz27e2 Qz27e1 Qz1f4d Qz3 Qz1 Qz2ee Qz1a9 Qz1ff7 Qzde Qz3d1 Qz8b1 Qz480 Qz127b Qz18 Qz2c Qz10 Qz31e Qz81 Qz54 Qz474 Qz165f Qz5 Qz1c5c Qzc Qze63 Qz63.
Import Qz463 Qz8b8 Qzd4 Qz186f.
Import Qz2a0c.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qz188e Qz1959 Qz27e1 Qz21b0 Qz28ca Qz28e6 Qzd4 Qz188f Qz1376 Qz3d1 Qz8b1 Qz1be7 Qz1374 Qz188c Qz1b66 Qz1be6 Qz1981 Qz3b9 Qz3ca.
Import Qz2a0c Qz2a3b Qz1e Qz5d5 Qz18.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.

Import Qz463 Qz466 Qz188a Qz1958 Qz4a Qz1893.

Import Qze3 Qz2ac Qz2a01 Qz2a12 Qzf2.
Local Opaque guest_table guestAst.

(* Only the observable words, child placement and saved cursors are
   needed for this step of the bank induction. *)
Definition child_publication (start d s t:S) ev rec tail lower :=
observed_equal s t ev rec /\parked_bank(memory t)ev rec tail=true /\
capture_on_switch start d t ev lower /\
exists child fresh kind m,
active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\
frame_record child /\w2n fresh+104<=w2n child /\w2n child+280<=w2n rec /\
kind<>n2w 0 /\frame_link t fresh ev rec kind m /\placed_frame_buffer t child.

Theorem published_buffer_bank (start s d t:S) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
reached Qz1e.entry_call start frame_dispatch_call d ->state_frame d=state_frame s ->
clock t<=clock(snd(evaluate(frame_dispatch_call,d))) ->clock t<=clock s ->
banked_buffer_head start s ->
(forall ev rec tail root stack,current_chain s ev rec tail ->executing_stack_state s ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
child_publication start d s t ev rec tail lower) ->
banked_buffer_head start t.
Proof.
intros M Base U P Cut Site Eq End T Bank Pub.
pose proof Bank as(ev & rec & tail & root & stack & Live & N & Spill & Launch & Banks & Pl & _).
destruct(proj1 Live)as(E & R & _).
assert(C:current_chain s ev rec tail)by exact(conj E(conj R Spill)).
destruct(Pub ev rec tail root stack C Live N Pl)
as(Obs & Parked & Sw & child & fresh & kind & m & Et & Ct & Fr & Sep & Below & NZ & Link & Buf).
destruct(preserve_driver_chains start s t root stack ev rec tail N Spill Launch T Obs)as(Sp & La).
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(parked_banks_observed s t root stack ev rec tail N);[exact Banks|].
intros a A;apply Obs;split;[now right|];intro Eaddr;rewrite Eaddr,frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Diff:~active_child t ev).
{ unfold active_child in *;intro A;rewrite Et in A;injection A as <-;lia. }
destruct(Sw Diff fresh Ct)as(Cap & Origin & Ready).
pose proof(Origin t eq_refl End)as New.
refine(launch_buffer_bank start s t ev rec tail child fresh Bank _ C Obs Et Ct Buf _).
- exists child,fresh,((ev,rec)::tail),root,(fresh::stack).
refine(conj(launched_execution start t lower child fresh M Base U P Cut Fr Sep New (Ready child Et))(conj(allocated_child root stack ev rec tail child fresh N Fr Below Sep)
(conj(spill_child t child fresh ev rec kind m _ NZ Link Sp)(conj _ _)))).
+ destruct Link as(_ & Prev & Kind & _).
exact(launch_child start t root fresh rec kind stack Prev Kind NZ New La).
+ cbn[parked_banks];rewrite Parked,Old;reflexivity.
- intros old top A B;right;exists kind,m;split;[exact NZ|split;[exact Link|]].
refine(captured_bounds d t ev fresh lower old top (proj1(path_mapped _ _ _ _ M Site)) _ Cap _ B).
+ intros p st args Sub Here Low.
assert(Alc:alloc_site p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(alloc_arenas start st p lower M Base U P Alc(reached_trans _ _ _ _ _ _ Site Sub)Low).
+ rewrite(f_equal (@globals _ _) Eq:globals d=globals s);exact A.
Qed.
End Qz2ef3.

Module Qz2ef4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz2231 Qz3ae Qz17c Qz318 Qz1a9 Qz4a Qz319 Qz2db Qz3ad Qz5be Qz7c1 Qz8eb Qz31e Qz81 Qz3ab Qzf0d Qz5 Qz86c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Example generic_floor_checked:
check_marks [] frame_dispatch_call=true /\writes_other_heap frame_dispatch_call=true /\
excludes_site mem_init_mark after_memory_init frame_dispatch_call=true /\
List.forallb(excluded_entry generic_marker writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma generic_word_interval {F}(d s:state 64 F) bs tx msg fence first owns (addr:word 64):
code d=guest_table ->runtime_tables_owning d bs tx msg fence first owns ->
reached frame_dispatch_call d begin_generic s ->
w2n bs<=w2n addr ->allocated_through (w2n addr+8)(globals d) ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
allocated_through (w2n addr+8)(globals s).
Proof.
intros Code (hp & old & fresh & warm & Ptr & _ & Max & BT & TF & FM & Top & Fit & Bs & _) Site Above Alloc.
destruct generic_floor_checked as(Marks & Pure & NoInit & Table).
assert(NoReset:forall q y args,reached frame_dispatch_call d q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
split.
- rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)frame_dispatch_call d begin_generic s Code ltac:(vm_compute;reflexivity) Site));exact Bs.
- refine(runtime_heap_floor frame_dispatch_call d _ Code NoReset generic_marker Table Marks Pure _ _ _ Site generic_observer).
exact Alloc.
Qed.
End Qz2ef4.

Module Qz2ef5.
Import Qz3ab.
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
Import Qzd4 Qz3 Qz3c9 Qz1a9 Qz4a Qz2c2 Qzde Qz8b1 Qz1cb4 Qz18 Qz1c78 Qze5f Qz81 Qz55 Qz2ef4 Qz6f5 Qze3 Qzf0d Qz5 Qz1e Qz86c Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition quiet_path {F}(d s:state 64 F):=exists f h,
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\
reached frame_dispatch_call d (function_body f) h /\ reached (function_body f) h begin_generic s.
Definition quiet_roots {F}(d s t:state 64 F):=forall bs tx msg fence first owns,
runtime_tables_owning d bs tx msg fence first owns ->gas_cell t msg 32=gas_cell s msg 32.

Definition quiet_words {F}(d s t:state 64 F):=forall bs tx msg fence first owns,
runtime_tables_owning d bs tx msg fence first owns ->
forall addr,w2n bs<=w2n addr ->allocated_through (w2n addr+8)(globals d) ->memory t addr=memory s addr.

Lemma quiet_words_root {F}(d s t:state 64 F):quiet_words d s t ->quiet_roots d s t.
Proof.
intros Keep bs tx msg fence first owns R.
pose proof R as(hp & _ & _ & _ & Ptr & _ & Max & BT & TF & FM & Top & Fit & _).
apply(Keep bs tx msg fence first owns R).
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- exists hp;split;[exact Ptr|].
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma quiet_start_words input ctxt s0 k (d s entry final t:S) child cr cm out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
code d=guest_table ->reached Qz1e.entry_call (set_clock k s0) frame_dispatch_call d ->
quiet_path d s ->reached begin_generic s (function_body guestFn_frame_start) entry ->
mapped entry ->empty_word entry ->active_child entry child ->
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->quiet_transfer entry cm ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
memory_globals t=memory_globals final ->
(forall a,w2n a<scratchStart ->memory entry a=memory s a) ->
FLOOKUP(globals entry)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals entry)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
quiet_words d s t.
Proof.
intros D DispatchCode Site (f & h & Kind & AtH & Inner) Start M Emp Act Cur Fr Bottom Gap Ptr Q Run Final Older Bs Hp
bs tx msg fence first owns Rt addr Above Alloc.
destruct(generic_word_interval d s bs tx msg fence first owns addr DispatchCode Rt (reached_trans _ _ _ _ _ _ AtH Inner) Above Alloc)
as(Name & hp & Heap & Bound & High).
change(w2n heap_limit)with scratchStart in High.
pose proof(initialized_interval_word input ctxt s0 k f h entry child bs hp addr D
(reached_trans _ _ _ _ _ _ Site AtH) Kind (reached_trans _ _ _ _ _ _ Inner Start)
Act Fr (eq_trans Bs Name) (eq_trans Hp Heap) High Above Bound)as WordAt.
assert(Small:w2n addr<scratchStart)by lia.
assert(Away:handler_outside child cr addr).
{ pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
split.
- intros i I E;rewrite E,frame_slot_offset in Small by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
- intro E;rewrite E,frame_slot_offset in Small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Quiet:quiet_transfer entry(load_table(memory entry)child 112)).
{ change(quiet_transfer entry(theWord(gas_cell entry child 112)));rewrite Ptr;exact Q. }
rewrite(f_equal fst Final:memory t=memory final),
(quiet_start_word_at entry final child cr out _ M Emp Act Cur Fr Gap Away Quiet WordAt Run).
exact(Older _ Small).
Qed.
End Qz2ef5.

Module Qz2ef6.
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
Import Qz21b6 Qz23ec Qz23e6 Qz23e9 Qz23e8 Qz2528 Qz2527 Qz2521 Qz2520 Qzd4 Qz3 Qz172e Qz4a Qzde Qze50 Qz8b1 Qz23 Qz3de Qz18 Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qz170f Qze3 Qz5 Qz12ab Qz1e Qz86c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition anchored_launch (en:S)msg:=
exists bs pl rows n bo arr tx log builder fence first,
sourceBase<=w2n bs /\indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
readable_paid_keys en en bs tx msg fence first.

Lemma paid_start_recipient input ctxt s0 k lower (en entry final:S) child cr cm out msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start begin_generic en ->
lower<=clock(snd(evaluate(begin_generic,en))) ->anchored_launch en msg ->
reached begin_generic en(function_body guestFn_frame_start)entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->readable_start_mode entry child cr cm ->
transfer_arguments en entry cm ->
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
gas_cell final msg 32=gas_cell en msg 32.
Proof.
intros D start U P Root Time
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & Low & T & J & Rows)
At Run Ev Cur Fr Lo Gap Ptr Mode Args Keys Older.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
assert(Ready:paid_heap_at en bs pl rows n bo arr tx log builder msg fence first final).
2:{ exact(proj1(proj2(proj2 Ready)) 32 (or_introl eq_refl)). }
refine(paid_start_post en bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(reached_return_time _ _ _ _ Pro))as TimeP.
destruct(readable_paid_prologue_tables en bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root eq_refl Di Bi
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(paid_prologue_writers en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ Seed Body Flow TimeP Move
(paid_dispatch_tables en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End Qz2ef6.

Module Qz2ef7.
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
Import Qz2370 Qz2a03 Qz2a04 Qz236e Qz251e Qz2521 Qz2520 Qzd4 Qz3 Qz2c0 Qz2b5 Qz1 Qz1893 Qz188f Qz188a Qz4a Qz2c2 Qzde Qz172f Qze50 Qz8b1 Qz18a0 Qz4e7 Qz18 Qz186f Qzdbc Qz2c4 Qz4eb Qze91 Qz2ac Qz5d5 Qz3d2 Qzf57 Qze5f Qz81 Qz54 Qz55 Qz6f5 Qze87 Qze43 Qze3 Qz5 Qz1e Qz1b62 Qz86c Qz159 Qzf56 Qz63.
Import Qz21b6 Qz2a05 Qz463.
Import Qz2a0c Qz23 Qzd7b Qz49e Qzf2.
Import Qz132e Qz3de Qz2a31 Qz2a2b Qz12c1 Qz284d Qz2c5 Qz127b Qze93 Qze86.
Import Qz2ef5 Qz1a9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2ef6.
Import Qz2a5a.
Lemma generic_publication_packet input ctxt s0 k lower (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->(quiet_generic_arguments s \/readable_launch_rows s) ->
unpaired_releases_from Qz1e.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1e.entry_call (set_clock k s0) lower ->lower<=clock t ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
(readable_launch_rows s ->paid_packet_entry s t) /\
((forall root,readable_launch_rows s ->anchored_launch s root ->gas_cell t root 32=gas_cell s root 32) /\
exists child cr msg,active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\w2n cr+104<=w2n child /\w2n child+280<=w2n rec /\
frame_link t cr ev rec (n2w 1) msg /\
(gas_cell t child 112=panSem.Word msg /\w2n child+280<=w2n(msg+n2w 32)%w /\
transfer_arguments s t msg) /\
(quiet_generic_arguments s ->forall d:S,code d=guest_table ->
reached Qz1e.entry_call (set_clock k s0) frame_dispatch_call d ->quiet_path d s ->quiet_words d s t) /\
gas_cell t ev 112=gas_cell s ev 112 /\placed_frame_buffer t child).
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha & fa & sa & (_ & Fpa & Spa) & _ & _ & Floor0 & Fit & _).
pose proof Stack as((Ev & Old & Emp0 & _) & (base & cap & top & _ & _ & T & B & _) & _).
destruct Emp0 as(empty & Empty).
assert(Emp0:empty_word s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as <-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:separated_records ev rec [])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(frame_mem_launch s t ev rec [] empty (proj1 Ms) Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & G & Addr & Stor & Zero & Mark & Keys & Len & Outer & Older & Qt & Args).
rewrite Spa in S0;injection S0 as <-.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Spa;injection Spa as <-.
destruct(frame_mem_open_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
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
destruct(frame_open_saved_link en opened ev rec(n2w 1)msg _ (proj1 Me) Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & OldLink).
rewrite Cur in Cr;injection Cr as <-.
assert(Lready:frame_link ready cr ev rec (n2w 1)msg)by(change(frame_link(state_frame ready)cr ev rec(n2w 1)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark & W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2 & W2).
destruct(resume_credit begin_generic s ready endcall cr ev rec (n2w 1) msg mark mark2 rv
After Mr CurR Lready W1 W2 Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Keep & Link & _ & _ & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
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
assert(PaidReady:readable_launch_rows s ->readable_start_mode entry child cr msg).
{ intro LiveRows.
split.
+ apply NNPP;intro Miss.
refine(missing_readable_launch_rows s entry site msg hp _ _ (fun i I=>Fields i ltac:(lia)) Args Miss LiveRows).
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
split.
{ intros LiveRows.
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Ptr(conj (PaidReady LiveRows)(conj _(conj Registered OlderEntry)))))))))))).
intros sender recipient Caller To.
rewrite (Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
split.
{ intros root LiveRows RootTables.
unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final).
refine(paid_start_recipient input ctxt s0 k lower s entry final child cr msg out root
D U Pairs Root _ RootTables LocalStart Body Ev' Cur' Fr Bottom Gap Ptr (PaidReady LiveRows) _ Registered OlderEntry).
- rewrite Run;exact Time.
- intros sender recipient Caller To.
rewrite (Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
assert(Observed:(quiet_transfer entry msg \/readable_start_mode entry child cr msg) /\active_child final child /\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\observed_equal entry final child cr /\
gas_cell final child 112=gas_cell entry child 112).
{ destruct Rows as[Quiet|Rows].
- assert(Q:quiet_transfer entry msg).
{ exact(upper_quiet_transfer site entry msg(w2n msg)Room(N.le_refl _)(mapped_addrs site entry Msite Men) HighCell (Qt Quiet)). }
destruct(quiet_start_links input ctxt s0 k entry final child cr msg out D
(reached_trans _ _ _ _ _ _ Root LocalStart) Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef & CurF & Watch & _ & Pointer).
exact(conj (or_introl Q)(conj Ef(conj CurF (conj Watch Pointer)))).
- pose proof(PaidReady Rows)as Q.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(readable_paid_start_links input ctxt s0 k lower entry final child cr msg out D U Pairs (N.le_trans _ _ _ Time Cl)
(reached_trans _ _ _ _ _ _ Root LocalStart) Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef & CurF & Watch & _ & Pointer).
exact(conj (or_intror Q)(conj Ef(conj CurF (conj Watch Pointer)))). }
destruct Observed as(Mode & Ef & CurF & Watch & Pointer).
exists child,cr,msg.
split;[unfold active_child;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split;[|split;[|split]]]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->gas_cell t cr i=gas_cell entry cr i).
{ intros i I Ne;unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(band_observes_link child cr cr i Gap (or_introl eq_refl) I Ne)). }
unfold frame_link;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by lia;lia.
- assert(Top:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite frame_slot_offset by lia;lia).
split.
{ unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
split;[exact Top|].
intros sender recipient Caller To.
assert(Same:forall i,i=16 \/i=32 ->gas_cell t msg i=gas_cell site msg i).
{ intros i I;rewrite <-(Fields i ltac:(lia));unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final).
apply Watch;split;[right;rewrite frame_slot_offset by lia;lia|].
intro E;apply(f_equal (@w2n 64))in E;rewrite !frame_slot_offset in E by lia;lia. }
rewrite !Same by auto;exact(Args sender recipient Caller To).
- intros Quiet d DispatchCode Site Path.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D
(reached_trans _ _ _ _ _ _ Root LocalStart) (or_introl eq_refl))as Emp.
refine(quiet_start_words input ctxt s0 k d s entry final t child cr msg out D DispatchCode Site Path
LocalStart Men Emp Ev' Cur' Fr Bottom Gap Ptr _ Body Final OlderEntry
(Registered _ (or_intror(or_introl eq_refl))) (Registered _ (or_introl eq_refl))).
exact(upper_quiet_transfer site entry msg(w2n msg)Room(N.le_refl _)(mapped_addrs site entry Msite Men) HighCell (Qt Quiet)).
- split.
{ assert(H:w2n(ev+n2w 112)%w=w2n ev+112).
{ apply frame_slot_offset;pose proof Fr0 as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;lia. }
unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final).
rewrite Watch.
- rewrite HighCell by lia;apply Older;right;split;[lia|].
intros i I E;apply(f_equal (@w2n 64))in E;rewrite H,frame_slot_offset in E by
(pose proof Fr0 as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
- split;[right;lia|].
intro E;apply(f_equal (@w2n 64))in E;rewrite H,frame_slot_offset in E by lia;lia. }
destruct(frame_open_buffer en opened ev (n2w 1) msg _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Ee Cont K M Open)
as(other & [= <-] & _ & _ & Buffer).
assert(Buf:placed_frame_buffer entry child).
{ refine(buffer_fields_transfer opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold buffer_offset in I;apply Above;rewrite frame_slot_offset by lia;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Hit (or_introl eq_refl))as Emp.
refine(buffer_data_transfer final t child Final _).
destruct Mode as[Qt0|Paid].
+ refine(initialized_quiet_start_buffer input ctxt s0 k entry final child cr out D Hit Men
(conj Ev'(conj Cur'(conj Emp _)))Fr Gap _ Body Buf).
* assert(Kept:forall i,List.In i [8;16;232] ->gas_cell entry child i=gas_cell opened child i).
{ intros i I;apply Above;rewrite frame_slot_offset by(cbn in I;intuition lia);lia. }
destruct Placed as(b & h & n & f & top0 & W).
exists b,h,n,f,top0;rewrite !Kept by(cbn;tauto);now rewrite Gentry.
* change(quiet_transfer entry(theWord(gas_cell entry child 112)));rewrite Ptr;exact Qt0.
+ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
exact(proj2(proj2(paid_start_buffer input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs
(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ LocalStart Run Body)) Body Buf))).
Qed.

Lemma generic_publication_records input ctxt s0 k lower (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->(quiet_generic_arguments s \/readable_launch_rows s) ->
unpaired_releases_from Qz1e.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1e.entry_call (set_clock k s0) lower ->lower<=clock t ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
(forall root,readable_launch_rows s ->anchored_launch s root ->gas_cell t root 32=gas_cell s root 32) /\
exists child cr msg,active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\w2n cr+104<=w2n child /\w2n child+280<=w2n rec /\
frame_link t cr ev rec (n2w 1) msg /\
(gas_cell t child 112=panSem.Word msg /\w2n child+280<=w2n(msg+n2w 32)%w /\
transfer_arguments s t msg) /\
(quiet_generic_arguments s ->forall d:S,code d=guest_table ->
reached Qz1e.entry_call (set_clock k s0) frame_dispatch_call d ->quiet_path d s ->quiet_words d s t) /\
gas_cell t ev 112=gas_cell s ev 112 /\placed_frame_buffer t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
exact(proj2(generic_publication_packet input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run)).
Qed.

Lemma generic_publication_layout input ctxt s0 k lower (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->(quiet_generic_arguments s \/readable_launch_rows s) ->
unpaired_releases_from Qz1e.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1e.entry_call (set_clock k s0) lower ->lower<=clock t ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists child cr msg,active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\w2n cr+104<=w2n child /\w2n child+280<=w2n rec /\
frame_link t cr ev rec (n2w 1) msg /\
(gas_cell t child 112=panSem.Word msg /\w2n child+280<=w2n(msg+n2w 32)%w /\
transfer_arguments s t msg) /\
(quiet_generic_arguments s ->forall d:S,code d=guest_table ->
reached Qz1e.entry_call (set_clock k s0) frame_dispatch_call d ->quiet_path d s ->quiet_roots d s t) /\
gas_cell t ev 112=gas_cell s ev 112 /\placed_frame_buffer t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
destruct(proj2(generic_publication_records input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run))
as(child & cr & msg & A & C & F & G & H & L & T & Keep & Rest).
exists child,cr,msg;split;[exact A|split;[exact C|split;[exact F|split;[exact G|split;[exact H|split;[exact L|split;[exact T|]]]]]]].
split;[|exact Rest].
intros Q d Code At Path;exact(quiet_words_root d s t (Keep Q d Code At Path)).
Qed.
End Qz2ef7.

Module Qz2ef8.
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
Import Qz2370 Qz2a03 Qz2a04 Qz236e Qz251e Qz2521 Qz2520 Qzd4 Qz3 Qz2c0 Qz2b5 Qz1 Qz1893 Qz188f Qz188a Qz4a Qz2c2 Qzde Qz172f Qze50 Qz8b1 Qz18a0 Qz4e7 Qz18 Qz186f Qzdbc Qz2c4 Qz4eb Qze91 Qz2ac Qz5d5 Qz3d2 Qzf57 Qze5f Qz81 Qz54 Qz55 Qz6f5 Qze87 Qze43 Qze3 Qz5 Qz1e Qz1b62 Qz86c Qz159 Qzf56 Qz63.
Import Qz2a05 Qz463.
Import Qz2a0c Qz23 Qzd7b Qz49e Qzf2.
Import Qz132e Qz3de Qz2a31 Qz2a2b Qz12c1 Qz284d Qz2c5 Qz127b Qze93 Qze86.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2ef3 Qz2ef7 Qz2a0e Qz2a11 Qz2a0d Qz2a12 Qz2900 Qz28ed Qz2231 Qz1a9 Qz28f0 Qz71b Qz1374.
Import ListNotations.

Theorem generic_child_publication input ctxt s0 k lower (d s t u:S) ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d begin_generic s ->
nested_frames root stack ((ev,rec)::tail) ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->parent_push_fits s ev ->observed_equal d s ev rec ->
(quiet_generic_arguments s \/readable_launch_rows s) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
lower<=clock t ->memory_globals u=memory_globals t ->
child_publication start d d u ev rec tail lower.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(generic_arenas input ctxt s0 k lower s D U P Root (N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Keep:forall a,w2n rec<=w2n a ->(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
{ rewrite(f_equal fst Eq:memory u=memory t).
destruct Mode as[Qt|Rows].
- exact(quiet_upper input ctxt s0 k s t ev rec D Root Ms Ga Fr Gap St Qt Run).
- exact(paid_upper input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Rows U P Time Run). }
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split.
- intros a A;rewrite Keep;[exact(Obs a A)| |].
+ destruct A as([(i & Small & ->)|Hi] & _);[rewrite Off by lia;lia|lia].
+ intros i I E;subst a;destruct A as([(j & Small & J)|Hi] & _).
* apply(f_equal w2n)in J;rewrite !Off in J by(cbn in I;intuition lia);lia.
* rewrite Off in Hi by(cbn in I;intuition lia);cbn in I;intuition lia.
- split.
+ refine(popped_bank s u ev rec tail root stack N St Fits _).
intros i I;apply Keep;[rewrite Off by(cbn in I;intuition lia);lia|].
intros j J H;apply(f_equal w2n)in H;rewrite !Off in H by(cbn in I,J;intuition lia);cbn in I,J;intuition lia.
+ split.
* intros Diff r Cur.
rewrite(f_equal snd Eq:globals u=globals t)in Cur.
destruct(published_buffer input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run r Cur)as(Origin & Ready & _).
split;[exact(capture_frame d t u ev r lower Eq(generic_capture input ctxt s0 k lower d s t ev rec D Root At Ms Ga Fr Gap St Mode U P Time Run Pl r Cur))|].
split;[exact(record_at_exit_run start d u t r _ _ _ At Run (f_equal fst Eq) Origin)|].
intros child A;refine(ready_operand_data t u child r Eq(Ready child _)).
unfold active_child in A;now rewrite(f_equal snd Eq:globals u=globals t)in A.
* destruct(generic_publication_layout input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)
as(child & cr & msg & Act & C & Fc & G & L & Link & _ & _ & _ & B).
exists child,cr,(n2w 1),msg.
unfold active_child,frame_link,gas_cell;rewrite(f_equal snd Eq:globals u=globals t),(f_equal fst Eq:memory u=memory t).
assert(NZ:(n2w 1:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link(buffer_data_transfer t u child Eq B)))))))).
Qed.
End Qz2ef8.

Module Qz2ef9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f3d Qz55 Qz1f3b Qz1f3c Qz1b56 Qzd4 Qz1b3c Qz3 Qz1 Qz19d2 Qz4a Qzde Qz8b1 Qz480 Qze0 Qz18 Qz872 Qz3d2 Qz5 Qz149 Qzd3 Qzf73.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.




(* The inherited address comes from the operand prefix, before the
   funds check. Only that branch reads through the parent message. *)
Definition paid_operand {F}(a en:state 64 F) ev :=
exists sender recipient,has_word en(strlit "caller")sender /\has_word en(strlit "to")recipient /\
(recipient=(ev+n2w 240)%w \/
exists pm,gas_cell a ev 112=panSem.Word pm /\
(operand_safe ev(pm+n2w 32)%w ->gas_cell a pm 32=panSem.Word recipient)).

Lemma paid_operand_data {F}(a h en:state 64 F) ev:
memory_globals h=memory_globals a ->paid_operand h en ev ->paid_operand a en ev.
Proof.
intros Data;unfold paid_operand,gas_cell;rewrite(f_equal fst Data:memory h=memory a);auto.
Qed.

Lemma paid_operand_at {F}(h u en:state 64 F) ev op tgt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
caller_path funds_mark tgt u(function_body(opcode_decl op))h ->
paid_addresses u en ->paid_operand h en ev.
Proof.
intros Op M Fr Ev Path (sender & recipient & Caller & To & LocalTo & _).
destruct(funds_addresses h u ev op tgt Op M Fr Ev Path)
as(pm & dest & Ptr & _ & Actual & Kind).
unfold has_word in Actual;rewrite LocalTo in Actual;injection Actual as <-.
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|Inherited];[now left|right;exists pm;auto].
Qed.
End Qz2ef9.

Module Qz2efa.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz23c8 Qz23d5 Qz86c Qz2371 Qz23c7 Qz2e9 Qz1cd Qzd7f Qzd4 Qz3 Qz1 Qzde Qz8b1 Qzf6a Qz480 Qz1b4b Qze0 Qz18 Qz872 Qz67 Qz2ac Qz10 Qzf57 Qz81 Qz54 Qz55 Qz1cc Qzf7 Qz5.
Open Scope N_scope.
Import finite_map.
Local Opaque evaluate guest_table.
Import asm.



Definition quiet_operand {F}(a en:state 64 F) ev :=
exists pm,gas_cell a ev 112=panSem.Word pm /\quiet_recipient en ev pm.

Lemma dispatched_quiet_operand {F} op p (a h t en:state 64 F) ev ret:
(op=244 \/op=250) ->function_body(opcode_decl op)=p ->
mapped h ->frame_record ev ->active_child a ev ->memory_globals h=memory_globals a ->
evaluate(p,h)=(Some(panSem.Return ret),t) ->
reached p h begin_generic en ->quiet_operand a en ev.
Proof.
intros Op <- M Fr Ev Data Run At.
assert(Args:fst(started_parts(function_body(opcode_decl op)))=fst(started_parts(operand_suffix op)))
by(destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target started_mark nil (function_body(opcode_decl op))=
Some(DecCall(strlit "started")One(strlit "generic_call")
(fst(started_parts(function_body(opcode_decl op))))Qz1b4b.after_started))
by(destruct Op as[->| ->];reflexivity).
destruct(checked_recipient_post op _ h t ret eq_refl Op Args Cut M Run)
as(pre & actual & mid & flag & post & fin & _ & _ & Entry & _ & Recipient & _).
pose proof(quiet_generic_unique op h en actual Op (proj1 M) At Entry)as <-.
assert(Active:active_child h ev)by(unfold active_child;rewrite(f_equal snd Data:globals h=globals a);exact Ev).
destruct(Recipient ev Fr Active)as(pm & Slot & Key).
exists pm;split;[unfold gas_cell;rewrite <-(f_equal fst Data:memory h=memory a);exact Slot|exact Key].
Qed.
End Qz2efa.

Module Qz2efb.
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
Import Qz2373 Qz229a Qz2536 Qz22eb Qz220e Qz1f3a Qzd4 Qz3 Qz60f Qz172e Qz44f Qz1a9 Qzde Qze50 Qz8b1 Qz186f Qz5d5 Qz81 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz1c7 Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The ordinary transaction may run arbitrary initcode. The child heap
   theorem only needs a readable sender and an allocated recipient. *)
Lemma creation_post_reserved input ctxt s0 k lower (d u entry fin:S) child cr m sender key out
bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call d ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
reached frame_dispatch_call d (function_body guestFn_frame_start)entry ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word m ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
indexed_transfer_tables entry bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
gas_cell entry m 16=panSem.Word sender ->gas_cell entry m 32=panSem.Word key ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first key ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->
memory_globals u=memory_globals fin ->
created_key u bs tx msg fence first key /\
(forall i,List.In i [32;152;160] ->gas_cell u msg i=gas_cell entry msg i).
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh Tables Journal Floor Sent Addr Sender K Body End.
assert(Id:switch_heap entry entry bs tx msg fence first).
{ split;[intros own R;exact R|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Tables)))as Fields.
unfold remaining_links;split;apply Fields;cbn[tx_rows List.In];tauto. }
pose proof(readable_creation_child_heap entry bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower entry fin child cr m sender key out D U P
(reached_trans _ _ _ _ _ _ Site At) Body
(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body))
(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor)
Act Cur Fr Low Gap Ptr Order Fresh (conj Tables Id) Journal Sent Addr Sender K)as Post.
destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Du & _ & Bu & _).
assert(Dom:memaddrs u=memaddrs fin)by(now rewrite Du,Df,(reached_domain _ _ _ _ At)).
assert(Byte:be u=be fin)by(now rewrite Bu,Bf,(reached_byte_order _ _ _ _ At)).
split.
- refine(created_key_keep fin u _ _ _ _ _ _ _ (created_key_keep entry fin _ _ _ _ _ _ (proj1(proj2 Post)) K)).
intros owns R;exact(proj1(relocation_data fin u bs tx msg fence first End Dom Byte owns R)).
- intros i I;unfold gas_cell;rewrite(f_equal fst End:memory u=memory fin).
exact(proj1(proj2(proj2 Post)) i I).
Qed.

Definition transfer_seed (entry:S) m key:=
gas_cell entry m 32=panSem.Word key /\
exists bs pl rows n bo arr tx log builder anchor fence first sender,
indexed_transfer_tables entry bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\
w2n sponge_frontier<=w2n bs /\gas_cell entry m 16=panSem.Word sender /\
readable_key bs tx anchor fence first entry sender /\created_key entry bs tx anchor fence first key.
End Qz2efb.

Module Qz2efc.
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
Import Qz2373 Qz229a Qz2536 Qz22eb Qz220e Qz1f3a Qzd4 Qz3 Qz60f Qz172e Qz44f Qz1a9 Qzde Qze50 Qz8b1 Qz186f Qz5d5 Qz81 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz1c7 Qz8c5.
Import Qz2efb Qzddd Qz12a0 Qz1ebf.
Import Qz4a Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


(* Fix the enclosing receipt message before unpacking the launch tables.
   The child message m is in scratch space and can differ from anchor. *)
Definition receipt_launch_rows {F}(s:state 64 F) m anchor :=
exists bs pl rows n bo arr tx log builder fence first sender key,
indexed_transfer_tables s bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n sponge_frontier<=w2n bs /\
gas_cell s m 16=panSem.Word sender /\gas_cell s m 32=panSem.Word key /\
(separated_block_account_key bs sender \/created_key s bs tx anchor fence first sender) /\created_key s bs tx anchor fence first key.

Lemma receipt_open_rows (s entry:S) m anchor hp:
table_heap_frame s entry hp hp ->
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
(forall off,off<=168 ->gas_cell entry m off=gas_cell s m off) ->
receipt_launch_rows s m anchor ->receipt_launch_rows entry m anchor.
Proof.
intros Frame J Cells (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & sender & key &
(R & Ix & Fld & Links) & Log & Mark & Send & Recv & A & B).
pose proof(indexed_table_heap_frame s entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,key.
rewrite J,Cells,Cells by lia.
refine(conj Tables(conj Log(conj Mark(conj Send(conj Recv _))))).
assert(Lift:forall k,created_key s bs tx anchor fence first k ->created_key entry bs tx anchor fence first k).
{ intros k K;refine(created_key_keep s entry _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(relocation_heap s entry bs tx anchor fence first hp hp Frame X Y)). }
split;[destruct A as[Sep|H];[now left|right;exact(Lift sender H)]|exact(Lift key B)].
Qed.

Lemma receipt_start_key input ctxt s0 k lower (d u entry fin:S) child cr m key out anchor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call d ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
reached frame_dispatch_call d (function_body guestFn_frame_start)entry ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word m ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
receipt_launch_rows entry m anchor ->gas_cell entry m 32=panSem.Word key ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->
memory_globals u=memory_globals fin ->
(exists bs tx fence first,created_key u bs tx anchor fence first key) /\
gas_cell u anchor 32=gas_cell entry anchor 32.
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & sender & addr &
Tables & J & Floor & Sent & Addr & Sender & Key) Read Body End.
rewrite Read in Addr;injection Addr as <-.
pose proof(creation_post_reserved input ctxt s0 k lower d u entry fin child cr m sender key out
bs pl rows n bo arr tx log builder anchor fence first D U P Site Run Time At Act Cur Fr Low Gap
Ptr Order Fresh Tables J Floor Sent Read Sender Key Body End)as(K & Words).
split;[|exact(Words 32 (or_introl eq_refl))].
exists bs,tx,fence,first;exact K.
Qed.

Lemma receipt_open_recipient (s entry:S) m anchor hp:
table_heap_frame s entry hp hp ->receipt_launch_rows s m anchor ->
gas_cell entry anchor 32=gas_cell s anchor 32.
Proof.
intros Frame (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & first & _ & _ &
((h & _ & _ & _ & H & _ & _ & _ & _ & _ & Fit & Bound & _) & _) & _).
destruct Frame as[Ptr _ _ _ _ _ _ _ Older].
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(w2n_lt hp);unfold gas_cell;apply Older;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz2efc.

Module Qz2efd.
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
Import Qz229a Qz2437 Qz242e Qz22eb Qz182f Qz2449 Qzd54 Qzf3 Qzd4 Qz2c5 Qz1 Qz24f8 Qz24fa Qz250d Qz2502 Qz2504 Qz2eda Qz44f Qz1a9 Qz4a Qzde Qz1bef Qz18 Qz186f Qz2edc Qz2ac Qz5d5 Qz250a Qzf5e Qz81 Qz2efc Qz71b Qze3 Qz5 Qz1cf9 Qz12ab Qz1e Qz4f.
Import Qz670.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition launch_for(s:S)(msg:word 64):=
exists bs pl rows n bo arr tx log builder fence first m ca sender sp fp,
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n sponge_frontier<=w2n bs /\
has_word s(strlit "cm")m /\
gas_cell s m 32=panSem.Word ca /\created_key s bs tx msg fence first ca /\
gas_cell s m 16=panSem.Word sender /\readable_key bs tx msg fence first s sender /\
has_word s(strlit "child_mark")sp /\has_word s(strlit "child_mem_mark")fp /\
w2n m+176<=w2n sp /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).

Lemma launch_for_open (s:S) m msg:
has_word s(strlit "cm")m ->launch_for s msg ->receipt_launch_rows s m msg.
Proof.
intros Cm (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & cm & ca & sender & sp & fp &
Tables & J & Floor & Name & Addr & New & Sent & Read & _).
unfold has_word in Cm,Name;rewrite Cm in Name;injection Name as <-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,ca.
exact(conj Tables(conj J(conj Floor(conj Sent(conj Addr(conj Read New)))))).
Qed.

Lemma launch_forget (s:S):launch_index s <->exists msg,launch_for s msg.
Proof.
split.
- intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & I).
exists msg,bs,pl,rows,n,bo,arr,tx,log,builder;exact I.
- intros(msg & bs & pl & rows & n & bo & arr & tx & log & builder & I).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg;exact I.
Qed.

Theorem prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower (d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(child_prelude,s)=(None,z) ->
(forall a,contained_word msg 176 a ->memory z a=memory s a) /\
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first /\
created_key z bs tx msg fence first ca /\preserves_reservations s z bs tx msg fence first /\
creation_keys s z /\(forall a,scratchStart<=w2n a ->w2n m<=w2n a ->memory z a=memory s a).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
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
assert(Close:creation_keys s e).
{ intros key In.
rewrite(f_equal globals E:globals e=globals v),
(creation_writer_keys c v guestFn_mark_account_created rv (proj1 Mc) (or_intror(or_introl eq_refl)) Mark key In),
(f_equal globals B:globals c=globals b),
(creation_writer_keys a b guestFn_destroy_storage ret (proj1 Ma) (or_introl eq_refl) Del key In),
(f_equal globals A:globals a=globals s);reflexivity. }
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re (proj1 journal_globals_fixed))Jd).
assert(Se:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(indexed_nonce_words input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg (or_intror Ke) Je Floor Inc ltac:(lia))as(NonceKeep & Tf & N).
pose proof(proj2(indexed_nonce_high input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r m
D Root Re U P Me Te Arg (or_intror Ke) Je Se Floor Inc ltac:(lia)))as Above.
destruct(prelude_frame_tables f z bs pl rows n bo arr tx log builder msg fence first ca F Tf
(created_key_keep e f _ _ _ _ _ _ N Ke))as(Tz & Kz).
assert(All:preserves_reservations s z bs tx msg fence first).
{ intros owns R.
apply(preserve_reservations_frame f z _ _ _ _ _ F),N,(preserve_reservations_frame v e _ _ _ _ _ E),Keep,
(preserve_reservations_frame b c _ _ _ _ _ B).
exact(proj1(proj2 Step owns(preserve_reservations_frame s a _ _ _ _ _ A owns R))). }
refine(conj _(conj Tz(conj Kz(conj All(conj _ _))))).
- intros addr C;rewrite(f_equal memory F:memory z=memory f),(NonceKeep addr C),
(f_equal memory E:memory e=memory v),(MarkKeep addr C),
(f_equal memory B:memory c=memory b),(DelKeep addr C),(f_equal memory A:memory a=memory s);reflexivity.
- intros key In;rewrite(f_equal globals F:globals z=globals f),
(nonce_keys_keep e f m r Me Se Inc key In);exact(Close key In).
- intros addr Lo Cap;change(w2n heap_limit)with scratchStart in Hi.
rewrite(f_equal memory F:memory z=memory f),(Above addr Lo Cap),(f_equal memory E:memory e=memory v),
(Hi addr Lo),(f_equal memory B:memory c=memory b),(High addr Lo),(f_equal memory A:memory a=memory s);reflexivity.
Qed.

Theorem launch_prelude_for msg input ctxt s0 k lower (d u s z o:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped s ->reached frame_dispatch_call d open_target z ->launch_for s msg ->has_word s(strlit "kind")(n2w 2) ->
(forall key,key=strlit "cm" \/List.In key resume_args ->FLOOKUP(locals z)key=FLOOKUP(locals s)key) ->qbb o ev rec s ->
evaluate(child_prelude,s)=(None,z) ->parent_push_fits s ev ->launch_for z msg /\parent_push_fits z ev /\
gas_cell z msg 32=gas_cell s msg 32.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M Hit
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & m & ca & sender & sp & fp & T & J & Floor & Cm & Cell & K & From & Read & Ms & Fs & Room & Sp & Fp) Kind Names I Pre Fits.
destruct(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u s z
D U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre)as(Words & Tz & Kz & All & Close & Above).
destruct(executing_scratch_ptr s ev rec(proj1(proj1 I)))as(top & H & Bound & Cap).
rewrite Sp in H;injection H as <-.
split.
2:{ split;[refine(fits_high s z ev Fe Fits _);intros addr L;apply Above;lia|].
pose proof(proj1 T)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit & Bound0 & _).
pose proof(w2n_lt hp);unfold gas_cell;apply Words;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Cells:forall i,i<176 ->gas_cell z m i=gas_cell s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k d open_target z _ D Root Hit (proj1 journal_globals_fixed))
(eq_trans(eq_sym(dispatch_journal input ctxt s0 k d _ s _ D Root Rd (proj1 journal_globals_fixed)))J)).
- unfold has_word;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|R];[now left|right;exact(created_key_keep s z _ _ _ _ _ _ All R)].
- unfold has_word;rewrite Names by (right;left;reflexivity);exact Ms.
- unfold has_word;rewrite Names by (right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End Qz2efd.

Module Qz2efe.
Import Parameters SourceSemantics SourceAllocation.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2406 Qz229a Qz2437 Qz242e Qz242a Qz243b Qz243f Qz2407 Qz2421 Qz22eb Qz182f Qzd54 Qzd4 Qz3 Qz1 Qz1c1f Qz2ed9 Qz250d Qz2502 Qz2eda Qz2ed8 Qz1c2a Qz188a Qz44f Qz1a9 Qz4a Qzde Qze50 Qz8b1 Qz23 Qz12a0 Qz1ebf Qz1bef Qz18 Qz186f Qz2ac Qz2e7a Qz5d5 Qz81 Qz54 Qz2efd Qze3 Qz1828 Qz5 Qz1cf9 Qz12ab Qz1e Qz159 Qz1c7 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition contract_for {F}(s:state 64 F) ev msg:=exists bs pl rows n bo arr tx log builder fence first ca sender,
frame_record ev /\active_child s ev /\
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
has_word s(strlit "sender_address")sender /\(separated_block_account_key bs sender \/created_key s bs tx msg fence first sender) /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n sponge_frontier<=w2n bs /\
has_word s(strlit "contract_address")ca /\created_key s bs tx msg fence first ca.

Lemma contract_gas_for (s t:S) ev msg:
contract_for s ev msg ->gas_step s t ev ->gas_locals s t ->contract_for t ev msg.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender &
Fr & Act & Ix & Sender & Key & J & Floor & K & Created) (G & D & B & W) Names.
assert(Outer:outer_frame s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(outer_effect s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(readable_key_regions bs tx msg fence first s t sender Pass Key)
(conj _(conj Floor(conj _(created_key_regions s t bs tx msg fence first ca Pass Created))))))))).
- unfold active_child;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp & old & fresh & warm & Ptr & Align & Lim & _).
destruct Ix as(R & Reads & Fields & Links).
refine(indexed_table_heap_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold heap_ptr_at;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply (proj2(proj2(proj2 Outer)));left.
assert(H:w2n heap_limit<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold has_word;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold has_word;rewrite Names by(left;reflexivity);exact K.
Qed.

Theorem flow_start_for (s w a stop:S) bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:
mapped s ->reached gc_rest2 s sc_call w ->reached gc_rest2 s (nonce_tail false)a ->
evaluate(nonce_tail false,a)=(v,stop) ->create_flow v ->
frame_record ev ->executing_stack_state s ev rec ->creation_keys s a ->
indexed_transfer_tables a bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word a(strlit "contract_address")ca ->has_word a(strlit "sender_address")sender ->
created_key a bs tx msg fence first ca ->readable_key bs tx msg fence first a sender ->launch_for w msg.
Proof.
intros M Sc Path Run Flow Fr Stack Keys Tables J Floor Ca Sender New Read.
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
unfold active_child in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(creation_marks a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(creation_message_run x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)
ltac:(rewrite G;exact Sa) ltac:(rewrite G;exact Fa) Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold gas_cell in A,B;rewrite W in A,B,Outside.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Site.
pose proof(start_identify s w site (proj1 M) Sc Site)as ->.

assert(Keep:preserves_reservations a site bs tx msg fence first).
{ intros owns R.
refine(runtime_tables_heap_frame a site bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj(creation_tables a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To(conj(created_key_keep a site _ _ _ _ _ _ Keep New)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Read as[Sep|R];[now left|right;exact(created_key_keep a site _ _ _ _ _ _ Keep R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.

Import ListNotations.

Theorem flow_contract_for msg input ctxt s0 k lower (d u s w last:S) ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d gc_rest2 s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
contract_for s ev msg ->executing_stack_state s ev rec ->
reached gc_rest2 s sc_call w ->evaluate(gc_rest2,s)=(v,last) ->create_flow v ->
launch_for w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run Flow.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.

destruct(contract_nonce_arm s last ev _ M (proj1(proj1 Stack)) Flow Run)as(x & y & Path & Gas & Names & Body).
destruct(contract_gas_for s x ev msg I Gas Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender &
Fr & Act & T & Addr & Key & J & Floor & Ca & New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(nonce_run x y false sender _ Mx Addr Flow Body)as(en & fin & rv & after & Site & Init & Arg & Nonce & Out & Loc & Next & Tail).
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(prelude_frame_tables x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te & Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:readable_key bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(created_key_keep x en _ _ _ _ _ _ (preserve_reservations_frame x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(indexed_nonce_reserved input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf & Keep).
destruct(prelude_frame_tables fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(created_key_keep en fin _ _ _ _ _ _ Keep Ke))as(Ta & Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
refine(flow_start_for s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v
M Sc Pa Tail Flow Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(executing_scratch_ptr s ev rec Stack)as(sp & Sp & _).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(nonce_keys_keep en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root (reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit (proj1 journal_globals_fixed));exact Je.
- unfold has_word;rewrite Loc;exact Ca.
- unfold has_word;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(created_key_keep fin after _ _ _ _ _ _ (preserve_reservations_frame fin after _ _ _ _ _ Out)
(created_key_keep en fin _ _ _ _ _ _ Keep R)).
Qed.

Theorem normal_contract_for msg input ctxt s0 k lower (d u s w last:S) ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d gc_rest2 s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
contract_for s ev msg ->executing_stack_state s ev rec ->
reached gc_rest2 s sc_call w ->evaluate(gc_rest2,s)=(Some(panSem.Return v),last) ->
launch_for w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
exact(flow_contract_for msg input ctxt s0 k lower d u s w last ev rec _ D U P Root Rd DRun Cut I Stack Sc Run
(or_introl(ex_intro _ v eq_refl))).
Qed.

(* Only a successful CREATE tail that reaches start_child needs a key.
   Keep the frame identities and the dispatch origin for the producer. *)
Definition receipt_contract_site {F}(d u:state 64 F) anchor :=
forall (second:bool) e h ev rec w last,
let handler:=function_body(if second then guestFn_op_create2 else guestFn_op_create) in
reached frame_dispatch_call d handler e ->state_frame e=state_frame d ->
reached handler e gc_rest2 h ->qbb d ev rec h ->
reached gc_rest2 h sc_call w ->
evaluate(gc_rest2,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->
state_frame u=state_frame last ->contract_for h ev anchor.
End Qz2efe.

Module Qz2eff.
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
Import Qz3 Qz229a Qzd4 Qz1a9 Qz8b1 Qz81 Qz5 Qz55 Qzde.
Import Qz2efe.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* Instantiate the launch proof once at the caller's message. *)
Definition creation_start_trace {F}(d u:state 64 F) (key:word 64) :=
forall anchor,receipt_contract_site d u anchor ->
exists bs tx fence first,created_key u bs tx anchor fence first key.

Definition creation_address {F}(d u:state 64 F) :=
exists child fresh m key,
active_child u child /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) /\
gas_cell u fresh 16=panSem.Word(n2w 2) /\gas_cell u child 112=panSem.Word m /\gas_cell u fresh 40=panSem.Word m /\gas_cell u m 32=panSem.Word key /\
w2n child+280<=w2n(m+n2w 32)%w /\creation_start_trace d u key.
End Qz2eff.
