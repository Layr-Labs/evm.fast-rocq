From Candidate Require Import ProofBatch0096 ProofBatch0083 ProofBatch0014 ProofBatch0000 ProofBatch0019 ProofBatch0006 ProofBatch0091 ProofBatch0095 ProofBatch0009 ProofBatch0067 ProofBatch0066 ProofBatch0004 ProofBatch0016 ProofBatch0054 ProofBatch0007 ProofBatch0077 ProofBatch0005 ProofBatch0003 ProofBatch0092 ProofBatch0058 ProofBatch0034 ProofBatch0094 ProofBatch0062 ProofBatch0001 ProofBatch0055 ProofBatch0086 ProofBatch0023 ProofBatch0027 ProofBatch0036 ProofBatch0084 ProofBatch0057 ProofBatch0042 ProofBatch0047 ProofBatch0015 ProofBatch0081 ProofBatch0056 ProofBatch0045 ProofBatch0082 ProofBatch0080 ProofBatch0063 ProofBatch0088 ProofBatch0073 ProofBatch0053 ProofBatch0043 ProofBatch0013 ProofBatch0044 ProofBatch0089 ProofBatch0079 ProofBatch0020 ProofBatch0076 ProofBatch0071 ProofBatch0072 ProofBatch0024 ProofBatch0064 ProofBatch0037 ProofBatch0022 ProofBatch0059 ProofBatch0018 ProofBatch0046 ProofBatch0078 ProofBatch0075 ProofBatch0035 ProofBatch0025 ProofBatch0070 ProofBatch0093 ProofBatch0033 ProofBatch0051 ProofBatch0065 ProofBatch0030 ProofBatch0012 ProofBatch0041 ProofBatch0061 ProofBatch0011 ProofBatch0026 ProofBatch0040 ProofBatch0090 ProofBatch0028 ProofBatch0085 ProofBatch0069 ProofBatch0038 ProofBatch0039 ProofBatch0029 ProofBatch0052 ProofBatch0074 ProofBatch0048 ProofBatch0049.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From InitE.Guest Require Ast HostMemory.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module Qz2300.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz22f2 Qz22f6 Qz22f7 Qz1c02 Qz1d0 Qz15 Qz274 Qzc4 Qz207e Qz22f4 Qz22f5 Qz2233 Qz12c Qz1418 Qz13eb Qz96 Qz206 Qz203 Qzd9f Qz1e Qz13b8 Qzfa Qzeb Qz1928 Qz1c06 Qza0 Qzd81 Qzf Qz6f.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz1c4a Qz207a Qz22fa Qz20af Qz22fd Qz20e4 Qzfc5 Qzaf Qz45e Qz9b Qz200 Qz20b0 Qz22f9 Qz21fe Qz118b.

Import Qz22ff Qz20d3 Qz20d2 BBCopy Qz26 Qz118f Qze6a.

Definition residual_call_damage (s t:S):Prop:=
exists j,source_work statement_steps frame_iteration s=Some j /\
(cleanup_step s t j \/ ~cleanup_step s t j /\exists pc (op:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w op)) /\
~priced_stack_at (frame_call_state(before_selection s)pc) op /\
List.In(w2n op)packet_writers /\ ~ (160<=w2n op<=164)).

Lemma classify_call_damage input ctxt s0 k (s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_iteration s ->
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record s tx ->w2n sponge_frontier<=w2n bs ->guest_arenas s ->
copy_ready s ->log_ready s bs tx msg fence first ->
(forall v,~packet_range_failure s v) ->
(forall e,active_child s e ->placed_frame_buffer s e) ->
evaluate(frame_iteration,s)=(None,t) ->
((located_target s msg bs /\~located_target t msg bs) \/mark_damage s t tx) ->
unpriced_damage s t ->residual_call_damage s t.
Proof.
intros D start Site M ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & Chain) & Prefix & _)
R Order Sponge Arena Copy Logs Ranges Buf Run Bad (j & W & Cases).
exists j;split;[exact W|].
destruct(classic(cleanup_step s t j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
destruct Cases as[Done|(pc & op & Pc & Fetch & Other)];[contradiction|].
exists pc,op;refine(conj Pc(conj Fetch(conj Other _))).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(p & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=frame_call_state(before_selection s)pc)in *.
pose proof R as(hp & _ & _ & _ & Ptr & _ & Max & BT & Tx & Fence & Msg & Bound & Bs & _).
change(w2n heap_limit)with scratchStart in Max.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
assert(NotLog:~(160<=w2n op<=164)).
{ intro Range.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(log_damage_safe start en u t root stack ev rec tail l (w2n op) bs pl rows n bo arr tx log builder msg fence first
M0 Dispatch Range Fetch M Nest Xs (Buf ev Ev) Arena Copy (runtime_message_tables_same_data s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl R)
(reserved_log_transfer s en bs tx msg fence first ev eq_refl (Logs ev Ev)) Call End)as(Target & Marks).
destruct Bad as[(Before & After)|Damage];[exact(After(Target Before))|apply Marks].
destruct Damage as(spec & h & r & stop & broken & Kind0 & H & Slot & Tr & Rest).
exists spec,h,r,stop,broken;refine(conj Kind0(conj H(conj Slot(conj _ Rest)))).
exact(truncate_row_segments s en h r Tr eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
split;[|exact NotLog].
apply NNPP;intro Excluded.
assert(Kind:(w2n op=64 \/w2n op=92) \/read_arithmetic op \/read_memory_code s (w2n op)).
{ apply NNPP;intro No.
assert(Case:read_case(w2n op))by(exact(pending_read_byte _ op (fun A=>No(or_intror(or_introl A)))
(fun B=>No(or_introl(or_introl B)))(fun T=>No(or_introl(or_intror T))) Other)).
destruct(memory_partition s _ (fun B=>No(or_intror(or_intror B))) Case)as[Writers|(_ & Fail)].
- exact(Excluded Writers).
- exact(Ranges _ Fail). }
assert(Fields:call_fields_kept en u ev tx).
{ destruct Kind as[Lookup|Rest].
{ exact(lookup_call_fields input ctxt s0 k en u root stack ev rec tail l (w2n op) bs tx msg fence first
D Dispatch Lookup Fetch M Nest Xs (reserved_chain_mg s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl (Chain ev rec tail(conj Ev(conj Cur Spill))))
(owned_packet_frame s en _ _ _ _ _ eq_refl Prefix) Call). }
apply(call_fields_later en u ev bs tx ltac:(lia)).
destruct Rest as[Ar|Mem].
- exact(arithmetic_call_fields input ctxt s0 k en u root stack ev rec tail l op bs D
Dispatch Ar Fetch Bs ltac:(lia) Nest Xs Call).
- destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
exact(memory_call_fields input ctxt s0 k en u ev rec op bs hp D Dispatch Mem Fetch Ptr Max Sponge M Arena (Buf ev Ev) Fe Gap (proj1 Xs) Call). }
destruct Fields as(Active & Low & High).
assert(Keep:call_fields_kept s t ev tx).
{ split;[change(active_child (state_frame t) ev);rewrite End;exact Active|].
split.
- intros h H MaxH a L U;rewrite(f_equal memory End:memory t=memory u);exact(Low h H MaxH a L U).
- intros a A;rewrite(f_equal memory End:memory t=memory u);exact(High a A). }
destruct(kept_call_fields_safe s t ev bs pl rows n bo arr tx log builder msg fence first R Order Ev Keep)as(Target & Marks).
destruct Bad as[(Before & After)|Damage];[exact(After(Target Before))|exact(Marks Damage)].
Qed.
End Qz2300.

Module Qz2301.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d87 Qz2266 Qz1d88 Qz20da Qzd Qzb Qz2e8 Qz362 Qz1d91 Qz45e Qz200 Qz26 Qz483 Qz1c07 Qz1cb5 Qzf33 Qz1e Qze13 Qz13b8 Qzfa Qz11e9 Qz2ef Qz7ca Qzeb Qz1d0 Qza14 Qza0 Qza1 Qz1930 Qz1e3 Qzf Qz1ced Qz15 Qz6f Qz1b2b Qzee5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.

Theorem account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
kept_class ev rec addr ->handler_outside ev rec addr ->operand_untouched ev addr ->w2n rec<=w2n addr ->
cellP s ev rec addr(memory s addr) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
memory t addr=memory s addr.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Cls Hand Unt Rx Live Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys (function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
cellP y ev rec addr(memory s addr)).
{ intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H.
assert(Ty:lower<=clock y)by exact(N.le_trans _ _ _ Time H).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Visit.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal (@memory_globals _)Eq) Live)as Ch.
destruct Kind as[->|[->| ->]].
- destruct account_charge_checked as(Cc & Ka & Kc).
exact(lookup_tail_cell false input ctxt s0 k _ bal_charge bal_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_balance_shape (proj1 account_tails_checked) Cc Ka Kc (fun _=>Order) Visit (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct account_charge_checked as(Cc & Ka & Kc).
exact(lookup_tail_cell false input ctxt s0 k _ bal_charge Qz1d87.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodehash_shape (proj2 account_tails_checked) Cc Ka Kc (fun _=>Order) Visit (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct (proj2 size_checks) as(Cc & Ka & Kc).
exact(lookup_tail_cell true input ctxt s0 k _ size_charge size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodesize_shape (proj1 size_checks) Cc Ka Kc (fun _=>Order) Visit (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Cls Unt Rx Lo Ch).
}
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec addr(memory s addr)).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main sys en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(cellP_data y z ev rec addr _ (f_equal (@memory_globals _)Fin)(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main sys en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(cellP_data y z ev rec addr _ (f_equal (@memory_globals _)Fin)(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t (n2w op) kk(proj1 Ms)Fetch Call W)as(z & j & Work & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qz2301.

Module Qz2302.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1d87 Qz20f0 Qz2301 Qz12c Qzd Qz13eb Qz45e Qz200 Qz96 Qzd9f Qzfc5 Qz26 Qz1e Qz95b Qze13 Qz13b8 Qzfa Qz7ca Qz1d0 Qzf Qz15 Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Lemma account_message_frame input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
copy_ready s ->placed_frame_buffer s ev ->guest_arenas s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
active_child t ev /\gas_cell t ev 112=gas_cell s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main Kind Sys Site U P Time Floor Order Live Copy Buf Arena Fetch Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof Live as(N & J & ((Ev & Cur & Empty & St) & L) & Ix).
pose proof(proj1(proj1 J))as Sx.
pose proof(executing_stack_floor s ev rec Sx)as Rec.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(copy_cells s ev Buf Arena (Copy ev Ev))as(H32 & _ & _ & Align & _).
assert(Price:exists code,account_opcode code=(n2w op:word 64)).
{ destruct Kind as[->|[->| ->]];[exists ReadBalance|exists ReadHash|exists ReadSize];reflexivity. }
destruct Price as(code & Id).
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Site (surjective_pairing (evaluate(main,sys))) Call))as Low.
destruct(account_dispatch_metered code input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D M Sys Site Time Copy Buf Live Floor U P ltac:(now rewrite Id) Call Low (ex_intro _ _ (conj H32 Align)))as(((New & _) & Obs) & _).
split;[exact(proj1 New)|split].
2:{ intros x Above;apply Obs;split;[now right|].
intro E;rewrite E,frame_slot_offset in Above by(pose proof(w2n_lt ev);lia);lia. }
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia).
unfold gas_cell.
refine(account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _
D Kind Sys Site U P Time Floor Order N Rec J Ix L _ _ _ _ (conj Sx(conj _ eq_refl)) Fetch Call).
- split;[right;rewrite Off by lia;lia|intros i I;apply Ne;cbn in I;lia].
- split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;rewrite R32,Off in E by lia;lia].
- split;[apply Ne;lia|rewrite Off by lia;lia].
- rewrite Off by lia;lia.
- destruct St as(base & sp & cap & fp & top & B & Sp & C & Size & Limit & Lw & Fitb & _).
intros base' cap' Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;rewrite Off by lia;lia.
Qed.
End Qz2302.

Module Qz2303.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import BBCopy Qz2302 Qz207e Qz2233 Qz12c Qzd Qz45e Qz200 Qz274 Qz206 Qz203 Qzc4 Qzd9f Qzfc5 Qz1bc3 Qz1ae7 Qz1e Qzfa Qz7ca Qzeb Qz1c4a Qz1c02 Qz1d0 Qza0 Qz1e3 Qzf Qz15 Qz6f Qzaf.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).





Definition root_account_damage (s t:S) msg:Prop:=
forall j pc (op:word 8),source_work statement_steps frame_iteration s=Some j ->
~cleanup_step s t j ->eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w op)) ->
w2n op=49 \/w2n op=63 \/w2n op=59 ->
(exists ev,active_child s ev /\gas_cell s ev 112=panSem.Word msg /\
active_child t ev /\gas_cell t ev 112=panSem.Word msg) /\
gas_cell t msg 32<>gas_cell s msg 32.

Lemma account_target_loss input ctxt s0 k sys lower (s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
guest_arenas s ->copy_ready s ->(forall e,active_child s e ->placed_frame_buffer s e) ->
evaluate(frame_iteration,s)=(None,t) ->
located_target s msg bs ->~located_target t msg bs ->root_account_damage s t msg.
Proof.
intros D start main Sys Site U P Time Floor M ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & Chain) & _)
Joint Arena Copy Buf Run Located Bad j pc op W Non Pc Fetch Kind.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(p & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=frame_call_state(before_selection s)pc)in *.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(joint_frame bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)
as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
change(active_child s child)in E';unfold active_child in E';rewrite Ev in E';injection E' as <-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D (reached_trans _ _ _ _ _ _ Sys Dispatch) Bs Ts BT ltac:(lia))as Order.
destruct(account_message_frame input ctxt s0 k sys en u (w2n op) lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Sys Dispatch U P Time Floor Order
(conj Nest(conj(conj Xs(conj(reserved_chain_mg s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl
(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl)))(conj(conj(proj1 Live)L)Ix)))
Copy (Buf ev Ev) Arena Fetch Call)as(New & Ptr & High).
assert(Et:active_child t ev)by(change(active_child(state_frame t)ev);rewrite End;exact New).
assert(Keep:gas_cell t ev 112=gas_cell s ev 112)by(unfold gas_cell;rewrite(f_equal memory End:memory t=memory u);exact Ptr).
destruct(Located ev Ev)as(pm & addr & Slot & Field & Key & Place).
assert(Diff:gas_cell t pm 32<>gas_cell s pm 32).
{ intro Same;apply Bad;intros child Act.
unfold active_child in Act,Et;rewrite Et in Act;injection Act as <-.
exists pm,addr;exact(conj(eq_trans Keep Slot)(conj(eq_trans Same Field)(conj Key Place))). }
destruct Place as[->|Above].
- split;[exists ev;rewrite Keep;auto|exact Diff].
- exfalso;apply Diff;unfold gas_cell;rewrite(f_equal memory End:memory t=memory u);exact(High _ Above).
Qed.
End Qz2303.

Module Qz2304.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz21ff Qz2300 Qz21fe Qz207e Qz22f0 Qz2303 Qzd Qz45e Qz200 Qz274 Qz206 Qz203 Qzc4 Qzd9f Qz1bc3 Qz1ae7 Qz1e Qzfa Qz7ca Qzeb Qz1c4a Qz1c02 Qz1d0 Qz1e3 Qzf Qz15 Qz6f.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).






Definition account_reader_step (s t:S):Prop:=
exists j pc (op:word 8),source_work statement_steps frame_iteration s=Some j /\
~cleanup_step s t j /\eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w op)) /\
(w2n op=49 \/w2n op=63 \/w2n op=59).

Definition other_record_damage (s t:S):Prop:=residual_call_damage s t /\~account_reader_step s t.




Lemma other_target_damage (s t:S) tx msg:
residual_call_damage s t ->root_account_damage s t msg ->
(account_reader_step s t ->call_records s t tx msg) ->other_record_damage s t.
Proof.
intros Res Root Keep;split;[exact Res|intro Hit].
pose proof(proj1(Keep Hit))as Same.
destruct Hit as(j & pc & op & W & Non & Pc & Fetch & Kind).
exact(proj2(Root j pc op W Non Pc Fetch ltac:(tauto))Same).
Qed.

Lemma account_reader_records input ctxt s0 k sys lower (s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(frame_iteration,s)=(None,t) ->
account_reader_step s t ->call_records s t tx msg.
Proof.
intros D start main Sys Site U P Time Floor M ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & Chain) & _)
Joint Run (j & pc & op & W & Non & Pc & Fetch & Kind).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(p & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=frame_call_state(before_selection s)pc)in *.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(joint_frame bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)
as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
change(active_child s child)in E';unfold active_child in E';rewrite Ev in E';injection E' as <-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D (reached_trans _ _ _ _ _ _ Sys Dispatch) Bs Ts BT ltac:(lia))as Order.
pose proof(account_dispatch_records input ctxt s0 k sys en u (w2n op) lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Sys Dispatch U P Time Floor Order Nest Lo
(conj Xs(conj(reserved_chain_mg s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl
(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl))) Ix L Fetch Call)as Effect.
exact(call_records_trans s en t tx msg (call_records_frame s en tx msg eq_refl)
(call_records_trans en u t tx msg (proj2 Effect) (call_records_frame u t tx msg End))).
Qed.
End Qz2304.

Module Qz2305.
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
Import Qz2249 Qz22e6 Qzd Qzb Qz2e8 Qz362 Qz200 Qz136 Qzd9f Qz483 Qz1c07 Qz1e Qzfa Qzeb Qz1d0 Qza0 Qza1 Qz13fd Qz1930 Qzf Qz1ced Qz6f Qzee5.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Lemma simple_records_cell_dispatch {F} main(start a out:state 64 F)ev rec op addr bs pl rows n bo arr tx log builder msg fence first:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
handler_outside ev rec addr ->
let Q:=records_effect bs pl rows n bo arr tx log builder msg fence first a in
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
Q y /\cellP y ev rec addr(memory a addr)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->Q out /\active_child out ev /\memory out addr=memory a addr.
Proof.
intros Byte Site Fetch M Fe Gap Low Hand Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x /\cellP x ev rec addr(memory a addr) ->Q y /\cellP y ev rec addr(memory a addr)).
{ intros x y SF (I & St);split;[exact(records_restore bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(cellP_data x y ev rec addr _ (f_equal (@memory_globals _) SF) St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z /\cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(I & ((E & _) & _) & _ & Same).
exact(conj(records_restore bs pl rows n bo arr tx log builder msg fence first a z (set_locals(locals a)z) eq_refl I)(conj E Same)).
- destruct(Act z _ Run eq_refl)as(Qz & ((Ez & Cz & Bz & Sz) & _) & _ & Same).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
destruct(exception_frame_keys entry u ev rec err v [strlit "ev"] eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(KeysEv & Keep).
split.
2:{ split.
- unfold active_child;rewrite(f_equal globals End:globals out=globals u),KeysEv by(now left);exact Ez.
- rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same. }
apply(records_restore bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(records_low bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+ intros key I;apply Keys;apply in_or_app;now left.
+ intros loc Hi;apply Words;lia.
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
Import Qzeec Qz1ceb Qze14 Qz12c Qzd Qzb Qze93 Qz96 Qz136 Qzd9f Qz483 Qz487 Qz1e Qzfa Qzeeb Qz1d0 Qza0 Qzf.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
(* The account read may grow the heap. Pass its resulting invariant to the
   actual stack-push tail, together with the address read from the message. *)
Theorem selfbalance_located_body {F} root (start s t:state 64 F) ev msg target r
(P:state 64 F->Prop):
reached root start (function_body guestFn_op_selfbalance) s ->mapped s ->frame_record ev ->
(w2n msg+40<=scratchStart \/w2n ev+280<=w2n(msg+n2w 32)%w) ->gas_cell s ev 112=Word msg ->gas_cell s msg 32=Word target ->
(forall x,P x ->active_child x ev) ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall stmt x y o fuel,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped x ->P x ->evaluate(stmt,x)=(o,y) ->launch_flow o ->P y) ->
(forall en z v,reached root start (function_body guestFn_get_account) en ->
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
assert(Enter:Qz1d0.entry_call mid(strlit "get_account")[balance_target](function_body guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(function_body guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(function_body guestFn_get_account,set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(function_body guestFn_get_account,en))in Run.
destruct(evaluate(function_body guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(Getter en z v GetAt eq_refl (Frame mid en eq_refl Lmid) Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as <- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl (mapped_preserved _ _ _ _ Body Mm) (Frame z last eq_refl Lz) Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(no_dispatch_nonfee_error (strlit "get_account") eq_refl _ _ _ _ Look en z ex (proj1 Mm) Body).
Qed.
End Qz2306.

Module Qz2307.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz1ce9 Qz2249 Qz21dd Qz2266 Qz2276 Qz22e6 Qz2306 Qz12c Qzd Qz1cc8 Qz45e Qz26 Qz120e Qz1eda Qz11a8 Qz483 Qz1c07 Qz1cb5 Qzf33 Qzf38 Qz1e Qze13 Qz13b8 Qz11e9 Qz2ef Qz7ca Qz1d0 Qza14 Qza1 Qz1e3 Qzf Qz1d85 Qz15 Qz1b2b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem selfbalance_records input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz15.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
separated_block_account_key bs target ->
kept_class ev rec addr ->w2n rec<=w2n addr ->
let P:=fun s=>cellP s ev rec addr(memory h addr) /\
records_effect bs pl rows n bo arr tx log builder msg fence first h s /\rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Cl High P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(selfbalance_located_body body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & _ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Cell & Rows & J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cellP_data x y ev rec addr _ (f_equal (@memory_globals _) F) Cell)|].
split;[exact(records_restore bs pl rows n bo arr tx log builder msg fence first h x y F Rows)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx (Cell & Rows & J & Ix & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(phrase_cell stmt x y ev rec fuel o addr _ Check Mx Fr Gap Cl Cell Call Flow)|].
split;[exact(records_stack bs pl rows n bo arr tx log builder msg fence first stmt h x y ev rec fuel o Check Mx Fr St Call Flow Rows)|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))).
- intros en z v Site Key (Cell & Rows & J & Ix & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:lookup_key en bs tx target).
{ destruct TK as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)as Jz.
pose proof(proj2(account_region_frame input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L) Floor target Kp Kb Key))as Keep.
split;[exact(high_cell_step en z ev rec addr _ Fr Gap High Cell (proj1(proj1 Jz)) Keep)|].
split.
{ refine(records_trans bs pl rows n bo arr tx log builder msg fence first h en z Rows _).
exact(account_records_effect input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) Floor target Kp Kb Key (proj1 Rows)). }
split.
+ exact Jz.
+ exact(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get).
Qed.
End Qz2307.

Module Qz2308.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d87 Qz2249 Qz21e3 Qz2305 Qz2307 Qz12c Qzd Qz362 Qz45e Qz200 Qz96 Qzd9f Qz26 Qz1c07 Qz1cb5 Qzf33 Qz1e Qze13 Qz13b8 Qz11e9 Qz2ef Qz7ca Qz1d0 Qza1 Qz1e3 Qzf Qz15 Qz1b2b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem selfbalance_dispatch_records input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
target_location s ev msg bs ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->
records_effect bs pl rows n bo arr tx log builder msg fence first s t /\active_child t ev /\memory t x=memory s x.
Proof.
intros D start main body Sys At U V Time Floor Order N (cm & target & C & Target & TK & Place) Lo J Ix L Fetch Call x Where.
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Top & _ & _ & _ & Msg & Bound & _).
change(w2n hp<=scratchStart)in Top;lia. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
pose proof(proj1(proj1 J))as Sx.
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
refine(simple_records_cell_dispatch main sys s t ev rec 71 x bs pl rows n bo arr tx log builder msg fence first (or_introl eq_refl) At Fetch Ms Fr Gap Lo Hd _ Call).
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & (_ & Lh) & Ih).
pose proof(records_frame bs pl rows n bo arr tx log builder msg fence first h h (proj1 Lh) eq_refl)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:gas_cell h ev 112=Word cm)by(unfold gas_cell;rewrite Mem;exact C).
assert(Th:gas_cell h cm 32=Word target)by(unfold gas_cell;rewrite Mem;exact Target).
assert(Chx:cellP h ev rec x(memory h x))by(rewrite Mem;exact(cellP_data s h ev rec x _ (f_equal (@memory_globals _) Eq) Cell)).
destruct(selfbalance_records input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b x
D Sys Site U V Time Floor Order N Lim Ch Th TK Cls ltac:(lia)
(conj Chx (conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh)))) Run Good)as(Cy & By & Jy & _).
rewrite Mem in Cy.
exact(conj (records_trans bs pl rows n bo arr tx log builder msg fence first s h y (records_frame bs pl rows n bo arr tx log builder msg fence first s h (proj1 L) Eq) By) Cy).
Qed.
End Qz2308.

Module Qz2309.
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
Import Qzd80 Qz21ff Qz12c Qzd Qzb Qz1734 Qz96 Qzd6c Qzdee Qz1e Qzf0f Qze00 Qzf12 Qzdff Qzd81 Qzf Qz819 Qza12 Qz1aa8 Qz848 Qz1a0 Qzd7b Qz89e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.





(* Journal writers update one transaction table. Its siblings need the
   original node words even if insertion relocates the destination. *)
Lemma call_records_peer {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->(forall spec,call_mark spec ->record_offset sp<>record_offset spec) ->
gas_cell s tx(record_offset sp)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
call_records s t tx msg.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Post Sp Off Field M T Body.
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
refine(call_records_rows s t bs pl rows n bo arr tx log builder msg fence first Post D B _ _ _).
- unfold gas_cell;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s h hp r q (proj1 Tr) (proj1(proj1 Group q I)) Same)as Id;subst r.
assert(Ne:table_address item<>table_address q).
{ rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist;rewrite map_app in Dist.
exact(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))sp spec _ _ Sp Member (Off spec Kind) Sl (proj1 Binding)). }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End (fun c k=>Peer b len c k Seg)Cell).
Qed.

Lemma call_records_journal {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp next:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->w2n log+journal_bytes<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp next log ->
call_records s t tx msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & _ & TF & FM & MF & FH & _ & _ & _ & Tx & _ & Group & _) Post Hp After D B W.
unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-.
refine(call_records_rows s t bs pl rows n bo arr tx log builder msg fence first Post D B _ _ _).
- unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s h hp r q (proj1 Tr) (proj1(proj1 Group q I)) Same)as Id;subst r.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(proj2(proj1 Group q I)log journal_bytes b len Own Seg)as Apart.
unfold contained_word in Cell;unfold segment_apart in Apart;apply W;lia.
Qed.
End Qz2309.

Module Qz230a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz21dd Qz1f1e Qz1a72 Qzd77 Qz12c Qzd Qz1c13 Qzb Qz1733 Qz170b Qz1a9c Qz96 Qzd6c Qzdee Qz281 Qz1e Qze02 Qz2ef Qzd78 Qz1d0 Qza0 Qzf0f Qz18b8 Qz1a63 Qz1e97 Qzdf4 Qz1607 Qz11b7 Qz1a68 Qzf20 Qzf Qz819 Qza12 Qz15 Qza01 Qz848 Qz1a0 Qze6a Qze32 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma beacon_runtime_frame_only {F}(s t:state 64 F)bs tx msg fence first owns:
state_frame t=state_frame s ->runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Eq Rt.
apply(runtime_tables_heap_frame s t bs tx msg fence first owns Rt(f_equal(@memaddrs 64 F)Eq)(f_equal(@be 64 F)Eq)).
- intros k _;change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals s)k);now rewrite Eq.
- intros a _;change(memory(state_frame t)a=memory s a);now rewrite Eq.
Qed.

Lemma transient_region_entry {F}(s en:state 64 F)bs tx log msg fence first hp top nj rn tab owns:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owns log journal_bytes ->
owner_hist s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->gas_cell s tx 64=Word tab ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->
memaddrs en=memaddrs s ->be en=be s ->journal_write_frame s en hp top log ->
runtime_tables_owning en bs tx msg fence first owns /\heap_ptr_at en top /\gas_cell en tx 64=Word tab /\exists r,table_address r=tab /\truncate_row en top r.
Proof.
intros M P H Al Span Before After Own O N Slot Ge De Be Jf.
pose proof P as(h & _ & _ & _ & Ptr & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(reserved_tables_across_journal s en bs tx msg fence first hp top owns log P H Hen Al Span Before After Own _ _ De Be (fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate.
- split;[exact Hen|split].
+ unfold gas_cell;rewrite Jf;[exact Slot|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
+ destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r & Sr & Tr & Far & _).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(truncate_row_raise_bound en hp top r);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp r Tr De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp r b len Tr Seg).
pose proof(Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia.
Qed.

Theorem transient_journal_regions {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->floored_rows s bs pl rows n bo arr tx rowfloor log kbuf address (BuilderKeyBuffer buf) msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 64=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->
((exists value,has_word s(strlit "value")value /\reached Qz15.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached Qz15.entry_call start(function_body guestFn_jdel)s /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->preserves_regions s t bs tx msg fence first.
Proof.
intros Ms (prior & (rn & N & _ & D & _ & R & O & _) & _) Before After Slot T K Cases extra Rt.
set(owns:=fun b len=>extra b len \/message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len).
assert(Pair:runtime_tables_owning s bs tx msg fence first owns)by exact(combine_runtime_regions s bs tx msg fence first extra _ Rt R).
exists owns;split;[|intros;now left].
assert(Own:owns log journal_bytes)by(right;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz15.entry_call start s t hp log tab (block_key_address bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
assert(Buf:owns (block_key_address bs) 64)by(right;left;left;unfold withdrawal_block_regions;right;right;right;left;left;left;split;reflexivity).
destruct(undo_tables en fin bs tx msg fence first (Build_record_table 64 52 56 8) tab (block_key_address bs) value rv owns
ltac:(right;left;left;left;auto) ltac:(right;left;right;auto) ltac:(right;right;auto)
(path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10) (transient_undo_key en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)
Se Te Ke Ve Ev)as(Pfin & _).
exact(beacon_runtime_frame_only fin t bs tx msg fence first owns Ft Pfin).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jdel_writer_frame Qz15.entry_call start s t hp log tab (block_key_address bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ injection Same as Mem Glob.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(reserved_tables_across_journal s t bs tx msg fence first hp hp owns log Pair H _ Al (conj(N.le_refl _)Lim) Before After Own _ _ Dom Byte _).
* unfold heap_ptr_at;rewrite Glob;exact H.
* now rewrite Glob.
* now rewrite Glob.
* intros a _ _;now rewrite Mem.
+ destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
apply(beacon_runtime_frame_only fin t bs tx msg fence first owns Ft).
refine(proj1(reserved_linked_delete en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields
(Build_record_table 64 52 56 8) tab rv owns ltac:(intros;now right) Pen ltac:(cbn;auto 10) Se (path_mapped _ _ _ _ Ms AtE) Te Ev _)).
intros _ h q _ ((_ & Field) & _) Ready;change(gas_cell en tx 64=Word(table_address q))in Field;rewrite Se in Field.
assert(q=r)by(apply(reusable_address_unique en h next q r Ready(proj1 Tr));congruence).
subst q;exact(proj2 Tr).
Qed.
End Qz230a.

Module Qz230b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz21ff Qz22e9 Qz2309 Qz230a Qzd77 Qz12c Qzd Qzb Qz1a9c Qzd6c Qz1e Qz2ef Qz1d0 Qzf2c Qz1e97 Qzdf4 Qzd81 Qzf Qz15 Qza01 Qz848.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem transient_journal_records {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->floored_rows s bs pl rows n bo arr tx rowfloor log kbuf address (BuilderKeyBuffer buf) msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 64=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->
((exists value,has_word s(strlit "value")value /\reached Qz15.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached Qz15.entry_call start(function_body guestFn_jdel)s /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
runtime_message_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
call_records s t tx msg.
Proof.
intros Ms (prior & (rn & N & _ & D & _ & R & O & _) & _) Before After Slot T K Cases Post.
set(owns:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
assert(Own:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz15.entry_call start s t hp log tab (block_key_address bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(call_records_trans s en t tx msg
(call_records_journal s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp next R Pen H After De Be Jf) _).
refine(call_records_trans en fin t tx msg _ (call_records_frame fin t tx msg Ft)).
refine(call_records_peer en fin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(Build_record_table 64 52 56 8) tab rv Pen (runtime_msg_state_frame t fin _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Ft) Post)
ltac:(cbn;auto 10) ltac:(intros spec [->| ->];cbn;lia) Se (path_mapped _ _ _ _ Ms AtE) Te _).
left;exists (block_key_address bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jdel_writer_frame Qz15.entry_call start s t hp log tab (block_key_address bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(call_records_data s t tx msg Same Dom Byte).
+ destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(call_records_trans s en t tx msg
(call_records_journal s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp next R Pen H After De Be Jf) _).
refine(call_records_trans en fin t tx msg _ (call_records_frame fin t tx msg Ft)).
refine(call_records_peer en fin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(Build_record_table 64 52 56 8) tab rv Pen (runtime_msg_state_frame t fin _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Ft) Post)
ltac:(cbn;auto 10) ltac:(intros spec [->| ->];cbn;lia) Se (path_mapped _ _ _ _ Ms AtE) Te _).
now right.
Qed.
End Qz230b.

Module Qz230c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz21ff Qz1d89 Qz230b Qz1f29 Qzd77 Qzb Qz1709 Qz1727 Qz1a9c Qz169f Qzd6c Qz1e Qz1257 Qz1dd Qz30f Qz1e9d Qz1d0 Qzf2c Qzd81 Qzf Qz15 Qza01 Qzc7 Qz12ce.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Theorem transient_tail_records {F}(start u t:state 64 F) f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz15.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word u(strlit "k")(block_key_address bs) ->
floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->call_records u t tx msg.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz1d0.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(rows_frame_step u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(call_records_trans u en _ tx msg (call_records_frame u en tx msg eq_refl) _).
refine(call_records_trans en z _ tx msg _ (call_records_frame z (empty_locals(set_locals(locals u)z)) tx msg eq_refl)).
refine(transient_journal_records start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _ (runtime_msg_state_frame (empty_locals(set_locals(locals u)z)) z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qz1257.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
right;exact(conj Visit Body).
Qed.
End Qz230c.

Module Qz230d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2e9 Qz505 Qz2c1 Qz21ff Qz22ae Qz1d89 Qz1f2b Qz1db1 Qz1cdb Qz230c Qz1038 Qzd77 Qzd Qzb Qz16f2 Qz1b8 Qz170b Qz1a9c Qz1700 Qz169f Qzd6c Qz1e Qze13 Qzb0 Qz2ef Qz165e Qz1257 Qz1d0 Qzf2c Qz1e3 Qzd81 Qzf Qz1029 Qz15 Qza01 Qz84f Qz1726 Qz1a0 Qz9b.
Import Qz1701.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Theorem transient_records {F}(start e t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz15.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->call_records e t tx msg.
Proof.
intros builder P M0 At (Early & _) KeyGap After Sk So Rows Run Post.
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
pose proof(Qz169f.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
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
pose proof(key_buffer_records e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia)
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W R)as Pair2.
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with |-call_records _ ?last _ _=>
pose proof(runtime_msg_state_frame last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;
refine(call_records_trans e t2 last tx msg _ (call_records_frame t2 last tx msg eq_refl)) end.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(call_records_trans e x2 t2 tx msg Pair2 _).
exact(transient_tail_records start x2 t2 (strlit "jdel") [] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) Before After K2 R2 Ey Tables2).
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
lazymatch goal with |-call_records _ ?last _ _=>
pose proof(runtime_msg_state_frame last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;
refine(call_records_trans e t4 last tx msg _ (call_records_frame t4 last tx msg eq_refl)) end.
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
refine(call_records_trans e x2 t4 tx msg Pair2 _).
refine(call_records_trans x2 x5 t4 tx msg _ _).
+ pose proof R2 as(_ & (_ & _ & _ & _ & _ & RM2 & _) & _).
pose proof R5 as(_ & (_ & _ & _ & _ & _ & RM5 & _) & _).
refine(call_records_heap x2 x5 bs pl rows n bo arr tx log builder msg fence first h RM2 RM5 _ (eq_trans D5 D4') (eq_trans B5 B4) (fun a _=>Keep a)).
unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ exact(transient_tail_records start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qz230d.

Module Qz230e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzef2 Qzeec Qz505 Qz2249 Qz2266 Qz21ff Qz1f2f Qz1d9b Qz1d8a Qz1f2d Qz22e6 Qz1d89 Qz1db0 Qz230d Qz1f2c Qz1db3 Qz1f50 Qz1db2 Qzd77 Qz12c Qzd Qz258 Qz170c Qz1a9c Qz96 Qz136 Qz1ccc Qz169f Qzd6c Qz483 Qz1c07 Qz1033 Qz1e Qze13 Qz1bf6 Qz959 Qz2ef Qz95a Qz1257 Qz1d0 Qza1 Qz1248 Qz1967 Qz1e3 Qzf Qz819 Qz13c1 Qz1029 Qz15 Qz13fe Qz1b2b Qza01 Qz84f Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem tstore_records {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz15.entry_call start(function_body guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
(forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
scratchStart<=w2n rec ->(kept_class ev rec addr /\w2n rec<=w2n addr) ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
records_effect bs pl rows n bo arr tx log builder msg fence first h t /\cellP t ev rec addr(memory h addr).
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
set(P:=fun x=>Q x /\records_effect bs pl rows n bo arr tx log builder msg fence first h x /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B (Rx & PairX & Slot & Current).
split;[|split].
2:{ exact(records_operand bs pl rows n bo arr tx log builder msg fence first h x y
(conj(f_equal snd E)(conj D(conj B (fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory y=memory x))))) PairX). }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(operand_rows x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM0 & _) & _).
pose proof(records_frame bs pl rows n bo arr tx log builder msg fence first h h RM0 eq_refl)as Id.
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
2:{ refine(records_low bs pl rows n bo arr tx log builder msg fence first h x z PairX D B _ LowW).
intros name I;apply Keys;cbn in I|-*;tauto. }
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
+ pose proof(evm_buffer_rows x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)
as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(proj1 PairX)as(top & _ & _ & _ & Ptr & _).
refine(records_trans bs pl rows n bo arr tx log builder msg fence first h x z PairX
(records_heap_words bs pl rows n bo arr tx log builder msg fence first x z top (proj1 PairX) RMz Ptr D B _)).
intros;apply Words;right;lia.
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(high_cell_step x z ev rec addr _ Fr Gap (proj2 Clear) Current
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
pose proof(high_cell_step x z ev rec addr _ Fr Gap (proj2 Clear) Current
(executing_stack_high_keys x z ev rec Fr Gap (transient_frame_keys x z args b ls rt o C En Body) High (proj1 Current)) High)as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(Qz13c1.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1257.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
refine(records_trans bs pl rows n bo arr tx log builder msg fence first h x z PairX (conj RMz _)).
refine(call_records_trans x en z tx msg (call_records_frame x en tx msg eq_refl) _).
exact(transient_records start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1257.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body RMz).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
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
Import Parameters.
Import SourceSemantics.
Import Qz2249 Qz2305 Qz1d89 Qz230e Qzd77 Qz12c Qzd Qz257 Qz1622 Qz362 Qz13e0 Qz1710 Qz171b Qz1717 Qz1715 Qz170c Qz1716 Qz1a9c Qz200 Qz96 Qz136 Qzd9f Qz171a Qz1bc3 Qzd6c Qz1624 Qz1c07 Qz1e Qzfa Qz2ef Qz7ca Qzf0e Qz1dd Qz9ab Qz1d0 Qza1 Qz1e3 Qz1623 Qzf Qz15 Qz1b2b Qz848 Qz118b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem tstore_dispatch_records input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(kept_class ev rec addr /\w2n rec<=w2n addr) ->handler_outside ev rec addr ->cellP s ev rec addr(memory s addr) ->
records_effect bs pl rows n bo arr tx log builder msg fence first s t /\active_child t ev /\memory t addr=memory s addr.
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
assert(Fresh:reached Qz15.entry_call start Qz9ab.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz9ab.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
rename Key into Kbuf.
refine(simple_records_cell_dispatch main sys s t ev rec 93 addr bs pl rows n bo arr tx log builder msg fence first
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
destruct(tstore_records start h y bs pl rows n bo arr tx first log (n2w 0) address buf msg fence first lo items ev rec kb r addr
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Kbuf) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Lo Clear Ch H Body Good)
as(Reg & Cy).
split;[|now rewrite Mem in Cy].
exact(records_trans bs pl rows n bo arr tx log builder msg fence first s h y
(records_frame bs pl rows n bo arr tx log builder msg fence first s h R Eq) Reg).
Qed.

Theorem tstore_message_records input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->executing_stack_words s ev rec ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->
records_effect bs pl rows n bo arr tx log builder msg fence first s t /\active_child t ev /\memory t x=memory s x.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call x Where.
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(tstore_dispatch_records input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items x
D M Base Sys Path Time U P After Fr Gap Lo (proj1 Sx) Fields Rows Fetch Call (conj Cls RxBound) Hd Cell).
Qed.
End Qz230f.

Module Qz2310.
Import Qzeba.
Import Qz2ef Qz1928 Qz20af.
Import Qz22a9 Qz1f6b Qz20d3 Qz1a5b.
Import Qz1f5e Qz22d7 Qz1a6c Qz1a82.
Import Qz22de Qz1f5d Qz21c9 Qz19b9 Qz1847 Qz1622.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import BBCopy Qz21ff Qz22e5 Qz22f1 Qz2300 Qz21fe Qz2304 Qz207e Qz2308 Qz1d89 Qz2233 Qz230f Qzd77 Qz12c Qzd Qz45f Qz45e Qz1a9c Qz200 Qz274 Qz206 Qz203 Qzc4 Qzd9f Qzfc5 Qz26 Qz1bc3 Qzd6c Qz1ae7 Qz1cb5 Qz1e Qz13b8 Qzfa Qz7ca Qzeb Qz1c4a Qz1c02 Qz1d0 Qza0 Qz1e3 Qzf Qz15 Qz6f Qza01 Qz118b Qzaf.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).






Definition record_storage_context (s:S)bs pl rows n bo arr tx log buf (address:word 64) msg fence first:Prop:=
exists head cell dir floor packet stop,
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s /\
w2n log<=w2n bo /\w2n bo+88<=w2n arr /\w2n log<=floor /\w2n tx+72<=w2n address.

Definition protected_record_step (s t:S):Prop:=
exists j pc (op:word 8),source_work statement_steps frame_iteration s=Some j /\
~cleanup_step s t j /\eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w op)) /\
(w2n op=71 \/w2n op=60 \/w2n op=93 \/w2n op=84 \/w2n op=85 \/w2n op=255).

Lemma protected_record_preservation input ctxt s0 k sys lower (s t:S)bs pl rows n bo arr tx log msg fence first buf address lo items kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz15.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
guest_arenas s ->copy_ready s ->(forall e,active_child s e ->placed_frame_buffer s e) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
record_storage_context s bs pl rows n bo arr tx log buf address msg fence first ->
message_warm_order s msg ->remaining_links s tx ->
(forall e,active_child s e ->reserved_log s bs tx msg fence first e) ->
evaluate(frame_iteration,s)=(None,t) ->
located_target s msg bs ->protected_record_step s t ->call_records s t tx msg /\located_target t msg bs.
Proof.
intros D start main builder Sys Site U P Time Floor M ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & Chain) & _)
Joint Arena Copy Buf KeyGap After Fields Rows SP Nib Kpl PL Kglobal Layout Context85 Warm Marks ResLog Run Located (j & pc & op & W & Non & Pc & Fetch & Kind).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(p & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=frame_call_state(before_selection s)pc)in *.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(joint_frame bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)
as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
change(active_child s child)in E';unfold active_child in E';rewrite Ev in E';injection E' as <-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D (reached_trans _ _ _ _ _ _ Sys Dispatch) Bs Ts BT ltac:(lia))as Order.
change(eval en frame_opcode_fetch=Some(ValWord(n2w (w2n op))))in Fetch.
assert(J:rj_inv en ev rec tail l bs tx msg fence first en).
{ exact(conj Xs(conj(reserved_chain_mg s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl
(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl))). }
assert(Both:call_records en u tx msg /\active_child u ev /\gas_cell u ev 112=gas_cell en ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory u x=memory en x)).
{ destruct Kind as[Kind|[Kind|[Kind|[Kind|[Kind|Kind]]]]];rewrite Kind in Fetch.
- pose proof(selfbalance_dispatch_records input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Dispatch U P Time Floor Order Nest (Located ev Ev) Lo J Ix L Fetch Call)as Effect.
destruct(Effect _ (or_introl eq_refl))as((_ & Records) & Act & Slot).
exact(conj Records(conj Act(conj Slot(fun x Above=>proj2(proj2(Effect x (or_intror Above))))))).
- split.
+ exact(proj2(extcopy_dispatch_records input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy (Buf ev Ev) Sys Dispatch U P Time Floor Order Nest Lo J Ix L Fetch Call)).
+ exact(copy_message_frame input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D KeyGap After Sys Dispatch U P Time Floor Order (conj Nest(conj J(conj(conj(proj1 Live)L)Ix)))
Copy (Buf ev Ev) Arena Fetch Call).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
pose proof(rows_frame_step s en bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items
ltac:(pose proof(proj1 Order);lia) After eq_refl Rows)as Ren.
pose proof(tstore_message_records input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M0 (Qz45f.declaration_base guestAst _ s0 D) Sys Dispatch Cut U P After Fe Gap Lo (proj1 Xs) Fields Ren Fetch Call)as Effect.
destruct(Effect _ (or_introl eq_refl))as((_ & Records) & Act & Slot).
exact(conj Records(conj Act(conj Slot(fun x Above=>proj2(proj2(Effect x (or_intror Above))))))).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(copy_cells s ev (Buf ev Ev) Arena (Copy ev Ev))as(Len & _ & _ & Mod & _).
exact(sload_message_records input ctxt s0 k lower sys en u bs pl rows n bo arr tx log buf address msg fence first lo ev rec aa ak kb
D M0 (Qz45f.declaration_base guestAst _ s0 D) Sys Dispatch Time U P SP Nib Kpl PL Fr Sep
(conj Live(ex_intro _ _ (conj Len Mod))) L (proj1 Ix) (Located ev Ev) Fields Warm
(mark_links_data s en tx eq_refl eq_refl eq_refl Marks) Kglobal
(storage_layout_frame start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia) After eq_refl Layout)
Fetch Call).
- destruct Context85 as(head & cell & dir & floor & packet & stop & Gs & O & BA & Low & Older).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(copy_cells s ev (Buf ev Ev) Arena (Copy ev Ev))as(Len & _ & _ & Mod & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ s D Sys Site)as HandlerOrigin.
assert(LocalG:beacon_state s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 Gs)(conj(proj1(proj2 Gs))(fun _ _=>eq_refl))). }
exact(sstore_message_records input ctxt s0 k lower sys s en u bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M0 (Qz45f.declaration_base guestAst _ s0 D) Sys Dispatch Time U P SP Nib HandlerOrigin Kpl PL Fr Sep
(conj Live(ex_intro _ _ (conj Len Mod))) L (proj1 Ix) (Located ev Ev)
(beacon_state_frame s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl LocalG)
KeyGap After O BA Low Older (mark_links_data s en tx eq_refl eq_refl eq_refl Marks) Kglobal
(storage_layout_frame start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia) After eq_refl Layout)
Fetch Call).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
exact(destruct_message_records input ctxt s0 k main sys en u start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Sys U P (path_mapped _ _ _ _ M0 Sys) Dispatch Fetch
(conj Nest(conj J(conj(conj(proj1 Live)L)Ix))) (Located ev Ev) Order Floor Time
(storage_layout_frame start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia) After eq_refl Layout)
(orders_memory msg tx s en eq_refl (conj Warm Fields))
(mark_links_data s en tx eq_refl eq_refl eq_refl Marks)
(reserved_log_transfer s en bs tx msg fence first ev eq_refl (ResLog ev Ev)) Call). }
destruct Both as(Records & Act & Slot & High).
pose proof(call_records_trans s en t tx msg (call_records_frame s en tx msg eq_refl)
(call_records_trans en u t tx msg Records (call_records_frame u t tx msg End)))as R.
split;[exact R|].
assert(Et:active_child t ev)by(change(active_child(state_frame t)ev);rewrite End;exact Act).
intros child Active;unfold active_child in Active,Et;rewrite Et in Active;injection Active as <-.
destruct(Located ev Ev)as(pm & addr & Ptr & Field & Key & Place).
exists pm,addr;split;[unfold gas_cell in Slot|-*;rewrite(f_equal memory End:memory t=memory u),Slot;exact Ptr|].
split;[|exact(conj Key Place)].
destruct Place as[->|Above];[rewrite(proj1 R);exact Field|].
unfold gas_cell;rewrite(f_equal memory End:memory t=memory u),(High _ Above);exact Field.
Qed.

(* After removing all local record writers, only a frame boundary or
   a call/create opcode can be responsible for the first lost record. *)
Definition remaining_record_damage (s t:S):Prop:=
exists j,source_work statement_steps frame_iteration s=Some j /\
(cleanup_step s t j \/ ~cleanup_step s t j /\exists pc (op:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w op)) /\
~priced_stack_at (frame_call_state(before_selection s)pc) op /\
(w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250)).

Lemma remaining_record_cases s t:
other_record_damage s t ->~protected_record_step s t ->remaining_record_damage s t.
Proof.
intros ((j & Work & [Clean|(Non & pc & op & Pc & Fetch & Price & Writer & NoLog)]) & NoRead) NoLocal.
- exists j;split;[exact Work|now left].
- exists j;split;[exact Work|right;split;[exact Non|]].
exists pc,op;refine(conj Pc(conj Fetch(conj Price _))).
assert(A:~(w2n op=49 \/w2n op=63 \/w2n op=59)).
{ intro H;apply NoRead;exists j,pc,op;exact(conj Work(conj Non(conj Pc(conj Fetch H)))). }
assert(B:~(w2n op=71 \/w2n op=60 \/w2n op=93 \/w2n op=84 \/w2n op=85 \/w2n op=255)).
{ intro H;apply NoLocal;exists j,pc,op;exact(conj Work(conj Non(conj Pc(conj Fetch H)))). }
cbn[packet_writers List.In]in Writer;lia.
Qed.
End Qz2310.

Module Qz2311.
Import Qz2234 Qz2233 Qz1a0.
Import Qz21ff.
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
Import Qz202 Qzb Qz2079 Qz2310 Qz47c Qz47d Qzd Qz206 Qz274 Qz200 Qz203 Qz1989 Qz33d Qz474 Qzc4 Qzd9f Qz70 Qz1e Qz2df Qzfa Qz2ef Qz8a Qz1928 Qz22 Qza0 Qz1c02 Qz1d0 Qzf Qz480 Qz6f Qz207 Qz2de Qz280.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The next loop guard excludes the root exit. Keep the actual epilogue
   and finish_child executions for the return and exception cases. *)
Definition record_pop (s t:S) tx msg bs:Prop:=
exists mid fin ep en z,
reached frame_iteration s frame_finish_select mid /\state_frame mid=state_frame s /\
has_word mid(strlit "done")(n2w 1) /\evaluate(frame_finish_select,mid)=(None,fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\
evaluate(epilogue_call,mid)=(None,ep) /\eval ep kind_test=Some(ValWord(n2w 0)) /\
reached frame_finish_select mid child_arm ep /\evaluate(child_arm,ep)=(None,fin) /\
state_frame en=state_frame ep /\reached child_arm ep Qz33d.finish_body en /\
call_records s en tx msg /\call_records z t tx msg /\
(located_target z msg bs ->located_target t msg bs) /\
((exists rv,evaluate(Qz33d.finish_body,en)=(Some(panSem.Return rv),z) /\state_frame fin=state_frame z) \/
(exists exn,evaluate(Qz33d.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\
exists h u,state_frame h=state_frame z /\evaluate(child_catch,h)=(None,u) /\state_frame fin=state_frame u)).

Definition record_launch (s t:S):Prop:=
exists pc (op:word 8) u,let en:=frame_call_state(before_selection s)pc in
eval s(gas_load(strlit "ev")0)=Some pc /\eval en frame_opcode_fetch=Some(ValWord(w2w op)) /\
~priced_stack_at en op /\
(w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250) /\
reached frame_iteration s frame_dispatch_call en /\evaluate(frame_dispatch_call,en)=(None,u) /\
state_frame t=state_frame u.

Theorem record_boundary (s t:S) tx msg bs:
mapped s ->evaluate(frame_iteration,s)=(None,t) ->enters_loop frame_guard t=true ->
(forall mid ep,state_frame mid=state_frame s ->evaluate(epilogue_call,mid)=(None,ep) ->call_records mid ep tx msg) ->
driver_stack_placed t ->
(exists hp,heap_ptr_at t hp /\w2n hp<=scratchStart /\w2n msg+176<=w2n hp /\w2n tx+72<=w2n hp) ->
remaining_record_damage s t ->record_pop s t tx msg bs \/record_launch s t.
Proof.
intros M Run Again Restore Stack Heap (j & W & [(mid & fin & k & Select & Done & Frame & Finish & _ & End & _)|
(Non & pc & op & Pc & Fetch & Price & Kind)]).
- left.
pose proof(reached_root frame_iteration s)as Iter.
destruct(step_decl_path _ _ _ _ _ _ _ _ Iter Run)as(x & y & [= <-] & Sq & Body & Final).
destruct(seq_done _ _ _ _ Body)as(m & A & B).
change(evaluate(frame_step_select,before_selection s)=(None,m))in A.
rewrite Select in A;injection A as <-.
change(evaluate(frame_finish_select,mid)=(None,y))in B.
rewrite Finish in B;injection B as <-.
assert(Site:reached frame_iteration s frame_finish_select mid).
{ eapply reached_child;[exact Sq|apply seq_right_run;exact Select]. }
assert(Go:~has_word fin(strlit "go")(n2w 0)).
{ intro Stop;rewrite Final in Again;destruct(frame_loop_enter _ Again)as(ww & Test & Pos & _).
pose proof(leave_word s fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Test;rewrite Go in Test;injection Test as <-;contradiction Pos;reflexivity. }
destruct(finish_branches_root mid fin Done Finish)as(ep & _ & Epi & [(Stop & _)|(Test & At & Arm)]);[contradiction|].
pose proof(mapped_preserved _ _ _ _ Epi (path_mapped _ _ _ _ M Site))as Me.
destruct(beacon_child_exit ep fin Me Arm)as(en & z & Same & Visit & Exit).
pose proof(call_records_trans s mid en tx msg (call_records_frame s mid tx msg Frame)
(call_records_trans mid ep en tx msg (Restore mid ep Frame Epi)(call_records_frame ep en tx msg Same)))as Keep.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ Me Visit).
assert(Suffix:call_records z t tx msg /\ (located_target z msg bs ->located_target t msg bs)).
{ destruct Exit as[(v & R & Eq)|(ex & R & h & u & H & Catch & U)].
- apply(record_suffix z t tx msg bs (mapped_preserved _ _ _ _ R Men) Stack Heap).
left;exact(eq_trans End Eq).
- apply(record_suffix z t tx msg bs (mapped_preserved _ _ _ _ R Men) Stack Heap).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))). }
exists mid,fin,ep,en,z;exact(conj Site(conj Frame(conj Done(conj Finish(conj End(conj (f_equal (@clock 64 _) Final)
(conj Epi(conj Test(conj At(conj Arm(conj Same(conj Visit (conj Keep(conj(proj1 Suffix)(conj(proj2 Suffix)Exit))))))))))))))).
- right.
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Clean|(q & u & byte & cost & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
exists pc,op,u;exact(conj Pc(conj Fetch(conj Price(conj Kind(conj
(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)(reached_root _ _)Run W Non Pc)(conj Call End)))))).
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
Import lemmas.
Import Qza12 Qz819 Qz1a0 Qz12c Qzd.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qzd81 Qzf0f.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz281 Qzd6c Qzdec.
Import Qz193b Qz1935 Qzf20 Qzd7b Qz1a6d.
Import Qz1a94 Qz15fd Qz2031 Qz1f6e Qz1937 Qz174c Qz47d Qz1e Qzd80 Qz1934.
Import Qzf Qza0.
Local Opaque evaluate guest_table.
Import Qz1ce0 Qz1a9c Qz1f3b Qz1f0b Qz1cd5 Qz1cdf Qzd77 Qz1a70 Qz2118 Qz1f5d Qz1f55 Qz1a82 Qz432 Qz1e Qz257 Qz9c3.
Section Replay.
Context {F:Type}(x y:state 64 F)(bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation R := (fun s prior=>rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior).
Local Abbreviation Rows := (fun s L=>floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Lemma registered_replay_rows prior :
R y prior ->pointer_floor lo prior ->
exists L,Rows y L /\ (forall r,List.In r L ->registered_storage_table prior(table_address r)).
Proof.
intros State Floor.
pose proof State as(rn & rows0 & Key & Cap & Dir & Hist & RM & OH & Ext & Cover).
destruct(registered_sublist prior rows0)as(L & I).
exists L;split.
2:{ intros q InL;exact(proj2(proj1(I q) InL)). }
exists prior;split;[exists rn|exact Floor].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
- intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each & Pair) & Ne).
assert(Sub:forall q,List.In q(L++(old++fresh)++warm) ->List.In q(rows0++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
+ intros q Hit;exact(Each q(Sub q Hit)).
+ intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
+ intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
- intros a R;destruct(Cover a R)as(q & Hit & Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
Qed.

Lemma registered_replay prior:
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
evaluate(epilogue_call,x)=(None,y) ->R x prior ->R y prior.
Proof.
intros M Tx Ord Low Regs Before After Run Rm.
destruct(epilogue_exit x y(proj1 M)Run)as[Fr|(e & w & sw & Fe & _ & _ & W & _ & Fw)].
+ exact(rollback_live_p_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Rm).
+ apply(rollback_live_p_frame w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(rollback_live_p_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn & L & N & Cap & D & T & R & O & E & Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(restore_head_live_p e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.

Lemma replay_protected_region prior owns b len:
R x prior ->runtime_tables_owning x bs tx msg fence first owns ->owns b len ->
group_pass x y log ->
(forall h q,heap_ptr_at x h ->reusable_instance_ready x h q ->registered_storage_table prior(table_address q) ->
forall c k,instance_segments q c k ->segment_apart b len c k) ->
(forall a,contained_word b len a ->memory y a=memory x a) /\
(forall h q,heap_ptr_at y h ->reusable_instance_ready y h q ->registered_storage_table prior(table_address q) ->
forall c k,instance_segments q c k ->segment_apart b len c k).
Proof.
intros Rm Rt O Pass Clear.
assert(Sep:journal_separated x tx log b len).
{ intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & SlotO) & _) & _) & Hist & _).
rewrite Name in N;injection N as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite Slot in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ d m S).
}
pose proof(tracked_from_live x bs pl rows n bo arr tx log address builder msg fence first prior owns b len
(registered_storage_table prior) Rm Rt O Sep (fun _ T=>T) Clear)as G.
destruct Rt as(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds b len O)as(Lo & Size & Fit).
assert(FitAll:forall u,heap_ptr_at x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold heap_ptr_at in Ph,Hu;rewrite Ph in Hu;injection Hu as <-;exact Fit. }
destruct(Pass b len _ Lo Size FitAll G)as(Next & Keep).
split;[exact Keep|]. intros hp r;exact(tracked_apart y log b len _ hp r Next).
Qed.
End Replay.

Import Qz1f5c Qz1f58 Qzc46.
Import Parameters.
Theorem storage_epilogue {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
mapped x ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
evaluate(epilogue_call,x)=(None,y) ->epilogue_protected x y ->group_pass x y log ->
preserves_reservations x y bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb /\
exists ws item,live_cache x ws item /\live_cache y ws item /\cache_locations pl bs msg item.
Proof.
intros M Low Before After Ord Run (_ & _ & Dom & Mono) Pass Preserve
(ws & item & L & Work & PW & Placed & Loc & C & Gap & prior & (rn & State) & Floor).
pose (builder:=BuilderKeyBuffer buf).
pose (owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof(cache_owns x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)
by(exists rn,L;exact State).
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(registered_replay x y bs pl rows n bo arr tx log address builder msg fence first prior M ltac:(lia) Ord Low Reg Before After Run Rx)as Ry.
destruct(registered_replay_rows y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L' & Rows & Only).
pose proof State as(_ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each & _).
pose proof(proj1 C)as(hp & H & Al & Lim & Base & Cache).
pose proof Cache as(_ & (_ & Slot) & _ & Earlier & _).
pose proof Placed as(l & u & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:message_table_regions bs pl rows n bo arr tx log builder fence first early span)
by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len, (b=early /\len=span) \/cache_regions ws item b len ->
(forall a,contained_word b len a ->memory y a=memory x a) /\
(forall top r,heap_ptr_at y top ->reusable_instance_ready y top r ->registered_storage_table prior(table_address r) ->
forall c k,instance_segments r c k ->segment_apart b len c k)).
{ intros b len O.
refine(replay_protected_region x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q & I & A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q & Away).
assert(q=r)by exact(reusable_address_unique x h top q r Q Ready A);subst q.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+ exact(Away _ _ _ _ E Seg).
+ pose proof(Away _ _ _ _ E Seg)as Clear.
unfold segment_apart,early,span in *;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+ pose proof(Gap c k b len ltac:(do 7 right;exists r;auto) S)as Clear.
unfold segment_apart in *;tauto. }
assert(New:live_cache y ws item).
{ pose proof Ry as(_ & _ & _ & _ & _ & _ & (stop & os & fs & wm & Ptr & Align & Bound & _) & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p & P & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
refine(cache_regions_frame x y hp stop ws item Cache Grow _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (epilogue_call,x)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run).
+ intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split.
2:{ exists ws,item;exact(conj (proj1 C)(conj New Loc)). }
exists ws,item,L';refine(conj Work(conj PW(conj _(conj Loc(conj _(conj _ Rows)))))).
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold contained_word,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(cache_owned_return y ws item kb bs pl rows n bo arr tx log builder msg fence first New
(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r & I & Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & os & fs & wm & Layout) & _ & ExtY & _) & _).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(proj2(Replay c k(or_intror(or_intror S)))top r(proj1 Layout)Ready(Only r I)b len Seg)as Clear.
unfold segment_apart in *;tauto.
Qed.
End Qz2312.

Module Qz2313.
Import Qz9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ae5 Qz1cd1 Qz1cd5 Qz20e9 Qz20d0 Qz2083 Qz20e8 Qz20f6 Qzd77 Qzd Qzf4f Qz47d Qz257 Qz47e Qzb Qz1622 Qz200 Qz206 Qz207 Qz136 Qz203 Qz482 Qzf58 Qz1210 Qz70 Qz1e Qzf54 Qz2c4 Qz2df Qz2ef Qz8a Qz1928 Qzf0e Qz1dd Qz1d0 Qz130e Qza0 Qz199c Qz1994 Qz1e3 Qz1623 Qzf Qz819 Qz15 Qz1a0 Qzc46.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import Qz207d Qz1c06 Qz2118 Qz1f5d Qz1cdf Qz1d89 Qz193c Qzd6c Qz1418 Qz1417.

Import Qz47c Qzc7 Qz2e8 Qz361 Qz2d0 Qz1928 Qzf Qz1e Qz13fd Qz257.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a6c Qz13fc Qzd9f.
Import Qz1937 Qz1935 Qz1990 Qzd77 Qzd6c.
Import Qze74 Qz21c9.
Lemma storage_catch {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->driver_stack_placed t ->evaluate(child_catch,s)=(None,t) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Ms Stack Run Storage.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(ev & rec & Fr & Lo & Gap & Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
destruct(exception_catalog_footprint en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
assert(J:forall key,List.In key Qz193c.rollback_counter_keys ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
apply(storage_layout_frame start u (set_locals(locals s)u) bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl).
destruct(storage_layout_frame start s en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Storage)
as(ws & item & Ls & Work & PW & Placed & Loc & Cx & SepL & Rows).
clear A. pose proof Cx as((h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in P;rewrite H in P;injection P;auto).
subst h.
assert(W:forall a,w2n a+8<=w2n hp ->memory u a=memory en a)by(intros;apply Words;change(w2n heap_limit)with scratchStart in Max;lia).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite Keys;[exact H|unfold catalog_opcode_keys,table_global_keys;cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab en u ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cx Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(rows_heap_step en u hp hp bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo Ls Rows _ J Before After).
constructor;[exact H|exact Hb|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;unfold catalog_opcode_keys,table_global_keys;cbn;tauto|apply Keys;unfold catalog_opcode_keys,table_global_keys;cbn;tauto|exact D|exact B|exact W]. }
split.
+ exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(cache_regions_frame en u hp hp ws item R (N.le_refl _) _ D B _).
* set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key (strlit "ws") allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);vm_compute;reflexivity.
* intros c len q Seg Fit;apply W.
pose proof(cache_regions_fit en hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame en u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm Layout Hb Al (conj(N.le_refl _)Max) _ _ D B _).
* apply Keys;unfold catalog_opcode_keys,table_global_keys;cbn;tauto.
* apply Keys;unfold catalog_opcode_keys,table_global_keys;cbn;tauto.
* intros q Cell;apply W;exact(lookup_layout_below en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm Layout q Cell).
Qed.
End Qz2313.

Module Qz2314.
Import Qza0 Qzb Qzd9f Qz1d0 Qz4a4 Qz49c.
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
Import Qzf Qz136 Qz1e Qz3c6 Qzf1f Qz1ae7 Qz120e Qzfc5 Qz1a6c Qz122e Qzd77 Qz1f69 Qz11ad Qz12c Qzd Qz206d Qz1f6a Qz206e Qz497 Qz18e Qz121e Qz33d Qz1ba7 Qz1b20 Qz1b0f Qzf0e Qz1a59 Qz1a5c Qz13fd Qze74 Qz13fc.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz21ca Qz1f5d Qzd6c Qz18f Qz2d7.
Theorem storage_message_arms {F}(head s t:state 64 F) child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop initial address kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
startup_stack s child rec ->frame_link s rec parent previous kind message ->kind<>n2w 2 ->
w2n child+280<=w2n parent ->suspended_operand_stack s parent ->frame_record parent ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->placed_frame_buffer s parent ->holds(suspended_output parent rec)(memory s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
reserved_chain s bs tx msg fence first [(parent,previous)] ->full_packet s parent previous ->
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first ->log_above s parent fence ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(function_body guestFn_finish_child,s)=(Some result,t) ->
let C:=fun a=>storage_layout initial a bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->C s ->
(forall u,state_frame u=state_frame(switch_parent s parent previous) ->
reached finish_body s finish_dispatch u ->active_child u parent ->has_word u(strlit "kind")kind ->
has_word u(strlit "child")child ->has_word u(strlit "msg")message ->mapped u ->G u ->C u ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->reserved_chain u bs tx msg fence first [(parent,previous)] ->
full_packet u parent previous ->log_above u parent fence ->
forall p v o,(p=failed_message_arm \/ p=returned_message_arm) ->reached finish_body s p u ->
evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->C v) ->C t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run.
intros Layout Before After Cs Arms.
refine(storage_message_finish initial bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After
s t child rec parent previous kind message result M Cs Stack Link Kind Fr Flow Run _).
intros u Frame At Ev Ki Ch Ms Off Size Mu Lu p v o Which Site Arm Ok.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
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
- intros p0 r [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu (parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu)as Sites.
split;[exact(Arms u Frame At Ev Ki Ch Ms Mu Gu Lu Iu Bu Cu Pu Fu p v o Which Site Arm Ok)|].
intro Eq;subst o.
exact(beacon_output_range head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm).
Qed.
End Qz2314.

Module Qz2315.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cd5 Qz193c Qz2118 Qz1d89 Qz1f5d Qz21ca Qzd77 Qz12c Qz4a2 Qz258 Qz973 Qz1222 Qz1223 Qz2d9 Qz136 Qz120a Qz120e Qzd6c Qz487 Qz1210 Qz1e Qz1226 Qz4a4 Qzee9 Qz49c Qz1227 Qz1c6a Qzf Qz819 Qz13fe Qz1a0 Qzdfe Qz122c Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.


Import Qz1cd5 Qz193c Qz2118 Qz1d89 Qz1f5d Qz21ca Qzd77 Qz12c Qz4a2 Qz258 Qz973 Qz1222 Qz1223 Qz2d9 Qz136 Qz120a Qz120e Qzd6c Qz487 Qz1210 Qz1e Qz1226 Qz4a4 Qzee9 Qz49c Qz1227 Qz1c6a Qzf Qz819 Qz13fe Qz1a0 Qzdfe Qz122c Qz9b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz1cd5 Qz193c Qz2118 Qz1d89 Qz1f5d Qz21ca Qzd77 Qz12c Qz4a2 Qz258 Qz973 Qz1222 Qz1223 Qz2d9 Qz136 Qz120a Qz120e Qzd6c Qz487 Qz1210 Qz1e Qz1226 Qz4a4 Qzee9 Qz49c Qz1227 Qz1c6a Qzf Qz819 Qz13fe Qz1a0 Qzdfe Qz122c Qz9b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.
Section ReturnStorage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Lemma storage_heap_frame (a b:state 64 F) hp stop:
table_heap_frame a b hp stop ->
(forall k,List.In k (strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
Layout a ->Layout b.
Proof.
intros Frame Keep (ws & item & Ls & Work & PW & Placed & Loc & C & SepL & Rows).
pose proof Frame as[Ptr Hb Align Span BG TG D B W].
pose proof C as((h & H & A & Cap & L & R) & KeyAway & BufAway & ptr & old & fresh & warm & Lay & Sep).
pose proof Lay as(P & Al & Max & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr;auto).
assert(ptr=hp)by(unfold heap_ptr_at in Ptr;rewrite P in Ptr;injection Ptr;auto).
subst h ptr.
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab a b ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
exact(rows_heap_step a b hp stop bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo Ls Rows Frame
(fun k I=>Keep k (or_intror I)) Before After). }
split.
+ exists stop;refine(conj Hb(conj Align(conj (proj2 Span)(conj L _)))).
refine(cache_regions_frame a b hp stop ws item R (proj1 Span) _ D B _).
* apply Keep;now left.
* intros c len q Seg Fit;apply W.
pose proof(cache_regions_fit a hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ split;[exact KeyAway|split;[exact BufAway|]].
exists stop,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame a b bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Hb Align Span BG TG D B _).
intros q Cell;apply W;exact(lookup_layout_below a bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay q Cell).
Qed.

Lemma storage_retdata (s t:state 64 F) ev rec:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
Layout s ->Layout t.
Proof.
intros M Fr Ix Zero Run Ls.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(storage_heap_frame s t hp top _ _ Ls).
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

Theorem storage_message_result (s t:state 64 F) p ev rec r:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->Layout s ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Layout t.
Proof.
intros Q M Fr Ix Zero Inv Run Flow.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
pose proof(storage_retdata s u ev rec M Fr Ix Zero SetData Inv)as GU.
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
apply(storage_high_frame start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u t D B);[|exact Low|exact GU].
intros k I;refine(full_globals_sound k _ (preserves_key_sound k 8)(message_result_push p) _ u t _ (proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
Qed.
End ReturnStorage.
End Qz2315.

Module Qz2316.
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
Import Qzd80 Qz1a97 Qz1a9e Qz1a6d Qzf11 Qzf1f Qzd Qz258 Qzb Qz172a Qz170b Qz1a9c Qz136 Qzd6c Qz1e Qz1c49 Qzeb Qzf0f Qz1a69 Qzf Qz819 Qza12 Qz6f Qz1a0 Qzd7b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Lemma access_rollback_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L child bound account storage ret:
mapped s ->w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Ch Fr Access Links Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

destruct(source_work_total statement_steps (function_body guestFn_rollback_child_access)s)as(k & Work).
destruct(owned_access_rollback s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Work)
as(_ & Own & Keep & _ & hp & o & f & Initial & Cold).
pose proof Initial as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bind & _ & Gr0 & _).
assert(Mutable:mutable_cells s t tx hp).
{ intros off r I Slot R b len a Seg Cell.
destruct(journal_mutable_spec off I)as(spec & Tin & _ & Eq);subst off.
destruct(row_binding_member s tx _ _ spec Bind Tin)as(pre & q & post & E & ((_ & Sl) & _)).
assert(Iq:List.In q(o++f))by(apply in_or_app;right;rewrite E;apply in_elt).
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1(proj1 Gr0 q(in_or_app _ _ _(or_introl Iq))))(proj1 R));congruence).
subst q;apply Cold;do 3 right;exists r,b,len;auto. }
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ s t _ (proj1 M) Run);vm_compute;reflexivity. }
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys;exact H).
pose proof(N.le_refl(w2n hp))as Grow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp hp RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t hp top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+ exact(group_owners_weaken t hp _ O _ (fun b len Own=>or_introl Own) Gr).
+ intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name _;apply Keys.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
End Qz2316.

Module Qz2317.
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
Import Qz2316 Qz1f0b Qz1cd5 Qz2118 Qz1f5d Qz21c9 Qz21ca Qzd77 Qzf11 Qzf1f Qz49b Qzd Qz258 Qzb Qzf2b Qz1223 Qz136 Qzd9f Qzd6c Qz1e Qzee9 Qz49c Qz1c49 Qzeb Qza0 Qzf Qz819 Qz6f Qz1a0.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.


Section Storage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Lemma access_layout_body (s t:state 64 F) child bound account storage ret:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
Layout s ->Layout t.
Proof.
intros M Ch Fr Access Links Run (ws & item & L & Work & PW & Placed & Loc & C & Gap & Rows).
pose (O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(source_work_total statement_steps (function_body guestFn_rollback_child_access)s)as(k & Debit).
destruct(owned_access_rollback s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Debit)
as(_ & Own & Keep & _).
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ s t _ (proj1 M) Run);vm_compute;reflexivity. }
exists ws,item,L;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
pose proof(proj1 C)as(_ & _ & _ & _ & Base & _);unfold sourceBase in Base.
intros a A B;apply(Keep (n2w 88)(w2n bs+80-88)a).
+ left;left;left;right;right;right;right;right;split;reflexivity.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _
(proj1(proj2 C))(proj1(proj2(proj2 C))) Own).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(proj1 C)as(hp & H & A & Cap & Low & R).
exists hp;split;[unfold heap_ptr_at;rewrite Keys;exact H|].
refine(conj A(conj Cap(conj Low(cache_regions_frame s t hp hp ws item R (N.le_refl _) (Keys _) D B _)))).
intros b len a Seg;exact(Keep b len a(or_intror Seg)).
- exact(access_rollback_rows s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
child bound account storage ret M After Rows Ch Fr Access Links Run).
Qed.

Lemma access_layout_call (s t:state 64 F) child bound account storage:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->Layout s ->Layout t.
Proof.
intros M Ch Fr Access Links Call L.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Move:forall a b:state 64 F,state_frame b=state_frame a ->Layout a ->Layout b).
{ intros a b;apply(storage_layout_frame start a b bs pl rows n bo arr tx log buf address msg fence first lo kb Before After). }
apply(Move last (set_locals(locals s)last) eq_refl).
exact(access_layout_body en last child bound account storage ret M Name Fr
(child_access_rows_frame s en bound child account storage eq_refl Access) Links Body (Move s en eq_refl L)).
Qed.

Lemma storage_failed_accounting (s t:state 64 F) ev:
mapped s ->active_child s ev ->frame_record ev ->evaluate(failed_accounting,s)=(None,t) ->
Layout s ->Layout t.
Proof.
intros M Ev Fr Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(storage_high_frame start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s t D B).
- intros k I;refine(full_globals_sound k _ (preserves_key_sound k 8)failed_accounting _ s t _ (proj1 M)Run).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
- intros a Bound;apply(failed_accounting_frame s t ev None(proj1 M)Ev Run).
intros i I;apply scratch_frame_slot_disjoint;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia].
Qed.
End Storage.
End Qz2317.

Module Qz2318.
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
Import Qz1f5d Qz2315 Qz2317 Qzd77 Qzf11 Qzf1f Qz12c Qz4a2 Qz1adf Qzb Qz1223 Qz96 Qz136 Qzd9f Qzfc5 Qz120e Qzd6c Qz1ae7 Qz1e Qz49c Qzeb Qzf Qz6f Qz1aeb Qze32 Qz122c.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Theorem storage_failed_arm {F}(start s u t:state 64 F) child parent previous r bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
let C:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->C u ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->C t.
Proof.
intros builder C BL LT Joint Ch Fr Low Gap Parent M Name Active Buf Zero View Cu Run Flow.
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
pose proof(access_layout_call start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a child bound x y M Name Fc Ru (child_message_links_frame s u child msg Mem Links) Roll Cu)as Ca.
pose proof(storage_failed_accounting start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
a c parent Ma Act Fr Account Ca)as Cc.
exact(storage_message_result start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
c t failed_message_result parent previous r (or_introl eq_refl) Mc Fr Ic FC Cc End Flow).
Qed.
End Qz2318.

Module Qz2319.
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
Import Qz1f69 Qz1f6a Qzb Qz2d7 Qz1f6e Qz136 Qz1b20 Qz120e Qz1212 Qz1e Qzee9 Qz1afd Qz1af3 Qz1b0f Qz1af6 Qz1ba7 Qzf Qz1afe Qz1af0 Qz496.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem protected_success_word {F}(u t:state 64 F) child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
forall hp old fresh warm,indexed_lookup_layout u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
evaluate(incorporate_success_call,u)=(None,t) ->
forall q, (beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence q \/
(w2n q+8<=w2n hp /\forall b len,packet_allocations u parent b len ->w2n q+8<=w2n b \/w2n b+len<=w2n q)) ->
memory t q=memory u q.
Proof.
intros C In Pk M Fr Gap Ch I Logs Floor hp old fresh warm L Run q Q.
set(Extra:=fun a:word 64=>w2n a+8<=w2n hp /\forall b len,packet_allocations u parent b len ->w2n a+8<=w2n b \/w2n b+len<=w2n a).
set(R:=fun a=>beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence a \/Extra a).
assert(Sites:owned_merge_log u parent R /\repayment_union_sites u R).
{ refine(protected_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Gap Ch I Logs Floor hp old fresh warm L Extra R (fun _ H=>H) (fun _ H=>proj1 H) _ _).
- intros l data cap Slot Data Cap Fit Low a (_ & Away).
apply(Away data (8*cap));right;exists l,cap;auto 8.
- intros b len Seg a (_ & Away);apply(Away b len);now left. }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
pose proof(success_layout_away u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a [[B|B]|[B _]];[exact(parent_log_band u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia|now left]. }
assert(Away:forall a,R a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [[[Read| ->]|Low]|[Low _]].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all: change(w2n hp<=scratchStart)in Limit;
split;[intros i J;apply scratch_frame_slot_disjoint;[exact Fr|cbn in J;intuition lia|lia]|
apply scratch_frame_slot_disjoint;[exact Fr|lia|lia]]. }
exact(success_call_owned_log_frame u t parent child hp R M Fr Gap (proj1(proj1 I)) Ch Ptr Limit Band
(or_introl(or_introl(or_intror eq_refl))) Away (proj1 Sites)(proj2 Sites) Run q Q).
Qed.
End Qz2319.

Module Qz231a.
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
Import Qzd80 Qz1cd5 Qz1cdf Qz1f5c Qz20d4 Qz2118 Qz1f55 Qz1f3b Qz1f5d Qz1f6a Qz2319 Qzd77 Qz12c Qz258 Qzb Qz2d7 Qz172b Qz170b Qz1a9c Qz1f6e Qz136 Qz1b20 Qz120e Qzd6c Qz281 Qz1210 Qz1e Qz1b0f Qz130e Qz1ba7 Qzdff Qzd81 Qzf Qz819 Qza12 Qz1aef Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qzd80 Qz1cd5 Qz1cdf Qz1f5c Qz20d4 Qz2118 Qz1f55 Qz1f3b Qz1f5d Qz1f6a Qz2319 Qzd77 Qz12c Qz258 Qzb Qz2d7 Qz172b Qz170b Qz1a9c Qz1f6e Qz136 Qz1b20 Qz120e Qzd6c Qz281 Qz1210 Qz1e Qz1b0f Qz130e Qz1ba7 Qzdff Qzd81 Qzf Qz819 Qza12 Qz1aef Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Lemma success_rows_post {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,log_row_cell bs tx msg log (L++(old++fresh)++warm) a ->memory t a=memory s a) ->
heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters Bs Ts Keep Pt At Span.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
assert(Layt:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Bs Ts Dom Byt).
intros a[B|[T|[M|(r & b & len & I & Seg & Cell)]]].
- apply Keep;left;now left.
- apply Keep;left;right;now left.
- apply Keep;left;right;right;now left.
- exact(Row r (in_or_app _ _ _(or_intror I)) b len a Seg Cell). }
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply Counters;cbn;tauto]. }
apply(cold_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;left;right;now left.
- intros a Cell;apply Keep;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:reusable_instance_group t stop(message_table_regions bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(heap_fold t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.

Definition packet_storage_layout {F}(start s:state 64 F)parent bs pl rows n bo arr tx log buf address msg fence first lo kb :=
exists ws item L,witness_cache_after_workspaces start ws /\w2n pl+64<=w2n ws /\
cache_placed s ws bs /\cache_locations pl bs msg item /\
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L item /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L /\
apart_from(packet_allocations s parent)item /\
(forall r,List.In r L ->apart_from(packet_allocations s parent)r).

Theorem storage_success {F}(start s t:state 64 F) child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain s bs tx msg fence first [(parent,previous)] ->full_packet s parent previous ->
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first ->log_above s parent fence ->
w2n log+journal_bytes<=w2n tx ->
packet_storage_layout start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(incorporate_success_call,s)=(None,t) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After
(ws & item & L & Work & PW & Placed & Loc & Prefix & Gap & Rows & ItemAway & RowAway) E.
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
exists ws,item,L;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros;apply Early;lia.
- split;[exact Loc|split].
2:{ split;[exact Gap|].
refine(success_rows_post s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L
Rows Lay After Dom Byte _ (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) _ Pt Al Span).
- intros k I;apply Keys;cbn in I|-*;tauto.
- intros a [[B|[T|[Msg|(r & b & len & I & S & W)]]]|J].
+ apply Early;unfold contained_word in B;lia.
+ apply Early;unfold contained_word in T;lia.
+ apply LK;right;right;now left.
+ apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base & Width & Wide & Rep) & _).
exact(Protected r (RowAway r Inner)b len a S W(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len S)))).
+ apply Early;unfold contained_word in J;lia. }
split.
+ destruct Cache as(h & H0 & _ & _ & Low & C0).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(cache_regions_frame s t hp top ws item C0 (proj1 Span) (Keys _ (or_introl eq_refl)) Dom Byte _).
intros b len a [(-> & ->)|Seg] Cell.
* pose proof Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
pose proof C0 as(_ & (_ & Slot) & _ & Earlier & _).
unfold gas_cell in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold contained_word in Cell;lia.
* exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(cache_regions_fit s hp ws item Low C0 b len(or_intror Seg))))).
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte LK).
Qed.
End Qz231a.

Module Qz231b.
Import Qz12c.
Import asm.
Import Qz769.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ae5 Qz1cd1 Qz1cd5 Qz20e9 Qz20d0 Qz2083 Qz20e8 Qz20f6 Qzd77 Qzd Qzf4f Qz47d Qz257 Qz47e Qzb Qz1622 Qz200 Qz206 Qz207 Qz136 Qz203 Qz482 Qzf58 Qz1210 Qz70 Qz1e Qzf54 Qz2c4 Qz2df Qz2ef Qz8a Qz1928 Qzf0e Qz1dd Qz1d0 Qz130e Qza0 Qz199c Qz1994 Qz1e3 Qz1623 Qzf Qz819 Qz15 Qz1a0 Qzc46.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import Qz207d Qz1c06 Qz2118 Qz1f5d Qz1cdf Qz1d89 Qz193c Qzd6c Qz1418 Qz1417.

Import Qzf Qzb Qz136 Qz1e Qz1d0 Qz96 Qzd9f Qz3c6 Qz255 Qz49c Qzf1f Qz1ae7 Qz120e Qzfc5 Qz258 Qz2d9 Qz1207 Qz2da Qz256 Qz1f67 Qz1a6c Qz122e Qz13fd Qz13fc Qzd77.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qzdfe Qze74 Qz497 Qz281 Qz9b.
Import Qz2031 Qz1f6e Qz1a9c Qz1b21 Qz21ca Qzf0f Qza12 Qzd81.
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
End Qz231b.

Module Qz231c.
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
Import Qzd80 Qz1cd5 Qz1cdf Qz1f5c Qz20d4 Qz2118 Qz1f55 Qz1f3b Qz1f5d Qz1f6a Qz2319 Qzd77 Qz12c Qz258 Qzb Qz2d7 Qz172b Qz170b Qz1a9c Qz1f6e Qz136 Qz1b20 Qz120e Qzd6c Qz281 Qz1210 Qz1e Qz1b0f Qz130e Qz1ba7 Qzdff Qzd81 Qzf Qz819 Qza12 Qz1aef Qz1a0 Qz9b.
Open Scope N_scope.
Import Qz231a Qz1f65 Qz2312 Qz2031 Qz1934 Qz1935 Qzf0f Qz15fd Qzf20.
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
End Qz231c.

Module Qz231d.
Import Qz1223.
Import Qza0 Qzb Qzd9f Qz1d0 Qz4a4 Qz49c.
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
Import Qzf Qz136 Qz1e Qz3c6 Qzf1f Qz1ae7 Qz120e Qzfc5 Qz1a6c Qz122e Qzd77 Qz1f69 Qz11ad Qz12c Qzd Qz206d Qz1f6a Qz206e Qz497 Qz18e Qz121e Qz33d Qz1ba7 Qz1b20 Qz1b0f Qzf0e Qz1a59 Qz1a5c Qz13fd Qze74 Qz13fc.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz21ca Qz1f5d Qzd6c Qz18f Qz2d7.
Import Qz206a Qz2314 Qz2318 Qz2315 Qz1f6b Qz2d9 Qz1af0 Qz4a2.
Import Qz231a Qz1f6e.
Import Qz231b Qz231c Qz2031 Qza12 Qz1f5c Qz1f55 Qz1cdf.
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
End Qz231d.

Module Qz231e.
Import Qzf0e Qza1.
Import Qz36a.
Import Qz2032 Qz2033 Qz2031.
Import Qz203a Qz1972.
Import Qz1a94.
Import Qz193b.
Import Qz1a6e.
Import Qz1cb4.
Import Qz1a70.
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
Import Qzf Qz1e Qz1a6c Qzd77 Qzd Qz33d Qz13fd Qze74.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qzf20 Qz206a Qz1f71 Qz12c Qz1a82 Qz1990 Qzd6c Qz206f Qza0 Qz1d0 Qz2063 Qz12dc Qz47c Qz206 Qz47d Qz1989 Qz2de Qz257 Qz1928 Qzb Qz474 Qz280.
Import Qz2079 Qz1f5d Qz21c9 Qz2312 Qz2313.
Import Qz231d Qz207e Qz207f Qz20d0 Qz1993 Qz1f6b Qzf1f Qz18e Qz122e Qz3c6 Qz1ae7.
Import Qzd80 Qz21cb.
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
evaluate(child_arm,ep)=(None,y) ->state_frame en=state_frame ep ->reached child_arm ep Qz33d.finish_body en ->
mapped en ->G en ->Layout en ->epilogue_protected x en ->
((exists rv,result=panSem.Return rv /\state_frame y=state_frame z) \/
(exists exn,result=Exception(strlit "EvmErr")exn /\exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u)) ->
evaluate(Qz33d.finish_body,en)=(Some result,z) ->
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
evaluate(Qz33d.finish_body,en)=(Some result,z) ->Layout z).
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
End Qz231e.

Module Qz231f.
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



Import Qz20d3 Qz1f6b Qz1a82 Qz231e Qz1f71 Qzf1f Qz12c Qz474 Qz18e Qz96 Qz136 Qzc4 Qz36a Qzd9f Qz3c6 Qz1c59 Qza0 Qzf Qz204d Qz122e Qz9b.
Import Qz21ff Qz21e3.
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
End Qz231f.

Module Qz2320.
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
Import Qz2232 Qz1f6a Qz1b0d Qz12c Qz1b15 Qz1b10 Qzb Qz1acd Qz1add Qz1b11 Qz2d7 Qz96 Qz136 Qz1b20 Qz120e Qz1212 Qz1e Qz1b16 Qz1afd Qz1af3 Qz1b17 Qz1b1a Qz1b0f Qz769 Qz1c46 Qz1ba7 Qzf Qz1afe Qz496 Qz209 Qz9b.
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
assert(D0:Qz1b15.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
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
End Qz2320.

Module Qz2321.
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
Import Qzeec Qz2232 Qz4d4 Qz12c Qzd Qz4a2 Qz973 Qz1223 Qz2d9 Qz136 Qz120a Qz4d0 Qzf36 Qzd9f Qz120e Qz483 Qz11 Qz1e Qz1226 Qz976 Qz4a4 Qzf35 Qzef0 Qz49c Qz1227 Qz1c6b Qzf0e Qz1d0 Qz1c6a Qzee8 Qzf Qz122c Qz9b.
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
assert(Enter:Qz1d0.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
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
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qz21ff Qz2203 Qzd77 Qz12c Qz4a2 Qz973 Qz1222 Qz1223 Qz2d9 Qz136 Qz120a Qz120e Qz487 Qz1e Qz1226 Qz4a4 Qzee9 Qz49c Qz1227 Qz1c6a Qzd81 Qzf Qz13fe Qz1a0 Qz122c Qz9b.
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
End Qz2322.

Module Qz2323.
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
Import Qzd80 Qz21ff Qz2203 Qz1f69 Qzd77 Qzf11 Qzf1f Qzd Qz258 Qzb Qz2d7 Qz96 Qz136 Qz120e Qz1212 Qz1210 Qz1e Qz1c49 Qz1afd Qz1af3 Qzeb Qz1af6 Qzf0f Qz1723 Qzd81 Qzf Qz819 Qz6f Qz848 Qz1afe Qz1af0 Qz1aef Qz496 Qz1a0 Qzd7b Qz89e.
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
End Qz2323.

Module Qz2324.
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
Import Qz2232 Qz2321 Qz21ff Qz2322 Qz2323 Qzd77 Qzf11 Qzf1f Qz49b Qz12c Qzd Qz4a2 Qz1adf Qzb Qzf2b Qz1223 Qz96 Qz136 Qzd9f Qzfc5 Qz120e Qz1ae7 Qz1e Qzee9 Qz49c Qzeb Qz1177 Qzd81 Qzf Qz6f Qz1aeb Qze32 Qz122c.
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
End Qz2324.

Module Qz2325.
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




Import Qz2232 Qz2321 Qz21ff Qz2322 Qz21ca Qz4a2 Qz257 Qz258 Qzb Qz37d Qz18f Qz2d9 Qz2d7 Qz96 Qz136 Qz2da Qz256 Qzd9f Qz49a Qz1e Qz4a4 Qz49c Qz1d0 Qzf Qz499 Qz1207 Qz255 Qz171.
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
End Qz2325.

Module Qz2326.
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
Import Qz2232 Qz2320 Qz2321 Qz37d Qzd9f Qz21ff Qz2324 Qz206d Qz1a6c Qz206a Qz2325 Qz2322 Qz2323 Qz1f69 Qz1f6a Qz13fc Qzd77 Qz12c Qzd Qz4a2 Qz1223 Qz33d Qz2d9 Qz2d7 Qz1b20 Qzfc5 Qz120e Qz1e Qz121e Qz206e Qz497 Qz4a4 Qz1b0f Qz13fd Qz1ba7 Qzf Qze74 Qz11ad Qz1af0.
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
End Qz2326.

Module Qz2327.
Import Qz231f Qz2233 Qz21e3 Qz206e Qz37d Qzd9f.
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
Import Qz21ff Qz193b Qz1a94 Qz1990 Qz2326 Qz207f Qz207e Qz1a6c Qz206a Qz2311 Qz1a70 Qz1a82 Qz231e Qz1f5e Qz1a6e Qz1f71 Qzd77 Qz12c Qz47c Qz33d Qz280 Qz206 Qz30c Qzd6c Qz1ae7 Qz1e Qz2ef Qz1d0 Qza0 Qzf20 Qzf.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64).
(* Both losses are observed on the very same finish_child invocation.
   A message return with the three parent fields keeps the links and
   restores the target of the suspended parent. *)





End Pop.
End Qz2327.

Module Qz2328.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qz231f Qz21e3 Qz2233 Qz2327 Qz1f5e Qz1c59 Qz20d3 Qzf1f Qza0 Qz36a Qz352 Qz12c Qz111c Qz774 Qz2df Qzf58 Qz206 Qz70 Qz207 Qzd9f.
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
exists x y rec p,Qzf58.driver_prefix head x /\enters_loop frame_guard x=true /\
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
End Qz2328.

Module Qz2329.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qz2328 Qz231f Qz21e3 Qz1f6b Qz1a70 Qzf1f Qz12c Qz3c6 Qz122e Qz1b20 Qz13b8 Qz136 Qz96 Qzf76 Qz769 Qz36a Qz352 Qz1b1f.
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
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf19 Qz9db Qz99 Qz197.
Import Qz4a1 Qz49e Qzeec Qzf1a Qz11 Qz190 Qz36b.
Import asm.
Import lemmas.
Import Qzf3d Qz11c0 Qz11be Qz11c2 Qzf1c Qz11c1.
Import Qz13e9 Qz13d9 Qz1916 Qz1917 Qz274 Qz203 Qzf1d Qzf40.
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
unfold Qzf1c.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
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
Import Qz12c Qzd Qz1417 Qz140f Qz200 Qz136 Qz1414 Qz487 Qz1e Qzfa Qz4a1 Qzf Qz13e9 Qz13d9 Qz232a Qz1916.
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

Import Qz9b Qz1418 Qz1917 Qz13e9 Qz1417 Qzf40.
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
End Qz232b.

Module Qz232c.
Import Qza01.
Import Qz274.
Import Qzd6c Qz13b8 Qzd9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzf Qz1e Qzd9f Qz2c4 Qz1d0 Qz1e3 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qza0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2ef Qz203 Qz206 Qza1.
Import Parameters.
Import SourceSemantics.

Import Qz1c6f Qzf20 Qz1a68 Qz192c Qz1928 Qz200 Qz96 Qz13e3 Qz13eb Qzf0e Qz136 Qzd80 Qz12c Qz1a0 Qz9b.

Import Qz2328 Qz2329 Qz232b Qz13e9 Qz207a Qz207d Qz1a70 Qz207e Qz13e2 Qz1418 Qz1b7d Qzf40 Qz232a Qz36a Qzf76 Qz274 Qzc4 Qzaf Qz1c06 Qz352 Qz7ca Qz1b1f.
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
End Qz232c.

Module Qz232d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf76 Qz1d88 Qz207e Qz1a70 Qz2328 Qz2329 Qz12c Qz362 Qz13e7 Qz13e2 Qz1418 Qz13eb Qz200 Qz96 Qz136 Qz1b20 Qz36a Qzd9f Qz3c6 Qz1e Qz13b8 Qzfa Qz1928 Qzf0e Qz13fd Qz1a68 Qzf Qz1fe9 Qz1925 Qz363 Qz1b1f.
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

Import Qz206 Qz274 Qz203 Qzc4 Qza0 Qz1d0 Qz6f Qz207 Qzaf Qzeb Qz232c Qz207f Qz1f71 Qz20bb Qz1c78 Qz1c02.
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
End Qz232d.

Module Qz232e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qz1f71.
Import Qz1c6d Qz18e Qz12c Qz13e7 Qz13e2 Qz96 Qz36a Qzd9f Qz111c Qz13b8 Qz2df Qz774 Qz352 Qz363 Qz1b1f.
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
End Qz232e.

Module Qz232f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf76 Qz1d88 Qz207e Qz1a70 Qz2328 Qz2329 Qz12c Qz362 Qz13e7 Qz13e2 Qz1418 Qz13eb Qz200 Qz96 Qz136 Qz1b20 Qz36a Qzd9f Qz3c6 Qz1e Qz13b8 Qzfa Qz1928 Qzf0e Qz13fd Qz1a68 Qzf Qz1fe9 Qz1925 Qz363 Qz1b1f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.

Import Qz206 Qz274 Qz203 Qzc4 Qza0 Qz1d0 Qz6f Qz207 Qzeb Qz232d Qz22f4 Qz22f5 Qz22f7 Qz232e Qz207f Qz1f71 Qz20bb Qz1c78 Qz1c02.

Import Qz352 Qz1c59.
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
End Qz232f.

Module Qz2330.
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

Import Qz21ff Qz232f Qz232e Qz21e3 Qz1a70 Qz2328 Qz232d Qz2233 Qz1f5e Qz12c Qz13e7 Qz170b Qz96 Qz1b20 Qz36a Qzd9f Qz13b8 Qzf0e Qza0 Qzdff Qzf Qz819 Qz848 Qz1a0 Qz1189 Qze6a.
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
Import Qz1d88 Qz362 Qz1c07 Qz96 Qz136 Qz13e3 Qz1b2b Qz12c.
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
End Qz2331.

Module Qz2332.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf76 Qzeec Qz122f Qz4d4 Qze14 Qz12c Qzd Qz2e6 Qz13dc Qz13e0 Qz96 Qz136 Qz2da Qz4d0 Qzf36 Qz256 Qzd9f Qz483 Qz487 Qz1e Qzfa Qzeeb Qze04 Qzf35 Qz4c7 Qzef0 Qz2ef Qz4d6 Qzf0e Qz30f Qz1d0 Qz489 Qza1 Qzee8 Qzf Qz4c5 Qz1e8 Qz1e2.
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
exact(run_memory_cell p en a (proj1 Mx) Safe (p,en)(reached_root _ _)(Qz256.checked_callee _ _ _ _ _ _ (proj1 Mx) Enter) o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Qz4c5.stack_lookup L)as ->.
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
{ intros x y Eq D B ((Stack & Bank & Record) & Old);split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(ProofBatch0066.Qz13dc.same_record x y Eq Record)]]|now rewrite(f_equal fst Eq:memory y=memory x)]. }
exact(proj2(checked_effects_sound stmt s P Transfer _ (checked_function_invocation stmt s P Transfer stack_effect
(saved_writer_cell stmt s ev rec a (memory s a) M Fr Gap Watch) M fuel) M stmt Check s r t (reached_root _ _) (conj Live eq_refl) Run Flow)).
Qed.
End Qz2332.

Module Qz2333.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzeec Qz2c1 Qz2331 Qz2258 Qz2332 Qze14 Qz49b Qz12c Qzd Qz258 Qz277 Qz1418 Qz13e3 Qzda6 Qz96 Qz136 Qz9d Qz9c Qz2da Qzc4 Qze0d Qz1c53 Qz1c4c Qz1c4f Qz487 Qz1f40 Qz1e Qzeeb Qzee9 Qz49c Qz2ef Qz36b Qza0 Qza1 Qz35f Qz196e Qzf Qz13fe Qz1b2b Qzb4.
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
{ apply(refund_fields_step s x G);[now rewrite(proj2 Mx),(proj2 M)|exact(Qze0d.reached_byte_order _ _ _ _ Site)| |exact Live].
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
evaluate(Qz1c53.after_started,post)=(Some(panSem.Return value),fin) ->
state_frame y=state_frame fin ->local_refund en y.
Proof.
intros M Live Depth Fp Mp Tail Fy.
pose proof(refund_depth en mid flag M Live Depth)as A.
pose proof(refund_equal mid post Fp (proj1(proj1 A)))as B.
pose proof(refund_phrase_step _ post fin 1 _ started_tail_checked Mp (proj1(proj1 B)) Tail Logic.I)as C.
exact(refund_join _ _ _ (refund_join _ _ _ A B)(refund_join _ _ _ C(refund_equal fin y Fy (proj1(proj1 C))))).
Qed.
End LocalRefund.
End Qz2333.

Module Qz2334.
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

Import Qz2333 Qz2330 Qz207e Qz232d Qz12c Qz257 Qz2e6 Qz2e8 Qz362 Qz361 Qz13e7 Qz13e1 Qz13e2 Qz13eb Qz200 Qz96 Qz2d0 Qz1b20 Qz36a Qzd9f Qz1e Qz13b8 Qza0 Qz13fd Qz196e Qz1a68 Qzf Qz363 Qzee5 Qzb4.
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
End Qz2334.

Module Qz2335.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1038 Qz12c Qzb Qzf7c Qz986 Qz279 Qzf.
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
destruct(Qz1038.mmap_nth _ _ _ _ _ Eval Fourth)as(rv & [= <-] & Value).
destruct Op as[->| ->].
- right;change(eval s(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord recipient))in Value.
cbn [eval] in Value;rewrite(increment_eval _ _ _ _ PM)in Value.
cbn[ValWord mem_load mem_load_f]in Value.
destruct(classical_dec _)in Value;destruct(is_wf_shape _ _)in Value;try discriminate Value.
injection Value as H;exact H.
- left;specialize(To eq_refl);change(has_word s(strlit "to")recipient)in Value.
unfold has_word in *;rewrite To in Value;now injection Value.
Qed.
End Qz2335.

Module Qz2336.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f5f Qz12c Qz1c44 Qzd Qzb Qz186a Qz96 Qz136 Qzd9f Qz490 Qz1d1 Qz1e Qz986 Qz962 Qz36b Qz1e5 Qz279 Qzf Qz190 Qz12b Qzf85 Qz332.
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
End Qz2336.

Module Qz2337.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2335 Qz2336 Qz2e3 Qz27a Qzdaa Qz12c Qzd Qzb Qz136 Qzd9f Qzf7c Qz490 Qz1c53 Qz1d1 Qz1e Qz986 Qzb0 Qz2ef Qzeb Qzf69 Qz1d0 Qza0 Qza1 Qz279 Qz1db Qzf.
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
End Qz2337.

Module Qz2338.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2333 Qz225d Qz12c Qz2ce Qz277 Qz278 Qz13e3 Qz96 Qz136 Qzc4 Qze0d Qz1c4c Qz1c4f Qz1f40 Qz1e Qz959 Qz49c Qz2ef Qzf Qz982 Qz1c56 Qzaf.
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
{ apply(refund_fields_step ev rec Fr Gap s u Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qze0d.reached_byte_order _ _ _ _ At)| |exact Live].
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
End Qz2338.

Module Qz2339.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2337 Qz2335 Qz2338 Qzaf Qz200 Qz96 Qz223c Qz232e Qz2334 Qz2330 Qz2333 Qz21fe Qz207e Qz21e3 Qz2258 Qzf1f Qz12c Qzd Qz13e3 Qz136 Qze0d Qzd9f Qz490 Qz1c53 Qz1c55 Qz1d1 Qz1e Qz986 Qzfa Qz2ef Qz1c59 Qzf69 Qz1d0 Qza0 Qza1 Qz279 Qzf Qz982.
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
assert(Cut:prefix_target started_mark [] body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts body))Qz1c53.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(checked_recipient_post op body h t value eq_refl Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & R & Call & Recipient & Qg & One & Fp & Mp & Tail & End).
exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Recipient(conj Qg _)))))).
destruct(classic(prefix_ready bs tx msg fence first pre))as[Ready|Missing];[right|now left].
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(prefix_ready_data bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qze0d.reached_byte_order _ _ _ _ R)(eq_sym B)) Ready)as New.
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
assert(Cut:prefix_target started_mark [] body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts body))Qz1c53.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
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
(eq_trans(Qze0d.reached_byte_order _ _ _ _ R)(eq_sym B)) Ready)as New.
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
End Qz2339.

Module Qz233a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2311 Qzd Qzb Qz1cca Qz200 Qz206 Qz203 Qzc4 Qz490 Qz1cc3 Qz1e Qzfa Qzeb Qz1928 Qz1d0 Qza0 Qz1930 Qzf Qz6f.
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

Import Qz2330 Qz2334 Qz207e Qza1.

Import Qz2339 Qz982 Qzaf Qz1e3.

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
End Qz233a.

Module Qz233b.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ff Qz1cbe Qz12c Qzd Qzb Qz136 Qzd9f Qz1d1 Qz1e Qz962 Qz36b Qz1e5 Qzf Qz1e8 Qz190 Qz12b Qzf85 Qz1e2 Qz332.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1f5f.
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
End Qz233b.

Module Qz233c.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f5f Qz1f60 Qz1cbe Qz12c Qz1c44 Qzd Qzb Qz186a Qz96 Qz136 Qzd9f Qz490 Qz1d1 Qz1e Qz986 Qz36b Qzf Qz190 Qz12b Qzf85.
Import Qz233b Qz2272 Qz226d.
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

Import Qz1f61.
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
End Qz233c.

Module Qz233d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf76 Qzeec Qz505 Qz1ff Qz21df Qz21e0 Qz1d8a Qz2332 Qz21e2 Qz2255 Qz1bd7 Qz12c Qzd Qzfe5 Qz362 Qzda6 Qz96 Qz136 Qz9c Qz2da Qzd9f Qzfc5 Qz1c07 Qz487 Qz1cb5 Qz1f40 Qz1c2f Qz1e Qz986 Qz959 Qzeeb Qz2ef Qz30f Qz1d0 Qz489 Qza1 Qz769 Qz4a1 Qz279 Qzf Qz1e2 Qzaf.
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
End Qz233d.

Module Qz233e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf76 Qzeec Qz505 Qz1ff Qz21df Qz21e0 Qz2256 Qz1d8a Qz233d Qz2332 Qz2273 Qz2272 Qz21e2 Qz2255 Qz1cbe Qz1bd7 Qz12c Qzd Qzfe5 Qz362 Qzda6 Qz96 Qz136 Qz2da Qz24e Qzfc5 Qz1c07 Qz1cc2 Qz1cc0 Qz487 Qz1cb5 Qz1f40 Qz1c2f Qz1e Qz986 Qz959 Qzeeb Qz2ef Qz4a8 Qz30f Qz1d0 Qz489 Qza1 Qz769 Qz4a1 Qzf Qz1e2 Qzaf.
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
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1cc2.charge_lookup Look)as ->.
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
Import Qzf76 Qzeec Qz505 Qz1ff Qz21df Qz21e0 Qz2256 Qz1d8a Qz233d Qz2332 Qz2273 Qz2272 Qz21e2 Qz2255 Qz1cbe Qz1bd7 Qz12c Qzd Qzfe5 Qz362 Qzda6 Qz96 Qz136 Qz2da Qz24e Qzfc5 Qz1c07 Qz1cc2 Qz1cc0 Qz487 Qz1cb5 Qz1f40 Qz1c2f Qz1e Qz986 Qz959 Qzeeb Qz2ef Qz4a8 Qz30f Qz1d0 Qz489 Qza1 Qz769 Qz4a1 Qzf Qz1e2 Qzaf.
Import Qz233e Qz1cc6 Qz1cc7 Qz1ccb.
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
End Qz233f.

Module Qz2340.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1f61 Qz21da Qz1f5f Qz1cbe Qz12c Qzd Qzb Qz96 Qz136 Qzd9f Qz1eda Qz1d1 Qz1e Qzfa Qzf Qz1197 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.





Import Qz21db Qz233c Qz226d Qz2272 Qz1f60 Qz30f Qz2ef Qz1832 Qz1d0 Qz489 Qz490 Qz1c44.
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
Qz1d0.entry_call x(strlit "get_account")args p ls rt ->current_key h x ev bs ->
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
End Qz2340.

Module Qz2341.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1f61 Qz21da Qz1f5f Qz1cbe Qz12c Qzd Qzb Qz96 Qz136 Qzd9f Qz1eda Qz1d1 Qz1e Qzfa Qzf Qz1197 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.





Import Qz21db Qz233c Qz226d Qz2272 Qz1f60 Qz30f Qz2ef Qz1832 Qz1d0 Qz489 Qz490 Qz1c44.
Import extra.


Import Qz233f Qz2340 Qz12b Qz2da Qz2090 Qz459 Qz248 Qza1 Qzc4 Qz36b.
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
End Qz2341.

Module Qz2342.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2341 Qzdaa Qz1cc8 Qz24e Qz1d1 Qz1e Qzfa Qz1d0 Qza0 Qz4a1 Qzf Qzfdb Qz1c54.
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
End Qz2342.

Module Qz2343.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e.
Import Qz473 Qz475.
Import Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz37a.
Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qza1 Qza0 Qz8a.

Import Qz483.
Import Qz37d Qz257 Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136 Qz9c Qzc4 Qz36a.
Import lemmas.
Import Qz496 Qz12b.
Import Qz498 Qz499 Qz2d9 Qz2d7 Qz472.
Import Qz49a.
Import Qz49c.
Import Qz4a5 Qz37d Qz378.
Definition create_success_tail:=match successful_create_result with Seq _ q=>q|_=>panLang.Skip end.
Example create_success_structure:successful_create_result=Seq incorporate_success_call create_success_tail.
Proof. reflexivity. Qed.
End Qz2343.

Module Qz2344.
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
Import Qzd Qz972 Qzb Qz2038 Qz1223 Qzd9f Qz11 Qz1e Qza0 Qz4a1 Qzf Qz2343 Qzc7.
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
End Qz2344.

Module Qz2345.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2342 Qz2341 Qz2344 Qz1f60 Qz21e3 Qz12c Qz1c44 Qzb Qz1cc8 Qz2038 Qz18d8 Qz96 Qz2d0 Qz136 Qzc4 Qzd9f Qz1eda Qz1aa1 Qz1d1 Qzfa Qzf Qzfdb Qz12b Qzb4.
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
destruct(Qz18d8.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
pose proof(if_raise_skip _ _ _ _ _ Guard)as ->.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & _ & P1).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & Emp & P2).
destruct(Qz18d8.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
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
intros i I Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia. }
assert(A:gas_cell y pm 32=panSem.Word addr).
{ unfold gas_cell;rewrite W;[exact Field|].
intros i I Eq;apply(f_equal (@w2n 64))in Eq.
destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;cbn in I.
rewrite (frame_slot_offset ev i)in Eq by(change(dimword 64)with 18446744073709551616;lia).
destruct Loc as[->|Top];[rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;change(scratchStart)with 2952790016 in Bound;lia)|];lia. }
pose proof(Qz1aa1.loaded_word y _ _ pm m (gas_address_eval y _ _ 112 Ey) P Read)as ->.
set(z:=set_var(strlit "msg")(ValWord pm)y)in *.
assert(M:has_word z(strlit "msg")pm)by(unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Qz1aa1.loaded_word z _ _ addr v (increment_eval z _ _ (n2w 32) M) A ReadAddr)as ->.
exists addr;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Key].
Qed.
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
Import Qz2341 Qz1d1 Qz24e Qz2342 Qz2345 Qz21e3 Qzd Qzb Qz1cc8 Qz1cc9 Qz2d0 Qz136 Qzd9f Qz1eda Qz1e Qz959 Qzfa Qz2ef Qz1d0 Qza0 Qzf Qz1e2.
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
Qz1d0.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt /\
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
enough(exists b ls rt z val last,Qz1d0.entry_call x(strlit "get_account")sender_args b ls rt /\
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
- destruct(Qz1cc9.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(Qz1cc9.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:evm_quiet_fn(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(b,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ sender_args b ls rt(proj1 Mx)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.
End Qz2346.

Module Qz2347.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2341 Qz1d1 Qz24e Qz2342 Qz2345 Qz21e3 Qzd Qzb Qz1cc8 Qz1cc9 Qz2d0 Qz136 Qzd9f Qz1eda Qz1e Qz959 Qzfa Qz2ef Qz1d0 Qza0 Qzf Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Import Qz2346 Qz959 Qz1c2d.

Definition compare_args:=match after_sender with DecCall _ _ _ a _=>a|_=>[] end.
Lemma compare_shape:after_sender=DecCall(strlit "insufficient")One(strlit "u256_lt")compare_args gc_t1.
Proof. reflexivity. Qed.

Lemma compare_frame (s z:S) b ls rt r:
code s=guest_table ->Qz1d0.entry_call s(strlit "u256_lt")compare_args b ls rt ->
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
enough(exists b ls rt z val last,Qz1d0.entry_call s(strlit "u256_lt")compare_args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=One /\shape_of val=rt /\
evaluate(gc_t1,set_var(strlit "insufficient")val(set_locals(locals s)z))=(r,last) /\
state_frame t=state_frame last)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
{ exists(set_var(strlit "insufficient")val(set_locals(locals s)z)),last.
refine(conj _(conj (compare_frame _ _ _ _ _ _ (proj1 M) Entry Run)(conj _(conj Tail End)))).
- exact(reached_child _ _ _ _ _ _ (reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(Qz1cc9.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(Qz1cc9.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:evm_quiet_fn(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(b,set_locals ls(dec_clock s))(proj1 M)(quiet_callee s _ compare_args b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.

Import Qz1f42.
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
End Qz2347.

Module Qz2348.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2269 Qz1cbe Qz2093 Qzd Qzf81 Qzfa6 Qz248 Qz136 Qz24e Qz490 Qz1e Qz986 Qzf9c Qzf9d Qz2091 Qz2ef ReachKey Qz30f Qz1d0 Qzf Qzf85 Qz2090.
Import Qz2da Qzb Qz9b Qz226d Qzfa2 Qz2275 Qz96.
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
Qz1d0.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->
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
Qz1d0.entry_call e(strlit "ext_code_of")[Var Local(strlit "addr")]p ls rt ->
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
End Qz2348.

Module Qz2349.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz1cd5 Qz21e0 Qz2270 Qz226a Qz2267 Qz1d89 Qzd77 Qzd Qzfa6 Qzfa2 Qz362 Qz13eb Qz96 Qz136 Qzf9f Qzd9f Qz490 Qzd6c Qz1c07 Qz1210 Qz1e Qz1ac2 Qz2ef Qz30f Qz1d0 Qza0 Qza1 Qz279 Qzf Qz819 Qz15 Qz11ad Qz1a0 Qz1e2.
Import Qz2348 Qzb Qzf57 Qzaf Qz1cbe Qz24e Qz2275 Qz2271 Qz2253 Qz2252 Qz21dc Qz21e3 Qzdff Qz120b Qz11e9 Qz11f0 Qz769 Qz11b9.
Import Qz2272.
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
Qz1d0.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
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
End Qz2349.

Module Qz234a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz21e0 Qz21cc Qz226a Qz226e Qz2267 Qz1f5d Qzd77 Qzd Qz257 Qzb Qz13eb Qz11b4 Qz11b3 Qz45e Qz136 Qz26 Qzd6c Qz11a8 Qz1e Qze13 Qz11e9 Qz2ef Qz7ca Qz1d0 Qza14 Qz1e3 Qzf Qz1d49 Qz1d4e Qz15 Qza01.
Import Qz2252 Qz1f5e Qz118b Qzf76.
Import Qz11f0 Qz483 Qz30f Qz1e2 Qz233d Qz192f Qzfaa Qz1bd3 Qz1c25 Qz96 Qz13e3 Qz157f Qz279 Qzfc5 Qzaf Qz12c Qz487 Qz959 Qz2275 Qz24e.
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
panSem.code start=guest_table ->reached Qz15.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->placed_frame_buffer x ev ->guest_arenas x ->
Qz1d0.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
record_words x z rec.
Proof.
intros Cs Root Here Mx Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz15.entry_call start expand_body u).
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
reached Qz15.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz1d0.entry_call x(strlit "ext_code_of")args p ls rt ->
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
Import Qz21e0 Qz2347 Qz2346 Qz2331 Qz21e3 Qz2275 Qz2349 Qz226c Qz233d Qz234a Qz226a Qzd77 Qz12c Qzd Qzb Qz1cc8 Qz13e3 Qz136 Qzd6c Qz11 Qz1c2d Qz1e Qz959 Qz2ef Qz1d0 Qza0 Qza1 Qz769 Qzf98 Qzf Qzb4.
Import Qz21dd Qz1abe Qzf20.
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
assert(Enter:Qz1d0.entry_call x(strlit "warm_address")warm_args p l sh)by(exists ws;auto).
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
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qzb4.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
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
End Qz234b.

Module Qz234c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz234b Qzd Qzb Qz1cc9 Qz1e Qz959 Qzfa Qz1d0 Qza0 Qzf Qz1e2.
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
enough(exists b ls rt z val last,Qz1d0.entry_call s(strlit "is_account_alive")warm_args b ls rt /\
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
- destruct(Qz1cc9.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(Qz1cc9.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:evm_quiet_fn(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(b,set_locals ls(dec_clock s))(proj1 M)(quiet_callee s _ warm_args b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.
End Qz234c.

Module Qz234d.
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
Import Qzed Qzd Qz258 Qz248 Qz11b3 Qz382 Qz30a Qz306 Qz1e Qz5d8 Qz633 Qz3bb Qz432 Qzc8c Qz11b1 Qzf.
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
End Qz234d.

Module Qz234e.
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
Import Qz9a8 Qz2c1 Qz9cc Qzd77 Qzd Qzb Qz1e Qz1abb Qzea8 Qz2ef Qzd0f Qz1d0 Qzf2c Qza0 Qz205c Qzd81 Qzf Qz848 Qz22c8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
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
Import Qz9a8 Qz1f11 Qz1f12 Qz1f13 Qz234e Qz9cc Qzd77 Qz12c Qzd Qzb Qz9a9 Qz1bd Qz1e Qz1d0 Qza0 Qz205c Qzd81 Qzf20 Qzf Qz819 Qza12 Qz17b6 Qz848 Qz1a0 Qze32.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.


Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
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
Import Qz234f Qzd Qzb Qz1e Qz1abf Qz1d0 Qz205c Qzd81 Qzf20 Qzf Qz1ccd.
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
Import Qz1f0a Qz1cd1 Qz1f0b Qz1cd5 Qz1cdf Qz2146 Qz2350 Qz9cc Qzd Qz257 Qzb Qz45e Qz26 Qzeba Qz1886 Qz1e Qz95b Qz1abf Qz1ac4 Qz2ef Qz7ca Qz150a Qz1dd Qz1d0 Qz130e Qz205c Qz1e3 Qz1187 Qzd81 Qzf20 Qz1199 Qzf Qz15 Qz1a0 Qz1ccd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem resident_paid_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz26.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qz1e3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(q' & oo & ff & ww & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,Hq;rewrite Hq in Hh;injection Hh as <-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
destruct(Qz1886.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nb & B & Nb & Prior).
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
Import Qz9a8 Qz2c1 Qzd Qzb Qz1cce Qz26 Qz1e Qz95b Qzea8 Qz2ef Qz7ca Qz1d0 Qzf2c Qza0 Qz822 Qz205c Qz1e3 Qzd81 Qzf Qzf8b Qz15 Qz848 Qz1175 Qz11aa.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Local Definition optional_tail_h:=after_account_mark(function_body guestFn_get_account_optional).
Theorem resident_high input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_get_account_optional)en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->table_resident_key_at en tx 8 20 target ->
has_word en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->
memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz26.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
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
(Qz1e3.reached_trans _ _ _ _ _ _ Visit Where) Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite <-H1;change(memory(state_frame result)addr=memory(state_frame after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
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
Import Qz9a8 Qz2253 Qz234e Qzd Qzb Qz45e Qz26 Qz1886 Qz1e Qz95b Qz2ef Qz7ca Qz1d0 Qz205c Qz1e3 Qzd81 Qz1199 Qzf Qza12 Qz15 Qz848 Qzd7b Qz89e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem resident_paid_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
End Qz2353.

Module Qz2354.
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
Import Qz116d Qz234e Qz119b Qzd Qzb Qz45e Qz26 Qz11a8 Qz116b Qz1e Qz2ef Qz7ca Qz1d0 Qza14 Qz1170 Qz205c Qzf Qz15 Qza01 Qz848 Qz1182 Qz119e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.





Theorem resident_indexes input ctxt s0 k sys s t rv key lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n bs<=w2n(block_key_address bs) ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor Low (R & C & Idx) Tk Bk Addr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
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
End Qz2354.

Module Qz2355.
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
Import Qzd80 Qz1a70 Qz2350 Qzd Qzb Qz45e Qz26 Qz1886 Qz1e Qz95b Qz1abf Qz1ac4 Qz2ef Qz7ca Qz1d0 Qz18d2 Qz205c Qz1e3 Qz1187 Qzd81 Qzf20 Qz1199 Qzf Qz15 Qz1ccd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.



Theorem resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz26.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
reached Qz15.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz2355.

Module Qz2356.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd80 Qz2352 Qz2354 Qz2355 Qzf1f Qzd Qzb Qz45e Qz96 Qz136 Qz11b9 Qzf33 Qze13 Qz11e9 Qz22c9 Qz7ca Qz1d0 Qza14 Qz769 Qz205c Qz1e3 Qzf Qz819 Qz15.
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
reached Qz15.entry_call start main sys ->reached main sys opt en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
split;[split;[exact It|unfold Qz11b9.ordered_message_handles;rewrite !W by lia;exact Handles]|].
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
End Qz2356.

Module Qz2357.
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
Import Qzd80 Qz1a97 Qz2146 Qz2355 Qzd Qzb Qz1a9f Qz172c Qz172a Qz45e Qz7ca Qz1dd Qz1d0 Qz205c Qzd81 Qzf Qz819 Qz15 Qz1ccd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Theorem resident_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz2357.

Module Qz2358.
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
Import Qzd80 Qz1aa9 Qz1f17 Qz234e Qzd Qzb Qz45e Qz26 Qz1886 Qz1e Qz95b Qz2ef Qz7ca Qz1d0 Qz205c Qz1e3 Qzd81 Qz1199 Qzf Qz15 Qz848 Qz1ccd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem resident_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
End Qz2358.

Module Qz2359.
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
Import Qz2146 Qz2147 Qz1a9e Qz2357 Qz2358 Qzd Qzb Qz1a9f Qz170b Qz45e Qz1a9c Qzd6c Qz7ca Qz1dd Qz1d0 Qz205c Qzf Qz819 Qz15 Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem resident_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
reached Qz15.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz2359.

Module Qz235a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz21e0 Qz21cc Qz234d Qz21e3 Qz2275 Qz1a70 Qz2351 Qz2352 Qz2353 Qz2356 Qz2355 Qz2359 Qz2267 Qz1f5d Qzd77 Qz12c Qzd Qzb Qz45e Qz96 Qz136 Qz26 Qzd6c Qz1e Qze13 Qz2ef Qz7ca Qz1d0 Qza14 Qz205c Qz1e3 Qzf Qz1d85 Qz15 Qz11ad Qz1a0.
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
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz235a.

Module Qz235b.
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
Import Qz505 Qz21e0 Qz22cb Qz2275 Qz2349 Qz235a Qz1f5d Qzd77 Qzd Qzb Qz45e Qz136 Qz26 Qzd6c Qz1e Qze13 Qz1abe Qz2ef Qz7ca Qz1d0 Qza1 Qz1e3 Qz1a68 Qzf20 Qzf Qz15.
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
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
assert(Enter:Qz1d0.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz1d0.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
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
Import Qz21e0 Qz234c Qz2346 Qz234b Qz2331 Qz2275 Qz2349 Qz235b Qz1f5d Qzd77 Qzd Qzb Qz13eb Qz13e3 Qz45e Qz136 Qzd6c Qz1e Qze13 Qz1abe Qz2ef Qz7ca Qz1d0 Qza0 Qz1e3 Qzf20 Qzf Qz15 Qzb4.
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
reached Qz15.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qzb4.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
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
End Qz235c.

Module Qz235d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf76 Qz21e3 Qz2275 Qz21dc Qz21e1 Qz2259 Qz225a Qz226a Qzd77 Qz12c Qzd Qz136 Qz9d Qz9c Qz2da Qzd9f Qzfc5 Qz1c4c Qzd6c Qz1cc2 Qzf33 Qzee9 Qz4a8 Qz769 Qz1a68 Qzf20 Qzf Qzaf Qzb4.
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
apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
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
+ intros i I Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn[refund_frame_fields List.In]in I;lia.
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
End Qz235d.

Module Qz235e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz234c Qz235d Qz234b Qzd Qz1cc8 Qz9d Qz2da Qzd9f Qz11 Qz1c2d Qz1cc2 Qz1e Qzfa Qz2ef Qz1d0 Qza0 Qzf Qz1e2.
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
Import alignment.
Import Qz235c Qz235d Qz2346 Qz235e Qz2333 Qz2275 Qz233d Qzd77 Qz12c Qzb Qz96 Qz136 Qz1c4c Qzd6c Qz1e Qz2ef Qz1d0 Qza0 Qz1e3 Qzf20 Qzf Qzb4.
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
+ intros j J Eq;apply Qzb4.offset_equal in Eq;cbn in J;change(dimword 64)with 18446744073709551616 in *;lia.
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
End Qz235f.

Module Qz2360.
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
Import Qzd80 Qz20ce Qz20d1 Qz1f6b Qz12c Qz172c Qz172b Qz170b Qz1a9c Qz1f6e Qz1b53 Qz1b20 Qzd6c Qz281 Qz1210 Qzdff Qzd81 Qzf Qz819 Qza12.
Import Qz20d4 Qz21e0 Qz21dc Qz21e3 Qz21dd Qz233d Qz1a70 Qz225a Qz1cd5 Qz1cdf Qz1f5e Qzd77 Qz136 Qz483 Qzd9f Qz45e Qz1a0 Qz1ccc Qz13e3 Qz13e0 Qz1c07 Qz1b2b Qzfc5 Qzaf Qz1ce7 Qz1212 Qz1211 Qz848 Qz89e Qz118b Qz1189 Qzd7b Qzc45 Qzf57 Qz2331 Qz9b Qzf0e Qz96 Qz769.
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
Import alignment.
Import Qz2c1 Qz2360 Qz258 Qz1876 Qz45e Qz1e Qz2ef Qzb1 Qz1d0 Qza0 Qza27 Qz1e3 Qzf Qzafe Qz15 Qz1a0 Qzdfe Qz9b.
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start main sys ->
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
End Qz2361.

Module Qz2362.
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
Import Qzd80 Qz20ce Qz20d1 Qz1f6b Qz12c Qz172c Qz172b Qz170b Qz1a9c Qz1f6e Qz1b53 Qz1b20 Qzd6c Qz281 Qz1210 Qzdff Qzd81 Qzf Qz819 Qza12.
Import Qz20d4 Qz21e0 Qz21dc Qz21e3 Qz21dd Qz233d Qz1a70 Qz225a Qz1cd5 Qz1cdf Qz1f5e Qzd77 Qz136 Qz483 Qzd9f Qz45e Qz1a0 Qz1ccc Qz13e3 Qz13e0 Qz1c07 Qz1b2b Qzfc5 Qzaf Qz1ce7 Qz1212 Qz1211 Qz848 Qz89e Qz118b Qz1189 Qzd7b Qzc45 Qzf57 Qz2331 Qz9b Qzf0e Qz96 Qz769.
Import Qz2360.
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
End Qz2362.

Module Qz2363.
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
Import Qzd80 Qz20ce Qz20d1 Qz1f6b Qz12c Qz172c Qz172b Qz170b Qz1a9c Qz1f6e Qz1b53 Qz1b20 Qzd6c Qz281 Qz1210 Qzdff Qzd81 Qzf Qz819 Qza12.
Import Qz20d4 Qz21e0 Qz21dc Qz21e3 Qz21dd Qz233d Qz1a70 Qz225a Qz1cd5 Qz1cdf Qz1f5e Qzd77 Qz136 Qz483 Qzd9f Qz45e Qz1a0 Qz1ccc Qz13e3 Qz13e0 Qz1c07 Qz1b2b Qzfc5 Qzaf Qz1ce7 Qz1212 Qz1211 Qz848 Qz89e Qz118b Qz1189 Qzd7b Qzc45 Qzf57 Qz2331 Qz9b Qzf0e Qz96 Qz769.
Import Qz2360 Qz2362 Qz150a Qz21cc Qz130e.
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
Import Qzd80 Qz20ce Qz20d1 Qz1f6b Qz12c Qz172c Qz172b Qz170b Qz1a9c Qz1f6e Qz1b53 Qz1b20 Qzd6c Qz281 Qz1210 Qzdff Qzd81 Qzf Qz819 Qza12.
Import Qz20d4 Qz21e0 Qz21dc Qz21e3 Qz21dd Qz233d Qz1a70 Qz225a Qz1cd5 Qz1cdf Qz1f5e Qzd77 Qz136 Qz483 Qzd9f Qz45e Qz1a0 Qz1ccc Qz13e3 Qz13e0 Qz1c07 Qz1b2b Qzfc5 Qzaf Qz1ce7 Qz1212 Qz1211 Qz848 Qz89e Qz118b Qz1189 Qzd7b Qzc45 Qzf57 Qz2331 Qz9b Qzf0e Qz96 Qz769.
Import Qz2360 Qz2362 Qz11e9 Qzf76.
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
End Qz2364.

Module Qz2365.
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
Import Qz21dd Qz2363 Qz2360 Qz2362 Qz2364 Qz21e3 Qz2275 Qz1a70 Qz1f5d Qz45e Qz136 Qzd6c Qzf0e Qzf.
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
Import alignment.
Import Qz2e9 Qz21e0 Qz22cb Qz2361 Qz2365 Qz2275 Qz2349 Qz235a Qz1f5d Qzd77 Qzd Qzb Qz45f Qz45e Qz136 Qz26 Qzd6c Qz1e Qze13 Qz1d5 Qz2ef Qz7ca Qzeca Qz1d0 Qza1 Qzc41 Qz1e3 Qz1a68 Qzf20 Qzf Qz1d85 Qzafe Qz15.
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
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qz1d5.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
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
M0 (Qz45f.declaration_base _ _ _ D) Sys Post Ptr Align Lim ltac:(lia) eq_refl Tail Frame HighK)as(stop & Out).
destruct(fresh_paid o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
(proj1(proj2(proj2 Clear))) Fr Fit Sponge Before After start kb Layout y z hp stop Out Mid)as(Keep & End).
split;[exists owns;exact(conj(Keep owns(Res owns Rx))Own)|].
split;[exact End|].
pose proof Live as(((_ & Cell) & _) & _).
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & _ & Low & Cap).
intros q Bound;rewrite HighK by lia;exact(High q Bound).
Qed.
End Qz2366.

Module Qz2367.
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
Import Qz21e0 Qz2275 Qz2349 Qz2366 Qz1f5d Qzd77 Qzd Qzb Qz45e Qz136 Qz26 Qzd6c Qz1e Qze13 Qz1abe Qz2ef Qz7ca Qz1d0 Qza0 Qza1 Qzc41 Qz1e3 Qzf20 Qzf Qz15.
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
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz2367.

Module Qz2368.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz234b Qz235e Qzd Qzb Qz1cc8 Qz1cc9 Qz1e Qz959 Qzfa Qz1d0 Qza0 Qzf Qz1e2.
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
enough(exists b ls rt z val last,Qz1d0.entry_call s(strlit "account_deployable")warm_args b ls rt /\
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
- destruct(Qz1cc9.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(Qz1cc9.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:evm_quiet_fn(strlit "account_deployable")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(b,set_locals ls(dec_clock s))(proj1 M)(quiet_callee s _ warm_args b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.
End Qz2368.

Module Qz2369.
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
Import Qz21e0 Qz235f Qz235d Qz2346 Qz2367 Qz2368 Qz2331 Qz2275 Qz2349 Qz233d Qz1f5d Qzd77 Qz12c Qzd Qzb Qz1cc8 Qz13e3 Qz45e Qz136 Qzd6c Qz1e Qze13 Qz1abe Qz2ef Qz7ca Qz1d0 Qza0 Qz1e3 Qzf20 Qzf Qz15 Qzb4.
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
reached Qz15.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qzb4.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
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
End Qz2369.

Module Qz236a.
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
Import Qz234f Qzd77 Qz12c Qzd Qzb Qz9a9 Qz1e Qza0 Qz205c Qzd81 Qzf20 Qzf Qz819 Qza12 Qz1ccd.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.


Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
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
End Qz236a.

Module Qz236b.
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
Import Qzd80 Qz236a Qz1a97 Qzd Qzb Qz1a9f Qz172c Qz172a Qz1e Qz432 Qzc8c Qz205c Qzd81 Qzf Qz819 Qz1ccd.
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
End Qz236b.

Module Qz236c.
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
Import Qz1cd1 Qz1f0b Qz1cd5 Qz1cdf Qz236b Qz236a Qzd Qz257 Qzb Qz1e Qz150a Qz205c Qzd81 Qzf Qz1a0.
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
End Qz236c.

Module Qz236d.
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
Import Qz116d Qzd80 Qz236a Qz119b Qz1aba Qzf1f Qzd Qzb Qz96 Qz136 Qz11b9 Qz11a8 Qzf33 Qz1e Qz11e9 Qzf2c Qzf14 Qz769 Qz205c Qzd81 Qzf Qz819 Qza01 Qz9b.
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
split;[split;[exact It|unfold Qz11b9.ordered_message_handles;rewrite !W by lia;exact Handles]|].
destruct Fr as(F & B & Align);change scratchEnd with 2965299200 in B.
assert(Fit:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exists rowA,rowB;split;[exact(proj1 It)|split;[exists h;exact New|]].
assert(High:forall off,off<=176 ->load_table(memory t)child off=load_table(memory en)child off).
{ intros off Bound;unfold load_table;apply f_equal.
apply(block_read_mark_high en t bs pl rows n bo arr tx log builder msg fence first rv R M Run).
rewrite frame_slot_offset by lia;change(w2n heap_limit)with scratchStart;lia. }
unfold child_message_links;rewrite !High by lia;rewrite !W by lia;exact Links.
Qed.
End Qz236d.

Module Qz236e.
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
Import Qz236b Qz1aa9 Qz1a9e Qzd Qz258 Qzb Qz1a9f Qz170b Qz1a9c Qzd6c Qz281 Qz1e Qz3bb Qz205c Qzd81 Qzf Qz819.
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
Import SourceSemantics Parameters.
Import Qzd80 Qz21dd Qz21e0 Qz236c Qz236b Qz236a Qz236d Qz236e Qz2253 Qz21e3 Qz2275 Qz1a70 Qz2267 Qz1aba Qz1ac6 Qzd77 Qz12c Qzd Qzb Qz96 Qz136 Qzd6c Qz1e Qz18d2 Qz205c Qzd81 Qzf Qz1d85 Qzf8b Qz11ad Qz1a0 Qz9b.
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
End Qz236f.

Module Qz2370.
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
Import Qz98a Qz862 Qzd Qz257 Qz990 Qz85d Qz45f Qz248 Qz45e Qz26 Qz3c6 Qz998 Qz993 Qz459 Qz483 Qz11 Qz422 Qz424 Qz1e Qz864 Qz9f8 Qz7ca Qz13ce Qz1dd Qz7d9 Qz30f Qz1d0 Qz4a1 Qz7ad Qz1e3 Qzf Qz991 Qz15 Qz18e7 Qz1a0 Qz1e2 Qzb2e Qz13cf Qz9b Qz647.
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
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & _)end.
assert(Fn:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(ws_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
exact(caller_prefix_key _ _ _ (proj1 predecode_key_checks) _ _ _ _ (spine_caller_path _ _ (proj1 decoder_spine_checks) _ (proj2 decoder_spine_checks) (set_locals ls(dec_clock s)) m decode_seq C Tail eq_refl) C (proj2 predecode_key_checks)).
- pose proof(excluded_reach _ _ (proj1 decoder_spine_checks) root_tail _ _ _ (path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)) eq_refl Tail)as Bad;discriminate Bad.
Qed.

Theorem root_hash_frame {F}(start en s t:state 64 F)p args b ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start root_read en ->
reached root_read en p s ->calls_here p(strlit "keccak256")args ->Qz1d0.entry_call s(strlit "keccak256")args b ls rt ->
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
reached Qz15.entry_call start root_read st ->
scratchStart<=w2n addr ->heap_ptr_at st base ->w2n base<=w2n heap_limit ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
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
End Qz2370.

Module Qz2371.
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
Import Qzd80 Qz1cd5 Qz1cdf Qz20ce Qz20d1 Qz20d4 Qz21e3 Qz21dc Qz233d Qz1a70 Qzd77 Qz12c Qz170b Qz1a9c Qz96 Qz136 Qz1ccc Qzd9f Qzfc5 Qzd6c Qz281 Qz1c07 Qz1211 Qzf57 Qz1ce7 Qz1212 Qz1210 Qz150a Qzf0e Qz769 Qzdff Qzf Qz819 Qz848 Qz1a0 Qz118b Qzd7b Qz1189 Qz89e Qzaf Qz9b.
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
End Qz2371.

Module Qz2372.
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
Import Qzed Qz2370 Qz2371 Qz309 Qzd Qz258 Qz45f Qz11b3 Qz45e Qz382 Qz26 Qz1ee Qz465 Qz1e Qz9f8 Qz2ef Qz7ca Qz3bb Qz1dd Qz30f Qz1d0 Qzc8c Qz11b1 Qzf Qz15 Qz18e7 Qz1a0 Qz9b.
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
reached Qz15.entry_call start root_read en ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock last ->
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
pose proof(Qz45f.declaration_base _ _ _ D)as Base.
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
destruct(heap_run_post Qz15.entry_call start 0 (proj1 Map)Base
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
Import Qz21dd Qz21e0 Qz21cc Qz21e3 Qz2275 Qz1a70 Qz2372 Qz1f5d Qz2371 Qz2172 Qzd77 Qzd Qz45e Qz136 Qzd6c Qzeba Qz7ca Qzf0e Qz1d0 Qza14 Qz1e3 Qzf Qz1d85 Qz15.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Theorem root_paid input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_ws_storage_root_of)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz2373.

Module Qz2374.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2367 Qzd Qzb Qz192 Qzfa Qz1d0 Qza0 Qzc41 Qzf Qz1e2.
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
End Qz2374.

Module Qz2375.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2c1 Qzd Qzb Qz82b Qzfa Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1e2.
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
End Qz2375.

Module Qz2376.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2c1 Qz2367 Qz2374 Qz2375 Qzd Qzb Qz192 Qzfa Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1e2.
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
assert(Enter:Qz1d0.entry_call m (strlit "record_pre_state_read") [Var Local(strlit "addr")] pc l sh)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite Km in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in LookupM;rewrite Cm,Fn in LookupM;destruct(_ && _)%bool in LookupM;[injection LookupM as <- <- <-|discriminate LookupM].
lazymatch type of Write with evaluate(_,?x)=_=>right;exists x,y,a,b,r,q end.
refine(conj _(conj (eq_trans Em Eu)(conj eq_refl(conj Write(conj Hit(conj (eq_trans Start Out)(conj Body (eq_trans Ez(eq_trans En Exit))))))))).
eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|eapply called_run;exact Enter].
Qed.
End Qz2376.

Module Qz2377.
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
Import Qz21e0 Qz2369 Qz235f Qz235d Qz2346 Qz22cb Qz236f Qz2331 Qz2275 Qz2349 Qz233d Qz2373 Qz1f5d Qz2376 Qzd77 Qz12c Qzd Qzb Qz1cc8 Qz13e3 Qz45e Qz136 Qzd6c Qz1e Qz1abe Qz2ef Qz7ca Qz1d0 Qza0 Qza1 Qz1e3 Qzf20 Qzf Qz15 Qzb4.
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
reached Qz15.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qzb4.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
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
End Qz2377.

Module Qz2378.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz21e0 Qz21e1 Qz2259 Qz225f Qz2e3 Qz1cbe Qzdaa Qzd Qzb Qz200 Qz24e Qz490 Qz1cc4 Qz1cc0 Qz1cc3 Qz1cc1 Qz1d1 Qz1e Qzfa Qzeb Qz1d0 Qza0 Qza1 Qz1930 Qzf Qz6f Qz1c54.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import Qz1cc6 Qz1ccb Qz1cc9 Qz1cc8 Qz1c53 Qz2ef Qz1e2 Qze0d Qz233f.
Definition creation_args second := if second:bool then create2_args else create_args.
Definition creation_binding second :=
DecCall(strlit "started")One(strlit "generic_create")(creation_args second)Qz1c53.after_started.
Definition creation_body second :=
function_body(if second:bool then guestFn_op_create2 else guestFn_op_create).

Definition creation_outcome (u en mid t:S) r :=
(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\
evaluate(gc_body,en)=(r,mid) /\state_frame t=state_frame mid) \/
(exists v w,evaluate(gc_body,en)=(Some(panSem.Return v),mid) /\
evaluate(Qz1c53.after_started,set_var(strlit "started")v(set_locals(locals u)mid))=(r,w) /\
state_frame t=state_frame w).

Definition creation_trace (h t:S) second (r:option(result 64)):Prop:=
(exists ex,evaluate(creation_prefix second,h)=(Some(Exception(strlit "EvmErr")ex),t)) \/
exists pre u ls rt mid,
evaluate(creation_prefix second,h)=(None,pre) /\memory_globals pre=memory_globals u /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz1d0.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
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
assert(Body:forall b ls rt,Qz1d0.entry_call u(strlit "generic_create")(creation_args second)b ls rt ->b=gc_body).
{ intros b ls rt(vs & _ & Look & _);exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) create_lookup Look). }
destruct Shape as[(v & ->)|(ex & ->)].
+ destruct(Qz1cc9.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & mid & val & w & E & G & _ & _ & Tail & SF).
pose proof(Body _ _ _ E)as ->.
exists pre,u,ls,rt,mid;refine(conj Exec(conj Data(conj Path(conj E(conj _ _))))).
* exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ E)).
* right;exists val,w;exact(conj G(conj Tail(eq_trans Exit SF))).
+ destruct(Qz1cc9.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & mid & E & Cases).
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
End Qz2378.

Module Qz2379.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf76 Qzeec Qz505 Qz1ff Qz21df Qz21e0 Qz2256 Qz1d8a Qz233d Qz2332 Qz2273 Qz2272 Qz21e2 Qz2255 Qz1cbe Qz1bd7 Qz12c Qzd Qzfe5 Qz362 Qzda6 Qz96 Qz136 Qz2da Qz24e Qzfc5 Qz1c07 Qz1cc2 Qz1cc0 Qz487 Qz1cb5 Qz1f40 Qz1c2f Qz1e Qz986 Qz959 Qzeeb Qz2ef Qz4a8 Qz30f Qz1d0 Qz489 Qza1 Qz769 Qz4a1 Qzf Qz1e2 Qzaf.
Import Qz233e Qz1cc6 Qz1cc7 Qz1ccb.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Import Qz233f.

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
End Qz2379.

Module Qz237a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf76 Qzeec Qz505 Qz1ff Qz21df Qz21e0 Qz2256 Qz1d8a Qz233d Qz2332 Qz2273 Qz2272 Qz21e2 Qz2255 Qz1cbe Qz1bd7 Qz12c Qzd Qzfe5 Qz362 Qzda6 Qz96 Qz136 Qz2da Qz24e Qzfc5 Qz1c07 Qz1cc2 Qz1cc0 Qz487 Qz1cb5 Qz1f40 Qz1c2f Qz1e Qz986 Qz959 Qzeeb Qz2ef Qz4a8 Qz30f Qz1d0 Qz489 Qza1 Qz769 Qz4a1 Qzf Qz1e2 Qzaf.
Import Qz233e Qz1cc6 Qz1cc7 Qz1ccb.
Import Qz233f Qz2379 Qz1e3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.



Import Qz186a Qz157f.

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
End Qz237a.

Module Qz237b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2342 Qz2378 Qz2345 Qz2341 Qz1c44 Qzb Qz1cc8 Qz2038 Qz197 Qz18d8 Qz11 Qz1cc6 Qz1d1 Qzfa Qz1d0 Qzf Qzfdb.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import alist.
Import extra.

Lemma contract_formal (u:S) second ls rt key:
code u=guest_table ->has_word u(strlit "ca")key ->
Qz1d0.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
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
destruct(Qz18d8.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
pose proof(if_raise_skip _ _ _ _ _ Guard)as ->.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & _ & P1).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & _ & P2).
destruct(Qz18d8.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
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
End Qz237b.

Module Qz237c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2378 Qzb Qz1810 Qz186a Qz1cc6 Qz1d1 Qz1e Qzfa Qz2ef Qz1d0 Qzf Qz1a0 Qz188e Qz9b.
Import Qz237a Qz2342 Qz237b Qz1cc8 Qz185a Qz2341 Qza0 Qz24e.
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
Qz1d0.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
caller_path account_mark Qz2342.sender_site x gc_body(set_locals ls(dec_clock u)) ->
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
End Qz237c.

Module Qz237d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzeec Qz2c1 Qz2331 Qz2258 Qz2332 Qze14 Qz49b Qz12c Qzd Qz258 Qz277 Qz1418 Qz13e3 Qzda6 Qz96 Qz136 Qz9d Qz9c Qz2da Qzc4 Qze0d Qz1c53 Qz1c4c Qz1c4f Qz487 Qz1f40 Qz1e Qzeeb Qzee9 Qz49c Qz2ef Qz36b Qza0 Qza1 Qz35f Qz196e Qzf Qz13fe Qz1b2b Qzb4.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2333 Qz2378 Qz2347 Qz2346 Qz1cc8 Qz1d0 Qz1e3 Qz1f42.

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
End Qz237d.

Module Qz237e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf76 Qzeec Qz505 Qz1ff Qz21df Qz21e0 Qz2256 Qz1d8a Qz233d Qz2332 Qz2273 Qz2272 Qz21e2 Qz2255 Qz1cbe Qz1bd7 Qz12c Qzd Qzfe5 Qz362 Qzda6 Qz96 Qz136 Qz2da Qz24e Qzfc5 Qz1c07 Qz1cc2 Qz1cc0 Qz487 Qz1cb5 Qz1f40 Qz1c2f Qz1e Qz986 Qz959 Qzeeb Qz2ef Qz4a8 Qz30f Qz1d0 Qz489 Qza1 Qz769 Qz4a1 Qzf Qz1e2 Qzaf.
Import Qz233e Qz1cc6 Qz1cc7 Qz1ccb.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Import Qz233f.


Import Qz2379 Qz237a Qz9b Qz1e3 Qze0d Qz1a0 Qzb.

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
Qz1d0.entry_call en f args b ls rt ->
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
assert(Enter:Qz1d0.entry_call x(strlit "alloc")[panLang.Const size] b ls rt)by(exists vs;auto).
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
assert(Ent:Qz1d0.entry_call en f args p l sh)by(exists ws;auto).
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
End Qz237e.

Module Qz237f.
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
Import Qzd80 Qz20ce Qz20d1 Qz1f6b Qz12c Qz172c Qz172b Qz170b Qz1a9c Qz1f6e Qz1b53 Qz1b20 Qzd6c Qz281 Qz1210 Qzdff Qzd81 Qzf Qz819 Qza12.
Import Qz20d4 Qz21e0 Qz21dc Qz21e3 Qz21dd Qz233d Qz1a70 Qz225a Qz1cd5 Qz1cdf Qz1f5e Qzd77 Qz136 Qz483 Qzd9f Qz45e Qz1a0 Qz1ccc Qz13e3 Qz13e0 Qz1c07 Qz1b2b Qzfc5 Qzaf Qz1ce7 Qz1212 Qz1211 Qz848 Qz89e Qz118b Qz1189 Qzd7b Qzc45 Qzf57 Qz2331 Qz9b Qzf0e Qz96 Qz769.
Import alist.
Import extra.
Import Qz2360 Qz2379 Qz237e Qzd Qz170c Qz1032 Qz1031 Qz1e4 Qzd5 Qz1d0 Qzb Qz1e.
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
Qz1d0.entry_call en f args b ls rt ->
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
End Qz237f.
