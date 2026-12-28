From Candidate Require Import ProofBatch0090 ProofBatch0009 ProofBatch0081 ProofBatch0120 ProofBatch0005 ProofBatch0091 ProofBatch0092 ProofBatch0083 ProofBatch0035 ProofBatch0027 ProofBatch0067 ProofBatch0066 ProofBatch0016 ProofBatch0054 ProofBatch0058 ProofBatch0084 ProofBatch0000 ProofBatch0036 ProofBatch0014 ProofBatch0082 ProofBatch0085 ProofBatch0097 ProofBatch0095 ProofBatch0018 ProofBatch0004 ProofBatch0001 ProofBatch0046 ProofBatch0073 ProofBatch0007 ProofBatch0057 ProofBatch0043 ProofBatch0047 ProofBatch0052 ProofBatch0013 ProofBatch0094 ProofBatch0077 ProofBatch0056 ProofBatch0015 ProofBatch0089 ProofBatch0080 ProofBatch0019 ProofBatch0006 ProofBatch0003 ProofBatch0022 ProofBatch0023 ProofBatch0042 ProofBatch0088 ProofBatch0026 ProofBatch0086 ProofBatch0096 ProofBatch0107 ProofBatch0105 ProofBatch0102 ProofBatch0100 ProofBatch0099 ProofBatch0060 ProofBatch0024 ProofBatch0055 ProofBatch0041 ProofBatch0062 ProofBatch0059 ProofBatch0098 ProofBatch0012 ProofBatch0037 ProofBatch0045 ProofBatch0070 ProofBatch0051 ProofBatch0071 ProofBatch0069 ProofBatch0074 ProofBatch0011 ProofBatch0049 ProofBatch0044 ProofBatch0053 ProofBatch0038 ProofBatch0039 ProofBatch0028 ProofBatch0030 ProofBatch0063 ProofBatch0116 ProofBatch0020 ProofBatch0111 ProofBatch0112 ProofBatch0119 ProofBatch0076 ProofBatch0079 ProofBatch0103 ProofBatch0072 ProofBatch0075 ProofBatch0061 ProofBatch0033 ProofBatch0068 ProofBatch0008 ProofBatch0065 ProofBatch0117 ProofBatch0118 ProofBatch0106.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Relations ZArith List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module QaH9.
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
Import QaAL QY Qih Qyb QatC QaDi Qi0 Qac.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Lemma packet_log_target {F}(x s:state 64 F) ev msg rec l:
memory s=memory x ->receipt_packet_floor x ev msg ->watched_logs (state_frame s) ev rec l ->
log_target_floor s ev msg.
Proof.
intros E Floor (( _ & Log) & _) p d Slot Ptr Low.
pose proof(packet_floor_log x s ev msg _ E Floor Log p d Slot Ptr Low);lia.
Qed.

Lemma packet_destruct_bounds {F}(x s:state 64 F) ev msg rec:
memory s=memory x ->receipt_packet_floor x ev msg ->full_packet s ev rec ->
(forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data) /\
(forall b len,relocated_segment s ev b len ->w2n msg+176<=w2n b).
Proof.
intros E Floor (tab & keys & nodes & ord & cap & size & stride & _ & _ & _ & Owned & _).
split;[exact(packet_floor_log x s ev msg _ E Floor Owned)|].
intros base len R;apply(Floor base len);left.
unfold relocated_segment,gas_cell in R;now rewrite E in R.
Qed.
End QaH9.

Module QceO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qr8 Qady Qxe Qav QfD QiD Qh3 Qdm QaT Qaq QaK Qcq Qlo QadA QHr QFr QQ Qadz QHk QPK QMC Qx6 QCC Qeg Qadd QqO QJ QN QG Qqd QtI QzM Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Lemma packet_memory_bank input ctxt s0 k a u v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call a ->
read_memory_code a v ->eval a frame_opcode_fetch=Some(ValWord(n2w v)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->mapped a ->guest_arenas a ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words a u ev rec /\placed_frame_buffer u ev.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap.
pose proof(executing_stack_floor a ev rec L)as Lo.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy & Ready)|[->|[(rev & ->)|(Store & Check)]]]].
- exact(keccak_dispatch_banks input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap Lo L Buf Arena
(keccak_ready_at_dispatch start a M (declaration_base guestAst _ s0 D) Site) Body).
- destruct(copy_cells a ev Buf Arena(Ready ev E))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Copy as[->|[->|[->| ->]]].
+ exact(copy_dispatch_banks input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(copy_dispatch_banks input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(rdc_dispatch_banks input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(mcopy_dispatch_banks input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap Lo L Buf Arena Lc Gc Gc2 Alc Rfc Body).
- pose proof(mload_dispatch_bank a u ev rec Fetch Ma Fr Gap L Buf Arena Body)as B.
split;[exact B|].
destruct(mload_keeps_buffer a u Ma Arena Fetch Body
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold active_child in Act,A;rewrite Act in A;injection A as <-;exact Out.
- exact(output_dispatch_banks input ctxt s0 k a u rev ev rec D Site Fetch Ma Fr Gap L Buf Arena Body).
- destruct(checked_store_fields a ev rec Fr(proj1 L)Buf(Check ev E))as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct Store as[->| ->].
+ exact(store_op_dispatch_bank_in_range true a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas (or_introl Cap) Align Roof Body).
+ exact(store_op_dispatch_bank_in_range false a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas (or_introl Cap) Align Roof Body).
Qed.

Lemma packet_memory_writes input ctxt s0 k a u v ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call a ->
read_memory_code a v ->eval a frame_opcode_fetch=Some(ValWord(n2w v)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->mapped a ->guest_arenas a ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
placeP a ev rec l ->
placeP u ev rec l /\
forall x,kept_class ev rec x ->handler_outside ev rec x ->w2n rec<=w2n x ->
x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x) ->
cellP a ev rec x(memory a x) ->memory u x=memory a x.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap Place.
pose proof(executing_stack_floor a ev rec L)as Lo.
pose proof(keccak_ready_at_dispatch start a M (declaration_base guestAst _ s0 D) Site)as ReadyK.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy & Ready)|[->|[(rev & ->)|(Store & Check)]]]].
- split;[exact(keccak_dispatch_place input ctxt s0 k a u ev rec l D Site Fetch Ma Fr Gap Lo Buf Arena Place ReadyK Body)|].
intros x C H R N32 N40 _ P.
exact(keccak_dispatch_cell input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(copy_cells a ev Buf Arena(Ready ev E))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Copy as[->|[->|[->| ->]]].
+ split;[exact(copy_dispatch_place input ctxt s0 k a u true ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(copy_dispatch_cell input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+ split;[exact(copy_dispatch_place input ctxt s0 k a u false ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(copy_dispatch_cell input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+ split;[exact(rdc_dispatch_place input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(rdc_dispatch_cell input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+ split;[exact(mcopy_dispatch_place input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Lo Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(mcopy_dispatch_cell input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- split;[exact(mload_dispatch_place a u ev rec l Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 _ P;exact(mload_dispatch_cell a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- split;[exact(output_dispatch_place input ctxt s0 k a u rev ev rec l D Site Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 O P;exact(output_dispatch_cell input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 O Buf Arena P Body).
- destruct(checked_store_fields a ev rec Fr(proj1 L)Buf(Check ev E))as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct Store as[->| ->].
+ split;[exact(wide_store_dispatch_place a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(wide_store_dispatch_cell a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+ split;[exact(byte_store_dispatch_place a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(byte_store_dispatch_cell a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End QceO.

Module QaIY.
Import QFm.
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
Import QGD QMt QamK QEE QsE QaP3 QaA9 QsA QXT QI1 Qah QfD QhB Qh3 Qiy QaT QZ Qih Qdl Qak Qbb Qvw Qasv Qtm QSC Qlo QQ QcQ QbO Qpg Qro QpQ QJ Q4j QIC Qi0 QaQ QN Qam QG Qqd Qaz Qbv Qej Qad QLD Qaay Qae.
Import Qx6 QMC Qcq Qay.
Import QceO Qr8 Qap QqO Qeg Qav QFr.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst dispatcher.

 
Theorem packet_arithmetic_keeps input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l (byte:word 8) bs tx msg fence first owns PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->(((read_arithmetic byte \/w2n byte=64) \/w2n byte=92) \/read_memory_code a (w2n byte)) ->w2n sponge_frontier<=w2n bs ->
(read_memory_code a (w2n byte) ->placed_frame_buffer a ev) ->guest_arenas a ->
eval a frame_opcode_fetch=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
current_chain a ev rec tail ->runtime_tables_owning a bs tx msg fence first owns ->
evaluate(frame_dispatch_call,a)=(None,out) ->receipt_packet_stack a msg ->ordered_segments a PropertyOfSegment ->
(forall x,owned_packet_cell a ev x ->memory out x=memory a x) /\
xinv ev rec tail l out /\ observed_equal a out ev rec /\ ordered_segments out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
pose proof Live as(_ & Ps & _).
pose proof Live as(Sx & (Act & Tl & _) & Pl & L88).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct(initialized_dispatch_after_digits input ctxt s0 k a D Site)as(bsg & ws & B & W & Fit).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
change(w2n heap_limit)with scratchStart in Hi.

assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Obs:observed_equal a out ev rec).
{ destruct Cases as[Cases|LoadOp].
2:{ exact(proj2(proj1(packet_memory_bank input ctxt s0 k a out _ ev rec D Ms Site LoadOp Fetch Call M Arena Sx (Buf LoadOp) Fe Gap))). }
destruct Cases as[Arith|Tload].
- assert(Price:priced_arithmetic_byte(n2w(w2n byte))=true).
{ destruct Arith as[Ar|Eq];[exact(proj2(log_arith_checks byte Ar))|rewrite Eq;vm_compute;reflexivity]. }
exact(proj2(arithmetic_frame_banks input ctxt s0 k a out ev rec _ D Site Price Fetch M Fe Gap Sx Call)).
- change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
exact(proj2(tload_frame_bank input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)). }
assert(Effects:placeP out ev rec l /\
FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") /\
(forall x,w2n msg+176<=w2n x ->w2n x+8<=w2n hp ->memory out x=memory a x) /\
(forall x,kept_class ev rec x ->handler_outside ev rec x ->scratchStart<=w2n x ->
w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x) ->cellP a ev rec x(memory a x) ->memory out x=memory a x)).
{ destruct Cases as[Cases|LoadOp].
2:{ destruct(packet_memory_writes input ctxt s0 k a out _ ev rec l D Ms Site LoadOp Fetch Call M Arena Sx (Buf LoadOp) Fe Gap (conj Sx(conj Pl L88)))as(Placed & Protect).
pose proof(keccak_ready_at_dispatch start a Ms (declaration_base guestAst _ s0 D) Site)as Rdy.
destruct(memory_read_interval input ctxt s0 k a out _ ev rec hp D Site LoadOp Rdy M Arena Sx (Buf LoadOp) Fetch Fe Low Gap Hp Hi Call)as(_ & Keys & Wint).
split;[exact Placed|split;[exact(Keys(strlit "heap_ptr")(or_introl eq_refl))|split]].
- intros x L H;exact(Wint x ltac:(lia) ltac:(lia)).
- intros x Cls Hd _;exact(Protect x Cls Hd). }
destruct Cases as[Cases|Tload].
2:{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k a D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n heap_limit)with scratchStart;lia))as(Ok1 & Ok2).
assert(Sk:forall q u,reached frame_dispatch_call a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(block_key_address bs)+52<=scratchStart)by lia.
split;[exact(tload_dispatch_place input ctxt s0 k a out ev rec l D Site Fetch M Fe Gap(conj Sx(conj Pl L88))Call)|].
destruct(tload_hole_dispatch input ctxt s0 k a out ev rec kb(block_key_address bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_ & Keys & Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
- intros x L H;exact(Wint x ltac:(split;right;lia) ltac:(lia)).
- intros x Cls Hd Sa _ _ _ _ Cell;exact(tload_dispatch_cell input ctxt s0 k a out ev rec x D Site Fetch M Fe Gap Cls Hd Sa Cell Call). }
destruct Cases as[Ar|Eq].
- pose proof(proj1(log_arith_checks byte Ar))as Check.
split;[exact(arith_dispatch_place2 input ctxt s0 k a out ev rec l ws _ D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)|].
destruct(arith_interval_dispatch2 input ctxt s0 k a out ev rec _ ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_ & Keys & Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+ intros x L H;exact(Wint x ltac:(lia) ltac:(lia)).
+ intros x Cls Hd Sa _ _ _ _ Cell;exact(arith_dispatch_cell2 input ctxt s0 k a out ev rec x ws _ D Site Check Fetch Fe Gap Cls Hd W ltac:(lia) Cell Call).
- assert(Check:ancestor_dispatch_check(n2w(w2n byte))=true)by(rewrite Eq;exact ancestor_byte_checked).
assert(Lb:w2n bs+80<=scratchStart)by lia.
split;[exact(anc_dispatch_place start a out ev rec l bs _ Ms Site Check Fetch Fe Gap Bs Lb(conj Sx(conj Pl L88))Call)|].
destruct(anc_interval_dispatch start a out ev rec _ bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_ & Keys & Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+ intros x L H;exact(Wint x ltac:(lia) ltac:(lia)).
+ intros x Cls Hd Sa _ _ _ _ Cell;exact(anc_dispatch_cell start a out ev rec x bs _ Ms Site Check Fetch Fe Gap Cls Hd Bs Lb ltac:(right;lia) Cell Call). }
destruct Effects as((Wo & Plo & L88o) & Heap & Wint & High).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
 
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment a p b len ->forall x,contained_word b len x ->
w2n msg+176<=w2n x /\w2n x+8<=w2n hp).
{ intros p r b len I Rs x Cw.
pose proof(FloorAtInput ev rec tail Chain p r I b len (or_introl Rs))as Mb.
assert(Pp:pair_packet a p r)by(destruct I as[E|I];[injection E as <- <-;exact(full_pair a ev rec Act)|exact(full_pair a p r(Tl p r I))]).
destruct(reserved_allocated a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
unfold contained_word in Cw;split;lia. }
assert(Keep:forall x,owned_packet_cell a ev x ->memory out x=memory a x).
{ intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[Hlow|X].
{ destruct(packet_heap_reserved a ev rec hp x(full_pair a ev rec Act)Fe Hp A Hlow)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2). }
pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x).
{ intros i I;unfold outside_interval;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(High x Cls Hd Sa (proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra)) Out (conj Sx(conj(Ba x Bm)eq_refl))).
}
split;[exact Keep|].
split.
2:{ split;[exact Obs|].
refine(ordered_steady a out ev rec tail root stack PropertyOfSegment Chain N Tl Old (proj1 Wo) Obs
(ample_headers a out ev rec (proj1 Chain) (proj1(proj1 Wo)) Fe Act (fun x A _=>Keep x A)) _).
intros b0 len0 Alloc.
refine(packet_headers_preserved a out ev rec Fe Act (fun a A _=>Keep a A) b0 len0 Alloc).
}
split;[exact Wo|split;[|exact(conj Plo L88o)]].
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite Heap;exact(conj H Bd).
- exact Keep.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
Qed.

Theorem packet_arithmetic input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l (byte:word 8) bs tx msg fence first owns PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->(((read_arithmetic byte \/w2n byte=64) \/w2n byte=92) \/read_memory_code a (w2n byte)) ->w2n sponge_frontier<=w2n bs ->
placed_frame_buffer a ev ->guest_arenas a ->
eval a frame_opcode_fetch=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
current_chain a ev rec tail ->runtime_tables_owning a bs tx msg fence first owns ->
evaluate(frame_dispatch_call,a)=(None,out) ->receipt_packet_stack a msg ->ordered_segments a PropertyOfSegment ->
xinv ev rec tail l out /\ observed_equal a out ev rec /\ ordered_segments out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
exact(proj2(packet_arithmetic_keeps input ctxt s0 k a out root stack ev rec tail l byte bs tx msg fence first owns PropertyOfSegment
D Site Cases Front (fun _=>Buf) Arena Fetch M N Live Chain Rt Call FloorAtInput Old)).
Qed.
End QaIY.

Module QaOt.
Import QFm.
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
Import QamK QlA Qr8 Qav Qh3 Qdm Qap QaT Qaq Qcq Qak QFr QQ Qer QJ QaQ QeH QN Qaa QG Qad Qay.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma packet_read_regions input ctxt s0 k a out ev rec (op:word 8) bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->
(priced_stack_at a op \/read_memory_code a (w2n op)) ->
w2n sponge_frontier<=w2n bs ->placed_frame_buffer a ev ->guest_arenas a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
runtime_tables_owning a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
evaluate(frame_dispatch_call,a)=(None,out) ->preserves_regions a out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M Fe Gap X Rt Prefix Run.
pose proof Rt as(hp & os & fs & ws & Hp & _ & Max & _).
pose proof(executing_stack_floor a ev rec X)as Low.
assert(Effect:(forall key,List.In key table_global_keys ->FLOOKUP(globals out)key=FLOOKUP(globals a)key) /\
forall p,w2n bs<=w2n p ->w2n p+8<=w2n hp ->memory out p=memory a p).
{ destruct Cases as[Price|Mem].
- destruct(priced_dispatch_footprint a out ev rec hp op Price Fetch M Fe Low Gap (proj1 X) Hp Max Run)
as(_ & Keys & Write).
split;[intros key I;apply Keys;apply in_or_app;now left|intros p _ End;exact(Write p End)].
- assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(memory_read_interval input ctxt s0 k a out (w2n op) ev rec hp D Site Mem
(keccak_ready_at_dispatch start a Ms (declaration_base guestAst _ s0 D) Site)
M Arena X Buf Fetch Fe Low Gap Hp Max Run)as(_ & Keys & Write).
split;[exact Keys|intros p L End;exact(Write p (N.le_trans _ _ _ Front L) End)]. }
destruct Effect as(Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
intros extra T;exists extra;split;[|auto].
refine(arith_runtime2 a out bs tx msg fence first extra owns(w2n bs)T Rt Prefix (N.le_refl _) _ _ _ Dom Be _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros h H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;exact Keep.
Qed.

Import QsA Qdl QcQ Q4j QtK QaIY QIC Qiy.

Lemma packet_nonwriter_owner input ctxt s0 k a out root stack ev rec tail l (op:word 8) bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->
((read_arithmetic op \/w2n op=64 \/w2n op=92) \/priced_stack_at a op \/read_memory_code a (w2n op)) ->
w2n sponge_frontier<=w2n bs ->placed_frame_buffer a ev ->guest_arenas a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->current_chain a ev rec tail ->
runtime_tables_owning a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
evaluate(frame_dispatch_call,a)=(None,out) ->receipt_packet_stack a msg ->
packet_owner a bs tx msg fence first ->receipt_order a ->
((read_arithmetic op \/w2n op=64 \/w2n op=92) ->preserves_regions a out bs tx msg fence first) ->
packet_owner out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N X C Rt Prefix Run Old Own Order Read.
refine(packet_owner_move a out bs tx msg fence first Own _ _).
- destruct Cases as[Ar|Other];[exact(Read Ar)|].
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
exact(packet_read_regions input ctxt s0 k a out ev rec op bs tx msg fence first owns D Site Other
Front Buf Arena Fetch M Fe Gap (proj1 X) Rt Prefix Run).
- intros Q Prev.
destruct Cases as[Ar|[Price|Mem]].
+ refine(proj1(proj2(proj2(packet_arithmetic input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q
D Site _ Front Buf Arena Fetch M N X C Rt Run Old (conj Prev Order)))));tauto.
+ pose proof Rt as(hp & os & fs & ws & Hp & _ & Max & _).
exact(proj1(proj2(proj2(packet_priced input ctxt s0 k a out root stack ev rec tail op hp l Q
D Site Price Fetch M N X Hp Max C Run (conj Prev Order))))).
+ exact(proj1(proj2(proj2(packet_arithmetic input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q
D Site (or_intror Mem) Front Buf Arena Fetch M N X C Rt Run Old (conj Prev Order))))).
Qed.
End QaOt.

Module QUD.
Import QY.
Import QFm.
Import QiR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj2 QkP QsA Qc1 Qav QhB Qp7 QiZ Qiy Qyb QaT QZ Qfm Qbf QbF QcY Qaj Qdl QaK Qak Qeq Qb1 QbA QQ QaR QcQ QdF Qab QsZ Qul Qai Qdv QaN Q4N Qer QCD Qjg Qjy QhA QrD QJ Qac Qag QmD QaIY Q4j QatC QIC Qaa QaQ QN Qzh QG QaF QbD QuO.
Import Qgu Qcq.
Import Qr8 Qap.
Import QmQ BBCopy QtI.
Import QtK QaOt QlA.
Import Qsz BBPc QiR.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma packet_segments_frame (s t:S) Q:
state_frame t=state_frame s ->packet_segments s Q ->packet_segments t Q.
Proof.
intros Frame Old ev rec tail (E & R & Ch) p r I b len Item.
rewrite(f_equal (@globals 64 _) Frame:globals t=globals s)in E,R.
pose proof(spill_chain_memory t s ev rec _ (eq_sym (f_equal (@memory 64 _)Frame)) Ch)as Chain.
apply(Old ev rec tail (conj E(conj R Chain)) p r I b len).
change(packet_allocations (state_frame s) p b len);rewrite <-Frame;exact Item.
Qed.

Lemma packet_stack_frame (s t:S) msg:
state_frame t=state_frame s ->receipt_packet_stack s msg ->receipt_packet_stack t msg.
Proof. exact(packet_segments_frame s t (above_message msg)). Qed.

Lemma packet_owner_frame (s t:S) bs tx msg fence first:
state_frame t=state_frame s ->packet_owner s bs tx msg fence first ->packet_owner t bs tx msg fence first.
Proof.
intros Same (owns & R & All);exists owns.
exact(conj(preserve_reservations_frame s t bs tx msg fence first Same owns R)
(packet_segments_frame s t owns Same All)).
Qed.

Definition packet_read_step (start:S) bs tx msg fence first (Live:S->Prop):=
forall x a u (op:word 8),Live x ->(read_arithmetic op \/w2n op=64 \/w2n op=92) ->
state_frame a=state_frame x ->reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
preserves_regions a u bs tx msg fence first.

Theorem packet_unchanged_chain {F}(start s t:state 64 F) ev rec tail l:
packet_full_head start s ->current_chain s ev rec tail ->clock t<=clock s ->
observed_equal s t ev rec ->xinv ev rec tail l t ->
packet_full_head start t.
Proof.
intros(B & X) Cs Time Obs Xt.
pose proof B as(ev0 & rec0 & tail0 & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof Cs as(E & R & C).
destruct(proj1 Live)as(V & Cur & _);unfold active_child in V;rewrite E in V;injection V as <-;rewrite R in Cur;injection Cur as <-.
pose proof(chain_determined s ev rec _ Spill _ C)as Eq;injection Eq as ->.
destruct(X ev rec tail Cs)as(_ & Pk).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a)by(intros a A;apply Obs;split;[right;exact A|intro Ea;subst a;rewrite R32 in A;lia]).
destruct(preserve_driver_chains start s t root stack ev rec tail Nest Spill Launch Time Obs)as(Sp & La).
assert(Bt:parked_banks(memory t)tail=true)by(rewrite(parked_banks_observed s t root stack ev rec tail Nest High);exact Banks).
destruct(X ev rec tail Cs)as((l0 & Xs) & _).
pose proof Xs as(_ &(_ & Tl & _) & _).
pose proof(parked_packets_frame s t root stack ev rec tail Nest Tl Pk High)as Pt.
pose proof Xt as(St & _).
pose proof(proj1 St)as(Et & Crt & _).
assert(Ct':current_chain t ev rec tail)by exact(conj Et(conj Crt Sp)).
split.
- exists ev,rec,tail,root,stack;split;[exact St|split;[exact Nest|split;[exact Sp|split;[exact La|exact Bt]]]].
- intros ev' rec' tail'(E' & R' & C').
unfold active_child in Et;rewrite Et in E';injection E' as <-;rewrite Crt in R';injection R' as <-.
pose proof(chain_determined t ev rec _ Sp _ C')as Eq2;injection Eq2 as <-.
exact(conj(ex_intro _ l Xt)Pt).
Qed.

Definition packet_live {F}(Live:state 64 F->Prop) (start:state 64 F) bs tx msg fence first x:=
Live x /\packet_full_head start x /\receipt_packet_stack x msg /\packet_owner x bs tx msg fence first /\receipt_order x.

Lemma packet_history_forget {F}(Live:state 64 F->Prop) start bs tx msg fence first head x:
live_history (packet_live Live start bs tx msg fence first) head x ->live_history Live head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- exact(history_next _ _ a b IH Past On Run (proj1 La) (fun On'=>proj1(Lb On'))).
Qed.

Definition receipt_packet_ranges {F}(head:state 64 F) lower (Live:state 64 F->Prop):=
forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
lower<=clock x ->live_history Live head x ->
forall a(op:word 8),state_frame a=state_frame x ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
List.In(w2n op)packet_ranges ->copy_ready a /\forall ev,active_child a ev ->store_range_check(memory a)ev=true.

Lemma packet_remaining_byte {F}(a:state 64 F)(op:word 8):
~(((read_arithmetic op \/w2n op=64) \/w2n op=92) \/read_memory_code a (w2n op)) ->
~priced_stack_at a op ->
(List.In(w2n op)packet_ranges ->copy_ready a /\forall ev,active_child a ev ->store_range_check(memory a)ev=true) ->
List.In(w2n op)packet_writers.
Proof.
intros Ex P Ranges.
assert(N:~read_arithmetic op)by(intro Ar;apply Ex;left;left;now left).
assert(B:w2n op<>64)by(intro H;apply Ex;left;left;now right).
assert(T:w2n op<>92)by(intro H;apply Ex;left;now right).
assert(No:~read_memory_code a (w2n op))by(intro H;apply Ex;now right).
destruct(pending_read_byte a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C & St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold packet_ranges in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.

Definition receipt_packet_steps {F}(start head:state 64 F) lower bs tx msg fence first (Live Aux:state 64 F->Prop):=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
Aux x ->banked_buffer_head start x ->packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
(cleanup_step(dec_clock x)y j ->gas_cell y msg 32=gas_cell x msg 32 /\packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~(((read_arithmetic op \/w2n op=64) \/w2n op=92) \/read_memory_code a (w2n op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
reached driver head frame_dispatch_call a ->lower<=clock u ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y).
End QUD.

Module QaX6.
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
Import Qpu QaKH Qa0x Qa0y QaRI Qa5V Qa5W Qa5X Qa1Y Qacl Qa5Y Qa1Z QaXN QaSF QaBa QaLm Qa5Z Qa50 QaAj QQJ QaFA QaNt QiY QxP QGm QaVB QjU QcC QY QT QaW Qm6 Qap QaT QZ Qih QaK Qcq Qak Qcv Qa4 QqL QaL QQ Qa6 QcQ Qab Qai Qan QJ QaY Qac QbE Qi0 Qaa QN Qam Qha Qa7 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem indexed_readable_destruct_deletion_input input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
(forall h mid,reached main start opcode h ->state_frame h=state_frame s ->
caller_path emit_mark emit_phrase mid opcode h ->
forall b len,relocated_segment s ev b len ->forall p,contained_word b len p ->
memory mid p=memory s p) ->
forall h site args x,reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
heap_in_range x /\deletion_prefix s x ev tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
intros h site args x Hit Eq At Here.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(before_deletion h x site args (fun u=>heap_in_range u /\deletion_prefix s u ev tx msg) Mh
_ _ _ At Here).
- intros u v Data Dom Be (Range & Pre).
split;[apply(same_heap_range u v);[now rewrite(f_equal snd Data:globals v=globals u)|exact Range]|].
exact(deletion_prefix_data s u v ev tx msg Data Dom Be Pre).
- intros mid Path.
pose proof(readable_emit_branch_covered input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
split.
{ destruct(proj1(proj1(Prefix _ (or_introl(or_introl eq_refl)))))as(top & _ & _ & _ & Hp & Al & Max & BT' & TF' & FM' & MF' & FH' & _).
exists top;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|exact(conj Max Al)]]. }
split;[exact(proj1(proj2(Prefix _ (or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(deletion_cell_location s ev rec l hp tab p Packet Fr Ptr Slot Pub Cell)as[Watch|(base' & len & Seg & Word)].
+ exact(proj2(proj2(Prefix p Watch))).
+ exact(HeapKeep h mid Hit Eq Path base' len Seg p Word).
- intros q u argv body ls rt z v Trail Name En Call (_ & Pre).
pose proof(readable_emit_branch_covered input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h u q argv Trail Name))as Prefix.
pose proof(watch_header s u ev l Slot (fun p Watch=>proj2(proj2(Prefix p (or_introl Watch)))))as Header.
pose proof(reserved_emit_layout s ev rec bs tx msg fence first hp Fr Packet Log Ptr Hi Msg Tx)as Seed.
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
exact(deletion_emit_call input ctxt initial k s h u z hp ev rec bs pl rows n bo arr tx log builder msg fence first q argv body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Ptr Msg Tx Packet Seed Header
(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor)
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) Trail Name En Call Pre).
Qed.

Theorem indexed_destruct_body_buffer input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
placed_frame_buffer h ev ->placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(destruct_high_words input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
exact(upper_emit_call input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Packet Header
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call p Above).
- destruct(indexed_readable_destruct_deletion_input input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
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

Theorem indexed_destruct_chain_ready input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
placed_frame_buffer s ev ->
(forall h site args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
rj_inv s ev rec tail l bs tx msg fence first x ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv s ev rec tail l bs tx msg fence first z) ->
forall t,evaluate(frame_dispatch_call,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Emit t Call.
pose proof(proj1 B)as N.
refine(destruct_chain_dispatch main start s t root stack ev rec tail l bs tx msg fence first Site Fetch
(path_mapped _ _ _ _ M Site) N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(reached_return_time _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(indexed_destruct_body_buffer input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log h y r Hit Eq Run Flow Low _).
change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(destruct_chain_flow h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _
(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq (proj1(proj2 B))) Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(destruct_query_rj input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal
h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4: exact(Q ltac:(cbn[Qa1Z.destruct_queries map In];auto) At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(deletion_site_rj s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X & C & Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.

Theorem indexed_destruct_chain_complete input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
placed_frame_buffer s ev ->
log_tail_apart s ev tail ->
forall t,evaluate(frame_dispatch_call,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Apart t Call.
pose proof(proj1 B)as N.
refine(indexed_destruct_chain_ready input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(emit_relocation_step input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.
pose proof(readable_emit_prefix_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b site args lower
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
End QaX6.

Module Qvf.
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
Import Qpu QaKH Qa0x Qa0y QaRI Qa5V Qa5W Qa5X Qa1Y Qacl Qa5Y Qa1Z QaXN QaSF QaBa QaLm Qa5Z Qa50 QaAj QQJ QaFA QaNt QiY QxP QGm QaVB QjU QcC QY QT QaW Qm6 Qap QaT QZ Qih QaK Qcq Qak Qcv Qa4 QqL QaL QQ Qa6 QcQ Qab Qai Qan QJ QaY Qac QbE Qi0 Qaa QN Qam Qha Qa7 QG.
Import SourceSemantics.
Import QaX6 Qtm Qaw1 Qom QiD Qak QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Definition destruct_fields (s:state 64 HostMemory.HostMemory)(ev rec:word 64):=
exists root stack tail l bs pl rows n bo arr tx log builder msg fence first a b,
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s /\
readable_target bs tx msg fence first s ev /\
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
reserved_log s bs tx msg fence first ev /\log_tail_apart s ev tail.

Theorem light_destruct_dispatch input ctxt s0 k s t ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
destruct_fields s ev rec ->placed_frame_buffer s ev ->qbb s ev rec t.
Proof.
intros D start U P Site Fetch Run Time
(root & stack & tail & l & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & B0 & Loc & Init & Journal & Log & Apart) Pb.
pose proof(proj1 Init)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k s D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
destruct(indexed_destruct_chain_complete input ctxt s0 k frame_dispatch_call s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms (reached_root _ _) Fetch B0 Loc Order Floor Cut Init Journal Log Pb Apart t Run)as(((X & _) & _ & Obs) & Bt).
exact(conj(conj X Obs)Bt).
Qed.
End Qvf.

Module Qa16.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QYD Qax QQ Qauq Qan QJ QmK QN QwA QadB Qajw.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.

Import Qab QU QG2 ReachKey QW1 QmN Qrd QJt QaHt QwW Qag Qac Qaq Qae Qaa Qaf.
End Qa16.

Module Qa17.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qag Qa16 Qawg QaP4.
Lemma delegated_gate_word (g x:S) val ev:
mapped g ->priced_address g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key) ->
reached delegation_gate g delegated_warm x ->exists key,has_word x(strlit "code_address")key.
Proof.
intros M Priced Dl Project At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold delegation_gate in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>
cbn[eval]in Eq;rewrite Dl in Eq;
destruct Priced as[(other & ->)|(key & fee & R & Rel)];
[injection Eq as <-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as <-]
end.
- change(reached panLang.Skip g delegated_warm x)in Tail.
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(? & ? & Impossible & _)];[discriminate Bad|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g delegated_warm x)in Tail.
destruct(charge_site g x delegated_warm M Tail eq_refl)as(_ & Run).

destruct(returning_local_call g x None _ _ Run)as(b & ls & sh & ret & u & _ & _ & _ & Loc).
exists key;unfold has_word;rewrite Loc;exact Word.
Qed.

Lemma delegated_binding_word op (mid x:S) val ev:
(op=244 \/op=250) ->mapped mid ->priced_address mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price(lookup_tail op)) mid delegated_warm x ->exists key,has_word x(strlit "code_address")key.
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
destruct(only_binding _ _ _ _ (proj1(proj2(binding_checks op Op))) Mu R eq_refl)as(Bad & _).
destruct Op as[->| ->];discriminate Bad.
Qed.
End Qa17.

Module Qbxb.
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
Import Qaz QT QN QQ Qaq QaH Qay Qae QnY QnW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qanm Qom QakC QKU QaW QjC QaPM QpO Qiz Qsv.
Local Abbreviation gc:=(function_body guestFn_get_code).

Lemma code_read_frame_keys {F}(x z:state 64 F) r:panSem.code x=guest_table ->evaluate(gc,x)=(r,z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];
try match goal with|- FLOOKUP _ ?k=_=>exact(full_globals_sound k _(preserves_key_sound k 16)(gc)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.





Theorem code_read_light {F}(s t o:state 64 F) ev rec ret bs pl rows n bo arr tx log builder msg fence first:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(gc,s)=(Some(panSem.Return ret),t) ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros buf RM Lo Hi M B Run Fe Gap (Banks & Buffer).
destruct(executing_scratch_ptr s ev rec (proj1 Banks))as(sp & _ & L & H).
refine(high_keys_banks o s t ev rec Fe Gap(code_read_frame_keys s t _ (proj1 M) Run) _ Banks Buffer).
intros a A;apply(runtime_get_code_high s t bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi M B Run).
change(scratchStart<=w2n a);lia.
Qed.

Lemma gc_safe:directly_safe gc.
Proof. unfold directly_safe,local_global_check;intros k I;cbn[arena_fields map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma gc_complete:complete_pairs gc=true.
Proof. vm_compute;reflexivity. Qed.
End Qbxb.

Module QNH.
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
Import Qaz QT QN QQ Qaq QaH Qay Qae QnY QnW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qanm Qom QakC QKU QaW QjC QaPM QpO Qiz Qsv.

Import SourceSemantics.
Import Qbxb QuN QwW QG Qai Qap QhL Qa6 QU Qi5 Qak Qab Qaa QJ Qpu Qac Qg2 QkH QcP QaJv Qao QaEo QfB QZV.


Import Qa27 QPJ Qcav Qag.
Lemma lookup_indexes_frame {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
state_frame y=state_frame x ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E H;exact(lookup_indexes_data x y _ _ _ _ _ _ _ _ _ _ _ _ H (f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)).
Qed.

Theorem local_ext_indexes input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
lookup_indexes ef bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Ready Order Addr Target Run.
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
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia) Sponge Rm Cache Idx Order eq_refl
(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl) Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(lookup_indexes_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(lookup_indexes_frame last1 ef _ _ _ _ _ _ _ _ _ _ _ _ Ft1).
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

destruct(runtime_get_code_tables en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Rz & Cz).
pose proof(runtime_get_code_read_indexes en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 I2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Iz.
apply(lookup_indexes_frame last2 last1 _ _ _ _ _ _ _ _ _ _ _ _ Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
apply(lookup_indexes_frame u2 last2 _ _ _ _ _ _ _ _ _ _ _ _ (direct_return_frame _ _ _ _ Tail2)).
exact(lookup_indexes_frame z2 u2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Rz(conj Cz Iz))).
Qed.
End QNH.

Module QaRU.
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
Import Qaz QT QN QQ Qaq QaH Qay Qae QnY QnW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qanm Qom QakC QKU QaW QjC QaPM QpO Qiz Qsv.

Import SourceSemantics.
Import Qbxb QuN QwW QG Qai Qap QhL Qa6 QU Qi5 Qak Qab Qaa QJ Qpu Qac Qg2 QkH QcP QaJv Qao QaEo QfB QZV.

Import QY QZ.
Theorem light_ext_code_target input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
qbb o ev rec ef /\gas_cell ef ev 112=gas_cell ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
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
pose proof(qbb_frame o ex en ev rec eq_refl Ix)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(exact(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).

pose proof(get_account_light input ctxt s0 k en z o ev rec v1 sp lower bs pl rows n bo arr tx log builder msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Fe Gap RMen target Kp Kaddr Spen SpLo SpRec Ien)as Iz.
pose proof(proj1(account_records_effect input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(qbb_frame o z u1 ev rec eq_refl Iz)as I1.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
pose proof Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(High:w2n(ev+n2w 112)%w=w2n ev+112)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ptr:gas_cell z ev 112=gas_cell ex ev 112).
{ exact(get_account_high_k input ctxt s0 k en z v1 (ev+n2w 112)%w sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In) RMen target Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia)). }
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
pose proof(qbb_frame o u1 en2 ev rec eq_refl I1)as Ien2.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(code_read_light en2 z2 o ev rec v2 bs pl rows n bo arr tx log builder msg fence first RM2(proj1 Order)(proj2 Order)
Me2 Sk Body2 Fe Gap Ien2)as Iz2.

lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
split.
2:{ unfold gas_cell;rewrite(f_equal memory Ft1:memory ef=memory last1),(f_equal memory Ft2:memory last1=memory last2),
(f_equal memory (direct_return_frame _ _ _ _ Tail2):memory last2=memory u2).
exact(eq_trans(runtime_get_code_high en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order) Me2 Sk Body2 (ev+n2w 112)%w ltac:(change(w2n heap_limit)with scratchStart;lia))Ptr). }
apply(qbb_frame o last1 ef ev rec Ft1).
apply(qbb_frame o last2 last1 ev rec Ft2).
exact(qbb_frame o u2 last2 ev rec(direct_return_frame _ _ _ _ Tail2)(qbb_frame o z2 u2 ev rec eq_refl Iz2)).
Qed.

Theorem light_ext_code input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
qbb o ev rec ef.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
exact(proj1(light_ext_code_target input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run)).
Qed.
End QaRU.

Module Qa8y.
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
Import Qaz QT QN QQ Qaq QaH Qay Qae QnY QnW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qanm Qom QakC QKU QaW QjC QaPM QpO Qiz Qsv.

Import SourceSemantics.
Import Qbxb QuN QwW QG Qai Qap QhL Qa6 QU Qi5 Qak Qab Qaa QJ Qpu Qac Qg2 QkH QcP QaJv Qao QaEo QfB QZV.


Import QaRU QaJw Qs5 Qbk Qad QRm Qpy Qnb Qa4 Qag.
Local Abbreviation ec:=(function_body guestFn_ext_code_of).
Lemma ec_safe:directly_safe ec.
Proof. unfold directly_safe,local_global_check;intros k I;cbn[arena_fields map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma ec_complete:complete_pairs ec=true.
Proof. vm_compute;reflexivity. Qed.
Lemma price_error_free {F}:@avoids_evm_error F cost_program.
Proof.
apply(evm_error_free_sound dispatch_nonfee (@no_dispatch_nonfee_error F)).
vm_compute;reflexivity.
Qed.

Lemma fresh_light {F}(x y o:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->fresh_step x y ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros Fe Gap (hp & stop & HF & G & Hi) (Banks & Buffer & fp0 & fp & sp & (Hp & Fp & Sp) & L & H & A & B & C & Al & Af & As0).
pose proof(table_heap_before _ _ _ _ HF)as Hb;unfold heap_ptr_at in Hb;rewrite Hp in Hb;injection Hb as <-.
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k I;apply G;cbn[frame_keys map List.In]in I;repeat destruct I as[<-|I];try discriminate 1;contradiction. }
destruct(executing_scratch_ptr x ev rec(proj1 Banks))as(ptr & _ & Lo & Hr).
destruct(high_keys_banks o x y ev rec Fe Gap Keys(fun a Ha=>Hi a ltac:(lia))Banks Buffer)as(W & Buf).
split;[exact W|split;[exact Buf|]].
exists stop,fp,sp;split.
- split;[exact(table_heap_after _ _ _ _ HF)|];rewrite (G(strlit "frame_mem_ptr")) by discriminate 1;rewrite (G(strlit "scratch_ptr"))by discriminate 1;auto.
- pose proof(table_heap_span _ _ _ _ HF)as Span;change(w2n heap_limit)with scratchStart in Span.
unfold ordered_arenas;split;[lia|split;[lia|exact(conj A(conj B(conj C(conj(table_heap_aligned _ _ _ _ HF)(conj Af As0)))))]].
Qed.

Import QY QZ.
Theorem light_price_target input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(cost_program)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(cost_program,ex)=(Some(panSem.Return v),ef) ->
rjbL o ev rec ef /\gas_cell ef ev 112=gas_cell ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

set(Q:=fun y:state 64 HostMemory.HostMemory=>rjbL o ev rec y /\gas_cell y ev 112=gas_cell ex ev 112).
refine(price_suffix ex ef v Q Mx Run _ (fun x X=>proj2(proj2(proj1 X))) _ _).
- intros x y E _ _ (H & Slot);split;[exact(rjbL_data o x y ev rec E H)|].
unfold gas_cell;rewrite(f_equal (@fst _ _) E:memory y=memory x);exact Slot.
- intros x y Fresh (H & Slot);split;[exact(fresh_light x y o ev rec Fe Gap Fresh H)|].
destruct Fresh as(_ & _ & _ & _ & Hi).
rewrite <-Slot;unfold gas_cell;apply Hi.
pose proof Fe as(Base & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros b ls rt val z Enter Body.
pose proof Enter as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(In:reached cost_program ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qaa.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(light_ext_code_target input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge Fe Gap (qbb_data o ex en ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))
(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(read_indexes_state_frame ex en _ _ eq_refl Idx)Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as((W & Buf) & Slot).
split;[|exact Slot].
exact(conj W(conj Buf(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End Qa8y.

Module Qayj.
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
Import Qaz QT QN QQ Qaq QaH Qay Qae QnY QnW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qanm Qom QakC QKU QaW QjC QaPM QpO Qiz Qsv.

Import SourceSemantics.
Import Qbxb QuN QwW QG Qai Qap QhL Qa6 QU Qi5 Qak Qab Qaa QJ Qpu Qac Qg2 QkH QcP QaJv Qao QaEo QfB QZV.


Import QaRU QaJw Qs5 Qbk Qad QRm Qpy Qnb Qa4 Qag.

Import Qa8y Qbt QaT Qbu Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Definition code_read_seed(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first /\
read_indexes en bs tx /\has_word en(strlit "addr")target /\lookup_key en bs tx target.

Import QY.
Definition launch_target (o:S) ev rec(x:S):=rjbL o ev rec x /\gas_cell x ev 112=gas_cell o ev 112.
Lemma light_read_anch_target input ctxt s0 k lower(a u e o:S) ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->rjbL o ev rec z /\gas_cell z ev 112=gas_cell x ev 112.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & target & Floor & Order & RM & Idx & Addr & Key).
destruct Enter as(vs & _ & Found & _).
assert(C:panSem.code x=guest_table)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ destruct(light_ext_code_target input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap (conj(proj1 Ien)(proj1(proj2 Ien))) RM Idx Order Addr Key Body)as((Bz & Pz) & Slot).
split;[|exact Slot].
exact(conj Bz(conj Pz(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I Lz(proj2(proj2 Ien))))).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ destruct(light_price_target input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body)as(Q & Slot).
exact(conj Q Slot).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(price_error_free en z ex C Body).
Qed.

Lemma light_read_anch input ctxt s0 k lower(a u e o:S) ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(rjbL o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
exact(proj1(light_read_anch_target input ctxt s0 k lower a u e o ev rec mark body site f args
D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)).
Qed.
End Qayj.

Module Qa18.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics.
Import extra.

Lemma local_price_indexes input ctxt s0 k s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start cost_program s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock t ->w2n sponge_frontier<=w2n bs ->
let P:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
P s ->storage_key_order bs tx ->has_word s(strlit "addr")addr ->w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->
evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->P t /\priced_lookup_key t bs tx ret.
Proof.
intros D start Site U P Time Floor Ready Rs Order Arg High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(priced_lookup_indexes s t bs pl rows n bo arr tx log builder msg fence first addr ret Ms Arg High Fit Run).
intros b ls rt val z Enter Call.
pose proof Enter as(vs & Args & Look & Tick);cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(u:=en)in * end.
assert(Reach:reached cost_program s(function_body guestFn_ext_code_of)u).
{ change cost_program with (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate).
eapply reached_child;[constructor|eapply bound_run;exact Enter]. }

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run Call)as T.
exact(local_ext_indexes input ctxt s0 k u z val lower bs pl rows n bo arr tx log builder msg fence first addr D
(reached_trans _ _ _ _ _ _ Site Reach)U P ltac:(lia)Floor
(lookup_indexes_data s u _ _ _ _ _ _ _ _ _ _ _ _ Rs eq_refl eq_refl eq_refl)Order eq_refl(or_introl(conj High Fit))Call).
Qed.
End Qa18.

Module QauZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics.
Import extra.


Import QaH Qayj Qa18.

Definition fixed_read_seed (en:S)bs pl rows n bo arr tx log builder msg fence first:=
exists key,w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first /\
has_word en(strlit "addr")key /\lookup_key en bs tx key.

Lemma forget_read_seed en bs pl rows n bo arr tx log builder msg fence first:
fixed_read_seed en bs pl rows n bo arr tx log builder msg fence first ->code_read_seed en.
Proof.
intros(key & Low & Order & (R & _ & I) & Rest).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key.
exact(conj Low(conj Order(conj R(conj I Rest)))).
Qed.

Lemma fixed_read_seed_var (x:S) bs pl rows n bo arr tx log builder msg fence first name key p ls rt:
mapped x ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
has_word x name key ->lookup_key x bs tx key ->
QJ.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Floor Order Ix Word Key (vs & Args & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists key;refine(conj Floor(conj Order(conj _ (conj eq_refl _)))).
- lazymatch goal with |-lookup_indexes ?en _ _ _ _ _ _ _ _ _ _ _ _ =>exact(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) end.
- lazymatch goal with |-lookup_key ?en _ _ _ =>exact(lookup_key_data x en _ _ _ Key eq_refl eq_refl eq_refl) end.
Qed.




Definition ext_marker(q:prog 64):=match q with panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "ext_code_of")|_=>false end.
Example ext_closed:forallb(excluded_entry ext_marker price_leaf_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example gate_no_ext:excludes_site ext_marker price_leaf_safe delegation_gate=true.
Proof. vm_compute;reflexivity. Qed.

Lemma fixed_light_after_price op (mid x:S) val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=244 \/op=250) ->mapped mid ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
message_setup_state mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes mid bs pl rows n bo arr tx log builder msg fence first ->
priced_address mid ev val ->priced_lookup_key mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price(lookup_tail op)) mid site x ->calls_here site(strlit "ext_code_of")args ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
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
destruct(only_binding _ _ _ _ (proj1(proj2(binding_checks op Op))) Mu R Mark)as(-> & ->).
destruct(priced_gate_lookup_indexes g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr (or_introl eq_refl)
(message_setup_same mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(lookup_indexes_data mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(priced_lookup_key_data mid g _ _ _ Pr eq_refl eq_refl eq_refl)(priced_address_data mid g _ _ eq_refl Placed) Dl (Project 1) Gate)
as(Iu & (flag & key & fee & Form & Ku) & Loc).
rewrite(handler_code_binding op Op)in Here;destruct Here as(_ & <-).
refine(fixed_read_seed_var u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold has_word;rewrite Loc;exact(Project flag key fee Form).
Qed.
End QauZ.

Module QbbR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QwW QaO.
End QbbR.

Module Qa4B.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QwW QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=masked_operand_name op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(masked_operand_name op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Definition wrong_price op(q:prog 64):=match q with
|panLang.Call _ f _=>bool_decide(f=strlit "calculate_delegation_cost")
|panLang.DecCall _ _ f args _=>bool_decide(f=strlit "calculate_delegation_cost") &&negb(priced_arg op args)
|_=>false end.
Example price_shapes op:(op=244 \/op=250) ->
forallb(excluded_entry(wrong_price op)outside_price)(functions guestAst)=true /\
excludes_site(wrong_price op)outside_price(started_prefix(function_body(launch_fn op)))=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
End Qa4B.

Module QKd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QwW QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=masked_operand_name op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(masked_operand_name op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.

Lemma handler_setup_writer f:member_name setup_writers f=true ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->
f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost".
Proof.
intros M A B;apply member_name_in in M;cbn[setup_writers map List.In]in M.
destruct M as[<-|[<-|[<-|[<-|[]]]]];auto;contradiction.
Qed.

Definition handler_lookup_layout (a:S)bs pl rows n bo arr tx log builder msg fence first:=
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\lookup_handles a bs pl rows n bo arr tx log builder msg fence first.
End QKd.

Module Qdxu.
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
Import Qpu QFM QaKH QczX Qa8k QaSF QaAj QcTG QaFA QaNt QiY QGm QY QT Qap QaT Qih QaK QaX6 QQ Qa6 QcQ Qab Qai QJ Qaa QN Qha Qa7 QG Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem indexed_destruct_recipient input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
evaluate(frame_dispatch_call,s)=(None,t) ->gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res Run.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(proj1(readable_destruct_after_move input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal _ Run)).
intros h site f args x body ls rt v z Hit Eq Name At Here Hx Rx En Call Bound.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
assert(G:globals h=globals s)by exact(f_equal (@globals 64 _)Eq).
assert(Eh:active_child h ev)by(unfold active_child;rewrite G;exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(reserved_emit_layout s ev rec bs tx msg fence first hp Fr Packet Res Ptr Hi Msg Tx)as Seed.
pose proof(readable_emit_prefix_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time
Init Journal At Here)as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun p Watch=>proj2(Prefix p Watch)))as Header.
destruct(proj1(Prefix _ (or_introl eq_refl)) hp Ptr)as(top & _ & _ & Words).
pose proof(emit_layout_coverage s x ev tx msg hp rec Fr Packet Ptr Seed Header Words)as Live.
assert(Ph:heap_ptr_at h hp)by(unfold heap_ptr_at;rewrite G;exact Ptr).
destruct(destruct_emit_call input ctxt initial k h x z hp ev tx msg site args body ls rt v D
(reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Ph Hi Msg Tx At Here Hx Live En Call)as(Post & Keep).
exact(conj Post(call_records_trans s x z tx msg Rx Keep)).
- destruct(indexed_readable_destruct_deletion_input input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(_ & Cov & Cells).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(deletion_call_records s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr Msg Tx Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(Post & Keep & _).
exact(conj Post(call_records_trans s x z tx msg Rx Keep)).
Qed.
End Qdxu.

Module Qdxv.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw Qc5 Qa2 QbE QaH QaQ Qar QaJ Qad QRF.
Open Scope N_scope.

Lemma receipt_warm_rows {F}(s:state 64 F) ev old msg left right:
child_message_links s ev old ->child_message_links s ev msg ->
List.Forall2(represents_block_row s old)message_access_rows left ->
List.Forall2(represents_block_row s msg)message_access_rows right ->
List.Forall2(represents_block_row s msg)message_access_rows left.
Proof.
intros(A & B)(C & D) X Y.
assert(E:forall spec,List.In spec message_access_rows ->
load_table(memory s)old(record_offset spec)=load_table(memory s)msg(record_offset spec)).
{ intros spec [<-|[<-|[]]];[exact(eq_trans(eq_sym A)C)|exact(eq_trans(eq_sym B)D)]. }
revert right Y E;induction X as[|spec item rest items H T IH];intros right Y E;[constructor|].
inversion Y as[|spec' other rest' others K U];subst.
destruct H as(P & Width & Stride).
pose proof(proj1 K)as V.
assert(Same:table_address item=table_address other).
{ rewrite <-(slot_load _ _ _ _ P),<-(slot_load _ _ _ _ V);exact(E spec(or_introl eq_refl)). }
constructor.
- split;[now rewrite Same|exact(conj Width Stride)].
- exact(IH _ U(fun a I=>E a(or_intror I))).
Qed.

Lemma receipt_owns_rebase {F}(s:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first old f low owns:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev old ->child_message_links s ev msg ->
runtime_tables_owning s bs tx old f low owns ->runtime_tables_owning s bs tx msg fence first owns.
Proof.
intros(hp & _ & _ & warm & Ptr & _ & _ & _ & Lower & Middle & Upper & End & _ & _ & _ & _ & W & _)
Old New (h & os & fs & ws & H & A & Max & Fit & _ & _ & _ & _ & Bs & Ts & O & R & V & Rest).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
exists h,os,fs,ws.
refine(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj Bs(conj Ts(conj O(conj R(conj _ Rest))))))))))))).
exact(receipt_warm_rows s ev old msg ws warm Old New V W).
Qed.
End Qdxv.

Module QaLu.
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
Import QiY Qc5 QY Qiy QaT Qak Qvf QKd QQ QcQ Qab Qai QJ Qdxu Qdxv Qi0 QN QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition destruct_floors {F}(s:state 64 F) ev (msg:word 64):=
(forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data) /\
(forall b len,relocated_segment s ev b len ->w2n msg+176<=w2n b).

Theorem destruct_root_recipient input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev msg ->readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruct_fields s ev rec ->destruct_floors s ev msg ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start U P Site Fetch Run Time (Floor & Order & Handles) Links Target Journal
(root & stack & tail & l & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & a & b &
(Nest & (X & (owns & R & Own) & Obs) & (Startup & _ & Access & Old) & _) &
_ & (R0 & Reads & Fields & Linked) & _ & Res & _) (LogFloor & PacketFloor).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bs in Bs0;injection Bs0 as <-.
rewrite Ts in Ts0;injection Ts0 as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(receipt_owns_rebase s ev bs pl rows n bo arr tx log builder msg fence first old f low)as Change.
 
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Active:xinv ev rec [] l s).
{ destruct X as(Stack & (Packet & _) & Bank & Header).
refine(conj Stack(conj (conj Packet(conj _ _))(conj Bank Header))).
- intros p r Bad;inversion Bad.
- intros tab stride Htab Hstride Small p r base len Bad;inversion Bad. }
refine(indexed_destruct_recipient input ctxt s0 k frame_dispatch_call s s t rec [] ev rec [] l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P (path_mapped _ _ _ _ M Site) (reached_root _ _) Fetch _ Target Order Floor
ltac:(rewrite Run;exact Time) (conj Tables(conj Reads(conj Fields Linked))) Journal _ Run).
- refine(conj (single_frame ev rec Fe Gap)(conj(conj Active(conj _ Obs))(conj(conj Startup(conj Tables(conj Access Links))) Handles))).
exists owns;split;[exact(Change owns Tables Old Links R)|].
intros p r In base len Rel.
destruct In as[Eq|Bad];[injection Eq as <- <-|inversion Bad].
exact(conj(proj1(Own ev rec (or_introl eq_refl) base len Rel))(PacketFloor base len Rel)).
- intros h data cap Slot Data Size Limit Low.
destruct(Res h data cap Slot Data Size Limit Low)as(_ & other & Ro & Saved).
split;[exact(LogFloor h data Slot Data Low)|].
exists other;exact(conj(Change other Tables Old Links Ro)Saved).
Qed.
End QaLu.

Module Qal6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa5B Q2U QxN Qbb Qbr QaV QG Qaf QJ QQ QT QN Qan Qaz Qav Qak QaH Qae Qha Qa6 Qh4 Qani QaKE QbY QNU Qab Qaa.
Import QL9 Qac Qag.
Import Qa5K Qa5O QiY Qvw QSC Qyj QU QaT Qbv QfE Qah QaE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem dispatch_table_bounds input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d body en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
storage_key_order bs tx /\FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Proof.
intros D start Site Later R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof R as(h & old & fresh & warm & _ & _ & Limit & Positive & Tlo & Fence & Msg & Bound & B & T & _).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & Q & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
destruct(tail_transaction_floor input ctxt s0 k st _ en bs tx D Visit Path B T Positive)as(j & Low & High & Name).
destruct journal_globals_fixed as((Stable & JK) & (Fixed & CK)).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(initialized_tail_journal start st M (Qav.declaration_base _ _ _ D) Visit)as(buf & actual & stop & (_ & _ & Cap & _) & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ en D Site Later)as(base & BG & K).
rewrite B in BG;injection BG as <-.
pose proof(block_key_above_record bs ltac:(lia)).
split;[split;lia|]. split;[exact K|]. split;[lia|]. split;[exact High|].
rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.

Theorem indexed_commit_high input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_modify_state_commit) en ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "addr")addr ->readable_key bs tx msg fence first en addr ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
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
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New & Index & Floor & All & High & _).
exact(conj(conj New(conj Index(conj Floor All)))High).
- destruct(creation_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New & Index & Floor & All & _ & High & _).
exact(conj(conj New(conj Index(conj Floor All)))High).
Qed.
End Qal6.

Module QbbS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaUM Qjw Qafi QT Qal6 QaT QQ QJ QaSC QN Qam Qha QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.

Theorem child_indexed_destroy input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first ca ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_destroy_storage)en ->
mapped en ->indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first ca ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
evaluate(function_body guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\
created_key t bs tx msg fence first ca /\transfer_step en t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path M (R & Ix & Order & Links) Key J Run.
destruct(dispatch_table_bounds input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(SK & K & Before & After & Cap).
pose proof(covered_destroy_storage en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(returning_indexed_storage_clear_with_message en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as(T & I & F & A & High & Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(created_key_keep en t bs tx msg fence first ca (fun owns H=>proj1(proj2 Step owns H)) Key).
Qed.
End QbbS.

Module Qagr.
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
Import QkH Qdu QbP QaA QT QU Qpy QaT Qaq Q33 Qajv QKU Qbu Qak QakC Qanm Qom QuN Qs5 QwW QQ QcP QbO Qaaf QGz Qcy Qab Qai Qaf Qan QHY QJ Qbt Qg2 Qac Qbx QfB Qpa Qaa QaH QN QpO Qmk Qke QG QaJ Qao Q5I Q6P.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Definition readable_phase {F} initial (s:state 64 F) tx key:=
account_key_phase initial s tx key \/ table_resident_key_at s tx 8 20 key.

Lemma readable_frame {F} phase(s t:state 64 F)tx key:state_frame t=state_frame s ->
readable_phase phase s tx key ->readable_phase phase t tx key.
Proof.
intros E[A|B];[left;exact(account_key_phase_frame phase s t tx key E A)|right;exact(table_resident_key_frame s t tx 8 20 key E B)].
Qed.
Theorem readable_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->readable_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\(phase=true ->readable_phase false t tx key).
Proof.
intros R Tables [Old|Res] M K Run.
- destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key Tables Old M K Run)as(Rt & Next).
split;[exact Rt|intro E;left;exact(Next E)].
- destruct(returning_transaction_mark_keeps_resident_key s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" 20 key (or_introl eq_refl) ltac:(cbn;lia) M Tables Res K Run)as(Rt & Next).
split;[exact Rt|intro E;right;exact Next].
Qed.

Theorem readable_optional_high input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_get_account_optional)en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->readable_phase true en tx target ->
has_word en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->
memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")(after_account_mark(function_body guestFn_get_account_optional)) en result rv eq_refl Run)as(after & Mark & Tail).
pose proof(readable_mark_step true en after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra & Next).
pose proof(transaction_read_mark_high en after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark addr Floor)as H1.
pose proof(transaction_read_mark_layout en after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")setter_layout_keys)by(unfold setter_layout_keys;cbn[List.map List.In];tauto).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call en after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Key).
assert(AtTail:reached(function_body guestFn_get_account_optional)en (after_account_mark(function_body guestFn_get_account_optional)) after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(optional_mark_branches _ _ after result target rv AtTail (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- rewrite <-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(readable_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm (readable_frame false after m tx target Fm (Next eq_refl)) M2 K2 Write)as(Rz & _).
pose proof(transaction_read_mark_high m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write addr Floor)as H2.
pose proof(transaction_read_mark_layout m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(state_frame m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(block_lookup_high_ga input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ Visit Where) Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite <-H1;change(memory(state_frame result)addr=memory(state_frame after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.

Theorem readable_account_high input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_get_account)s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_phase true s tx key ->has_word s(strlit "addr")key ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Cs.
destruct(reached_optional_return_high input ctxt s0 k s t ret D Root Run)as(args & ls & result & z & A & L & Get & HighK).
pose proof Run as Run1;rewrite get_account_shape in Run1.
assert(R0:reached(function_body guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If empty_sender_test empty_sender_call panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-get_account_shape;exact(reached_root _ _)).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs & b & ls1 & rt & v & mid & last & A1 & L1 & Visit & Get1 & _ & _ & _).
rewrite A in A1;injection A1 as <-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0 & -> & Lm & _).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold has_word in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(readable_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:has_word en(strlit "addr")key)by(unfold has_word,en;cbn[set_locals locals];exact Lm).
assert(Ren:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(Qaa.reached_trans _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(readable_optional_high input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.

Theorem readable_account_light input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_phase true en tx key ->has_word en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs & Ps).
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)
by(intros a A;exact(readable_account_high input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia) ltac:(lia) U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_introl eq_refl)).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_introl eq_refl))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(get_account_returns_scratch en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
exact(high_keys_banks o en z ev rec Fe Gap Gk High Bs Ps).
Qed.

Definition readable_rt(en:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first key,
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first /\readable_phase true en tx key /\has_word en(strlit "addr")key.

 
Lemma readable_inv_light input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory) ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
mapped start' ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
(forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
reached QG.entry_call start(function_body guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z /\
readable_rt(set_locals ls(dec_clock x))) ->
preserves_invocation root start'(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re & Low & (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct(executing_scratch_ptr _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(readable_account_light input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.

Lemma readable_inv_anch input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->readable_rt(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(rjbL o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "get_account")args p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->
reached QG.entry_call start(function_body guestFn_get_account)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\readable_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(cut_invocation_anchor a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' & Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' & _ & Look' & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(readable_inv_light input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS
x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz & Pz).
exact(conj Bz(conj Pz(arenas_after input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)ga_safe ga_complete Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End Qagr.

Module QaBD.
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
Import QkH Qjw Qbk6 QxP Qc1 QRz QT QU Qap QHp QcP Qai QJ Qag Qaa QN Qam Qha QG Qad.
Import Qq1 QiY Qasf Qavy QLr Qab Qbk Qac QQ Qal6 QUj QaT QfE Qagr.
Import Qbd Qaw Qh6 Qbe QbL Q81 Qar QaS Qa3 QaJ QaD Qa2 Qb2.
Import QaH QL8 QhL QY.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem indexed_getter_separated input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
Tables s ->has_word s(strlit "addr")ca ->separated_block_account_key bs ca ->
w2n sponge_frontier<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
refine(returning_account_frame_k input ctxt initial k getter s s t ret Tables D Site
(reached_root _ _) I _ _ _ _ Call).
- intros u w Frame L.
exact(indexed_transfer_tables_same_data u w bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u ((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next (Live & Indexes & Ord & Links) F.
exact(indexed_table_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F).
- intros en last rv At Fr Ad L Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Opt)as Tl.
exact(returning_initialized_indexed_optional input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D (reached_trans _ _ _ _ _ _ Site At) U P ltac:(lia) L Floor (Ad ca Addr) Key Opt).
Qed.

Lemma indexed_low_read {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->w2n key+27<=w2n bs+80 ->heap_account_read true s tx key.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Low.
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
leaf_table_slot s base(record_offset spec)(table_address q) ->truncate_row s hp q ->table_bytes q=20 ->first_read_key hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(row_binding_member s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh (Build_record_table 8 20 24 32) a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
Qed.

Local Abbreviation nonce:=(function_body guestFn_increment_nonce).

Theorem indexed_nonce_high input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached QG.entry_call boot frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t /\forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Sp Floor Call Time.
assert(Phase:readable_phase true s tx ca).
{ pose proof(proj1(proj2 I))as Reads.
destruct(readable_key_reads bs tx msg fence first s ca K Reads)as[[Low|High]|[Res _]].
- left;right;exact(indexed_low_read s bs pl rows n bo arr tx log builder msg fence first ca (proj1 I)Reads Low).
- left;left;exact(conj(proj1 Reads)High).
- right;exact Res. }
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct K as[Sep|Created].
- exact(conj(indexed_getter_separated input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))(or_introl Sep)).
- pose proof(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) Created)as Kg.
destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Kg Floor Get ltac:(lia))as(New & Keep & _).
exact(conj New(or_intror(created_key_keep g z _ _ _ _ _ _ Keep Kg))). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(created_key_keep z u _ _ _ _ _ _ (fun X H=>proj1(relocation_heap z u _ _ _ _ _ hp top Frame X H)) Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(indexed_commit_high input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as(Final & High).
split;[exact(indexed_transfer_tables_same_data last t _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals End)(f_equal memaddrs End)(f_equal be End)Final)|].
intros a H Fit.
rewrite(f_equal memory End:memory t=memory last),High by exact H.
rewrite(fresh_high _ _ _ _ Fresh a H),<-(f_equal memory E:memory g=memory s).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
exact(readable_account_high input ctxt initial k g z val a sp lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Visit)
(proj1(indexed_transfer_tables_same_data s g _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)) ca (readable_frame true s g tx ca E Phase) Arg
ltac:(rewrite(f_equal globals E:globals g=globals s);exact Sp) Fit H U P Get ltac:(lia)).
Qed.
End QaBD.

Module QcZn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qbl QY QT QbiK Qbp5 QcRw QU QcS QaE QQ Qa9 Qab Qac Qag Qaf QJ QdL QaH Qaa QN Qaz Qbv Qao Q86 Qae.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation set_account := (function_body guestFn_set_account).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation journal_set := (function_body guestFn_jset).
Local Abbreviation storage_key := (function_body guestFn_sk_make).

Import SourceSemantics.
Import QbRz QxN QfE Qah Qbb Qa5B Qav QG Qak.
Local Opaque evaluate guestAst guest_table.

Definition nonce_layout {F}(en:state 64 F)(R:state 64 F->Prop)log:Prop:=
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
(forall u,reached commit en journal_set u ->R u) /\
(forall u,reached commit en clear_storage u ->
R u /\(forall z,reached clear_storage u table_set z ->R z) /\
(forall z,reached clear_storage u journal_del z ->R z)).

Example commit_journal_stable:keeps_key(strlit "journal")after_init_name commit=true.
Proof. vm_compute;reflexivity. Qed.

Theorem nonce_layout_ready input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start commit en ->
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
nonce_layout en R log ->commit_layout_sites en R bs log.
Proof.
intros D start M Visit R (J & Writes & Clear).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Ce.
assert(Binding:forall body u,(body=journal_set \/body=journal_del) ->reached commit en body u ->journal_binding u log).
{ intros body u Kind At.
destruct(reached_journal_entry_layout start u body M (Qav.declaration_base _ _ _ D)
Kind(reached_trans _ _ _ _ _ _ Visit At))as(hp & buf & _ & _ & _ & _ & Cap).
split;[|exact Cap].
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ Ce commit_journal_stable At));exact J. }
split.
- intros u At;exact(conj(Writes u At)(Binding _ _ (or_introl eq_refl)At)).
- intros u At;destruct(Clear u At)as(Ru & Setters & Deletes).
refine(conj Ru(conj Setters(conj _ _))).
+ intros z Key.
destruct Ru as(h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & BG & _).
exact(initialized_destroy_key input ctxt s0 k u bs D(reached_trans _ _ _ _ _ _ Visit At)BG _ z Key).
+ intros z Del;exact(conj(Deletes z Del)(Binding _ _ (or_intror eq_refl)(reached_trans _ _ _ _ _ _ At Del))).
Qed.
End QcZn.

Module QcZo.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa5B QxN Qcb Qbb Qbr QdW QaV Qdc Qah QG Qaf QJ QQ QT QN Qaa Qan Qaz Qbv Qck QcK Qa4g Qa4h QaE QfE Qav Qak QaH Qae.
Open Scope N_scope.
Local Opaque evaluate.

Import QcZn Q2U Qh4 QbRz QbiK QEh Qab Qag Qac.
Local Opaque guest_table guestAst.
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_set := (function_body guestFn_jset).

Example write_after_init:
before_cut tail_marker ProofBatch0086.QxN.journal_entry_mark
ProofBatch0086.QxN.before_journal_name journal_set=false.
Proof. vm_compute;reflexivity. Qed.

Theorem nonce_writer_bounds input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start commit en ->
(body=journal_set \/body=clear_storage) ->reached commit en body u ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\w2n(block_key_address bs)+64<=w2n tx.
Proof.
intros D start Root Kind Visit J (hp & old & fresh & warm & _ & _ & Limit & Positive & TF & FM & MF & End & B & T & _).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Bad:before_cut tail_marker ProofBatch0086.QxN.journal_entry_mark
ProofBatch0086.QxN.before_journal_name body=false).
{ destruct Kind as[->| ->];[exact write_after_init|exact destroy_requires_initialization]. }
destruct ProofBatch0086.QxN.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad (reached_trans _ _ _ _ _ _ Root Visit))as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(tail_transaction_floor input ctxt s0 k st _ u bs tx D Init Path B T Positive)as(j & Low & High & Name).
destruct journal_globals_fixed as((Stable & JK) & _).
pose proof(reached_keeps_key _ _ JK _ _ _ _ (path_code _ _ C _ _ Init) Stable Path)as FromInit.
pose proof(reached_keeps_key _ _ JK _ _ _ _ (path_code _ _ C _ _ Root) commit_journal_stable Visit)as FromCommit.
rewrite <-(proj2 FromCommit),(proj2 FromInit),Name in J;injection J as <-.
pose proof(block_key_above_record bs ltac:(lia));lia.
Qed.

Theorem nonce_commit_high input ctxt s0 k en t bs pl rows n bo arr tx log builder msg fence first ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start commit en ->
nonce_layout en (fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first)log ->
scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros D start M Visit L High Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
destruct(nonce_layout_ready input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first D M Visit L)as(Journal & Clear).
refine(observed_commit_return en t (fun st=>memory st a=memory en a) ret Map Run _ _ _ eq_refl).
- intros u v Frame Old;exact(eq_trans(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)Frame)Old).
- intros u v _ Same _ _ Old;rewrite(f_equal fst Same:memory v=memory u);exact Old.
- intros body u v val Kind At Eval Old;rewrite <-Old.
assert(Tables:runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
{ destruct Kind as[->| ->];[exact(proj1(Journal u At))|exact(proj1(Clear u At))]. }
destruct(nonce_writer_bounds input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first D Visit Kind At(proj1 L)Tables)as(Before & After & Buffer).
destruct Kind as[->| ->].
+ destruct(Journal u At)as(_ & Log & Cap).
exact(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log builder msg fence first val a Map Tables Before After Log Cap At Eval High).
+ exact(returning_clear_storage_keeps_high_cell u v bs pl rows n bo arr tx log builder msg fence first val a (path_mapped _ _ _ _ Map At)(Clear u At)Before After Buffer High Eval).
Qed.
End QcZo.

Module QcZp.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG Qe6 QGH QhN QaO QbR QcC Qc2 Qay QgY Qax Qaa QJ Qaf Qan QcG Qbc Qis Qav Qak QN.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QFW QT.
Definition nonce_observer(p:prog 64):=match p with
|DecCall k One f [Var Local addr] _ =>
bool_decide(k=strlit "a") && bool_decide(f=strlit "get_account") && bool_decide(addr=strlit "addr")
|_=>false end.
Example nonce_heap_checks:
forallb(excluded_entry nonce_observer QhN.writer_family)(functions guestAst)=true /\
forallb(excluded_entry nonce_observer init_only)(functions guestAst)=true /\
excludes_site nonce_observer init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem initialized_nonce_heap {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(function_body guestFn_increment_nonce)s ->
heap_in_range s.
Proof.
intros M Base Hit.
destruct nonce_heap_checks as(Writers & Init & First).
exact(source_heap_region start s nonce_observer (function_body guestFn_increment_nonce) M
Base Writers Init eq_refl eq_refl First eq_refl Hit).
Qed.
End QcZp.

Module Qa19.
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
Import QbW QT QaW QagS QdT QQ QgK Q7S QN.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Example is_account_alive_frame_globals:
call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_is_account_alive)=true /\
call_global_check(strlit "cur_cont")(enabled(checked_keys(strlit "cur_cont")))(function_body guestFn_is_account_alive)=true /\
call_global_check(strlit "evm_empty")(enabled(checked_keys(strlit "evm_empty")))(function_body guestFn_is_account_alive)=true /\
call_global_check(strlit "frame_mem_ptr")(enabled(checked_keys(strlit "frame_mem_ptr")))(function_body guestFn_is_account_alive)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example get_account_optional_scratch_check:arena_check ext_scratch_calls(function_body guestFn_get_account_optional)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem get_account_optional_returns_scratch {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return v),t) ->scratch_value sp(globals t).
Proof.
intros M Sp Run.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) ext_scratch_helpers ext_scratch_seed (ext_scratch_seed_env sp))as Env.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ get_account_optional_scratch_check s t _ M Sp Run Logic.I).
Qed.

Theorem is_account_alive_frame_keys {F}(s t:state 64 F) r:
code s=guest_table ->evaluate(function_body guestFn_is_account_alive,s)=(r,t) ->
forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct is_account_alive_frame_globals as(G1 & G2 & G3 & G4).
destruct K as[->|[->|[->| ->]]].
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G1 s t r C Run).
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G2 s t r C Run).
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G3 s t r C Run).
- exact(full_globals_sound _ _(@checked_keys_sound F _)_ G4 s t r C Run).
Qed.
End Qa19.

Module Qbod.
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
Import Qa19 Qiz Qbl QT Qsv QnW QU Qpy QaT Qaq Qajv QKU QnY Qbu Qak QakC Qanm Qom QuN Qs5 QwW QQ QcP QbO Qab Qai Qan QJ Qbt Qaa QPJ QaH QN QamW QpO QG Qao.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem is_account_alive_light input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true en tx key ->has_word en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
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
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(get_account_optional_returns_scratch x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite (f_equal fst Data:memory last=memory u).
exact(optional_high_ga input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ At0 At) Rx Phase eq_refl Sp ltac:(lia) ltac:(lia) U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_introl eq_refl)).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_introl eq_refl))).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_intror(or_intror eq_refl)))).
+ rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
exact(qbb_data o last _ ev rec eq_refl (high_keys_banks o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.

Lemma alive_safe:directly_safe(function_body guestFn_is_account_alive).
Proof. unfold directly_safe,local_global_check;intros k I;cbn[arena_fields map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma alive_complete:complete_pairs(function_body guestFn_is_account_alive)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma is_account_alive_inv_light input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory) ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
mapped start' ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
(forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
reached QG.entry_call start(function_body guestFn_is_account_alive)(set_locals ls(dec_clock x)) /\lower<=clock z /\
ga_rt(set_locals ls(dec_clock x))) ->
preserves_invocation root start'(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re & Low & (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct(executing_scratch_ptr _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(is_account_alive_light input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma alive_inv_anch input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(rjbL o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "is_account_alive")args p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->
reached QG.entry_call start(function_body guestFn_is_account_alive)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(cut_invocation_anchor a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' & Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' & _ & Look' & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(is_account_alive_inv_light input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS
x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz & Pz).
exact(conj Bz(conj Pz(arenas_after input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)alive_safe alive_complete Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End Qbod.

Module QaKe.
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
Import QkH Qdu QbP QaA QT QU Qpy Qaq Q33 Qajv QKU Qbu Qak QakC Qanm QuN Qs5 QQ QcP QbO Qaaf QGz Qcy Qab Qai Qaf Qan QHY QJ Qg2 Qac Qbx QfB Qpa Qaa QaH QN QpO Qmk Qke QG QaJ Qao Q5I Q6P.

Import Qbod Qagr QwW QaoL Qom QaT Qa7 QlY Qa4 Qbt.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition direct_seed root (h:S) f (Seed:S->Prop):=
forall site args x p ls rt,calls_here site f args ->lreach root h site x ->
QJ.entry_call x f args p ls rt ->Seed(set_locals ls(dec_clock x)).


Lemma direct_get_account input ctxt s0 k lower (a u h o:S) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
direct_seed (before_mark mark body) h(strlit "get_account") readable_rt ->
preserves_lexical_invocation(before_mark mark body)h(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct(executing_scratch_ptr _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(readable_account_light input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QaKe.

Module QaqC.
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
Import QT QaW Q33 QKU QQ QeT QaFC QgK Qaf QJ Qey Q7S QN Qao.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation nonce_body:=(function_body guestFn_increment_nonce).

Example nonce_keys_check:
List.forallb(fun k=>call_global_check k(enabled(checked_keys k))nonce_copy_tail)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Example nonce_evm_check:evm_free evm_quiet_fn nonce_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma nonce_keys_keep {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->evaluate(nonce_body,s)=(Some(panSem.Return v),t) ->
forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Sp Run k In.
assert(Shape:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail)by reflexivity.
rewrite Shape in Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 M)Fn Lookup)as ->.
rewrite(f_equal globals Frame:globals t=globals last).
pose proof nonce_keys_check as All;rewrite List.forallb_forall in All.
rewrite(full_globals_sound _ _ (@checked_keys_sound F k) nonce_copy_tail (All k In) _ _ _ (path_code _ _ (proj1 M) _ _ Post) Tail).
change(FLOOKUP(globals mid)k=FLOOKUP(globals s)k).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]].
all:try solve[apply(get_account_frame_keys (set_locals ls(dec_clock s)) mid _ (proj1 M)Get);auto 5].
change(scratch_value sp(globals s))in Sp.
unfold scratch_value,scratch_key in Sp;rewrite Sp;exact(get_account_returns_scratch (set_locals ls(dec_clock s)) mid sp value M Sp Get).
Qed.
End QaqC.

Module Qa3m.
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
Import QaBD Qha QiY QU Qap QcZo QcZn QcZp QcC QT QbRz QaKe QaqC Qav QaT Qaq Qak QakC QaE Qe6 Qom QuN QwW QQ QcP QeT QaFC Qab Qagr Qai Qan QJ Qg2 Qac QlY Qaa QaH QN QpO Qa7 QG Qaz Qad Qao.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation nonce_body:=(function_body guestFn_increment_nonce).

Definition nonce_writes(s:S):=
forall en,reached nonce_body s(function_body guestFn_modify_state_commit)en ->
exists bs pl rows n bo arr tx log builder msg fence first,
nonce_layout en (fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first)log.

Definition indexed_nonce_entry(s:S):=
exists bs pl rows n bo arr tx log builder msg fence first addr,
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
has_word s(strlit "addr")addr /\readable_key bs tx msg fence first s addr /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n sponge_frontier<=w2n bs.

Definition nonce_commits(s:S):=nonce_writes s \/indexed_nonce_entry s.
Definition nonce_seed(s:S):=(readable_rt s /\nonce_writes s) \/indexed_nonce_entry s.

Theorem nonce_light input ctxt s0 k(d s t o:S) ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d nonce_body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
frame_record ev ->w2n rec+104<=w2n ev ->nonce_seed s ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros D start Site Rd U P Run Low Fr Gap Seed I.
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Visit.
destruct Seed as[Seed|Indexed].
2:{ destruct Indexed as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & Tables & Addr & Key & J & Floor).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(executing_scratch_ptr s ev rec(proj1(proj1 I)))as(sp & Sp & Bound & Cap).
destruct(indexed_nonce_high input ctxt s0 k d s t key lower bs pl rows n bo arr tx log builder msg fence first ret sp
D Site Rd U P Ms Tables Addr Key J Sp Floor Run Low)as(_ & High).
refine(high_keys_banks o s t ev rec Fr Gap (nonce_keys_keep s t sp ret Ms Sp Run) _ (proj1 I)(proj2 I)).
intros a Hi;exact(High a ltac:(lia) ltac:(lia)). }
destruct Seed as((bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Phase & Addr) & Sites).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(Qav.declaration_base _ _ _ D)as Base.
pose proof(initialized_nonce_heap start s Map Base Visit)as Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(executing_scratch_ptr s ev rec(proj1(proj1 I)))as(sp & Sp & Floor & Cap).
refine(high_keys_banks o s t ev rec Fr Gap (nonce_keys_keep s t sp ret Ms Sp Run) _ (proj1 I)(proj2 I)).
set(H:=fun x:S=>forall a,w2n rec<=w2n a ->memory x a=memory s a).
refine(returning_increment_nonce_entry s t ret (fun x=>H x /\heap_in_range x) H Ms
(conj(fun a _=>eq_refl)Init) _ _ _ _ _ _ Run).
- intros u v E A;change(H(state_frame v) /\heap_in_range(state_frame v));rewrite E;exact A.
- intros u v E A;change(H(state_frame v));rewrite E;exact A.
- intros en last v At Frame Arg (Old & Heap) Get.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Time.
split.
+ intros a Hi;rewrite <-(Old a Hi).
exact(readable_account_high input ctxt s0 k en last v a sp lower bs pl rows n bo arr tx log builder msg fence first
D Root (runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Frame RM)key
(readable_frame true s en tx key Frame Phase)(Arg key Addr)
ltac:(rewrite(f_equal globals Frame:globals en=globals s);exact Sp) ltac:(lia) ltac:(lia) U P Get ltac:(lia)).
+ exact(heap_run_post QG.entry_call start 0 (proj1 Map)Base
(source_release_marks start Map Base)(function_body guestFn_get_account,en)Root eq_refl _ _ Get
Logic.I (N.le_0_l _)Heap).
- intros pre At (_ & hp & Ptr & _ & Hi & Al);exists hp;exact(conj Ptr(conj Al Hi)).
- intros pre updated hp next At (Old & h & Ptr & Lo & _) [Before After Al Span _ _ _ _ _] Keys Keep.
split.
+ intros a Hi;rewrite(Keep a ltac:(lia));exact(Old a Hi).
+ unfold heap_ptr_at in Before;rewrite Ptr in Before;injection Before as <-.
exists next;split;[exact After|split;[exact(N.le_trans _ _ _ Lo(proj1 Span))|exact(conj(proj2 Span)Al)]].
- intros en last v At Arg (Old & _) Edit a Hi.
destruct(Sites en At)as(b & p & r & count & out & ar & tr & l & bu & m & f & fst & Layout).
rewrite <-(Old a Hi).
exact(nonce_commit_high input ctxt s0 k en last b p r count out ar tr l bu m f fst v a D Map
(reached_trans _ _ _ _ _ _ Visit At)Layout ltac:(lia) Edit).
Qed.

Lemma direct_increment_nonce input ctxt s0 k lower (a u h o:S) ev rec body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "increment_nonce")args ->
direct_seed (body) h(strlit "increment_nonce") nonce_seed ->
preserves_lexical_invocation(body)h(qbb o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rd At)(call_site_child x site _ args p ls rt Here Enter))as Rp.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Rp DRun Body)as Bound.
assert(Low:lower<=clock z)by lia.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(nonce_light input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(qbb_data o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl).
Qed.
End Qa3m.

Module QbbT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa4p Qb4y QkE QY QT QU QaZ Qaf QJ Qac Qaa QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition prelude_invocation(s:S)ca body (u v:S):Prop:=
reached child_prelude s body u /\has_word u(strlit "addr")ca /\
exists ret,evaluate(body,u)=(Some(panSem.Return ret),v).

Definition prelude_trace (s:S) ca z:Prop:=
exists a b c d e f,
state_frame a=state_frame s /\prelude_invocation s ca (function_body guestFn_destroy_storage)a b /\
state_frame c=state_frame b /\prelude_invocation s ca (function_body guestFn_mark_account_created)c d /\
state_frame e=state_frame d /\prelude_invocation s ca (function_body guestFn_increment_nonce)e f /\
state_frame z=state_frame f.

Theorem prelude_trace_run(s z:S)m ca:
code s=guest_table ->has_word s(strlit "cm")m ->has_word s(strlit "kind")(n2w 2) ->
gas_cell s m 32=panSem.Word ca ->evaluate(child_prelude,s)=(None,z) ->
prelude_trace s ca z.
Proof.
intros C M K Cell Prefix.
assert(Site:reached child_prelude s create_init s).
{ eapply reached_child;[apply reached_root|].
unfold child_prelude;cbn[function_body guestFn_start_child body].
lazymatch goal with |-child_run(If ?g ?a ?b)_ _ _ =>
exact(branch_run g a b s (n2w 1) ltac:(cbn[eval];rewrite K;reflexivity)) end. }
rewrite evaluate_eqn in Prefix;cbn[child_prelude function_body guestFn_start_child body evaluate_body eval]in Prefix.
rewrite K in Prefix.
destruct(creation_target s z m ca C M Cell Prefix)as(x & fin & At & Eq & Target & Writes & Out).
pose proof(reached_trans _ _ _ _ _ _ Site At)as W.
destruct(seq_done _ _ _ _ Writes)as(y & Delete & More).
destruct(seq_done _ _ _ _ More)as(w & Mark & Nonce).
pose proof(reached_child _ _ _ _ _ _ W (seq_right_run _ _ _ _ Delete))as Y.
pose proof(reached_child _ _ _ _ _ _ Y (seq_right_run _ _ _ _ Mark))as N.
destruct(target_callee x y (strlit "destroy_storage")(strlit "addr")(function_body guestFn_destroy_storage)ca
(path_code _ _ C _ _ W) ltac:(vm_compute;reflexivity) Target Delete)as(a & b & v & P & A & Addr & Del & B & Ty).
destruct(target_callee y w (strlit "mark_account_created")(strlit "addr")(function_body guestFn_mark_account_created)ca
(path_code _ _ C _ _ Y) ltac:(vm_compute;reflexivity) Ty Mark)as(c & d & v' & Q & D & Adr & Mk & E & Tw).
destruct(target_callee w fin (strlit "increment_nonce")(strlit "addr")(function_body guestFn_increment_nonce)ca
(path_code _ _ C _ _ N) ltac:(vm_compute;reflexivity) Tw Nonce)as(e & f & v'' & R & F & Arg & Inc & G & _).
exists a,b,c,d,e,f.
refine(conj(eq_trans A Eq)(conj _(conj(eq_trans D B)(conj _(conj(eq_trans F E)(conj _(eq_trans Out G))))))).
- split;[eapply reached_trans;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply reached_trans;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- split;[exact(reached_trans _ _ _ _ _ _ N R)|split;[exact Arg|now exists v'']].
Qed.
End QbbT.

Module QbAT.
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
Import QyW QlS Qti QY QT Qkz Qav QaT QZ Qaq Qbu Qak Qom Qs5 QQ QeT Qat Qab Qai QfH Qan QJ QlY Qaa QN QpO Qa7 QG QgD Qqg.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma direct_child_message input ctxt s0 k lower (a u h o:S) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "child_message")args ->
preserves_lexical_invocation(before_mark mark body)h(qbb o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(reached_exit_clock _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(cm_call_arenas start a frame_dispatch_call lower site' x args Map
(Qav.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(child_entry_arguments(dec_clock x)vs p ls rt Look)as(-> & gas & bank & Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Order & _).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(q & Q & _ & Cap).
rewrite Sp in Q;injection Q as <-.
destruct(child_message_globals(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m & -> & Lo & Hi & Gm).
destruct(constructed_child_message_footprint(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
split.
- refine(light_scratch_keep x z o ev rec fp sp m Fe Gap Ga Fp Sp Lo ltac:(lia) Cap Gm _ (proj1 Ix)).
intros addr A;apply Outside;unfold outside_allocation;lia.
- apply(buffer_fields_transfer x z ev);[| |exact(proj2 Ix)].
+ change(globals z=globals x |+ (strlit "scratch_ptr",ValWord m))in Gm.
rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+ intros i I;unfold buffer_offset in I;unfold gas_cell;apply Outside;unfold outside_allocation;right.
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbAT.

Module QbtC.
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
Import QbiY QY QT Qo5 QU QZ Qaq QaC Qb5 QTM QbC Qao7 Qom QuN QQ Qnb Qab Q6K Qan Qbt Qag QjC Qtr QN Qao Qau Qa8.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Definition qroom {F}(o:state 64 F) ev rec (x:state 64 F):=qbb o ev rec x /\parent_push_fits x ev.

Lemma qroom_data {F}(o x z:state 64 F) ev rec:
memory_globals z=memory_globals x ->qroom o ev rec x ->qroom o ev rec z.
Proof.
intros D (Ix & Fit);split;[exact(qbb_data o x z ev rec D Ix)|].
refine(fits_fields x z ev Fit _);intros;unfold gas_cell;now rewrite(f_equal fst D:memory z=memory x).
Qed.

Lemma charge_inv_room {F} root(start o:state 64 F) ev rec site args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "charge_state_gas")args ->
preserves_invocation root start(qroom o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At (Ix & Fit) Enter Body Fl.
split;[exact(charge_inv_q root start o ev rec site args M Fe Gap Here x p ls rt r z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx & _) & _).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(slot3_kp(set_locals ls(dec_clock x))z ev _ state_charge_leaves r(proj1 Mx)Ev Fe
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
refine(fits_fields x z ev Fit _).
intros i [-> | ->];apply Kp;right;right;[exists 16|exists 232];cbn;tauto.
Qed.

Lemma retclear_room {F}(x z o:state 64 F) ev rec r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->qroom o ev rec x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->launch_flow r ->
qroom o ev rec z.
Proof.
intros Mx Fe Gap (Ix & Fit) Run Flow.
split;[exact(retclear_light_r x z o ev rec r Mx Fe Gap Ix Run Flow)|].
destruct Ix as((Sx & Ox) & Bx).
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@avoids_evm_error F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qau.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(ordinary_call_exit _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
refine(fits_fields x (set_locals(locals x)u) ev Fit _).
intros i I;apply Keep;intros j J Eq;apply offset_equal in Eq;
change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia.
Qed.

Lemma store_room {F}(x z o:state 64 F) ev rec a e r:
slot_write[64;72;184]a e=true ->frame_record ev ->w2n rec+104<=w2n ev ->
qroom o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->launch_flow r ->qroom o ev rec z.
Proof.
intros Sq Fe Gap (Ix & Fit) Run Flow.
split;[exact(store_light_q x z o ev rec a e r Sq Fe Gap Ix Run Flow)|].
pose proof Ix as((Sx & _) & _);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
refine(fits_fields x z ev Fit _).
intros j J;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro Eq.
apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in In;intuition lia.
Qed.
End QbtC.

Module QaEt.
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
Import Qb6 Qjr QT Qm6 QaoL QaKe QbAT QaqC Qa3m QUL QaT Qaq Qbu Qak QIN Qom QuN QwW QQ QeT Qab Qai Qan QJ QlY Qaa QN Qa7 QG QYm Qao.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).
Definition tail_effect f:=create_inc f ||bool_decide(f=strlit "child_message").
Example tail_covered:create_checked tail_effect prefix=true.
Proof. vm_compute;reflexivity. Qed.

Lemma tail_increment_nonce input ctxt s0 k lower (a u h o:S) ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest2 h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "increment_nonce")args ->
direct_seed prefix h(strlit "increment_nonce") nonce_seed ->
preserves_lexical_invocation prefix h(qbb o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u h x z sc_mark gc_rest2 site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(nonce_light input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(qbb_data o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl).
Qed.

Import Qdm.
Definition tail_active (h:S):=exists ev rec,executing_stack_state h ev rec.
Definition tail_sites(o:S) ev rec (h:S):=
direct_seed prefix h(strlit "increment_nonce")nonce_seed /\
forall w last ex,tail_active h ->reached gc_rest2 h sc_call w ->qbb o ev rec w ->
evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.

Lemma tail_throw_light input ctxt s0 k lower (a u h last o:S) ev rec ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest2 h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->tail_sites o ev rec h ->qbb o ev rec h ->
evaluate(gc_rest2,h)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap (Seed & Launch) I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
assert(W:direct_gc o ev rec prefix h tail_effect).
{ intros site f args Name Here;unfold tail_effect,create_inc in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(tail_increment_nonce input ctxt s0 k lower a u h o ev rec site args D U P Root Rd DRun Cut M Fe Gap Here Seed).
- exact(direct_child_message input ctxt s0 k lower a u h o ev rec sc_mark gc_rest2 site args D U P Root Rd DRun Cut Fe Gap Here). }
destruct(throwing_prefix_path _ _ _ sc_cut gc_rest2 h h last _ ex(reached_root gc_rest2 h)Run)as[Pre|(w & lst & Path & Site & Bind)].
{ exact(gc_direct_keep h last o ev rec _ _ tail_effect tail_covered M Fe Gap W I Pre eq_refl). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(gc_direct_keep h pre o ev rec _ None tail_effect tail_covered M Fe Gap W I Exec Logic.I)as Ipre.
pose proof(qbb_data o pre w ev rec(eq_sym Data)Ipre)as Iw.
destruct(seq_split _ _ _ _ _ Bind)as[(m & Sc & Ret)|(_ & Sc)].
- exfalso;rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;discriminate Ret.
- exact(qbb_frame o lst last ev rec Exit(Launch w lst ex (ex_intro _ ev(ex_intro _ rec(proj1(proj1 I))))(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Iw Sc)).
Qed.
End QaEt.

Module Qb5Y.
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
Import QkH Qpu QaJv Qas QT QU QaEo Qap Qaq Qak Qi5 Qom QuN QZV QQ QcP Qa6 Qab Qai QJ QhL Qg2 Qaa QaPM QaH QN QpO QG Qao Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Theorem ext_read_above_record input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n rec<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr Above.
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
pose proof(qbb_frame o ex en ev rec eq_refl Ix)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(exact(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).

pose proof(get_account_high_k input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In) RMen _ Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia))as Kz.
pose proof(proj1(account_records_effect input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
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
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(runtime_get_code_high en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n heap_limit)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal (@memory 64 _) Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal (@memory 64 _) Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _ => _ end]=>destruct x end;inversion Tail2;subst;
change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.

Theorem ext_read_frame input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr Above.
exact(ext_read_above_record input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr ltac:(lia)).
Qed.
End Qb5Y.

Module Qa2a.
Import QpO.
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
Import QbiY QaJw Qas QY QT QU QRm Qb5Y Qap QZ Qaq Qak Qi5 Qanm QuN QaRU Qa8y Qs5 QZV QQ QcP Qa6 Qab Qai QJ QhL Qg2 Qtr Qaa QaH QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Definition has_room {F}(o:state 64 F) ev rec(x:state 64 F):=rjbL o ev rec x /\parent_push_fits x ev.

Lemma fits_high {F}(x z:state 64 F) ev:
frame_record ev ->parent_push_fits x ev ->
(forall a,w2n ev<=w2n a ->memory z a=memory x a) ->parent_push_fits z ev.
Proof.
intros (L & H & _) Fit K.
change scratchEnd with 2965299200 in H.
apply(fits_fields x z ev Fit);intros i I;unfold gas_cell;apply K.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem price_above_record input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(cost_program)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(cost_program,ex)=(Some(panSem.Return v),ef) ->
forall q,w2n rec<=w2n q ->memory ef q=memory ex q.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run q Above.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

refine(proj2(price_suffix ex ef v (fun y=>rjbL o ev rec y /\memory y q=memory ex q) Mx Run _
(fun x X=>proj2(proj2(proj1 X))) _ _)).
{ intros x y E _ _ (Bx & Fx);split;[exact(rjbL_data o x y ev rec E Bx)|].
now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step (Bx & Fx);split;[exact(fresh_light x y o ev rec Fe Gap Step Bx)|].
destruct Step as(hp & stop & HF & G & Hi).
rewrite <-Fx;apply Hi.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Bx)))as(sp & _ & Lo & Bound);lia. }
intros b ls rt val z Enter Body.
pose proof Enter as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(In:reached cost_program ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qaa.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(light_ext_code input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge Fe Gap (qbb_data o ex en ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))
(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(read_indexes_state_frame ex en _ _ eq_refl Idx)Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W & Buf).
split.
2:{
exact(ext_read_above_record input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge Fe Gap (qbb_data o ex en ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))
(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(read_indexes_state_frame ex en _ _ eq_refl Idx)Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)Body q Above). }
exact(conj W(conj Buf(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.

Theorem price_room input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(cost_program)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(cost_program,ex)=(Some(panSem.Return v),ef) ->
parent_push_fits ex ev ->parent_push_fits ef ev.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run Fits.
apply(fits_high ex ef ev Fe Fits).
intros q Above.
exact(price_above_record input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run q ltac:(lia)).
Qed.
End Qa2a.

Module QbS2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaq QZ Qtr QY Qa2a Qom QuN Qag QbtC.
Import Parameters SourceSemantics.
Open Scope N_scope.

 
Definition parent_watch {F}(origin:option(state 64 F))(x:state 64 F) ev:=
match origin with
|None=>parent_push_fits x ev
|Some s=>gas_cell x ev 112=gas_cell s ev 112
end.

Definition watched_bank {F}(origin:option(state 64 F))(o:state 64 F) ev rec x:=
qbb o ev rec x /\parent_watch origin x ev.

Lemma watched_high {F} origin (x z:state 64 F) ev:
frame_record ev ->parent_watch origin x ev ->
(forall a,w2n ev<=w2n a ->memory z a=memory x a) ->parent_watch origin z ev.
Proof.
destruct origin as[s|];[|exact(fits_high x z ev)].
intros(_ & Roof & _) Eq Keep;change scratchEnd with 2965299200 in Roof.
unfold parent_watch,gas_cell in *;rewrite Keep;[exact Eq|].
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma watched_data {F} origin(o x z:state 64 F) ev rec:
memory_globals z=memory_globals x ->watched_bank origin o ev rec x ->watched_bank origin o ev rec z.
Proof.
intros E (B & Watch);split;[exact(qbb_data o x z ev rec E B)|].
destruct origin.
- unfold parent_watch,gas_cell in *;rewrite(f_equal fst E:memory z=memory x);exact Watch.
- exact(proj2(qroom_data o x z ev rec E(conj B Watch))).
Qed.
End QbS2.

Module QceP.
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
Import QyW QcC QlS Qti QT Qm6 QcZo QaKe QaBD QbAT QaqC QcZp Qa3m QbtC QUL QaEt Qkz Qav QaT Qaq Qbu Qak Qe6 Qom QuN QwW QQ QcP QeT Qat QaFC Qab Qagr Qai Qa2a QfH Qan QJ Qg2 Qac QlY Qtr Qaa QN QpO Qa7 QG Qad Qao Qqg.
Import QbS2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation nonce_body:=(function_body guestFn_increment_nonce).

Theorem nonce_room saved input ctxt s0 k(d s t o:S) ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d nonce_body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
frame_record ev ->w2n rec+104<=w2n ev ->nonce_seed s ->qbb o ev rec s ->parent_watch saved s ev ->parent_watch saved t ev.
Proof.
intros D start Site Rd U P Run Low Fr Gap Seed I Fits.
apply(watched_high saved s t ev Fr Fits);intros cell Above.
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Visit.
destruct Seed as[Seed|Indexed].
2:{ destruct Indexed as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & Tables & Addr & Key & J & Floor).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(executing_scratch_ptr s ev rec(proj1(proj1 I)))as(sp & Sp & Bound & Cap).
destruct(indexed_nonce_high input ctxt s0 k d s t key lower bs pl rows n bo arr tx log builder msg fence first ret sp
D Site Rd U P Ms Tables Addr Key J Sp Floor Run Low)as(_ & High).
exact(High cell ltac:(lia) ltac:(lia)). }
destruct Seed as((bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Phase & Addr) & Sites).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(Qav.declaration_base _ _ _ D)as Base.
pose proof(initialized_nonce_heap start s Map Base Visit)as Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(executing_scratch_ptr s ev rec(proj1(proj1 I)))as(sp & Sp & Floor & Cap).

set(H:=fun x:S=>forall a,w2n rec<=w2n a ->memory x a=memory s a).
enough(Final: H t)by exact(Final cell ltac:(lia)).
refine(returning_increment_nonce_entry s t ret (fun x=>H x /\heap_in_range x) H Ms
(conj(fun a _=>eq_refl)Init) _ _ _ _ _ _ Run).
- intros u v E A;change(H(state_frame v) /\heap_in_range(state_frame v));rewrite E;exact A.
- intros u v E A;change(H(state_frame v));rewrite E;exact A.
- intros en last v At Frame Arg (Old & Heap) Get.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Time.
split.
+ intros a Hi;rewrite <-(Old a Hi).
exact(readable_account_high input ctxt s0 k en last v a sp lower bs pl rows n bo arr tx log builder msg fence first
D Root (runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Frame RM)key
(readable_frame true s en tx key Frame Phase)(Arg key Addr)
ltac:(rewrite(f_equal globals Frame:globals en=globals s);exact Sp) ltac:(lia) ltac:(lia) U P Get ltac:(lia)).
+ exact(heap_run_post QG.entry_call start 0 (proj1 Map)Base
(source_release_marks start Map Base)(function_body guestFn_get_account,en)Root eq_refl _ _ Get
Logic.I (N.le_0_l _)Heap).
- intros pre At (_ & hp & Ptr & _ & Hi & Al);exists hp;exact(conj Ptr(conj Al Hi)).
- intros pre updated hp next At (Old & h & Ptr & Lo & _) [Before After Al Span _ _ _ _ _] Keys Keep.
split.
+ intros a Hi;rewrite(Keep a ltac:(lia));exact(Old a Hi).
+ unfold heap_ptr_at in Before;rewrite Ptr in Before;injection Before as <-.
exists next;split;[exact After|split;[exact(N.le_trans _ _ _ Lo(proj1 Span))|exact(conj(proj2 Span)Al)]].
- intros en last v At Arg (Old & _) Edit a Hi.
destruct(Sites en At)as(b & p & r & count & out & ar & tr & l & bu & m & f & fst & Layout).
rewrite <-(Old a Hi).
exact(nonce_commit_high input ctxt s0 k en last b p r count out ar tr l bu m f fst v a D Map
(reached_trans _ _ _ _ _ _ Visit At)Layout ltac:(lia) Edit).
Qed.

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).
Lemma tail_nonce_room saved input ctxt s0 k lower (a u h o:S) ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest2 h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "increment_nonce")args ->
direct_seed prefix h(strlit "increment_nonce") nonce_seed ->
preserves_lexical_invocation prefix h(watched_bank saved o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route (Ix & Fits) Enter Body Fl.
split;[exact(tail_increment_nonce input ctxt s0 k lower a u h o ev rec site args D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u h x z sc_mark gc_rest2 site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(nonce_room saved input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(qbb_data o x _ ev rec eq_refl Ix) Fits).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl).
Qed.

Lemma room_child_message saved input ctxt s0 k lower (a u h o:S) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "child_message")args ->
preserves_lexical_invocation(before_mark mark body)h(watched_bank saved o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route (Ix & Fits) Enter Body Fl.
split;[exact(direct_child_message input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)|].
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(reached_exit_clock _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(cm_call_arenas start a frame_dispatch_call lower site' x args Map
(Qav.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(child_entry_arguments(dec_clock x)vs p ls rt Look)as(-> & gas & bank & Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Order & _).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(q & Q & _ & Cap).
rewrite Sp in Q;injection Q as <-.
destruct(child_message_globals(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m & -> & Lo & Hi & Gm).
destruct(constructed_child_message_footprint(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
apply(watched_high saved x z ev Fe Fits);intros addr A;apply Outside;unfold outside_allocation;lia.
Qed.
End QceP.

Module QaaD.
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
Import Qjw QUj Qayh Qc1 QaDa QfE QkE QY QU QbbS Qa3m QbbT Qap QaT Qaq QakC Qom QuN QQ QcP Qab Qai QJ Qac Qag Qaa QN QpO Qha QG Qae.
Import QceP QbS2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition prelude_indexed(s:S):=
exists bs pl rows n bo arr tx log builder msg fence first m ca,
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n sponge_frontier<=w2n bs /\
has_word s(strlit "cm")m /\has_word s(strlit "kind")(n2w 2) /\
gas_cell s m 32=panSem.Word ca /\created_key s bs tx msg fence first ca.

Lemma prelude_frame_tables (x y:S) bs pl rows n bo arr tx log builder msg fence first ca:
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>created_key u bs tx msg fence first ca in
state_frame y=state_frame x ->Tables x ->Key x ->Tables y /\Key y.
Proof.
intros Tables Key Eq Tbl K;split.
- exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(created_key_keep x y bs tx msg fence first ca(preserve_reservations_frame x y _ _ _ _ _ Eq)K).
Qed.

Theorem indexed_prelude_parent input ctxt s0 k lower (d u s z o:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped s ->prelude_indexed s ->qbb o ev rec s ->
evaluate(child_prelude,s)=(None,z) ->qbb o ev rec z /\gas_cell z ev 112=gas_cell s ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M
(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & m & ca & T & J & Floor & Cm & Kind & Cell & K) I Pre.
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
as(Tb & Kb & _ & High & _).
destruct(prelude_frame_tables b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc & Kc).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & _).
pose proof(created_key_keep c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(prelude_frame_tables v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te & Ke).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
assert(Seed:nonce_seed e).
{ right.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
exact(conj Te(conj Arg(conj(or_intror Ke)(conj(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re
(proj1 journal_globals_fixed))Jd) Floor)))). }
destruct(executing_scratch_ptr s ev rec(proj1(proj1 I)))as(sp & _ & Bound & Cap).
assert(Preserve:forall x,w2n rec<=w2n x ->memory e x=memory s x).
{ intros x H;change(w2n heap_limit)with scratchStart in Hi;rewrite(f_equal memory E:memory e=memory v),Hi,(f_equal memory B:memory c=memory b),
High,(f_equal memory A:memory a=memory s);[reflexivity|lia|lia]. }
assert(Ie:qbb o ev rec e).
{ refine(high_keys_banks o s e ev rec Fe Gap _ Preserve (proj1 I)(proj2 I)).
+ intros key In.
rewrite(f_equal globals E:globals e=globals v),
(creation_writer_keys c v guestFn_mark_account_created rv (proj1 Mc) (or_intror(or_introl eq_refl)) Mark key In),
(f_equal globals B:globals c=globals b),
(creation_writer_keys a b guestFn_destroy_storage ret (proj1 Ma) (or_introl eq_refl) Del key In),
(f_equal globals A:globals a=globals s);reflexivity.
}
split.
- exact(qbb_frame o f z ev rec F(nonce_light input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia) Fe Gap Seed Ie)).
- rewrite(f_equal (fun state=>gas_cell state ev 112) F:gas_cell z ev 112=gas_cell f ev 112).
refine(nonce_room (Some s) input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia) Fe Gap Seed Ie _).
refine(watched_high (Some s) s e ev Fe eq_refl _).
intros x H;apply Preserve;lia.
Qed.
End QaaD.

Module Qb5Z.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q8M QkE QT QU Qh7 QJ Qac QN QxS Qaci Qau Qcu.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QVi QeT QBP QUL Qag QQ Qaa.

Lemma child_exception_prefix(s t:S) err:
code s=guest_table ->evaluate(function_body guestFn_start_child,s)=(Some(Exception evm_tag err),t) ->
exists z,reached(function_body guestFn_start_child)s child_prelude(ordinary_entry s) /\
evaluate(child_prelude,ordinary_entry s)=(None,z) /\memory_globals t=memory_globals z.
Proof.
intros C Run;rewrite start_child_exn_shape in Run|-*.
destruct(finished_decl true _ _ _ _ _ _ err Run)as(v & u & [= <-] & B & ->).
lazymatch type of B with evaluate(?q,_) = _ =>change(evaluate(q,ordinary_entry s)=(Some(Exception evm_tag err),u))in B end.
destruct(quiet_before_throw child_prelude _ (ordinary_entry s) u err C ltac:(vm_compute;reflexivity) B)as(z & Pre & Tail).
exists z;split.
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
split;[exact Pre|].
destruct(seq_cases _ _ _ _ _ Tail)as[(r & _ & Guard)|(v & Guard & Rest)].
- destruct(guard_effect _ _ _ _ _ _ Guard)as(M & G);exact(f_equal2 pair M G).
- exfalso;pose proof(evaluate_code_invariant _ _ _ _ Guard)as Cv.
rewrite(evaluate_code_invariant _ _ _ _ Pre)in Cv;change(code v=code s)in Cv;rewrite C in Cv.
destruct(quiet_before_throw panLang.Skip _ v u err Cv eq_refl Rest)as(w & Skip & Start).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(quiet_before_throw sc_open _ v u err Cv ltac:(vm_compute;reflexivity) Start)as(y & Open & After).
exact(after_open_quiet y u err (eq_trans(evaluate_code_invariant _ _ _ _ Open) Cv) After).
Qed.
End Qb5Z.

Module QaFX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjw QaKI QkE QY QT QU QaaD Qb5Z QUL Qap QaT Qaq Qak Qom QuN QQ QeT QVi Qab Qai QJ Qac Qag Qaa QN Qha QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition indexed_start(s:S):=
exists bs pl rows n bo arr tx log builder msg fence first m ca,
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n sponge_frontier<=w2n bs /\
has_word s(strlit "cm")m /\
gas_cell s m 32=panSem.Word ca /\created_key s bs tx msg fence first ca.

Definition indexed_start_for(s:S) msg:=
exists bs pl rows n bo arr tx log builder fence first m ca,
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n sponge_frontier<=w2n bs /\
has_word s(strlit "cm")m /\
gas_cell s m 32=panSem.Word ca /\created_key s bs tx msg fence first ca.

Lemma indexed_exception_for msg (s t:S) err:
code s=guest_table ->indexed_start_for s msg ->evaluate(sc_call,s)=(Some(Exception evm_tag err),t) ->
exists en z,(indexed_start_for en msg /\has_word en(strlit "kind")(n2w 2) /\
FLOOKUP(locals en)(strlit "cm")=FLOOKUP(locals s)(strlit "cm")) /\reached sc_call s child_prelude en /\state_frame en=state_frame s /\
evaluate(child_prelude,en)=(None,z) /\memory_globals t=memory_globals z.
Proof.
intros C (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & m & ca & T & J & Floor & Cm & Cell & K) Run;unfold sc_call in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,_))as[[r|]last]eqn:Body;[destruct r|];try discriminate Run.
1: destruct(negb _)in Run;discriminate Run.
injection Run as -> -> <-.
assert(At:reached sc_call s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|apply called_run with (rt:=rt)];exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Tick]]. }
change(extra.OPT_MMAP(eval s)QaKI.create_args=Some vs)in A.
cbn[QaKI.create_args extra.OPT_MMAP eval]in A;rewrite Cm in A.
destruct(FLOOKUP(locals s)(strlit "child_mark"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "child_mem_mark"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(function_body guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
destruct(child_exception_prefix (set_locals ls(dec_clock s)) last err C Body)as(z & R & Pre & Data).
exists (ordinary_entry(set_locals ls(dec_clock s))),z.
split.
{ subst ls;split;[|split;[reflexivity|rewrite Cm;reflexivity]];exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca.
lazymatch goal with |-indexed_transfer_tables ?en _ _ _ _ _ _ _ _ _ _ _ _ /\ _ =>destruct(prelude_frame_tables s en bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts & Ks) end.
exact(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell Ks))))). }
exact(conj(reached_trans _ _ _ _ _ _ At R)(conj eq_refl(conj Pre Data))).
Qed.

Lemma indexed_exception_prefix(s t:S) err:
code s=guest_table ->indexed_start s ->evaluate(sc_call,s)=(Some(Exception evm_tag err),t) ->
exists en z,prelude_indexed en /\reached sc_call s child_prelude en /\state_frame en=state_frame s /\
evaluate(child_prelude,en)=(None,z) /\memory_globals t=memory_globals z.
Proof.
intros C (bs & pl & rows & n & bo & arr & tx & log & builder & msg & Seed) Run.
assert(At:indexed_start_for s msg)by(exists bs,pl,rows,n,bo,arr,tx,log,builder;exact Seed).
destruct(indexed_exception_for msg s t err C At Run)as(en & z & ((b & p & rs & ct & out & ar & tr & l & build & fence & first & m & ca & T & J & Floor & Cm & Cell & K) & Kind & _) & Rest).
exists en,z;split;[|exact Rest].
exists b,p,rs,ct,out,ar,tr,l,build,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))).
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
Lemma indexed_start_throw_parent input ctxt s0 k lower (a u w last o:S) ev rec ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->
indexed_start w ->qbb o ev rec w ->
evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last /\gas_cell last ev 112=gas_cell w ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(indexed_exception_prefix w last ex(proj1 Mw)Seed Run)as(s & z & Ready & At & Frame & Pre & Data).
destruct(indexed_prelude_parent input ctxt s0 k lower a u s z o ev rec D U P Root
(reached_trans _ _ _ _ _ _ Rd At) DRun Cut Fe Gap (path_mapped _ _ _ _ Mw At)
Ready (qbb_frame o w s ev rec Frame I) Pre)as(Q & Slot).
split;[exact(qbb_data o z last ev rec Data Q)|].
unfold gas_cell in Slot|-*;rewrite(f_equal fst Data:memory last=memory z),Slot,(f_equal memory Frame:memory s=memory w);reflexivity.
Qed.

Lemma indexed_start_throw input ctxt s0 k lower (a u w last o:S) ev rec ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->
indexed_start w ->qbb o ev rec w ->
evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
exact(proj1(indexed_start_throw_parent input ctxt s0 k lower a u w last o ev rec ex
D U P Root Rd DRun Cut Fe Gap Seed I Run)).
Qed.
End QaFX.

Module QaZq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasY QasB Qasg Qarl Qc4 Qb0 Q9a QeP QT QU QbX Qav QGq Qak Qczo QKq Qdg QQ Qab QJ Qaa QN QG Qaca.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import panLang.
 
Theorem beacon_returned_catalog input ctxt s0 k b t bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start beacon_call_site b ->
evaluate(beacon_call,b)=(None,t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->
has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog b bo arr pl rows n bs cell ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros D start Checked Rb Run Ws Pl Low Cat.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Checked))as[U P].
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
rewrite(proj2 beacon_call_shape)in Run.
destruct(open_system_call2 b t beacon_args (proj1 Mb) Run)as(ls & rv & z & Body & -> & Rs & Entry).
set(sys:=set_locals ls(dec_clock b))in *.
assert(Site:reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply reached_trans;[|exact Rs].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Rb Site)as Root.
destruct(initialized_beacon_witness_catalog input ctxt s0 k b sys D Rb Site U P)
as(_ & _ & _ & _ & _ & _ & ws & Wh & _ & Sw & _).
rewrite Ws in Wh;injection Wh as <-.
destruct(block_entry_word start b 0 M (declaration_base _ _ _ D) U P Rb (N.le_0_l _))as(before & Rbefore & ToB & BeB & _).
destruct(environment_locations_cut input ctxt s0 k 0 D U P before Rbefore (N.le_0_l _))as(be & hp & Be & _).
rewrite Be in BeB.
pose proof(beacon_env_room input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb (N.le_0_l _) Cat BeB)as Room.
pose proof(beacon_env_band beacon_args sys input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb (N.le_0_l _) Cat BeB Entry Root)as Band.
destruct(beacon_join_from_storage input ctxt s0 k b sys z 0 bs pl rows n bo arr cell (be+n2w 32)%w rv
D Rb Pl Entry Root U P (N.le_0_l _) Body Cat Sw Low Band Room
(fun j=>beacon_journal_band beacon_args sys j input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb (N.le_0_l _) Cat BeB Entry Root))
as(Early & Join & _).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(prior_withdrawal_catalog_frame b sys bo arr pl rows n bs cell Mb eq_refl Cat)as C.
destruct(joined_system_return input ctxt s0 k b sys z rv 0 bs pl rows n bo arr cell D Rb Pl Root Body (N.le_0_l _) U P Low Early Join C)as(Final & _).
exact(prior_withdrawal_catalog_frame z (set_locals(locals b)z) bo arr pl rows n bs cell
(mapped_preserved _ _ _ _ Body Ms) eq_refl Final).
Qed.
End QaZq.

Module Qbhd.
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
Import Qbl QE8 Qjw Qc1 QbIw QRz QT QU Qap Qak Qi5 QNH QQ QcP QbO Qab Qai QJ Qac Qaa QN QG Qaz.
Import Qa19.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Import alignment.

Theorem created_alive_post input ctxt s0 k(en z:state 64 HostMemory.HostMemory) ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n(block_key_address bs) ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first key ->has_word en(strlit "addr")key ->
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
preserves_reservations en z bs tx msg fence first /\
(forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
Proof.
intros D start At0 U P Run Low Floor Order Ix Created Ka.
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
pose proof(local_resident_indexes input ctxt s0 k x y _ key lower bs pl rows n bo arr tx log builder msg fence first
D Site U P ltac:(lia) Floor Order Index Tx Bl Arg B)as Post.
pose proof(resident_reservations input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D Site U P B ltac:(lia) Floor key Tx Bl Arg (proj1 Index))as Pass.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split;[apply(lookup_indexes_frame last z _ _ _ _ _ _ _ _ _ _ _ _ Ez);exact(lookup_indexes_data y last _ _ _ _ _ _ _ _ _ _ _ _ Post Data Dom Byte)|].
split.
- intros X R.
pose proof(Pass X(preserve_reservations_frame en x _ _ _ _ _ eq_refl X R))as Ry.
exact(preserve_reservations_frame last z _ _ _ _ _ Ez X(owning_data_same y last bs tx msg fence first X Ry Data Dom Byte)).
- intros sp Sp.
rewrite(f_equal globals Ez:globals z=globals last),(f_equal snd Data:globals last=globals y).
exact(get_account_optional_returns_scratch x y sp _ Me Sp B).
Qed.
End Qbhd.

Module Qboe.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QJx Qb7 QT Qah QaV Qbb Qic Qbr Qcc QcO Qaf QJ QhX QN QG QkX Qhc.

Open Scope N_scope.

Local Fixpoint preceding_calls(p:prog 64):list funname:=
if tail_marker p then [] else
match p with
| Seq a b|If _ a b=>preceding_calls a++preceding_calls b
| While _ b|Dec _ _ _ b=>preceding_calls b
| DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b
| Call _ f _=>[f]
| _=>[]
end.

Local Fixpoint preceding_functions fuel seen pending:=
match fuel,pending with
| S k,f::tail=>
if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail
else preceding_functions k(f::seen)(preceding_calls(body_named f)++tail)
| _,_=>seen
end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000 [](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition witness_read_suffix(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.

Local Example witness_after_initialization:
forallb(cut_entry tail_marker witness_read_suffix before_name)(functions guestAst)=true /\
before_cut tail_marker witness_read_suffix before_name QG.entry_call=true /\
before_cut tail_marker witness_read_suffix before_name (function_body guestFn_ws_storage_root_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example nibble_stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque functions keeps_key Qah.entry_ok forallb.

Theorem create_root_nibble input ctxt initial k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start (function_body guestFn_ws_storage_root_of) s ->
allocated_before_block s nibble_key 64.
Proof.
intros D start Visit.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct witness_after_initialization as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q & st & K & Before & After).
pose proof(reached_selected tail_marker _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_nibble input ctxt initial k st D Before)as(bs & ptr & B & P & Fit).
pose proof(path_code _ _ C _ _ Before)as Code.
exists bs,ptr;split;[|split;[|exact Fit]].
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Code
(proj2 block_pointer_after_init)After));exact B.
- rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Code nibble_stable After));exact P.
Qed.
End Qboe.

Module QcpI.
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
Import QbW Qb4n Qa69 QcC QT QaW Qav QagS Qap QdT Qak Qc2 Qe6 QQ Qcc Qab Qai QgK Qaf Qan QJ Qcf Q7S QN QG QadI Qad Qae.

Import Qbc9 Qboe Qa7a QaUP QajL QacQ Qke QaH QakC QKU QuN Qom QpO Qaa Qac Qaq QwW QU QcP Qg2 Qbt QJx.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Theorem deploy_storage_light input ctxt s0 k (s t o:S) ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
frame_record ev ->w2n rec+104<=w2n ev ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
qbb o ev rec s ->qbb o ev rec t.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Ms) Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ exact(qbb_frame o s t ev rec Eq I). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(runtime_msg_state_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(block_read_mark_layout x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(qbb_frame o s x ev rec Ex I)as Ix.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Sp & Floor & Cap).
assert(Iy:qbb o ev rec y).
{ refine(high_keys_banks o x y ev rec Fr Gap _ _ (proj1 Ix)(proj2 Ix)).
- intros name In;apply G;unfold setter_layout_keys,frame_keys in *;cbn[List.map List.In]in In|-*;tauto.
- intros addr Hi;apply(block_read_mark_high x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n heap_limit)with scratchStart;lia. }
pose proof(qbb_frame o y a ev rec Ea Iy)as Ia.
apply(qbb_frame o b t ev rec Et).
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
refine(high_keys_banks o a b ev rec Fr Gap _ _ (proj1 Ia)(proj2 Ia)).
- intros name In;assert(Cases:List.In name root_keys \/name=strlit "scratch_ptr").
{ unfold frame_keys in In;unfold root_keys;cbn[List.map List.In]in In|-*;intuition congruence. }
destruct Cases as[InK| ->].
+ pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(full_globals_sound _ _ (@checked_keys_sound _ name) root_read (All name InK) a b _ (proj1 Ma) Read).
+ rewrite Spa;exact(sr_returns_scratch a b sp q Ma Spa Read).
- intros addr Hi;refine(root_high_cell input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia) Ha Fit Spa ltac:(lia) U P ltac:(lia) Nib _ Read).
change(w2n heap_limit)with scratchStart in Lim;lia.
Qed.
End QcpI.

Module Qb50.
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
Import QbP QKV QaP2 QTO QbDX QQs Qak4 Qcno QrK Qas QT QU Qav Qap Qaq Qak QaE QQ Qa6 Qcy Qab Qai QHY QJ Qag Qey Qaa Qqy QaQ QN QpO Qmk QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qb4l QaH Qg2 Qpa QLr Qdh QuW QcP.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem resident_account_tables input ctxt s0 k (en z:S) ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at en tx 8 20 target ->table_resident_key_at en bs 72 20 target ->
has_word en(strlit "addr")target ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Root U P Time Sponge RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root (function_body guestFn_get_account)en)as Visit.
destruct(reached_optional_return_high input ctxt s0 k en z ret D Root Run)as(args & ls0 & result & y & A0 & L0 & Get0 & HighK).
rewrite get_account_shape in Visit,Run,Root.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).

assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qcy.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
pose proof(proj1(resident_paid_effect input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Root ReadSite) U P Get0 ltac:(lia) Sponge target
(table_resident_key_frame en e _ _ _ _ eq_refl Tk)
(table_resident_key_frame en e _ _ _ _ eq_refl Bk) K
(runtime_msg_state_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)))as Ry.
destruct Ry as(hp & old & fresh & warm & L).
pose proof L as(Ptr & Align & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(empty_fresh start en y (set_var(strlit "a")result(set_locals(locals en)y)) last z _ hp ret
M0 (Qav.declaration_base _ _ _ D) Root Post Ptr Align Lim ltac:(lia) eq_refl Tail Frame HighK)as(stop & Out).
exists stop,old,fresh,warm.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(runtime_lookup_layout_frame y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L
(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out)
(G (strlit "bs") ltac:(discriminate))(G (strlit "ts") ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_).
intros a Cell.
exact(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Sponge
(lookup_layout_above_block y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End Qb50.

Module QaX7.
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
Import QkH Qdu QbP QaA QT QU Qpy Qaq Q33 Qajv QKU Qbu Qak QakC Qanm QuN Qs5 QQ QcP QbO Qaaf QGz Qcy Qab Qai Qaf Qan QHY QJ Qg2 Qac Qbx QfB Qpa Qaa QaH QN QpO Qmk Qke QG QaJ Qao Q5I Q6P.

Import Qbod Qagr QwW QaoL Qom QaT Qa7 QlY Qa4 Qbt.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaKe QcpI Qb50 QaUP QeT Qey QcP Qg2 Qaa Qpa Qap QaH QU QuN.
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.


Definition deploy_seed(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,
w2n sponge_frontier<=w2n bs /\
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first /\
table_resident_key_at en tx 8 20 target /\table_resident_key_at en bs 72 20 target /\
has_word en(strlit "addr")target.

Theorem deploy_light input ctxt s0 k (en z o:S) ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_account_deployable)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->deploy_seed en ->qbb o ev rec en ->qbb o ev rec z.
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
apply(qbb_frame o last z ev rec Frame).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(deploy_storage_light input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Post) U P Tail ltac:(lia) Fr Gap Key
(runtime_msg_state_frame mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(qbb_frame o mid x ev rec eq_refl Im)).
Qed.

Lemma direct_account_deployable input ctxt s0 k lower (a u h o:S) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "account_deployable")args ->
direct_seed (before_mark mark body) h(strlit "account_deployable") deploy_seed ->
preserves_lexical_invocation(before_mark mark body)h(qbb o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(deploy_light input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(qbb_data o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl).
Qed.
End QaX7.

Module Qa8z.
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
Import Qa19 Qiz Qbl QT Qsv QnW QU Qpy QaT Qaq Qajv QKU QnY Qbu Qak QakC Qanm Qom QuN Qs5 QwW QQ QcP QbO Qab Qai Qan QJ Qbt Qaa QPJ QaH QN QamW QpO QG Qao.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.


Import Qbod Qagr QlY Qa7 QaKe QaX7 Qap QaP2 QaQ Qi5 Qpa.
Import alignment.
Theorem is_alive_readable input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_phase true en tx key ->has_word en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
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
exact(qbb_data o last _ ev rec eq_refl (high_keys_banks o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma direct_alive_readable input ctxt s0 k lower (a u h o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
direct_seed (before_mark mark body) h(strlit "is_account_alive") readable_rt ->
preserves_lexical_invocation(before_mark mark body)h(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct(executing_scratch_ptr _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(is_alive_readable input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.


Definition owned_creation_address (s:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first addr owns,
w2n sponge_frontier<=w2n bs /\lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning s bs tx msg fence first owns /\owns addr 24 /\aligned 3 addr /\has_word s(strlit "addr")addr.

Lemma owned_deploy_seed s:owned_creation_address s ->deploy_seed s.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & addr & owns & Floor & (RM & Cache & Read) & Own & Room & Al & Addr).
destruct(address_queries s bs tx msg fence first addr (ex_intro _ owns(conj Own Room)) Al Read)as(Tk & Bk).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj Floor(conj RM(conj Tk(conj Bk Addr)))).
Qed.

Lemma deploy_readable s:deploy_seed s ->readable_rt s.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & addr & _ & RM & Tk & _ & Addr).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj RM(conj(or_intror Tk)Addr)).
Qed.
End Qa8z.

Module Qbxc.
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
Import Qaw Qjw QaPS QaGY QaOf Qa3 QIA Qalg Qb8 QY QT QU QnR QlT QQ QRw QbL Qalz QxY QOH QkB QAU QarL Qbh QaH QaQ QN Qam Qar Qke QaJ Qad Qbe QaS Qb2.
Open Scope N_scope.

Local Abbreviation setter := (function_body guestFn_htab_set).

Local Opaque evaluate guest_table guestAst.

 
Lemma created_access_key {F}(x:state 64 F)bs tx msg fence first ca hp row:
let spec:=Build_record_table 152 20 24 4 in
created_key x bs tx msg fence first ca ->
gas_cell x msg 152=panSem.Word(table_address row) ->
heap_ptr_at x hp ->reusable_instance_ready x hp row ->resident_read_key hp row ca.
Proof.
intros spec(Al & _ & owns & (top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & Group & _ & Bounds) & Own)
Slot H Ready.
pose proof(heap_fold x hp top H Ptr)as Eq;subst top.
destruct(row_binding_member x msg message_access_rows warm spec T (or_introl eq_refl))as(pre & actual & post & Ord & (Field & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R & Apart).
assert(Eq:row=actual)by(apply(reusable_address_unique x hp hp row actual Ready R);
pose proof(proj2 Field)as B;change(gas_cell x msg 152=panSem.Word(table_address actual))in B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_ & _ & End).
change(table_bytes row=20)in Bytes.
refine(allocated_region_supplies_resident_query hp row ca 3 Al ltac:(lia) End _).
intros b len c n [-> ->] Seg;exact(Apart ca 24 c n Own Seg).
Qed.
Theorem resident_warm_owned {F}(s t:state 64 F)bs tx msg fence first r hp key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->
resident_read_key hp r key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
mutable_cells s t tx hp /\exists top,heap_ptr_at t top /\w2n hp<=w2n top.
Proof.
intros BsOwn TxOwn FenceOwn M (h0 & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Row H Q ArgD Key Val Run.
pose proof(heap_fold s hp h0 H Ptr)as E;subst h0.
destruct(warm_binding_spec s msg r Slot)as(spec & Member & AtSlot).
destruct(row_binding_member s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(reusable_address_unique s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(reusable_set_segment s t hp r key value ret (proj1 Row) H Max M ArgD Key Val Run)as Keep.
assert(Mutable:mutable_cells s t tx hp).
{ intros off q I SlotQ Tr b len a Seg Cell.
destruct(journal_mutable_spec off I)as(specQ & InSpec & Mut & E);subst off.
destruct(row_binding_member s tx tx_rows fresh specQ Tx InSpec)as(preR & row & postR & Parts & (Sq & _)).
assert(Iq:List.In row(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(Im:List.In row((old++fresh)++warm))by(apply in_or_app;now left).
assert(row=q)by(apply(reusable_address_unique s hp hp row q(proj1(proj1 Gr row Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
subst row.
assert(Ne:table_address r<>table_address q)by(intro Bad;exact(nodup_app_distinct (old++fresh) warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg) Cell). }
rewrite Eq in Gr,ND.
destruct(setter_layout_globals s t hp ret M H A Max Run)as(_ & top & P & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Next:exists arrays,reusable_instance_group t top owns(front++replace_arrays r arrays::post) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ destruct(resident_query_truncate_result s t hp r key value ret Row H A Max Q M ArgD Key Val Run)
as[Same|(ns & ord & stop & Ps & _ & Grown)].
- exists(table_arrays_at r);replace(replace_arrays r(table_arrays_at r))with r by(destruct r;reflexivity).
pose proof(raise_row_bound _ _ _ _ Same(proj1 Span))as New.
exact(bounded_segment_member s t hp top owns front r post Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj2(proj2(proj2(proj1 New))))).
- pose proof(heap_fold t top stop P Ps)as E;subst stop.
exists(table_arrays_at(relocated_row r hp ns ord)).
exact(relocated_segment_member s t hp top owns front r post ns ord Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj1 Grown)). }
destruct Next as(arrays & Group & W).
split;[|split;[exact W|split;[exact Mutable|exists top;exact(conj P(proj1 Span))]]].
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,fresh,(pre++replace_arrays r arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(updated_row_bindings t msg _ pre r post arrays);rewrite <-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
*
replace ((old++fresh)++(pre++replace_arrays r arrays::post))with(front++replace_arrays r arrays::post)by(unfold front;repeat rewrite <-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qbxc.

Module QaFE.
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
Import QalW Qaw QaA Q1W Qjw Qc1 Qim QY QT QU Qbxc Qtk Qaq Qi5 QaD QNH QQ Qg0 QJI Qbz Qac Qbx QaQ QN Qar Qaz QaJ Qc7 QhI Qad Qb2 Q3U Qand.
Import QlA QiY.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_setter_view {F}(s t:state 64 F) child tab key:
mapped s ->has_word s(strlit "contract_address")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->evaluate(warm_call,s)=(None,t) ->
exists setter_entry fin rv,
state_frame setter_entry=state_frame s /\state_frame t=state_frame fin /\locals t=locals s /\
has_word setter_entry(strlit "t")tab /\has_word setter_entry(strlit "key")key /\
has_word setter_entry(strlit "value")(n2w 1) /\
evaluate(function_body guestFn_htab_set,setter_entry)=(Some(panSem.Return rv),fin).
Proof.
intros M K Ev (D & Slot) Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & sh & ret & z & (vs & Args & Look & _) & Call & Outer & Names).
cbn[Q1W.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(returning_sequence warm_mark _ entry z ret eq_refl Call)as(mid & Write & End).
assert(EndFrame:state_frame z=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call entry mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval entry)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(panSem.code entry)with(panSem.code s)in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in * end.
exists setter_entry,fin,rv.
split;[reflexivity|split;[now rewrite Outer,EndFrame,Inner|split;[exact Names|]]].
exact(conj eq_refl(conj eq_refl(conj eq_refl SetCall))).
Qed.

Theorem creation_warm_lookup {F}(s t:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first ca:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(warm_call,s)=(None,t) ->
locals t=locals s /\created_key t bs tx msg fence first ca /\
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first /\
preserves_regions s t bs tx msg fence first.
Proof.
intros M Fr Ev Link Tr K Created I Run.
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
pose proof(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(created_access_key en bs tx msg fence first ca hp r Ce SlotE H (proj1 Re))as Query.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Pass:preserves_regions s t bs tx msg fence first).
{ intros X Old.
set(Both:=fun b len=>O b len \/X b len).
pose proof(join_reservations en bs tx msg fence first O X Rm
(preserve_reservations_frame s en _ _ _ _ _ Entry X Old))as Joined.
exists Both;split;[|intros;now right].
refine(owning_state_frame fin t bs tx msg fence first Both Exit _).
refine(proj1(resident_warm_owned en fin bs tx msg fence first r hp ca (n2w 1) rv Both _ _ _
Me Joined (or_introl SlotE) Re H Query Tab Key V SetCall)).
- left;left;left;left;split;reflexivity.
- left;left;right;split;reflexivity.
- left;right;split;reflexivity. }
split;[exact Names|split;[exact(created_key_regions s t bs tx msg fence first ca Pass Created)|]].
split;[|exact Pass].
destruct(Pass O(proj1 I))as(Y & Rt & Inc).
refine(lookup_indexes_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit (conj _ (conj _ _))).
+ exact(runtime_subset fin bs tx msg fence first O Y
(owning_state_frame t fin bs tx msg fence first Y(eq_sym Exit)Rt)Inc).
+ exact(runtime_account_set_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first
(block_key_address bs) warm_fields (Build_record_table 152 20 24 4) (table_address r) ca (n2w 1) rv
Rm Cache (or_introl eq_refl) eq_refl SlotE Me Tab Key V SetCall).
+ exact(warm_set_keeps_read_indexes en fin bs pl rows n bo arr tx log builder msg fence first
(table_address r) ca (n2w 1) rv Rm Idx SlotE Me Tab Key V SetCall).
Qed.
End QaFE.

Module QavE.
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
Import QYn Qaw QbP QaA QY QT QU Qm6 QdR Qaq Qbu QakC Qom QuN QwW QQ Qbz QlH Qan Qac QbE QlY Qbx Quz QkA QaH QN QpO Qar Qa7 QaJ Qc7 QhI Qad Qbe Q3U Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

 
Theorem warm_reusable_light {F}(s t o:state 64 F) ev rec r hp addr ret:
frame_record ev ->w2n rec+104<=w2n ev ->w2n heap_limit<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->gas_cell s ev 168=Word(table_address r) ->
reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs & Ps) Run.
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
pose proof(reusable_set_high en fin hp r addr(n2w 1)rv(reusable_ready_frame s en hp r eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(htab_set_frame_keys en fin _(proj1 Men)SetCall)as G.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
destruct(high_keys_banks o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf & Pf).
exact(qbb_frame o fin t ev rec FrT(conj Bf Pf)).
Qed.

Definition creation_warm_row (s:S) ev:=exists hp r,
gas_cell s ev 168=Word(table_address r) /\ reusable_instance_ready s hp r /\
heap_ptr_at s hp /\ w2n hp<=w2n heap_limit.

Lemma creation_runtime_row (s:S) ev bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 168=gas_cell s msg 152 ->creation_warm_row s ev.
Proof.
intros(hp & old & fresh & warm & Hp & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & Group & _) Link.
destruct(row_binding_member s msg message_access_rows warm (Build_record_table 152 20 24 4)
Warm (or_introl eq_refl))as(pre & r & post & -> & (_ & Cell) & _).
exists hp,r;split;[rewrite Link;exact Cell|].
split;[|exact(conj Hp Lim)].
refine (proj1(proj1 Group r _));apply in_or_app;right;apply in_or_app;right;now left.
Qed.

Definition after_create_warm:=match before_mark gc_m2 gc_rest1 with Seq _ b=>b|_=>panLang.Skip end.

Lemma creation_warm_invocation (s o:S) ev rec site args:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->creation_warm_row s ev ->
calls_here site(strlit "warm_address")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s(qbb o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap (hp & row & Cell & Ready & Hp & Lim) Here x p ls rt r z Route Ix Enter Body Fl.
change(lreach (Seq(panLang.Call(Some(None,None))(strlit "warm_address")
[Var Local(strlit "contract_address")])after_create_warm)s site x)in Route.
assert(E:x=s).
{ destruct(lreach_seq_inv _ _ _ _ _ Route)as[[_ E]|[L|(u & _ & L)]];[exact E| |].
- destruct(lreach_call_inv _ _ _ _ _ _ L)as[[_ E]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[exact E|discriminate Eq].
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs & _ & Look & _).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
set(en:=set_locals ls(dec_clock s))in *.
pose proof(proj1(proj1 Ix))as Ex.
destruct(executing_scratch_ptr s ev rec Ex)as(sp & _ & Low & High).
assert(HL:w2n heap_limit<=w2n rec)by(change(w2n heap_limit)with scratchStart;lia).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(warm_reusable_light en z o ev rec row hp addr rv Fe Gap HL M (proj1(proj1 Ex)) Cell
(reusable_ready_frame s en hp row eq_refl Ready) Hp Lim Addr (qbb_data o s en ev rec eq_refl Ix) Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body).
Qed.
End QavE.

Module QaAp.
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
Import QbP Q1W Qjw Qc1 QY QT QU Qm6 Qa8z QaKe QaFE QavE Qtk Qap QdR Qaq Qbu QaK Qi5 QNH QwW QQ Qab Qagr Qbz QlH QJ Qac QbE QkA QN Qa7 Qaz.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Import Qa6 QiY.
Definition creation_read_entry (s:S) ev:=exists bs pl rows n bo arr tx log builder msg fence first ca,
frame_record ev /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
gas_cell s ev 168=gas_cell s msg 152 /\linked_slot s msg 152 /\
has_word s(strlit "contract_address")ca /\created_key s bs tx msg fence first ca /\
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
has_word s(strlit "sender_address")sender /\readable_key bs tx msg fence first s sender.

Definition warmed_address (t:S):=exists bs pl rows n bo arr tx log builder msg fence first ca,
w2n sponge_frontier<=w2n bs /\lookup_indexes t bs pl rows n bo arr tx log builder msg fence first /\
created_key t bs tx msg fence first ca /\has_word t(strlit "contract_address")ca /\
w2n bs<=w2n(block_key_address bs) /\exists ev,frame_record ev /\active_child t ev.

Lemma warmed_post (s t:S) ev:mapped s ->creation_read_entry s ev ->
evaluate(warm_call,s)=(None,t) ->warmed_address t.
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Fr & Ev & Link & Tr & K & Key & I & Floor & Order & _) Run.
destruct(creation_warm_lookup s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names & KeyT & It & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj It(conj KeyT(conj _(conj _ _)))));[unfold has_word;rewrite Names;exact K|pose proof(proj1 Order);lia|].
exists ev;split;[exact Fr|].
destruct(creation_setter_view s t ev (load_table(memory s)ev 168) ca M K Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Run)
as(en & fin & rv & Entry & Exit & _ & _ & _ & _ & Call).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
unfold active_child;rewrite(f_equal globals Exit:globals t=globals fin),
(htab_set_frame_keys en fin _ (proj1 Me) Call _ (or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
Qed.

Lemma warmed_entry (s:S) f p ls rt expected:
mapped s ->warmed_address s ->
FLOOKUP guest_table f=Some([(strlit "addr",One)],(expected,One)) ->
QJ.entry_call s f Q1W.warm_args p ls rt ->
owned_creation_address(set_locals ls(dec_clock s)).
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Floor & Ix & Created & K & _) Fn (vs & Args & Look & _).
rewrite(proj1 M)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & _).
cbn[Q1W.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s)).
destruct(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created)
as(Al & _ & X & R & Own).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,X.
exact(conj Floor(conj(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(conj R(conj Own(conj Al Addr))))).
Qed.

Definition after_alive_cut:=match after_create_warm with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.

Lemma creation_alive_seed (s:S) ev:
mapped s ->creation_read_entry s ev ->
direct_seed (before_mark gc_m2 gc_rest1) s(strlit "is_account_alive") readable_rt.
Proof.
intros M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(u & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Q1W.warm_args after_alive_cut)u site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & z & _ & _ & _ & _ & Rest)].
+ pose proof(proj2 Here)as Eq;subst args.
apply deploy_readable;apply owned_deploy_seed.
exact(warmed_entry u (strlit "is_account_alive") p ls rt (function_body guestFn_is_account_alive) Mx (warmed_post s u ev M Seed Warm)
ltac:(vm_compute;reflexivity) Enter).
+ exfalso;exact(no_call_reach _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
Qed.
End QaAp.

Module QceQ.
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
Import Qaz QT QN QQ Qaq QaH Qay Qae QnY QnW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qanm Qom QakC QKU QaW QjC QaPM QpO Qiz Qsv.

Import SourceSemantics.
Import Qbxb QuN QwW QG Qai Qap QhL Qa6 QU Qak Qab Qaa QJ Qpu Qac Qg2 QkH QcP QaJv Qao QaEo QfB QZV.


Import Qrd QaLe Qc5 QbE QZ QdR QY QzQ Qtk Qar QoK QasU Qi5.

Lemma setup_linked_rows {F}(s:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
linked_slot s msg 152 /\linked_slot s msg 160.
Proof.
intros(_ & _ & _ & (L & H) & a & b & RM & (floor & Rows) & _).
split;intros hp Ptr;
destruct(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev floor a b RM Ptr Rows L H)
as(A & B & _ & _ & Ra & Rb & _).
- exists a;split;[rewrite A,L;apply load_cell_word|exact Ra].
- exists b;split;[rewrite B,H;apply load_cell_word|exact Rb].
Qed.

Lemma setup_frame_above {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->w2n rec<=w2n ev ->
message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
guest_arenas t ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
(forall off,off=152 \/off=160 ->gas_cell t msg off=gas_cell s msg off) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
warm_link_at t msg 152 ->warm_link_at t msg 160 ->
message_setup_state t ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fe Gap (_ & (fp & sp & Fp & Sp & Bound) & St & (L & H) & _) Arena Keys Hi Slots RM W1 W2.
assert(Links:child_message_links t ev msg).
{ pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
unfold child_message_links,load_table in *;unfold gas_cell in Slots.
split;rewrite Hi by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);
rewrite Slots by auto;assumption. }
split;[exact Arena|split].
- exists fp,sp;rewrite !Keys by(cbn;tauto);auto.
- exact(conj(startup_stack_above s t ev rec (w2n rec) Fe Gap Keys Hi St)
(conj Links(warm_links_root_memory t ev bs pl rows n bo arr tx log builder msg fence first RM Fe Links W1 W2))).
Qed.
End QceQ.

Module QcpJ.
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
Import Qaz QT QN QQ Qaq QaH Qay Qae QnY QnW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qanm Qom QakC QKU QaW QjC QaPM QpO Qiz Qsv.

Import SourceSemantics.
Import Qbxb QuN QwW QG Qai Qap QhL Qa6 QU Qak Qab Qaa QJ Qpu Qac Qg2 QkH QcP QaJv Qao QaEo QfB QZV.


Import Qrd QaLe Qc5 QbE QZ QdR QY QzQ Qtk Qar QoK QasU Qi5.


Import QceQ Qcaw Qcl5 QPJ Qcav.

Local Abbreviation gc:=(function_body guestFn_get_code).

Theorem inner_code_setup input ctxt s0 k(en z:state 64 HostMemory.HostMemory) ev rec ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start gc en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(gc,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec<=w2n ev ->storage_key_order bs tx ->
message_setup_state en ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
message_setup_state z ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Fe Gap (Lo & Hi) Live (RM & Cache & Ix) Sk.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Men.
pose proof Live as(Arena & (fp & sp & Fp & Sp & _ & SpRec) & _ & Links & a & b & _ & (floor & Rows) & _).
pose proof Arena as(hp & f & top & (_ & _ & Top) & _ & _ & Bot & Bound & _).
rewrite Sp in Top;injection Top as <-.
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory en addr).
{ intros q H;apply(runtime_get_code_high en z bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi Men Sk Run).
change(scratchStart<=w2n q);lia. }
assert(Slots:forall off,off=152 \/off=160 ->gas_cell z msg off=gas_cell en msg off).
{ pose proof RM as(h & old & fresh & warm & _ & _ & Limit & _ & _ & Fence & End & First & _).
intros off I;unfold gas_cell;apply(runtime_get_code_fenced en z bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi Men Sk Run);
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;change(w2n heap_limit)with 2952790016 in Limit;lia);lia. }
destruct(runtime_code_child_rows en z bs pl rows n bo arr tx log builder msg fence first ret floor ev a b
Men RM Sk Lo Hi Fe Rows Links Run)as(next & A & B & _ & _ & Ra & Rb & _).
pose proof(proj1(runtime_get_code_tables en z bs pl rows n bo arr tx log builder msg fence first ret RM Cache Lo Hi Men Sk Run))as Rz.
refine(setup_frame_above en z ev rec bs pl rows n bo arr tx log builder msg fence first Fe Gap Live
(arenas_after input ctxt s0 k lower en z gc _ D U P At gc_safe gc_complete Run Logic.I Low Arena)
(code_read_frame_keys en z _ (proj1 Men)Run) High Slots Rz _ _).
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
- exists next,a;split;[|exact Ra].
rewrite Slots by auto;rewrite A,load_cell_word,<- (proj1 Links);unfold load_table;rewrite High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
- pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
exists next,b;split;[|exact Rb].
rewrite Slots by auto;rewrite B,load_cell_word,<- (proj2 Links);unfold load_table;rewrite High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.
End QcpJ.

Module Qdxw.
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
Import Qaz QT QN QQ Qaq QaH Qay Qae QnY QnW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qanm Qom QakC QKU QaW QjC QaPM QpO Qiz Qsv.

Import SourceSemantics.
Import Qbxb QuN QwW QG Qai Qap QhL Qa6 QU Qak Qab Qaa QJ Qpu Qac Qg2 QkH QcP QaJv Qao QaEo QfB QZV.


Import Qrd QaLe Qc5 QbE QZ QdR QY QzQ Qtk Qar QoK QasU Qi5.


Import QceQ QbM7 Q33 QavW Qad.
Local Abbreviation ga:=(function_body guestFn_get_account).

Theorem inner_account_setup input ctxt s0 k(en z:state 64 HostMemory.HostMemory) ev rec ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start ga en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(ga,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec<=w2n ev ->w2n sponge_frontier<=w2n bs ->
message_setup_state en ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")key ->w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
message_setup_state z ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Fe Gap Floor Live (RM & Cache & Ix) Ka HighKey Fit.
pose proof Live as(Arena & (fp & sp & Fp & Sp & _ & SpRec) & _).
pose proof Arena as(hp & f & top & (_ & _ & Top) & _ & _ & Lo & Bound & _).
rewrite Sp in Top;injection Top as <-.
assert(SpLo:scratchStart<=w2n sp)by lia.
pose proof(key_facts_of_lookup en bs tx key Ix (or_introl(conj HighKey Fit)))as(Kp & _).
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)
by(intros a A;exact(get_account_high_k input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia) ltac:(lia) U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_introl eq_refl)).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_introl eq_refl))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(get_account_returns_scratch en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }

assert(Pin:pinned_reads en en bs tx msg).
{ split;[exact(conj Cache(conj Ix(setup_linked_rows en ev rec bs pl rows n bo arr tx log builder msg fence first Live)))|auto]. }
destruct(getter_pinned_reads en input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first ret
D At U P RM Ka (or_introl(or_intror(conj HighKey Fit))) Floor Run Low Pin)as(Rz & (Cz & Iz & A & B) & Slots).
split;[|exact(conj Rz(conj Cz Iz))].
refine(setup_frame_above en z ev rec bs pl rows n bo arr tx log builder msg fence first Fe Gap Live
(arenas_after input ctxt s0 k lower en z ga _ D U P At ga_safe ga_complete Run Logic.I Low Arena)
Gk High Slots Rz _ _).
all:destruct Rz as(h & old & fresh & warm & Ptr & _);exists h;auto.
Qed.
End Qdxw.

Module QbbU.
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
Import Qaz QT QN QQ Qaq QaH Qay Qae QnY QnW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qanm Qom QakC QKU QaW QjC QaPM QpO Qiz Qsv.

Import SourceSemantics.
Import Qbxb QuN QwW QG Qai Qap QhL Qa6 QU Qi5 Qak Qab Qaa QJ Qpu Qac Qg2 QkH QcP QaJv Qao QaEo QfB QZV.


Import QcpJ Qdxw QNH Qrd Qag.
Theorem inner_ext_setup input ctxt s0 k ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec<=w2n ev ->message_setup_state ex ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
message_setup_state ef ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Fe Gap Ix Ready Order Addr High Fit Run.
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

let T:=constr:(fun u:state 64 HostMemory.HostMemory=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first)in
assert(Same:forall x y,state_frame y=state_frame x -> T x -> T y)
by(intros x y E;exact(message_setup_same x y ev rec ev bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E))).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(inner_account_setup input ctxt s0 k en z ev rec v1 lower bs pl rows n bo arr tx log builder msg fence first target
D (Qaa.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Fe Gap Sponge (Same ex en eq_refl Ix)
(lookup_indexes_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready) eq_refl High Fit)as(Iz & Rz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Same last1 ef Ft1).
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

pose proof(lookup_indexes_frame z en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as Ready2.
pose proof(proj1 Ready2)as RM2.
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.


pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In2 Run0 Body2)as Tz2.
pose proof(inner_code_setup input ctxt s0 k en2 z2 ev rec v2 lower bs pl rows n bo arr tx log builder msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ At In2) U P Body2 ltac:(lia) Fe Gap Order (Same z en2 eq_refl Iz) Ready2 Sk)as Iz2.
apply(Same last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
exact(Same u2 last2 (direct_return_frame _ _ _ _ Tail2)(Same z2 u2 eq_refl Iz2)).
Qed.
End QbbU.

Module QaRV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.




Example price_setup_route op:(op=244 \/op=250) ->
route_to price_site price_leaf price_leaf_safe(setup_prefix op)=Some(actual_price op).
Proof. intros[->| ->];reflexivity. Qed.
End QaRV.

Module QaNC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QYD Qax QQ Qauq Qan QJ QmK QN QwA QadB Qajw.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.

Import Qab QU QG2 ReachKey QW1 QmN Qrd QJt QaHt QwW Qag Qac Qaq Qae Qaa Qaf.

Import Qawg Qbl Qaad Qxs QxK Qb5.
Definition early_allow f:=bool_decide(strlit "charge_gas"=f) ||bool_decide(strlit "extend_memory_cost2"=f) ||arithmetic_reader 12 f.
Definition warm_prefix_allow f:=early_allow f ||bool_decide(f=strlit "calculate_delegation_cost").

Example early_warm_check op:(op=244 \/op=250) ->
rrk_check wcall wcx (wlf op) warm_prefix_allow (masked_operand_name op)(setup_prefix op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.


Example early_price_check op:(op=244 \/op=250) ->
rrk_check Qawg.price_site Qawg.price_descendants (wlf op) warm_prefix_allow (masked_operand_name op)(setup_prefix op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Theorem early_invocation {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in

forall site f args,early_allow f=true ->calls_here site f args ->returned_invocation(setup_prefix op)s P site f args.
Proof.
intros M Fr Root Sep P site f args Check Here;unfold early_allow in Check;apply orb_true_iff in Check as[Effect|Pure].
+ apply orb_true_iff in Effect as[X|X];apply bool_decide_spec in X;intros x b ls rt rv t At Px Enter Run;
eapply(gas_setup_invocation op s ev rec root bs pl rows n bo arr tx log builder msg fence first site f args M Fr Root Sep ltac:(intuition congruence) x b ls rt (Some(panSem.Return rv)) t At Px Enter Run Logic.I);intuition congruence.
+ intros x p ls rt rv t At Px Enter Run;destruct Enter as(vs & A & Look & _);pose proof(path_code _ _ (proj1 M) _ _ At)as C;rewrite C in Look.
pose proof(arithmetic_reader_sound 12 f Pure vs p ls rt Look (set_locals ls(dec_clock x)) t _ C Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(message_setup_same x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.

Theorem early_at_marker {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in

(forall site args,calls_here site(strlit "calculate_delegation_cost")args ->
operand_invocation(setup_prefix op)s P(masked_operand_name op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args) ->
P s ->has_word s(masked_operand_name op)(ev+n2w 240)%w ->
forall mark allow,forallb(excluded_entry mark allow)(functions guestAst)=true ->
rrk_check mark allow(wlf op)warm_prefix_allow(masked_operand_name op)(setup_prefix op)=true ->
forall site t,reached(setup_prefix op)s site t ->mark site=true ->P t /\has_word t(masked_operand_name op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Root Geo P CD Ps Key mark allow Closed Check site t R Mk.
assert(Tr:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y).
{ intros x y E;apply(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);
[exact(f_equal(@memory_globals _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(early_invocation op s ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Geo)as Call.
assert(Leaves:forall q,wlf op q=true ->forall x y,reached(setup_prefix op)s q x ->P x ->has_word x(masked_operand_name op)(ev+n2w 240)%w ->
evaluate(q,x)=(None,y) ->P y).
{ intros q L x y Rq Px Kx E;unfold wlf in L;apply orb_true_iff in L as[L|L].
- exact(ordinary_setup_leaf op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Geo L x y Rq Px E).
- apply wmark_shape in L;subst q.
exact(original_warm_returns x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M Rq)Fr Root Px Kx E). }
assert(Calls:forall site' f args,warm_prefix_allow f=true ->calls_here site' f args ->
operand_invocation(setup_prefix op)s P(masked_operand_name op)(ev+n2w 240)%w site' f args).
{ intros site' f args A Here;unfold warm_prefix_allow in A;apply orb_true_iff in A as[A|A].
- intros x b ls' rt' rv y Rx Px _ En E;exact(Call site' f args A Here x b ls' rt' rv y Rx Px En E).
- apply bool_decide_spec in A;subst f;exact(CD site' args Here). }
destruct(rrk_sound mark allow(wlf op)warm_prefix_allow(masked_operand_name op)(setup_prefix op)s P(ev+n2w 240)%w
Tr Leaves Calls Closed(setup_prefix op)Check s site t(proj1 M)(reached_root _ _)Ps Key R Mk)as(Pt & Kt).
exact(conj Pt Kt).
Qed.
End QaNC.

Module Qal7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QwW QaO.

Import QalA QaNC QW1.
 
Definition inner_read_setup {F} main(start:state 64 F)(P:state 64 F->Prop):=
forall site x args ls rt,reached main start site x ->calls_here site(strlit "calculate_delegation_cost")args ->
QJ.entry_call x(strlit "calculate_delegation_cost")args cost_program ls rt ->
let en:=set_locals ls(dec_clock x)in P en ->
forall pc l sh v y,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),y) ->P y.

Lemma early_cost {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (setup_prefix op)s P ->
forall site args,calls_here site(strlit "calculate_delegation_cost")args ->
operand_invocation(setup_prefix op)s P(masked_operand_name op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args.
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

Lemma early_priced_word op main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->
mapped start ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup main start P ->
reached main start(price_and_warm name(lookup_tail op))s ->P s ->
reached(price_and_warm name(lookup_tail op))s delegated_warm x ->
exists key,has_word x(strlit "code_address")key.
Proof.
intros Op M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *.
- destruct(only_binding _ _ _ _ (proj1(binding_checks op Op)) (Ms:mapped en) Tail eq_refl)as(Bad & _);discriminate Bad.
- match goal with R:evaluate(cost_program,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x0 y E;apply(message_setup_same x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
pose proof(Code _ s _ ls _ At (conj eq_refl eq_refl) Enter (Same s en eq_refl Live))as Inner.

match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>
pose proof(delegation_returns_placed_address en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root (Same s en eq_refl Live)Call Inner)as Placed;
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
refine(delegated_binding_word op mid x rv ev Op (mapped_preserved _ _ _ _ Call Ms)(priced_address_data z mid ev rv eq_refl Placed) _ Tail)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma early_pricing_sites input ctxt s0 k lower op z (s x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(op=244 \/op=250) ->mapped s ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(masked_operand_name op)(ev+n2w 240)%w ->
inner_read_setup (setup_prefix op)z P ->
reached(setup_prefix op)z(actual_price op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(masked_operand_name op)]cost_program ls rt ->
reached QG.entry_call start cost_program(set_locals ls(dec_clock s))) ->
reached(actual_price op)s site x ->lower<=clock x ->
calls_here site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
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
unfold actual_price,price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *;

assert(Aen:has_word en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(lookup_indexes_data s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(only_binding _ _ _ _ (proj1(binding_checks op Op)) (Ms:mapped en) Tail Mark)as(-> & ->).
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
refine(fixed_light_after_price op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op (mapped_preserved _ _ _ _ Call Ms) Fr Floor Order (Same y mid eq_refl Py)
(lookup_indexes_data y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(priced_address_data y mid ev rv eq_refl Placed)(priced_lookup_key_data y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here Ex)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qal7.

Module Qawn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Import QbbU.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Import QaXP QUZ QCJ Qjf.
Example paid_shapes op:(op=241 \/op=242) ->
forallb(excluded_entry(wrong_price op)outside_price)(functions guestAst)=true /\
excludes_site(wrong_price op)outside_price(funds_setup op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Lemma paid_dispatch_read input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P site x args ls rt At Here Enter en Pen pc l sh v y Ex Body.
subst f0.

assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
destruct(paid_shapes op Op)as(Closed & Scan).
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)Scan At)as No.
assert(Shape:price_site site=true /\args=[Var Local(masked_operand_name op)]).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[wrong_price]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark & ->).
destruct(paid_price_reached op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_ & IxX & _) & Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.

destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & Rq & Hq).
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
End Qawn.

Module QbJa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Import QbbU.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Import QaXP QUZ QCJ Qjf.
Import Qbu Qawn Qa0A.

Definition exact_code_seed bs pl rows n bo arr tx log builder msg fence first(en:S):=
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first /\
exists key,has_word en(strlit "addr")key /\lookup_key en bs tx key.
Lemma exact_seed_var (x:S) bs pl rows n bo arr tx log builder msg fence first name key p ls rt:
mapped x ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
has_word x name key ->lookup_key x bs tx key ->
QJ.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->
exact_code_seed bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros M Floor Order Ix Word Key (vs & Args & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
match goal with |-exact_code_seed _ _ _ _ _ _ _ _ _ _ _ _ ?en =>
split;[exact(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)|];
exists key;exact(conj eq_refl (lookup_key_data x en _ _ _ Key eq_refl eq_refl eq_refl)) end.
Qed.
Lemma exact_after_price op (mid x:S) val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped mid ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
message_setup_state mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes mid bs pl rows n bo arr tx log builder msg fence first ->
priced_address mid ev val ->priced_lookup_key mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price(paid_tail op)) mid site x ->calls_here site(strlit "ext_code_of")args ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->exact_code_seed bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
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
refine(exact_seed_var u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold has_word;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma exact_pricing_sites input ctxt s0 k lower op z (s x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(masked_operand_name op)(ev+n2w 240)%w ->
inner_read_setup (funds_setup op)z P ->
reached(funds_setup op)z(paid_price op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(masked_operand_name op)]cost_program ls rt ->
reached QG.entry_call start cost_program(set_locals ls(dec_clock s))) ->
reached(paid_price op)s site x ->lower<=clock x ->
calls_here site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
exact_code_seed bs pl rows n bo arr tx log builder msg fence first(set_locals ls0(dec_clock x)).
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
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *;

assert(Aen:has_word en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(lookup_indexes_data s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(only_binding _ _ _ _ (proj1(binding_checks 244 (or_introl eq_refl))) (Ms:mapped en) Tail Mark)as(-> & ->).
destruct Here as(_ & <-).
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
refine(exact_after_price op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op (mapped_preserved _ _ _ _ Call Ms) Fr Floor Order (Same y mid eq_refl Py)
(lookup_indexes_data y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(priced_address_data y mid ev rv eq_refl Placed)(priced_lookup_key_data y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here Ex)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma exact_handler_seed input ctxt s0 k lower op (e x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
reached QG.entry_call start(function_body(opcode_decl op))e ->
reached(funds_setup op)e site x ->lower<=clock x ->
calls_here site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->exact_code_seed bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Here En.
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (proj1(paid_route op Op))
e x site (proj1 M) At Mark)as(s & Price & Tail).
destruct(paid_price_reached op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live & Ix & _) & Orig).
refine(exact_pricing_sites input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op (path_mapped _ _ _ _ M Price) Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ (strlit "calculate_delegation_cost") [Var Local(masked_operand_name op)] Reach Price (conj eq_refl eq_refl))as(a & R & Call).
exact(reached_child _ _ _ _ _ _ R(call_site_child s a _ _ _ l ty Call Enter)).
Qed.
End QbJa.

Module QawH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Import QbbU.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Import QaXP QUZ QCJ Qjf.
Import Qbu Qawn Qa0A.

Import QbJa Qade QaAO.

Import Qad QeH Qbh QaTz QaC QaI QTM Q6K Q77 Qbo QbK QqL Qbl QxK.
Definition sender_indexes {F}(x:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first.
Section Sender.
Context {F:Type}(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:=(fun x:state 64 F=>sender_indexes x ev bs pl rows n bo arr tx log builder msg fence first).
Lemma sender_index_frame (x y:state 64 F):state_frame y=state_frame x ->P x ->P y.
Proof.
intros E (V & I);split;[rewrite(f_equal (@globals _ _) E:globals y=globals x);exact V|exact(lookup_indexes_frame x y _ _ _ _ _ _ _ _ _ _ _ _ E I)].
Qed.
Lemma sender_index_heap (s t:state 64 F):P s ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros(V & Rt & Cache & Idx) Keys Ev D B Keep.
split;[now rewrite Ev|].
pose proof Rt as(hp & _ & _ & _ & H & Al & Lim & _ & _ & _ & Top & End & _).
assert(Hp:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact H).
assert(W:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia).
split;[apply(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt H Hp Al (conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(bounded_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply W]].
Qed.
Hypothesis Fe:frame_record ev.
Lemma sender_slot_disjoint a i:w2n a+8<=scratchStart ->i<=280 ->a<>(ev+n2w i)%w.
Proof.
intros L H ->;pose proof Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset in L by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma sender_store_step x y a e:slot_write[72;184]a e=true ->P x ->evaluate(panLang.Store a e,x)=(None,y) ->P y.
Proof.
intros Sq I Run;pose proof(proj1 I)as Ev.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(sender_index_heap x y I);try assumption;try solve[rewrite(proj2(store_keeps_bindings _ _ _ _ Run));auto].
intros addr Low.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
apply(sender_slot_disjoint addr i Low);cbn in In;intuition lia.
Qed.
Lemma sender_charge_step x y f args p ls rt rv:
(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->
mapped x ->P x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->P y.
Proof.
intros K M I Enter Run;pose proof(proj1 I)as Ev;pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(en:=set_locals ls(dec_clock x))in *.
destruct K as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M)Fn Found)as ->.
pose proof(setup_helper_globals en y _ _ (or_intror eq_refl)(proj1 M)Run)as G.
apply(sender_index_heap x y I);try solve[exact D|exact B|rewrite G;auto].
intros addr Low.
assert(Safe:table_writes_separate (function_body guestFn_charge_gas) en addr).
{ apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 M) Ev (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl).
intros i In;apply(sender_slot_disjoint addr i Low);cbn in In;intuition lia. }
exact(run_memory_cell (function_body guestFn_charge_gas) en addr (proj1 M) Safe (_,en)(reached_root _ _) (Qbo.checked_callee _ _ _ _ _ _ (proj1 M) Enter) _ y Run).
- pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)QTM.charge_lookup Found)as ->.
pose proof(charge_globals en y _ (proj1 M) Run)as G.
apply(sender_index_heap x y I);try solve[exact D|exact B|rewrite G;auto].
intros addr Low;destruct state_charge_writes_checked as(A & K & W).
apply(slot3_body_keep en y ev _ _ _ (proj1 M) Ev A K W charge_cw Run addr).
intros i In;apply(sender_slot_disjoint addr i Low);cbn in In;intuition lia.
Qed.
End Sender.
End QawH.

Module Qaf7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmO QlA Q9L QY QT QZ Qaq QaI QaC Qb5 Qbo QTM QQ QawH Q6K QJ Qag QaH Qqy QaQ QN Q77 QeH Qad Qao QaS QbK Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

 
Definition outer_frame {F}(s t:state 64 F) (ev:word 64):=
memaddrs t=memaddrs s /\be t=be s /\
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->memory t a=memory s a).

Lemma outer_data {F}(s t:state 64 F) ev:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->outer_frame s t ev.
Proof.
intros E D B;refine(conj D(conj B(conj _ _))).
- intros;now rewrite(f_equal snd E:globals t=globals s).
- intros;now rewrite(f_equal fst E:memory t=memory s).
Qed.
Lemma outer_trans {F}(s t u:state 64 F) ev:
outer_frame s t ev ->outer_frame t u ev ->outer_frame s u ev.
Proof.
intros(D & B & K & W)(D' & B' & K' & W').
refine(conj(eq_trans D' D)(conj(eq_trans B' B)(conj _ _))).
- intros k In;exact(eq_trans(K' k In)(K k In)).
- intros k In;exact(eq_trans(W' k In)(W k In)).
Qed.
Theorem outer_tables {F}(s t:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(hp & old & fresh & warm & Hp & Al & Lim & O1 & O2 & O3 & O4 & O5 & Bs & Ts & Rb & Rt & Rm & G & Nd & Own) Dom Be Keys Keep.
assert(SS:w2n heap_limit=scratchStart)by(reflexivity).
assert(KeepH:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Keep;lia).
pose proof(w2n_lt hp) as Hd.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact Hp|].
split;[exact Al|split;[exact Lim|split;[exact O1|split;[exact O2|split;[exact O3|split;[exact O4|split;[exact O5|]]]]]]].
split;[rewrite Keys by(cbn;auto);exact Bs|split;[rewrite Keys by(cbn;auto);exact Ts|]].
split;[|split;[|split;[|split;[exact(group_heap_frame s t hp owns _ G Dom Be KeepH)|split;[exact Nd|exact Own]]]]].
- apply(rows_heap_frame s t bs _ _ 80);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rb].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(rows_heap_frame s t tx _ _ 72);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rt].
intros row In;unfold tx_rows in In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(rows_heap_frame s t msg _ _ 176);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rm].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
Qed.

Lemma outer_effect (s t:S) ev bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
outer_frame s t ev ->
target_cells s t ev msg /\preserves_regions s t bs tx msg fence first.
Proof.
intros(hp & _ & _ & _ & _ & _ & Hi & _ & _ & _ & Msg & Fit & _)(D & B & K & W).
split.
- split;[unfold gas_cell;apply W;left|intros a A;exact(W a(or_intror A))].
refine(N.le_trans _ _ _ _ Hi);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros owns R;exists owns;split;[exact(outer_tables s t bs tx msg fence first owns R D B K (fun a A=>W a(or_introl A)))|auto].
Qed.

Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:frame_record ev.
Lemma outer_disjoint a i:w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->i<280 ->a<>(ev+n2w i)%w.
Proof. intros[L|H] Fit;[apply(sender_slot_disjoint ev Fe a i L);lia|exact(above_field_disjoint ev a i H Fit)]. Qed.
Lemma outer_store (x y:state 64 F) a e:slot_write[72;184]a e=true ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->evaluate(panLang.Store a e,x)=(None,y) ->outer_frame x y ev.
Proof.
intros Sq Ev Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj D(conj B(conj _ _)));try assumption;try solve[rewrite(proj2(store_keeps_bindings _ _ _ _ Run));auto].
intros addr Low.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
apply(outer_disjoint addr i Low);cbn in In;intuition lia.
Qed.
Lemma outer_charge (x y:state 64 F) f args p ls rt rv:
(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->outer_frame x y ev.
Proof.
intros K M Ev Enter Run;pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(en:=set_locals ls(dec_clock x))in *.
destruct K as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M)Fn Found)as ->.
pose proof(setup_helper_globals en y _ _ (or_intror eq_refl)(proj1 M)Run)as G.
refine(conj D(conj B(conj _ _)));try solve[exact D|exact B|rewrite G;auto].
intros addr Low.
assert(Safe:table_writes_separate (function_body guestFn_charge_gas) en addr).
{ apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 M) Ev (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl).
intros i In;apply(outer_disjoint addr i Low);cbn in In;intuition lia. }
exact(run_memory_cell (function_body guestFn_charge_gas) en addr (proj1 M) Safe (_,en)(reached_root _ _) (Qbo.checked_callee _ _ _ _ _ _ (proj1 M) Enter) _ y Run).
- pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)QTM.charge_lookup Found)as ->.
pose proof(charge_globals en y _ (proj1 M) Run)as G.
refine(conj D(conj B(conj _ _)));try solve[exact D|exact B|rewrite G;auto].
intros addr Low;destruct state_charge_writes_checked as(A & K & W).
apply(slot3_body_keep en y ev _ _ _ (proj1 M) Ev A K W charge_cw Run addr).
intros i In;apply(outer_disjoint addr i Low);cbn in In;intuition lia.
Qed.
End Writes.
End Qaf7.

Module QcEf.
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
Import Qa19 QbP QanG Q1W Qjw Qasz Qc1 QT QU Qbhd QaAp QZ QaK QNH QQ Qaf7 QawH Qai QJ QN QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Lemma alive_pass input ctxt s0 k lower (s z:S) b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->warmed_address s ->
QJ.entry_call s(strlit "is_account_alive")Q1W.warm_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
warmed_address(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Floor & Ix & Created & K & Order & ev & Fr & Ev) (vs & Args & Look & _) Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Q1W.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
destruct(created_alive_post input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor Order (lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post & Pass & _).
pose proof(created_key_keep en z bs tx msg fence first ca Pass
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj(lookup_indexes_frame z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(created_key_keep z q bs tx msg fence first ca(preserve_reservations_frame z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order _))))).
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- exists ev;split;[exact Fr|].
change(active_child z ev);unfold active_child.
rewrite(is_account_alive_frame_keys en z _ (proj1 M) Run _ (or_introl eq_refl));exact Ev.
Qed.

Lemma gas_pass (s t:S) ev:
warmed_address s ->active_child s ev ->gas_step s t ev ->gas_locals s t ->warmed_address t.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Floor & Ix & Created & K & Order & child & Fr & Ev) Act (G & D & B & W) Names.
unfold active_child in Act,Ev;rewrite Act in Ev;injection Ev as <-.
assert(Outer:outer_frame s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(outer_effect s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj _(conj(created_key_regions s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first s t
(conj Act Ix)(proj1(proj2(proj2 Outer))) ltac:(rewrite G;reflexivity) D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold has_word;rewrite Names by(left;reflexivity);exact K.
- exists ev;split;[exact Fr|unfold active_child;rewrite G;exact Act].
Qed.
End QcEf.

Module QbqR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QanG Q1W Qasz QaAp QaK QQ QbO QlH Qan QkA QN Qa7.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.

Definition deploy_lex ev (p:prog 64):=forall (s x:S) site args,
mapped s ->active_child s ev ->lreach p s site x ->calls_here site(strlit "account_deployable")args ->
gas_step s x ev /\gas_locals s x /\args=Q1W.warm_args.

Lemma deploy_decl ev k sh e q:~gas_name k ->deploy_lex ev q ->deploy_lex ev(Dec k sh e q).
Proof.
intros Ne Q s x site args M Act Route Here.
destruct(lreach_dec_inv _ _ _ _ _ _ _ Route)as[[-> _]|(v & _ & _ & Rest)];[contradiction|].
destruct(Q (set_var k v s) x site args M Act Rest Here)as(G & L & A).
split;[exact G|split;[|exact A]].
intros name I;rewrite L by exact I;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.

Lemma deploy_before ev p q:gas_phrase ev p ->hasc(strlit "account_deployable")p=false ->
deploy_lex ev q ->deploy_lex ev(Seq p q).
Proof.
intros Gas Free Q s x site args M Act Route Here.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(u & Run & Rest)]];[contradiction| |].
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here Free).
- destruct(Gas s u None M Act (or_introl eq_refl)Run)as(G & Loc).
assert(Au:active_child u ev)by(unfold active_child;rewrite(proj1 G);exact Act).
destruct(Q u x site args (mapped_preserved _ _ _ _ Run M) Au Rest Here)as(H & L & E).
exact(conj(gas_chain _ _ _ ev G H)(conj(fun k I=>eq_trans(L k I)(Loc eq_refl k I))E)).
Qed.

Theorem deploy_after_alive ev:deploy_lex ev after_alive_cut.
Proof.
apply deploy_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply deploy_before.
- apply gas_if,gas_seq;[apply gas_assign;unfold gas_name;intros [H|H];discriminate H|apply gas_charge].
- vm_compute;reflexivity.
- apply deploy_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply deploy_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply deploy_before;[apply gas_write;vm_compute;reflexivity|vm_compute;reflexivity|].
change(deploy_lex ev(DecCall(strlit "deployable")One(strlit "account_deployable")Q1W.warm_args panLang.Skip)).
intros s x site args M Act Route Here.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ Route)as[(-> & ->)|(b & l & ty & val & z & _ & _ & _ & _ & Rest)].
+ split;[split;[reflexivity|split;[reflexivity|split;[reflexivity|auto]]]|split;[unfold gas_locals;intros;reflexivity|exact(eq_sym(proj2 Here))]].
+ exfalso;exact(no_call_reach _ _ _ _ _ _ Rest Here eq_refl).
Qed.
End QbqR.

Module Qbhe.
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
Import QaNs Q1W QT QcEf Qm6 QaX7 Qa8z QaKe QbqR QaAp QavE QaT Qbu QQ QcP Qab Qai QlH QJ QkA Qaa QN Qa7 QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Lemma creation_deploy_seed input ctxt s0 k lower (a u s:S) ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_rest1 s ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped s ->creation_read_entry s ev ->
direct_seed (before_mark gc_m2 gc_rest1) s(strlit "account_deployable") deploy_seed.
Proof.
intros D start U P Site Rd DRun Low M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Q1W.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & z & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite warm_shape,alive_shape in Rd.
pose proof(reached_child _ _ _ _ _ _ Rd(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(alive_pass input ctxt s0 k lower w z b l ty val D U P
(reached_trans _ _ _ _ _ _ Site Hit)(mapped_preserved _ _ _ _ Warm M)
(warmed_post s w ev M Seed Warm) E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)z))in *.
pose proof Post as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & child & _ & Active).
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Call (mapped_preserved _ _ _ _ Warm M)).
destruct(deploy_after_alive child q x site args Mq Active Rest Here)as(G & Names & ->).
apply owned_deploy_seed.
exact(warmed_entry x (strlit "account_deployable") p ls rt (function_body guestFn_account_deployable)
Mx (gas_pass q x child Post Active G Names) ltac:(vm_compute;reflexivity) Enter).
Qed.
End Qbhe.

Module QaxS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QmO Qaw Qa9d QlA QUZ QaqX Q9L QaAi QiY QbXG QbnI Qade Q9X Qa3 QY QT QU QZ Qaq QaK Qi5 QaD QwW QQ QjA Qa2 Qab Qagr Qbd Qan QJ Qac Qag QbL QPJ Q81 QaH QN Qar QaJ Qad Qbe QaS Qb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma band_lookup_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->w2n key+27<=w2n bs+80 ->lookup_key s bs tx key.
Proof.
intros((hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) & _ & (ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Low.
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
leaf_table_slot s base(record_offset spec)(table_address q) ->truncate_row s hp q ->table_bytes q=20 ->first_read_key hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(row_binding_member s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh (Build_record_table 8 20 24 32) a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs (block_rows++[account_index_table]) old account_index_table b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma lookup_handles_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(I & O)E D B;exact(conj(lookup_indexes_data s t bs pl rows n bo arr tx log builder msg fence first I E D B)(handles_data s t bs msg E O)).
Qed.

Lemma readable_rt_old (s:S):ga_rt s ->readable_rt s.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & R & K & A).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;exact(conj R(conj(or_introl K)A)).
Qed.

Lemma runtime_readable_sender op (s h pre:S) ev bs pl rows n bo arr tx log buf msg fence first:
frame_record ev ->state_frame h=state_frame s ->
runtime_message_tables s bs pl rows n bo arr tx log buf msg fence first ->
readable_target bs tx msg fence first s ev ->(op=241 ->target_cells s pre ev msg) ->
(forall pm addr,gas_cell s ev 112=panSem.Word pm ->gas_cell s pm 32=panSem.Word addr ->readable_key bs tx msg fence first s addr ->readable_key bs tx msg fence first pre addr) ->
exists pm addr,gas_cell h ev 112=panSem.Word pm /\ operand_safe ev(pm+n2w 32)%w /\
gas_cell h pm 32=panSem.Word addr /\ (op=241 ->gas_cell pre pm 32=panSem.Word addr) /\
readable_key bs tx msg fence first pre addr.
Proof.
intros(Lo & Hi & _) E Tables (pm & addr & Ptr & Field & Key & Loc)Cells Pass.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
assert(Cell:op=241 ->gas_cell pre pm 32=gas_cell s pm 32).
{ intro Call;destruct(Cells Call)as(Low & High);destruct Loc as[->|Top];[exact Low|apply High;exact Top]. }
exists pm,addr;unfold gas_cell in *;rewrite(f_equal memory E:memory h=memory s).
refine(conj Ptr(conj _ (conj Field(conj (fun E=>eq_trans(Cell E)Field) (Pass pm addr Ptr Field Key))))).
destruct Loc as[->|Top].
- pose proof(Tables)as(hp & _ & _ & _ & _ & _ & Hp & _ & _ & _ & Msg & Fit & _).
change(w2n hp<=scratchStart)in Hp.
assert(Slot:w2n(msg+n2w 32)%w=w2n msg+32)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
split;[|left;lia];intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite Slot,frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[apply above_field_disjoint;lia|right;lia].
Qed.

Lemma sender_lookup_address op (h x:S) ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
reached(funds_setup op)h site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,gas_cell h ev 112=panSem.Word pm /\ operand_safe ev(pm+n2w 32)%w /\
gas_cell h pm 32=panSem.Word addr /\ (op=241 ->gas_cell x pm 32=panSem.Word addr) /\
readable_key bs tx msg fence first x addr) ->
exists addr,readable_key bs tx msg fence first x addr /\has_word(set_locals ls(dec_clock x))(strlit "addr")addr.
Proof.
intros Op M Fr Ev At Site Here (vs & Av & Look & _) Ix (pm & addr & Ptr & Safe & Old & New & Key).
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
specialize(New eq_refl);unfold gas_cell in New;rewrite New in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as <-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as <-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs.
exists addr;split;[exact Key|].
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
Lemma sender_readable_runtime op (h x:S) ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
reached(funds_setup op)h site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,gas_cell h ev 112=panSem.Word pm /\ operand_safe ev(pm+n2w 32)%w /\
gas_cell h pm 32=panSem.Word addr /\ (op=241 ->gas_cell x pm 32=panSem.Word addr) /\
readable_key bs tx msg fence first x addr) ->readable_rt(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Ev At Site Here Entry Ix Sender.
destruct(sender_lookup_address op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr & Key & Arg).
assert(Phase:readable_phase true x tx addr).
{ destruct(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Ix))(band_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(runtime_tables_data x en _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ix) eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Arg.
Qed.
End QaxS.

Module QceR.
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
Import QY QT Qvv QZ Qaq Qb5 Qbo QaK QkO Qa4 QQ Qaf7 QPx Qiu QJ QN QeK QbK.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Opaque evaluate guestAst guest_table.

Definition creation_cells {F}(x z:state 64 F) ev:=
outer_frame x z ev /\gas_cell z ev 112=gas_cell x ev 112.

Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:frame_record ev.

Lemma creation_disjoint i:i<280 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w.
Proof.
intros A B E;apply(f_equal (@w2n 64))in E.
pose proof(proj1(proj2 Fe))as High;change(w2n ev+280<=2965299200)in High.
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma creation_pop (x z:state 64 F)args p ls rt rr:
mapped x ->active_child x ev ->QJ.entry_call x(strlit "stack_pop")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->finish_or_error rr ->creation_cells x z ev.
Proof.
intros M E Enter Body Fl.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) Enter Qvv.pop_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
- destruct(active_frame_read en ev 16 M Fe E ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp v E Read Body)as(G & _ & W).
split;[refine(conj D(conj B(conj _ _)))|unfold gas_cell;apply W;apply creation_disjoint;lia].
+ rewrite G;auto.
+ intros a Low;apply W;apply(outer_disjoint ev Fe a 16 Low);lia.
- pose proof(pop_exception_memory en z tag ex(proj1 M)Body)as Eq.
split;[exact(outer_data x z ev Eq D B)|unfold gas_cell;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
Qed.

Lemma creation_charge (x z:state 64 F)args p ls rt rr:
mapped x ->active_child x ev ->QJ.entry_call x(strlit "charge_gas")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->finish_or_error rr ->creation_cells x z ev.
Proof.
intros M Ev Enter Body Fl.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) Enter Fn)as ->.
pose proof(charge_exception_unchanged (set_locals ls(dec_clock x)) z tag ex (proj1 M) Body)as Eq.
split;[exact(outer_data x z ev Eq D B)|unfold gas_cell;rewrite(f_equal fst Eq:memory z=memory(set_locals ls(dec_clock x)));reflexivity]. }
split;[exact(outer_charge ev Fe x z _ args p ls rt v (or_introl eq_refl) M Ev Enter Body)|].
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) Enter Fn)as ->.
set(en:=set_locals ls(dec_clock x))in *.
unfold gas_cell;set(addr:=(ev+n2w 112)%w).
assert(Safe:table_writes_separate (function_body guestFn_charge_gas) en addr).
{ apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 M) Ev (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl).
intros i In;apply creation_disjoint;cbn in In;intuition lia. }
exact(run_memory_cell (function_body guestFn_charge_gas) en addr (proj1 M) Safe (_,en)(reached_root _ _) (Qbo.checked_callee _ _ _ _ _ _ (proj1 M) Enter) _ z Body).
Qed.
End Writes.
End QceR.

Module Qbjh.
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
Import QmO QYc QaUO Qcon Qb6 Q9X QpA QHO QyP QY QT QceR Qkz Qig QZ Qaq Qbu QaK QEs QHT Qa4 QPS Qs5 Qzn QQ Qea QqO Qab Qaf7 Qan QJ Qag QN QG Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Lemma expand_cells {F}(start x z o:state 64 F) site ev rec args p ls rt r:
panSem.code start=guest_table ->reached QG.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
creation_cells x z ev.
Proof.
intros Cs Root Here Mx Fe Gap((Sx & Ox) & Bf & Ba) Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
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
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_create)e ->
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
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_create)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->rjbL e ev rec e ->
reached(creation_prefix false)e site x ->calls_here site(strlit "get_account")args ->
creation_cells e x ev /\active_child x ev.
Proof.
intros C Reach M Fe Gap I At Here.
assert(Site:account_mark site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Q9X.binding_spine_path account_mark account_clear account_closed _ (proj1 account_shape) e x site(proj1 M)At Site)as Path.
destruct(before_mark_state _ _ _ _ _ Path)as(t & Run & Same).
destruct(account_segment_keep start e t ev rec C Reach M Fe Gap I Run)as(Fx & ((Sx & _) & _)).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
- apply(compose_cells e t x ev Fx);split.
+ refine(outer_data t x ev(eq_sym Same)_ _).
* rewrite D,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity.
* rewrite B;exact(QHT.reached_byte_order _ _ _ _ At).
+ unfold gas_cell;rewrite(f_equal fst Same:memory t=memory x);reflexivity.
- unfold active_child;rewrite <-(f_equal snd Same:globals t=globals x);exact(proj1(proj1 Sx)).
Qed.
End Qbjh.

Module QaX8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QmO Qaw Qa9d QlA QUZ QaqX Q9L QaAi QiY QbXG QbnI Qade Q9X Qa3 QY QT QU QZ Qaq QaK Qi5 QaD QwW QQ QjA Qa2 Qab Qagr Qbd Qan QJ Qac Qag QbL QPJ Q81 QaH QN Qar QaJ Qad Qbe QaS Qb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.


Import QaxS Qbjh Qbdc QYc QawH Qaf7 Qs5 QG.

Lemma creation_runtime (start h x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_create)h ->
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->rjbL h ev rec h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->readable_target bs tx msg fence first h ev ->
reached(creation_prefix false)h site x ->calls_here site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->readable_rt(set_locals ls(dec_clock x)).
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
End QaX8.

Module QaZr.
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
Import Qdu Qaw Qa3 QY QT QU Qj3 QZ QaD Qdh QQ Qac QkB Qbh QaH QN Qam Qar QaJ Qad Qbe QaS.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

 

Import Qtk Qd4 Qb2 QbL QaH0 QnR QaX.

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
End QaZr.

Module Qdxx.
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
Import Qdu Qaw Qa3 QY QT QU Qj3 QZ QaD Qdh QQ Qac QkB Qbh QaH QN Qam Qar QaJ Qad Qbe QaS.
Import QaZr QarL QaX.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

 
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
End Qdxx.

Module QaSR.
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
Import QkH Qy0 Qdu QaA Qjw Qa27 QRO QbsY QiY QaxO QxP Qc1 QbIw QaH3 QRz Qb7 Qas QT QU Qdxx Qap QQb Qak QLv Qgn Qi5 QGZ Qsl QQ QcP Qa6 Qtl Qp3 QGz QTk Qab Qai Qhy QJ QaOa QhL Qg2 Qac Qpa Qaa Qbh QaH QFw QN QG Qaz QaJ Qad Qbk.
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
Variable builder:Qas.builder_region.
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
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
pose proof(Qaa.reached_trans _ _ _ _ _ _ At Reach)as Site.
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
reached QG.entry_call boot (function_body guestFn_get_account)c ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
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
End QaSR.

Module QbNC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLr QiY Qc1 QY QceR QnR Qap QZ Qaq QaK Qi5 QaPN QNH QuW Qdh Qaf7 QawH Qac QN Qam.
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
End QbNC.

Module QbtD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QYc Qjw Qbdc QiY Qc1 QT QU Qbjh Qaq Qi5 Qs5 QQ Qaf7 QaxS Qagr QawH Qan QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_sender_key (start h x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_create)h ->
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->rjbL h ev rec h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->readable_target bs tx msg fence first h ev ->
reached(creation_prefix false)h site x ->calls_here site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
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
End QbtD.

Module Qbof.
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
Import Qa0B QcAp Qccq QcS9 Qbk0 QT QU Qba Qap Qc2 QaG QdG QbT Qat Qes QN QZX Qad Qao Qae.

Import QbnJ Qa7b QaqZ QbbA QYc Qbda QLr Qs5 QakC QKU Qrb Qay Qab Qaq QpO QQ QJ.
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
End Qbof.

Module QcZq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbbA QYc QyP Qbjh Qea QN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

 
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
End QcZq.

Module QcZr.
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
Import QmO QpA QY QT Qig Qvv QZ Qaq Qb5 Qbo QaK QEs QkO Qa4 Qs5 QQ QqO Qaf7 QPx Qiu Qan QJ QN QG QeK Qao QbK.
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
mapped x ->active_child x ev ->QJ.entry_call x(strlit "stack_pop")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->finish_or_error rr ->warming_cells x z ev.
Proof.
intros M E Enter Body Fl.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) Enter Qvv.pop_lookup)as ->.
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
mapped x ->active_child x ev ->QJ.entry_call x(strlit "charge_gas")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->finish_or_error rr ->warming_cells x z ev.
Proof.
intros M Ev Enter Body Fl.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) Enter Fn)as ->.
pose proof(charge_exception_unchanged (set_locals ls(dec_clock x)) z tag ex (proj1 M) Body)as Eq.
split;[exact(outer_data x z ev Eq D B)|unfold gas_cell;rewrite(f_equal fst Eq:memory z=memory(set_locals ls(dec_clock x)));reflexivity]. }
split;[exact(outer_charge ev Fe x z _ args p ls rt v (or_introl eq_refl) M Ev Enter Body)|].
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) Enter Fn)as ->.
set(en:=set_locals ls(dec_clock x))in *.
unfold gas_cell;set(addr:=(ev+n2w 168)%w).
assert(Safe:table_writes_separate (function_body guestFn_charge_gas) en addr).
{ apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 M) Ev (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl).
intros i In;apply warming_disjoint;cbn in In;intuition lia. }
exact(run_memory_cell (function_body guestFn_charge_gas) en addr (proj1 M) Safe (_,en)(reached_root _ _) (Qbo.checked_callee _ _ _ _ _ _ (proj1 M) Enter) _ z Body).
Qed.
End Writes.
Lemma expand_warming_cells {F}(start x z o:state 64 F) site ev rec args p ls rt r:
panSem.code start=guest_table ->reached QG.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
warming_cells x z ev.
Proof.
intros Cs Root Here Mx Fe Gap((Sx & Ox) & Bf & Ba) Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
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
End QcZr.

Module QaMN.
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
Import Qa0B QYc Qcon QLr Qbda Qa7b QaqZ QHO QyP QY QT QceR Qbjh Qbof QbNC QcZq Qkz Qap Qaq QbT QPS Qs5 Qzn QQ Qea Qab Qaf7 Qan QJ Qbt Qag QN QZ QnR QcZr QG Qad Qae.
Import QaZr.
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
reached QG.entry_call start(function_body(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->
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
End QaMN.

Module QbYC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QYc QiY QY QT QaX8 QaSR QbNC QbtD QaMN Qpy Qap QaT QZ Qaq QPS Qs5 QwW QQ Qa6 Qab Qagr Qai Qan QJ Qbt Qaa QN QpO QG Qao.
Import QaZr.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_getter_scan input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End QbYC.

Module QM0.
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
Import Qj2 QaKF QsF QnG QQI QaLf QkP QaZq Qb0 QzC QU Qn5 QbX QcR QaO QdN QgO Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QCi QG Qzo Qpc Qm7 Qao QbgD.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 
Definition later_catalog_history {F}(start b:state 64 F):=
(forall bo arr pl rows n bs cell s t,reached QG.entry_call start history_call_site s ->evaluate(history_call,s)=(None,t) ->returned_system_call QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start tx_body s ->
evaluate(tx_body,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell).
End QM0.

Module QbqS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import QaRV QamM QavV QaH2 Qauq Qajw QadB QaHt QwW QmK QaH Qay QaT Qdm Qc5 QoK Qae ReachKey QW1 Qac.
End QbqS.

Module QQ2.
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
Import Qj2 QaKF QsF QnG QQI QaLf QkP QaZq Qb0 QzC QU Qn5 QbX QcR QaO QdN QgO Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QCi QG Qzo Qpc Qm7 Qao QbgD.
Import QM0 QbqS Qb5 Qan QT Qac QJ3 QaPY QHs Qanm Qs5 Qbt QaT QadB QaAM Qak QmN QmK QQ Qab QUi QarU QavC Qawl QTc QSy.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qtm Qaw1 QJu QjA Qmi QKd QaH Qc5 QoK QaR Qb1 QbA QbF Qbf Qgu QaN QaF QcY Qv7 Qfm BBCopy Qaj QiR Qdm Qaq.
Import ListNotations.

 
Definition active_lookup_handles(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=244 \/w2n op=250) ->
forall bs pl rows n bo arr tx log builder msg fence first,
active_warm_driver bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->
lookup_handles (dec_clock x) bs pl rows n bo arr tx log builder msg fence first.

Lemma initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->
lookup_handles a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Ix.
pose proof(proj1(proj1 Ix))as(hp & old & fresh & warm & _ & _ & Lim & Fit & Tx & Fence & Msg & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
exact(conj Floor(conj(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))Ix)).
Qed.
End QQ2.

Module QazY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QwW QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=masked_operand_name op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(masked_operand_name op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Lemma fixed_early_handler_seed input ctxt s0 k lower op (e x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(op=244 \/op=250) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body(launch_fn op)))e(setup_prefix op)z ->inner_read_setup (setup_prefix op)z P) ->
reached QG.entry_call start(function_body(launch_fn op))e ->
reached(started_prefix(function_body(launch_fn op)))e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
calls_here site f args ->QJ.entry_call x f args p ls rt ->fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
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
Import QY Qa4.
Lemma early_handler_seed input ctxt s0 k lower op (e x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(op=244 \/op=250) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body(launch_fn op)))e(setup_prefix op)z ->inner_read_setup (setup_prefix op)z P) ->
reached QG.entry_call start(function_body(launch_fn op))e ->
reached(started_prefix(function_body(launch_fn op)))e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
calls_here site f args ->QJ.entry_call x f args p ls rt ->code_read_seed(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
exact(forget_read_seed _ bs pl rows n bo arr tx log builder msg fence first
(fixed_early_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fr Floor Order J Cb Reach At Low Kind Here En)).
Qed.
Lemma early_handler_target input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->launch_fn op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body f0))e(setup_prefix op)z ->inner_read_setup (setup_prefix op)z P) ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->calls_here site f args ->
forall x p ls rt r z,reached(started_prefix(function_body f0))e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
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
QJ.entry_call x(strlit "warm_address")args p ls rt ->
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
End QazY.

Module QaBc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Import QbbU.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QwW QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=masked_operand_name op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(masked_operand_name op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Lemma inner_dispatch_read input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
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
End QaBc.

Module QZO.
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
Import Qj2 QaKF QsF QnG QQI QaLf QkP QaZq Qb0 QzC QU Qn5 QbX QcR QaO QdN QgO Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QCi QG Qzo Qpc Qm7 Qao QbgD.
Import QM0 QbqS Qb5 Qan QT Qac QJ3 QaPY QHs Qanm Qs5 Qbt QaT QadB QaAM Qak QmN QmK QQ Qab QUi QarU QavC Qawl QTc QSy.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qtm Qaw1 QJu QjA Qmi QKd QaH Qc5 QoK QaR Qb1 QbA QbF Qbf Qgu QaN QaF QcY Qv7 Qfm BBCopy Qaj QiR Qdm Qaq.
Import ListNotations.


Import QQ2 QazY Qal7 Qao8 Qeq Qrd.

Import QaBc.

Import Qcq Qom Qay Qdm Qaq.
 
Definition rejected_watch (start:state 64 HostMemory.HostMemory) lower (code:N->Prop)
(success:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->N->Prop):=
forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
guest_arenas(dec_clock x) ->code(w2n op) ->
~(exists z,success a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.

Theorem priced_read_dispatch_watch input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
active_lookup_handles start lower ->bb_aw_head start lower ->
rejected_watch start lower (fun v=>v=244 \/v=250) (launch_success_at).
Proof.
intros D start U P B AWH.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Lop NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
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
reached QG.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w(w2n op))) ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QZO.

Module QaFF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Import QbbU.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Import QaXP QUZ QCJ Qjf.
Import Qbu Qawn Qa0A.
Lemma paid_after_price op (mid x:S) val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped mid ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
message_setup_state mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes mid bs pl rows n bo arr tx log builder msg fence first ->
priced_address mid ev val ->priced_lookup_key mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price(paid_tail op)) mid site x ->calls_here site(strlit "ext_code_of")args ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(masked_operand_name op)(ev+n2w 240)%w ->
inner_read_setup (funds_setup op)z P ->
reached(funds_setup op)z(paid_price op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(masked_operand_name op)]cost_program ls rt ->
reached QG.entry_call start cost_program(set_locals ls(dec_clock s))) ->
reached(paid_price op)s site x ->lower<=clock x ->
calls_here site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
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
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
reached QG.entry_call start(function_body(opcode_decl op))e ->
reached(funds_setup op)e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
calls_here site f args ->QJ.entry_call x f args p ls rt ->fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
reached QG.entry_call start(function_body(opcode_decl op))e ->
reached(funds_setup op)e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
calls_here site f args ->QJ.entry_call x f args p ls rt ->code_read_seed(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
exact(forget_read_seed _ bs pl rows n bo arr tx log builder msg fence first
(fixed_paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fr Floor Order J Cb Reach At Low Kind Here En)).
Qed.
Lemma paid_handler_read input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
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
End QaFF.

Module QZk.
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
Import Qj2 QaKF QsF QnG QQI QaLf QkP QaZq Qb0 QzC QU Qn5 QbX QcR QaO QdN QgO Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QCi QG Qzo Qpc Qm7 Qao QbgD.
Import QM0 QbqS Qb5 Qan QT Qac QJ3 QaPY QHs Qanm Qs5 Qbt QaT QadB QaAM Qak QmN QmK QQ Qab QUi QarU QavC Qawl QTc QSy.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qtm Qaw1 QJu QjA Qmi QKd QaH Qc5 QoK QaR Qb1 QbA QbF Qbf Qgu QaN QaF QcY Qv7 Qfm BBCopy Qaj QiR Qdm Qaq.
Import ListNotations.


Import QQ2 QazY Qal7 Qao8 Qeq Qrd.

Import QaBc.

Import QaEY BBCall Qbu QCJ QZO Qawn QaFF.
Definition call_lookup_handles(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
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

Definition alive_writer {F}(start:state 64 F) lower:=forall s u e ev rec,reached QG.entry_call start frame_dispatch_call s ->evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->
reached frame_dispatch_call s(function_body guestFn_op_call)e ->reached QG.entry_call start(function_body guestFn_op_call)e ->
state_frame e=state_frame(dispatch_entry s(n2w 241)) ->executing_stack_state s ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
forall site f args,f=strlit "is_account_alive" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body guestFn_op_call))e(rjbL e ev rec)site f args.



Theorem paid_call input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
call_lookup_handles start lower ->bb_aw_head start lower ->
bb_ww_callWS start lower ->bb_ww_callGS start lower ->alive_writer start lower ->bb_disp_res7 start lower ->bb_disp_res6 start lower.
Proof.
intros D start U P B AWH WS GS Alive Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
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
End QZk.

Module Qb51.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QYD Qax QQ Qauq Qan QJ QmK QN QwA QadB Qajw.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.

Import Qab QU QG2 ReachKey QW1 QmN Qrd QJt QaHt QwW Qag Qac Qaq Qae Qaa Qaf.

Import Qawg Qbl Qaad Qxs QxK Qb5.
Import Qao Q5u QaNC QUZ Qa0A Qal7 Qbo Q3u Q77 QbK Qbt QRm.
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
exact(run_memory_cell body en addr (proj1 Mu) Safe (body,en)(reached_root _ _) (Qbo.checked_callee _ _ _ _ _ _ (proj1 Mu) Enter) r t Run).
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
End Qb51.

Module Qa4C.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Import QbbU.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Import QaXP QUZ QCJ Qjf.
Import Qa0A Qb51.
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
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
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
QJ.entry_call x(strlit "warm_address")args p ls rt ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
forall site x args p ls rt,reached(funds_setup op)e site x ->calls_here site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
exact(paid_handler_warm a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba (proj1 Ix) Links W1 W2 J Cb).
Qed.
End Qa4C.

Module QbND.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qb5 Qax Qajw Qade QUZ Qan Qao.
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
End QbND.

Module QblC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Import QbbU.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Import QaXP QUZ QCJ Qjf.
Import Qbu Qawn Qa0A.
Import QbND QaFF Qade QkH QPJ QhL.

Lemma ext_getter_seed (x:S) args p ls rt:
mapped x ->code_read_seed x ->
calls_here (function_body guestFn_ext_code_of)(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->ga_rt(set_locals ls(dec_clock x)).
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
calls_here site(strlit "get_account")args ->sender_site site=false ->
forall v b l ty,reached(funds_setup op)e site v ->
QJ.entry_call v(strlit "get_account")args b l ty ->ga_rt(set_locals l(dec_clock v)).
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
End QblC.

Module QbNE.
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
Import Qj2 QaKF QsF QnG QQI QaLf QkP QaZq Qb0 QzC QU Qn5 QbX QcR QaO QdN QgO Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QCi QG Qzo Qpc Qm7 Qao QbgD.
Import QM0 QbqS Qb5 Qan QT Qac QJ3 QaPY QHs Qanm Qs5 Qbt QaT QadB QaAM Qak QmN QmK QQ Qab QUi QarU QavC Qawl QTc QSy.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qtm Qaw1 QJu QjA Qmi QKd QaH Qc5 QoK QaR Qb1 QbA QbF Qbf Qgu QaN QaF QcY Qv7 Qfm BBCopy Qaj QiR Qdm Qaq.
Import ListNotations.


Import QQ2 QazY Qal7 Qao8 Qeq Qrd.

Import QaBc.

Import QaEY BBCall Qbu QCJ QZO Qawn QaFF.
Import QZk Qa4C.
Import QwW QblC Qade.
End QbNE.

Module QaVK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Import QbbU.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Import QaXP QUZ QCJ Qjf.
Import Qbu Qawn Qa0A.

Import QbJa Qade QaAO.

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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
reached QG.entry_call start(function_body(opcode_decl op))e ->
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
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ Closed _ _ _ _ _ _ (proj1 Ms)H Ok)as Safe;
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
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
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ alive_closed _ _ _ _ _ _ C E (proj1 Scan))as Safe;
pose proof(excluded_reach _ _ alive_closed _ _ _ _ Cu Safe Tail);congruence end.
- match type of Scan with context[if ?b then _ else _]=>destruct b eqn:Cond in Scan end;[|discriminate Scan].
apply andb_true_iff in Scan;pose proof(excluded_reach _ _ alive_closed _ _ _ _ Cu (proj2 Scan) Tail);congruence.
Qed.
End QaVK.

Module QbtE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Import QbbU.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Import QaXP QUZ QCJ Qjf.
Import Qbu Qawn Qa0A.
Import QbND QaFF Qade QkH QPJ QhL.

Import Qbod QaVK QaAO Qanm.
Lemma paid_alive_writer input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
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
End QbtE.

Module QbNF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Import QbbU.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Import QaXP QUZ QCJ Qjf.
Import Qbu Qawn Qa0A.

Import QbJa Qade QaAO.

Import Qad QeH Qbh QaTz QaC QaI QTM Q6K Q77 Qbo QbK QqL Qbl QxK.
Import QawH QaVK QaJ6 QbwS Qb6 Q9X Qpn Qa1 QbMJ Qa19.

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
End QbNF.

Module QceS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Import QbbU.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Import QaXP QUZ QCJ Qjf.
Import Qbu Qawn Qa0A.

Import QbJa Qade QaAO.

Import Qad QeH Qbh QaTz QaC QaI QTM Q6K Q77 Qbo QbK QqL Qbl QxK.
Import QawH QaVK QaJ6 QbwS Qb6 Q9X Qpn Qa1 QbMJ Qa19.

Import QbNF Qcm Qah QHT.

Example paid_keeps_active op:(op=241 \/op=242) ->keeps_key(strlit "ev")leaves_active(funds_setup op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
End QceS.

Module QceT.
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

Import Qbl QiK QUZ Qade QbwS Qb6 QJf QHO QyP QY QT QaW QmG Qkz QiD QdR QZ Qaq Qb5 Qbu Qbo Qcq QTM QPL QbC QqL Qs5 Qzn QQ QmN QeT QbO Qea Qab QaJ6 Q6K Qan QJ Qbt Qag QbE QjC QN QgD Qao.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Qao7.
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
End QceT.

Module QceU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Import QbbU.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Import QaXP QUZ QCJ Qjf.
Import Qbu Qawn Qa0A.

Import QbJa Qade QaAO.

Import Qad QeH Qbh QaTz QaC QaI QTM Q6K Q77 Qbo QbK QqL Qbl QxK.
Import QawH QaVK QaJ6 QbwS Qb6 Q9X Qpn Qa1 QbMJ Qa19.

Import QbNF Qcm Qah QHT.

Import Qig QqO QEs QceS QceT.
Example sender_skip_expansion:excludes_site sender_site sender_clear(discard "extend_memory"[quote_arg])=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sender_after_indexes op(start e m x o:S) ev rec bs pl rows n bo arr tx log builder msg fence first site:
code start=guest_table ->reached QG.entry_call start(function_body(opcode_decl op))e ->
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
destruct(before_mark_state _ _ _ _ _ (Q9X.binding_spine_path sender_site sender_clear sender_closed _
Spine u x site Cu Rest Mk))as(t & Run & Same).
pose proof(mapped_preserved _ _ _ _ E Mm)as Mu.
destruct(sender_flow ev bs pl rows n bo arr tx log builder msg fence first _ u t _ Fe Mu Pu Check ltac:(intros ? ? ? Bad;discriminate Bad) Run)as(_ & It).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_indexes_data t x _ _ _ _ _ _ _ _ _ _ _ _ It (eq_sym Same)).
+ rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+ rewrite Byte;exact(QHT.reached_byte_order _ _ _ _ Rest).
Qed.
End QceU.

Module QaQa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Import QbbU.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Import QaXP QUZ QCJ Qjf.
Import Qbu Qawn Qa0A.

Import QbJa Qade QaAO.

Import Qad QeH Qbh QaTz QaC QaI QTM Q6K Q77 Qbo QbK QqL Qbl QxK.
Import QawH QaVK QaJ6 QbwS Qb6 Q9X Qpn Qa1 QbMJ Qa19.

Import QbNF Qcm Qah QHT.

Import Qig QqO QEs QceS QceT.
Import Qcq QaFF QceU QbtE Qa4C Qanm QgD.
Example cc_no_alive:excludes_site alive_call alive_clear(funds_setup 242)=true.
Proof. vm_compute;reflexivity. Qed.
End QaQa.

Module QbNG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatd Q46 QG2 Qas QT QU QYD Q6O QRm Qba Qax Qaq QSl Qi5 Qac7 Qbc Qbq QZV QQ QjA QEK Q2n Qacv QaWr QadZ Qan QJ QN.
Import QbbU.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEZ Qbx Qab Qaa Qaf QmN QJt Qac Qag Qa17 Qa16 Qao Qrd QwA Qawg QaP4.


Import Qak Qae QNH Qai Qap Qa6 Qa34 QG QcP.
Import SourceSemantics Parameters.
Import extra.


Import QaH Qayj Qa18.


Import QauZ QZ QaO.

Import QbbR QadB QmK QavV QSl Qkz.

Import Qa4B Qs5 Qbt QaT QamM Qdm Qay Qc5 QoK Qb5 QcP.


Import QaRV QKd Qal7 QaNC QaH2 Qauq Qajw QaHt QwW ReachKey QW1.
Import QaXP QUZ QCJ Qjf.
Import Qbu Qawn Qa0A.

Import QbJa Qade QaAO.

Import Qad QeH Qbh QaTz QaC QaI QTM Q6K Q77 Qbo QbK QqL Qbl QxK.
Import QawH QaVK QaJ6 QbwS Qb6 Q9X Qpn Qa1 QbMJ Qa19.

Import QbNF Qcm Qah QHT.

Import Qig QqO QEs QceS QceT.
Import Qcq QaFF QceU QbtE Qa4C Qanm QgD.
Import QaQa QbnI QbXG QaqX QY QaAi QaK QGn QL8 QamW QkH QPJ.

Definition sender_location (op:N)(h x:S)ev(bs:word 64)tx:=
exists pm addr,gas_cell h ev 112=panSem.Word pm /\
(if op=?241 then gas_cell x pm 32=panSem.Word addr
else operand_safe ev(pm+n2w 32)%w /\gas_cell h pm 32=panSem.Word addr) /\
(w2n addr+20<=w2n bs \/ (w2n heap_limit<=w2n addr /\w2n addr+20<=dimword 64) \/heap_account_read true x tx addr).

Lemma sender_runtime op (h x:S) ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
reached(funds_setup op)h site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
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
End QbNG.

Module Qbfg.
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
Import Qaw QaA QlA Q9L QY QT QQQ Qrd QU QOk QYD Q6O QdR QZ Qaq QQ Qg0 QEK QJI Qaf7 Q2n Qbz Qadp Qac Qag QqM QbE Q2b Qbx Qbh QJd QaQ QN Qam Qar QaJ Qc7 QhI Qpt Qad Qao Qae.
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
End Qbfg.

Module QcpK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbl QUZ Qa0A QaP4 Qb6 Q9X QG2 QY QT Qrd QU QZ Qaq Qb5 QSl Qbo QHT QQ Q5u QW1 QEK QbW8 Qab Qbfg Qaf7 Qawg Qaf QJ Qac Qag Qbx QN Q77 QwA Qao QbK.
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
QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->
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
exact(run_memory_cell body en addr (proj1 Mu) Safe (body,en)(reached_root _ _) (Qbo.checked_callee _ _ _ _ _ _ (proj1 Mu) Enter) r t Run).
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
apply(pass_trans s t x ev bs tx msg fence first Jt);apply(data_pass t x ev bs tx msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QHT.reached_byte_order _ _ _ _ At)].
Qed.
End QcpK.

Module Qb52.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaXP QUZ Qa0A Qatd QaEZ QCJ QT Qrd QU Qkz QYD QRm Qba Qal7 Qax QagS Qap QZ Qaq QSl Qjf QaO Qi5 Qac7 Qbc QNH QauZ Qa18 QwW QZV QQ Qa6 Qab QaVK QbJa Qai Q2n Qacv Qawg QadZ Qan QJ Qac Qag Qaa QN QG QwA Qao Qae.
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
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec /\exact_code_seed bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(masked_operand_name op)(ev+n2w 240)%w ->
inner_read_setup (funds_setup op)z P ->
reached(funds_setup op)z(paid_price op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(masked_operand_name op)]cost_program ls rt ->
reached QG.entry_call start cost_program(set_locals ls(dec_clock s))) ->
reached(paid_price op)s site x ->lower<=clock x ->
calls_here site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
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
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
reached QG.entry_call start(function_body(opcode_decl op))e ->
reached(funds_setup op)e site x ->lower<=clock x ->
calls_here site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec /\exact_code_seed bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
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
End Qb52.

Module QcpL.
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
Import QkH Qdu Qaw Qfy Qbl QaA Qpu QaJv QlA QanF QFM Qccl QE8 Qa27 Q9L Qas QT QQQ QU Qba Qavw QaEo QcS Qap Qbg Qak QFS Qi5 QNH Qsl QZV QQ QcP Qcz Qa6 Qat Qtl Qp3 QJI Qab Qai Qbp QJ Qac Qag QTH QfB QPQ Qaa QaPM QaH QaQ QN QG Qaz QaJ Qao QaS QsN Qae.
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
Theorem account_regions_only input ctxt initial k en z ret lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
Theorem ext_sender_regions input ctxt s0 k ex ef v lower (ev sp:word 64) bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia) Sponge Rm Cache Idx Order eq_refl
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

pose proof(Qaa.reached_trans _ _ _ _ _ _ At In)as Hit.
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
End QcpL.

Module QcZs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmO Qbl QUZ Qade Qb6 Q9X QCJ QT Qkz Qax Qig QxK Qaq QaI Qjf Qpn QEs Qbc QHT Qbq Qs5 QwW QQ QqO Qab Qaf7 QceU QbNF QawH Qaf QJ Qac Qag Qbx QN QG Qao.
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
code start=guest_table ->reached QG.entry_call start(function_body(opcode_decl op))e ->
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
destruct(before_mark_state _ _ _ _ _ (Q9X.binding_spine_path sender_site sender_clear sender_closed _
Spine u x site Cu Rest Mk))as(t & Run & Same).
pose proof(mapped_preserved _ _ _ _ E Mm)as Mu.
destruct(outer_tail m ev _ u t Fe Mu Pu Check Run)as(_ & W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(outer_trans m t x ev W);apply(outer_data t x ev (eq_sym Same)).
+ rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+ rewrite Byte;exact(QHT.reached_byte_order _ _ _ _ Rest).
Qed.
End QcZs.

Module QcEg.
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
Import QkH Qaw Qbl QlA QbMJ Q9L Qas QT QQQ QU QaY3 Qap Qajv Qak Qi5 QGZ QQ QcP Qa6 Qtl Qp3 QTk QNF Qab Qaf7 Qai QJ Qaa QFH QaH QaQ QFw QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Lemma optional_witness_dual input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first owns).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm & Ro) Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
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
reached QG.entry_call start(function_body guestFn_get_account_optional)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
reached QG.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached (function_body guestFn_is_account_alive) en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)as(R & Cache & I).
pose proof(scoped_optional_high input ctxt initial k x y _ key lower bs pl rows n bo arr tx log builder msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ Visit At) U P ltac:(lia) Sponge R Cache I Order eq_refl Hi Fit B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split;[apply(lookup_indexes_data y);assumption|].
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit At)as Hit.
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
End QcEg.

Module QcEh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa19 Qbl QlA QaAO QUZ Q9L QbwS Qb6 Qas QCJ QT Qah Qrd Qkz Qax QxK Qcm Qap QaT QZ Qaq Qjf Qi5 QHT QNH QwW QQ Qa6 Qab QcEg Qb52 QaVK QaJ6 Qaf7 QceS QbNF QawH QaQa Qai Qaf Qan QJ Qac Qag Qaa QN QG Qao Qae.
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
frame_record ev ->mapped x ->sender_transit x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->sender_transit y.
Proof.
intros K Fe M I Enter Run;apply(transit_outer x y I).
- exact(sender_charge_step ev bs pl rows n bo arr tx log builder msg fence first Fe x y f args p ls rt rv K M (proj1 I) Enter Run).
- exact(outer_charge ev Fe x y f args p ls rt rv K M (proj1(proj1 I)) Enter Run).
Qed.
End Transit.

Theorem sender_before_transit input ctxt s0 k lower op (a u e z m:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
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
destruct(before_mark_state _ _ _ _ _ (QbwS.sequence_spine_path paid_expand_mark expansion_clear expansion_closed _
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
- rewrite Byte;exact(QHT.reached_byte_order _ _ _ _ Rm).
Qed.
End QcEh.

Module QcEi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QlA QanF QaAO QUZ Qa0A Q9L Qatd Qade QCJ Qc5 QT Qrd Qkz Qal7 Qax Qdm QagS Qap QaT Qaq QSl Qjf Qcq QaO Qi5 Qac7 Qbc Qanm QNH QKd QauZ Qs5 QwW QQ QcP Qa6 QJI Qab QbtE Qb52 QaVK QceT QaJ6 QcpL QaFF Qa4C Qaf7 QcZs QceU QbNF QaQa QcEh Qai Qaf Qan QJ Qac Qag Qaa QN QG QgD Qao QamM QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma paid_code_success_pass input ctxt s0 k lower op (e x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site mark allow:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
reached QG.entry_call start(function_body(opcode_decl op))e ->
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
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ Closed _ _ _ _ _ _ (proj1 Ms)H Ok)as Safe;
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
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
End QcEi.

Module QcZt.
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
Import Qbnf Qbl QaA QY Qrd QU QRm Qba QZ Qaq Qbkp QQ Qat Qxu Qab Qbfg Qaf7 QJ Qac Qag Qad QeC Qae.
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
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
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
End QcZt.

Module QcEj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QlA QaXP QUZ Qa0A Q9L Qatd QaEZ Qade QCJ Qc5 QT Qrd QU Qkz QYD QRm Qba Qal7 Qax Qdm Qap QaT QZ Qaq QSl Qjf Qcq QaO Qi5 Qbc QKd QauZ Qa18 QwW QZV QQ QcP Qa6 Qab QcEi Qb52 QaVK QbJa QcpL Qbfg QcZt Qai Q2n Qacv Qawg Qan QJ Qac Qag Qaa QN QG QwA Qao QamM QoK Qay Qae.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start cost_program en ->lower<=clock y ->mapped en ->frame_record ev ->w2n rec<=w2n ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P en ->lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")orig ->lookup_key en bs tx orig ->
evaluate(cost_program,en)=(Some(panSem.Return rv),y) ->
(forall b ls rt val z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(masked_operand_name op)(ev+n2w 240)%w ->
inner_read_setup (funds_setup op)z P ->
reached(funds_setup op)z(paid_price op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(masked_operand_name op)]cost_program ls rt ->
reached QG.entry_call start cost_program(set_locals ls(dec_clock s))) ->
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
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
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
End QcEj.

Module QaVL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiK QaXP QUZ QaP4 Qade QavV Qc5 QT Qrd QU Qal7 Qax Qdm QaT Qaq QSl QaK Qjf Qcq Qi5 Qbc QKd QQ QSj QjA Qauq Qbfg QcpK Qaf7 QcEj Qai Qawg QtG Qan QJ Qac Qag Qaa QN QG QeK QwA Qao QamM QoK Qay.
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
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=guest_table)by exact C.
pose proof(excluded_reach m ax closed _ _ _ _ Ce Off More);congruence.
+ lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>
lazymatch goal with E:QJ.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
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
End QaVL.

Module QTd.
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
Import Qj2 QaKF QsF QnG QQI QaLf QkP QaZq Qb0 QzC QU Qn5 QbX QcR QaO QdN QgO Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QCi QG Qzo Qpc Qm7 Qao QbgD.
Import QM0 QbqS Qb5 Qan QT Qac QJ3 QaPY QHs Qanm Qs5 Qbt QaT QadB QaAM Qak QmN QmK QQ Qab QUi QarU QavC Qawl QTc QSy.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qtm Qaw1 QJu QjA Qmi QKd QaH Qc5 QoK QaR Qb1 QbA QbF Qbf Qgu QaN QaF QcY Qv7 Qfm BBCopy Qaj QiR Qdm Qaq.
Import ListNotations.


Import QQ2 QazY Qal7 Qao8 Qeq Qrd.

Import QaBc.

Import QaEY BBCall Qbu QCJ QZO Qawn QaFF.
Import QZk Qa4C.
Import QwW QblC Qade.
Import QbNE QbtE.
Import QbNG QaQa QUZ Qjf QaK Qi5.
Import Qagr QaxS Q9L QiY QY Qg2.
Import QaVL Qbfg QlA.

Import QxZ.
 
Definition call_lookup_core(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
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
forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first /\
child_message_links a ev msg /\readable_target bs tx msg fence first x ev.

Import QZO.
Theorem selected_cc_watch input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
call_lookup_core start lower ->bb_aw_head start lower ->
selected_paid_targets start lower ->
rejected_watch start lower (fun v=>v=242) (fun a z _=>launch_success_cc a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
call_lookup_core start lower ->bb_aw_head start lower ->
selected_paid_targets start lower ->
rejected_watch start lower (fun v=>v=241) (fun a z _=>launch_success_call a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QTd.

Module Qbhf.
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
Import QbP QpA QT Qax Qaq Qb5 QKU Qbu QakC QIN QPS Qs5 Qzn QQ QmN Qat Qab Qan QJ Qbt QN Qajw Qae.
Open Scope N_scope.
Definition creation_setup f:=member_name setup_writers f ||bool_decide(f=strlit "get_account").
Definition creation_bad (q:prog 64):=match q with
|panLang.Call _ f _|DecCall _ _ f _ _=>creation_setup f && negb(bool_decide(f=strlit "extend_memory")) && negb(bool_decide(f=strlit "get_account"))
|_=>false end.
Definition creation_forbidden:=Eval vm_compute in grow_bad creation_bad [] 20.




Definition creation_prefix (double:bool):=before_mark create_mark(function_body(if double then guestFn_op_create2 else guestFn_op_create)).


Local Opaque guest_table guestAst evaluate creation_forbidden.
End Qbhf.

Module Q2C.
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
Import Qj2 QaKF QsF QnG QQI QaLf QkP QaZq Qb0 QzC QU Qn5 QbX QcR QaO QdN QgO Qdg Qoq Qai Qoc Qjg Qjy QhA QJ QAA Qly QeB QN QAW QCi QG Qzo Qpc Qm7 Qao QbgD.
Import QM0 QbqS Qb5 Qan QT Qac QJ3 QaPY QHs Qanm Qs5 Qbt QaT QadB QaAM Qak QmN QmK QQ Qab QUi QarU QavC Qawl QTc QSy.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qtm Qaw1 QJu QjA Qmi QKd QaH Qc5 QoK QaR Qb1 QbA QbF Qbf Qgu QaN QaF QcY Qv7 Qfm BBCopy Qaj QiR Qdm Qaq.
Import ListNotations.


Import QQ2 QazY Qal7 Qao8 Qeq Qrd.

Import QaBc.

Import QaEY BBCall Qbu QCJ QZO Qawn QaFF.
Import QZk Qa4C.
Import QwW QblC Qade.
Import QbNE QbtE.
Import QbNG QaQa QUZ Qjf QaK Qi5.
Import Qagr QaxS Q9L QiY QY Qg2.
Import QaVL Qbfg QlA.

Import QxZ.
 

Import QTd Qbhf Qm6 QaaO Q2T QPS Qdm Qom QuN QQ.
Definition creation_handler (d:bool):=function_body(if d then guestFn_op_create2 else guestFn_op_create).
Definition creation_writers (d:bool) {F}(e:state 64 F) ev rec:=
(d=false ->forall site args,calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix d)e(rjbL e ev rec)site(strlit "get_account")args) /\
(forall site f args,(if d then create2_wr f else create_wr f)=true ->f<>strlit "alloc" ->calls_here site f args ->
preserves_invocation(creation_prefix d)e(rjbL e ev rec)site f args) /\
(forall en,reached(creation_handler d)e gc_body en ->gc_writers_at e ev rec en) /\
(forall u2 last2 exn,reached(creation_handler d)e gc_rest2 u2 ->qbb e ev rec u2 ->
evaluate(gc_rest2,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End Q2C.

Module QaE5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYc QTu Q9X Qm6 Qax Qb5 Qbu QbY QbO Qan QJ Qac QN Q2C Qajw.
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
before_mark generic_site(creation_handler d)=QYc.creation_prefix d.
Proof. destruct d;vm_compute;repeat split;reflexivity. Qed.

Lemma generic_entry_prefix d(e en:S):
code e=guest_table ->reached(creation_handler d)e gc_body en ->
exists pre,evaluate(QYc.creation_prefix d,e)=(None,pre) /\state_frame en=state_frame pre.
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
End QaE5.

Module Qdxy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYc QTu Q9X Qm6 Qax Qb5 Qbu QbY QbO Qan QJ Qac QN Q2C Qajw.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.


Import QaE5 QacC QPS QaL Q0j QcAo Qa1S QaqZ QU Qad Qae Qab QQ.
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
End Qdxy.

Module QcpM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYc QacC QcAq QbRU QaqZ Qhx QnR Qap QbT QPS QaL QuW QKc Qdh QQ QbO QjA QaQ QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).


Import alignment.




Import QJ Qdxy QaE5 Qjw QU QaH Qm6 Q2C Qc1 Qac.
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
End QcpM.

Module Qa54.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q98 QaLk QaVz QaUO Q9X QYz Qm6 Qaku QZ Qaq Qbu QaL QbO Qaf7 Qan QJ QN.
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
destruct(Qaku.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & E1 & S1 & P1).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & E2 & S2 & P2).
destruct(Qaku.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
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
End Qa54.

Module QbJb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa5L Q98 QaLk QaVz QaUO Qbs7 QlG QYz Qm6 Qax Qaku Qb5 QaL QQ QbO Qab QJ Qac QN Qajw.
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
exists pc ls rt v mid,QJ.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
caller_path warming_head gc_rest1 w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;eassumption]. Qed.

Lemma warming_origin (en w:S):
mapped en ->reached gc_body en gc_rest1 w ->
exists x p ls rt rv z,caller_path account_mark sender_site x gc_body en /\
QJ.entry_call x(strlit "get_account")sender_args p ls rt /\
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\state_frame w=state_frame z /\
FLOOKUP(locals w)(strlit "sender_address")=FLOOKUP(locals x)(strlit "sender_address").
Proof.
intros M At.
pose proof(sequence_spine_path warming_head warming_clear warming_closed gc_body warming_spine en w gc_rest1 (proj1 M) At eq_refl)as Path.
rewrite sender_shape in Path.
destruct(Qaku.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & E1 & S1 & P1).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & E2 & S2 & P2).
destruct(Qaku.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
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
destruct(Qaku.path_seq _ _ _ _ _ _ Tail eq_refl)as(q & Branch & End).
pose proof(Qaku.path_at _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(rejected_creation_stops _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as <-;split;[exact Frame|].
unfold post;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QbJb.

Module QaBd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QbP Q98 QaE0 QiY Qc1 QlG QY QT Qm6 QaSR Qa54 QbJb QavE Qap QaT QZ QbM Qaq QaK Qi5 QNH QQ QcP Qa6 Qab Qaf7 QaxS Qagr QawH Qai QJ Qac Qaa QN QG Qa8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import QU Q33 Qhx Qbs7 QaZr Qjw QaAp Qtk.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
- unfold gas_cell;apply Keep;intros i In E;apply Qa8.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in In;lia.
Qed.

Theorem reads_from_sender input ctxt s0 k lower(a u h w:S) ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End QaBd.

Module QbS3.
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
Import Qbl QiK QbbA QYc QHO QyP QT QmG Qbof QaaO Qkz Qap QdR QZ Qaq Qb5 QbT QPS QqL Qs5 Qzn QQ QmN QeT QbO Qea Qab Qan QJ Qbt Qag QbE QjC QN QG Qao.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem pair_prefix_light (start e:S) ev rec (second:bool):
panSem.code start=guest_table ->
reached QG.entry_call start(function_body(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->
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
End QbS3.

Module Qa4D.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QbP Q98 QaE0 QiY QT Qm6 QaKe Qa54 QbM Qaq Qbu QaK Qi5 QQ Qab Qaf7 QaxS Qagr QawH QPJ QN Qa7.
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
End Qa4D.

Module QbEB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QYc QT QaX8 Qm6 QbYC QU Qjw QaqZ QcpM QpO QaBd QY Qac QaE5 QbS3 QbNC Qa4D QaMN Qap QaT Qaq QbT QPS Qs5 QQ Qa6 Qagr Qai QJ Qbt Qag Qaa QN QG Q2C.
Import QaZr.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma handler_sender_warm input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End QbEB.
