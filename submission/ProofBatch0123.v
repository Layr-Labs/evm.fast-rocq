From Candidate Require Import ProofBatch0022 ProofBatch0036 ProofBatch0009 ProofBatch0000 ProofBatch0019 ProofBatch0067 ProofBatch0066 ProofBatch0054 ProofBatch0004 ProofBatch0006 ProofBatch0083 ProofBatch0089 ProofBatch0023 ProofBatch0027 ProofBatch0122 ProofBatch0120 ProofBatch0081 ProofBatch0046 ProofBatch0005 ProofBatch0082 ProofBatch0045 ProofBatch0084 ProofBatch0056 ProofBatch0014 ProofBatch0015 ProofBatch0024 ProofBatch0037 ProofBatch0057 ProofBatch0055 ProofBatch0078 ProofBatch0063 ProofBatch0059 ProofBatch0018 ProofBatch0070 ProofBatch0121 ProofBatch0016 ProofBatch0042 ProofBatch0075 ProofBatch0097 ProofBatch0080 ProofBatch0092 ProofBatch0091 ProofBatch0099 ProofBatch0053 ProofBatch0090 ProofBatch0008 ProofBatch0035 ProofBatch0001 ProofBatch0062 ProofBatch0117 ProofBatch0116 ProofBatch0033 ProofBatch0065 ProofBatch0044 ProofBatch0003 ProofBatch0007 ProofBatch0088 ProofBatch0118 ProofBatch0119 ProofBatch0058 ProofBatch0011 ProofBatch0098 ProofBatch0077 ProofBatch0020 ProofBatch0028 ProofBatch0043 ProofBatch0096 ProofBatch0106 ProofBatch0012 ProofBatch0086 ProofBatch0095 ProofBatch0110 ProofBatch0047 ProofBatch0041 ProofBatch0061 ProofBatch0013 ProofBatch0094 ProofBatch0076 ProofBatch0074 ProofBatch0100 ProofBatch0072 ProofBatch0051 ProofBatch0103 ProofBatch0087 ProofBatch0030 ProofBatch0064 ProofBatch0025 ProofBatch0073 ProofBatch0010 ProofBatch0026 ProofBatch0071 ProofBatch0038 ProofBatch0039 ProofBatch0052 ProofBatch0034 ProofBatch0068 ProofBatch0049 ProofBatch0031 ProofBatch0069 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0017 ProofBatch0032 ProofBatch0060 ProofBatch0108 ProofBatch0102 ProofBatch0079 ProofBatch0085 ProofBatch0114 ProofBatch0107 ProofBatch0105 ProofBatch0101 ProofBatch0109.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QbYF.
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
Import asm.
Import QaA QAJ QY QT Qrr QrT QiD Qdm QdR Qaq QaI Qaj QaK QRx Qaby Qa4 Qs5 QQ QnI Qab Qbz QaBF QZ QVA Q7R Qafy QN Qqd Qlm Qaci Qa8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma launch_refund_apart ev base off i:
frame_record ev ->launch_location ev base off ->i<=232 ->i<>112 ->
(base+n2w off)%w<>(ev+n2w i)%w.
Proof.
intros (Floor & Roof & _) [(-> & ->)|Low] I Ne E.
- apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia.
- change(scratchStart<=w2n ev)in Floor;change scratchEnd with 2965299200 in Roof.
rewrite E,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma optional_refund_pointer {F} base off (s t:state 64 F) ev:
mapped s ->frame_record ev ->launch_location ev base off ->active_child s ev ->
evaluate(refund_if_charged,s)=(None,t) ->gas_cell t base off=gas_cell s base off.
Proof.
intros M Fr Loc Ev Run.
rewrite evaluate_eqn in Run;cbn[refund_if_charged evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(function_body guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(scalar_frame_access s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(refund_frame_credit entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(load_cell_word entry ev 64)(load_cell_word entry ev 72)(load_cell_word entry ev 192)Call)as(_ & _ & _ & Other).
unfold gas_cell;apply Other;apply(launch_refund_apart ev base off _ Fr Loc);lia.
Qed.

Lemma reject_branch_pointer {F} base off (s t:state 64 F) ev rec r:
mapped s ->frame_record ev ->launch_location ev base off ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(reject_branch,s)=(r,t) ->finish_or_error r ->gas_cell t base off=gas_cell s base off.
Proof.
intros M Fr Loc Gap Stack Run Flow.
assert(Is:bank_words s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
assert(Parts:exists u v w,evaluate(refund_slot 64 "gas",s)=(None,u) /\
evaluate(refund_slot 72 "reservoir",u)=(None,v) /\evaluate(refund_if_charged,v)=(None,w) /\
evaluate(reject_push_tail,w)=(r,t)).
{ destruct r as[[| | | |rv|tag rv|evt]|];try contradiction Flow.
- destruct(returning_sequence(refund_slot 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence(refund_slot 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & End).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl End)as(w & Cond & Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(quiet_before_throw(refund_slot 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw(refund_slot 72 "reservoir")_ u t rv(proj1(mapped_preserved _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(quiet_before_throw refund_if_charged _ v t rv(proj1(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M)))ltac:(vm_compute;reflexivity) End)as(w & Cond & Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))). }
destruct Parts as(u & v & w & A & B & Cond & Push).
pose proof(light_refund_store_keep s u s ev rec(gas_addr(strlit "ev")64)(Op Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(light_refund_store_keep u v s ev rec(gas_addr(strlit "ev")72)(Op Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(light_optional_refund_keep v w s ev rec Mv Fr Gap Iv Cond)as Iw.
destruct(launch_cell_slot w ev rec base off Fr Gap(proj1 Iw) Loc)as(Cls & _ & Words & Apart & _).
assert(Ptr:gas_cell t base off=gas_cell w base off)by
exact(stack_phrase_kept _ w t ev rec 2 _ _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv) Fr Gap Words Apart Cls Push ltac:(destruct r;exact Flow ||contradiction)).
rewrite Ptr.
rewrite(optional_refund_pointer base off v w ev Mv Fr Loc (proj1(proj1(proj1 Iv))) Cond).
destruct(refund_effect _ _ _ _ A)as(e & reg & g & Act & Amt & Reg & Total & Keep).
destruct(refund_effect _ _ _ _ B)as(e' & _ & _ & Act' & _ & _ & _ & Other).
pose proof(proj1(proj1 Stack))as Ev;unfold active_child in Ev;rewrite Ev in Act;injection Act as <-.
rewrite (proj2(store_keeps_bindings _ _ _ _ A)),Ev in Act';injection Act' as <-.
unfold gas_cell;rewrite Other,Keep by(apply(launch_refund_apart ev base off _ Fr Loc);lia);reflexivity.
Qed.

Theorem rejected_generic_pointer {F} base off (s t:state 64 F) ev rec flag:
mapped s ->frame_record ev ->launch_location ev base off ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
gas_cell t base off=gas_cell s base off.
Proof.
intros M Fr Loc Gap Sx Run Reject.
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).
destruct(rejected_call_before_message s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero & u & last & At & Branch & End & Gl & Mem).

pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:bank_words s u ev rec).
{ apply(light_refund_keep s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
pose proof(reject_branch_pointer base off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch Logic.I)as K.
unfold gas_cell in *;rewrite(f_equal (@memory 64 _)End:memory t=memory last),K.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(launch_refund_apart ev base off _ Fr Loc);lia.
Qed.
End QbYF.

Module QaAq.
Import QaBF QbYF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbt QyP QY QT Qo5 QU QZ Qaq QaC Qb5 QTM QY1 QPL QbC Qao7 Qom QuN QQ Qnb Qea Qab QJ Qag QVA QjC QN Qqd Qao Qau.
Import Qan.
Import Qzn Qbl QdZ Qel QuT QlY Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Lemma retclear_pointer_at {F} base off (x z o:state 64 F) ev rec r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->qbb o ev rec x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->launch_flow r ->
gas_cell z base off=gas_cell x base off.
Proof.
intros Mx Fe Gap Loc((Sx & Ox) & Bx) Run Flow.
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
unfold gas_cell;apply Keep;intros i In.
apply(launch_refund_apart ev base off i Fe Loc);cbn in In;intuition lia.
Qed.

Definition reject_special(p:prog 64):bool:=retclear_site p ||match p with panLang.Store a e=>slot_write[64;72;184]a e |_=>false end.

Definition pointer_bank_at {F} base off (s o:state 64 F) ev rec(x:state 64 F):=
qbb o ev rec x /\gas_cell x base off=gas_cell s base off.

Lemma checked_rejection_pointer_at {F} base off (s t o:state 64 F) ev rec stmt r bound:
checked_extra_effects reject_special bound stmt=true ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->qbb o ev rec s ->
(forall site f args,bound f=true ->call_rbnd f=false ->calls_here site f args ->
preserves_lexical_invocation stmt s(pointer_bank_at base off s o ev rec)site f args) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->pointer_bank_at base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Extra Run Flow.
set(Q:=fun x=>qbb o ev rec x /\gas_cell x base off=gas_cell s base off).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _ (H & Slot);split;[exact(qbb_data o x z ev rec E H)|unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Same:forall x z,memory_globals z=memory_globals x ->Q x ->Q z)
by(intros x z E (H & Slot);split;[exact(qbb_data o x z ev rec E H)|unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Calls:forall site f args,writes_or_reads bound f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s Q site f args).
{ intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q f Ar T M site args Here). }
destruct(call_rbnd f)eqn:B.
2:{ exact(Extra site f args Reg B Here). }
intros x p ls rt r0 z Route (Ix & Slot) Enter Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
unfold call_rbnd in B;apply Bool.orb_true_iff in B as[Stack|Credit].
+ split;[exact(stack_inv_q _ s o ev rec site f args M Fe Gap Stack Here x p ls rt r0 z At Ix Enter Body Fl)|].
destruct(launch_cell_slot x ev rec base off Fe Gap(proj1(proj1 Ix)) Loc)as(Cls & _ & Cell).
exact(eq_trans(proj2(proj2(packet_stack_writer _ s ev rec _ _ M Fe Gap Cls site f args Stack Here x p ls rt r0 z At Cell Enter Body Fl)))Slot).
+ apply bool_decide_spec in Credit;subst f.
split;[exact(credit_inv_light _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)credit_lookup Look)as ->.
rewrite <-Slot;unfold gas_cell.
apply(slot3_body_keep (set_locals ls(dec_clock x))z ev _ [strlit "min"] r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Body).
intros i I;apply(launch_refund_apart ev base off i Fe Loc);cbn in I;intuition lia.
}
refine(lexical_phrase_check stmt s Q Same (fun p=>reject_special p || arithmetic_read_only(arithmetic_reader 5)p) _ _ Calls stmt Check s r t(lr0 _ _)(conj Init eq_refl)Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Same x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1(path_mapped _ _ _ _ M At))Body)Full). }
destruct Full as(Ix & Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold reject_special in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply retclear_shape in Rc;subst q.
exact(conj(retclear_light_r x z o ev rec r0 Mx Fe Gap Ix Body Fl)(eq_trans(retclear_pointer_at base off x z o ev rec r0 Mx Fe Gap Loc Ix Body Fl)Slot)).
+ destruct q;try discriminate Sp.
split;[exact(store_light_q x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)|].
rewrite <-Slot;unfold gas_cell.

pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Body with evaluate(panLang.Store ?a ?v,_)=_ =>
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x v)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction) end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst w Sp (proj1(proj1(proj1(proj1 Ix)))) A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body)));apply(launch_refund_apart ev base off i Fe Loc);cbn in In;intuition lia.
Qed.

Lemma insufficient_pointer_at {F} base off (s t o:state 64 F) ev rec stmt r:
(stmt=cc_reject \/stmt=call_reject) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->qbb o ev rec s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->gas_cell t base off=gas_cell s base off.
Proof.
intros Kind M Fe Gap Loc Init Run Flow.
assert(Check:checked_extra_effects reject_special call_rbnd stmt=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
refine(proj2(checked_rejection_pointer_at base off s t o ev rec stmt r call_rbnd Check M Fe Gap Loc Init _ Run Flow)).
intros site f args On Off;congruence.
Qed.

Definition pointer_bank {F}(s o:state 64 F) ev rec:=pointer_bank_at ev 112 s o ev rec.
End QaAq.

Module QaT4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbl QyP QY Qm6 QZ Qaq Qbu QTM QY1 QbC Qom QuN Qzn QQ Qea Qab Q6K Qan Qbt QaAq QN Qao.
Import QlY QaoL Qa7 QaBF.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Lemma creation_pointer_checks:
checked_extra_effects reject_special(create_direct create_get)(before_mark gc_m1 gc_body)=true /\
checked_extra_effects reject_special(create_direct (fun _=>false))gc_rej1=true /\
checked_extra_effects reject_special(create_direct create_reads)(before_mark gc_m2 gc_rest1)=true /\
checked_extra_effects reject_special(create_direct create_inc)gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma creation_checked_pointer_at {F} base off(s t o:state 64 F) ev rec stmt r writers:
checked_extra_effects reject_special(create_direct writers)stmt=true ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->qbb o ev rec s ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s(pointer_bank_at base off s o ev rec)site f args) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->pointer_bank_at base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Writers Run Flow.
refine(checked_rejection_pointer_at base off s t o ev rec stmt r (create_direct writers) Check M Fe Gap Loc Init _ Run Flow).
intros site f args B Ex Here.
unfold call_rbnd in Ex;apply orb_false_iff in Ex as[Stack Credit].
unfold create_direct in B;rewrite Stack,Credit in B;rewrite !orb_true_iff in B.
destruct B as[[[[Bad|Lt]|Cg]|Bad]|Wr];try discriminate Bad.
- apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;refine(reader_invocation stmt s (pointer_bank_at base off s o ev rec) _ Ar _ M site args Here).
intros x z E _ _ (H & Slot);split;[exact(qbb_data o x z ev rec E H)|unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- apply bool_decide_spec in Cg;subst f.
apply lexical_invocation_from_reached;intros x p ls rt r0 z At (Ix & Slot) Enter Body Fl.
split;[exact(charge_inv_q _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)QTM.charge_lookup Look)as ->.
rewrite <-Slot;unfold gas_cell.
apply(slot3_body_keep (set_locals ls(dec_clock x))z ev _ state_charge_leaves r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I E;destruct Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct Loc as[(-> & ->)|Low].
+ apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ assert(H:w2n ev<=w2n(ev+n2w i)%w)by(destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
apply(f_equal w2n)in E;lia.
- exact(Writers site f args Wr Here).
Qed.
End QaT4.

Module QcEt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb6 Qjr QyP QY Qm6 Qkz Qaq Qbu Qa4 QIN QbC Qom QuN QaL QQ Qea Qab Qan QJ Qbt Qac QaT4 QaAq Qaa QN QYm.
Import QlY QaoL QaBF.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Creation.
Context {F:Type} (base:word 64) (off:N)(en o:state 64 F)(ev rec:word 64).
Local Abbreviation Inv:=(pointer_bank_at base off en o ev rec).
Definition bank_calls p (s:state 64 F) (writers:mlstring->bool):=
forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation p s(pointer_bank_at base off s o ev rec)site f args.

Definition creation_bank_writers:=
bank_calls(before_mark gc_m1 gc_body)en create_get /\
(forall s,reached gc_body en gc_col s ->bank_calls gc_col s create_inc) /\
(forall s,reached gc_body en gc_rest1 s ->bank_calls(before_mark gc_m2 gc_rest1)s create_reads).

Hypotheses (M:mapped en)(Fe:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Loc:launch_location ev base off).

Lemma creation_piece s t p r writers:
checked_extra_effects reject_special(create_direct writers)p=true ->
mapped s ->bank_calls p s writers ->
Inv s ->evaluate(p,s)=(r,t) ->launch_flow r ->Inv t.
Proof.
intros Check Ms Sites (Bank & Slot) Run Flow.
destruct(creation_checked_pointer_at base off s t o ev rec p r writers Check Ms Fe Gap Loc Bank Sites Run Flow)as(Q & E).
exact(conj Q(eq_trans E Slot)).
Qed.

Lemma creation_stage p mark c a b (s t:state 64 F) r first arm:
prefix_target mark [] p=Some(Seq(If c a panLang.Skip)b) ->
checked_extra_effects reject_special(create_direct first)(before_mark mark p)=true ->
checked_extra_effects reject_special(create_direct arm)a=true ->
bank_calls(before_mark mark p)s first ->(forall u,reached gc_body en a u ->bank_calls a u arm) ->
reached gc_body en p s ->Inv s ->evaluate(p,s)=(r,t) ->finish_or_error r ->
Inv t \/exists m last,reached gc_body en b m /\Inv m /\evaluate(b,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Cut K L Start ArmSites Root Is Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c a panLang.Skip)b)u p s /\
reached gc_body en(Seq(If c a panLang.Skip)b)u /\evaluate(Seq(If c a panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ Root Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- exact(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Prefix:forall y v,evaluate(before_mark mark p,s)=(v,y) ->launch_flow v ->Inv y).
{ intros y v E G;exact(creation_piece s y _ v first K Ms Start Is E G). }
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u & last & Path & Site & Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre & Slot).
assert(Iu:Inv u).
{ split;[exact(qbb_data o pre u ev rec(eq_sym Data)Ipre)|].
unfold gas_cell;rewrite <-(f_equal fst Data:memory pre=memory u);exact Slot. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c a panLang.Skip,u)=(v,m) ->launch_flow v ->Inv m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try (injection E as <- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(creation_piece u m _ v arm L (path_mapped _ _ _ _ M Site) (ArmSites u SiteB) Iu E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;destruct(Arm last r Test Go)as(Bank & E).
split;[exact(qbb_frame o last t ev rec Exit Bank)|].
unfold gas_cell;rewrite(f_equal memory Exit:memory t=memory last);exact E.
Qed.

Theorem creation_to_nonce_at t r:
creation_bank_writers -> qbb o ev rec en ->evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
Inv t \/exists m last,reached gc_body en gc_rest2 m /\Inv m /\
evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros (Get & Inc & Reads) Seed Run Flow.
destruct creation_pointer_checks as(K1 & K2 & K3 & K4).
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct(creation_stage _ _ _ _ _ en t r _ (fun _=>false) C1 K1 K2 Get (fun x _ site f args N=>False_rect _ (Bool.diff_false_true N)) (reached_root _ _)(conj Seed eq_refl)Run Flow)
as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
destruct(creation_stage _ _ _ _ _ m last r _ _ C2 K3 K4 (Reads m Visit) Inc Visit Im Rest Flow)
as[(B & Slot)|(u & z & Hit & Iu & Body & Final)].
- left;split;[exact(qbb_frame o last t ev rec Exit B)|].
unfold gas_cell;rewrite(f_equal memory Exit:memory t=memory last);exact Slot.
- right;exists u,z;exact(conj Hit(conj Iu(conj Body(eq_trans Exit Final)))).
Qed.
End Creation.

Definition creation_to_nonce {F}(en o:state 64 F) ev rec M Fe Gap :=
creation_to_nonce_at ev 112 en o ev rec M Fe Gap (or_introl(conj eq_refl eq_refl)).
End QcEt.

Module QdxL.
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
Import HostMemory.
Import extra.
Import QT Qm6 QaoL QaKe QaqC Qa3m QcZD QbJh QceP QcZE QcZF QaT Qaq Qa4 Qom QuN QwW QQ QcP QeT Qab Qai Qan QJ Qac QcEt QaAq QlY Qaa QN Qa7 QG Qbjj Qao.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma bank_increment_nonce input ctxt s0 k lower (a u h o:S) ev rec body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "increment_nonce")args ->
direct_seed (body) h(strlit "increment_nonce") nonce_seed ->
preserves_lexical_invocation(body)h(pointer_bank h o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route (Ix & Slot) Enter Body Fl.
split;[exact(direct_increment_nonce input ctxt s0 k lower a u h o ev rec body site args
D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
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
- exact(nonce_room (Some h) input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(qbb_data o x _ ev rec eq_refl Ix) Slot).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl).
Qed.

Theorem creation_sources_to_nonce input ctxt s0 k lower (a u en o t:S) ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_sources92 ev en ->
qbb o ev rec en ->evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
pointer_bank en o ev rec t \/exists m last,reached gc_body en gc_rest2 m /\pointer_bank en o ev rec m /\
evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start U P Site R Body Low Me Fr Gap (Get & Inc & Others) Init Run Flow.
refine(creation_to_nonce en o ev rec Me Fr Gap t r _ Init Run Flow).
split;[|split].
- intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
exact(room_get_account (Some en) input ctxt s0 k lower a u en o ev rec gc_m1 gc_body site args
D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold create_inc in Name;apply bool_decide_spec in Name;subst f.
exact(bank_increment_nonce input ctxt s0 k lower a u s o ev rec gc_col site args
D U P Site (reached_trans _ _ _ _ _ _ R Rs) Body Low (path_mapped _ _ _ _ Me Rs) Fr Gap Here (Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm & Alive & Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+ apply bool_decide_spec in W;subst f.
exact(creation_warm_room (Some s) s o ev rec site args Ms Fr Gap Warm Here).
+ apply bool_decide_spec in A;subst f.
exact(room_alive (Some s) input ctxt s0 k lower a u s o ev rec gc_m2 gc_rest1 site args
D U P Site (reached_trans _ _ _ _ _ _ R Rs) Body Low Ms Fr Gap Here Alive).
+ apply bool_decide_spec in B;subst f.
exact(room_account_deployable (Some s) input ctxt s0 k lower a u s o ev rec gc_m2 gc_rest1 site args
D U P Site (reached_trans _ _ _ _ _ _ R Rs) Body Low Ms Fr Gap Here Deploy).
Qed.
End QdxL.

Module QaWK.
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
Import HostMemory.
Import extra.
Import Qb6 Qjr QlG QyP QY Qm6 QaoL QaKe Qa3m QUL QaEt QceP QaT Qaq Qbu Qa4 QIN QbC Qom QuN QaL QQ Qab Qai QJ Qac QaT4 QdxL QaAq Qaa QN QG QYm Qbjj QaBF QcEt.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).

Lemma tail_pointer_check:
checked_extra_effects reject_special(create_direct tail_effect)prefix=true.
Proof. vm_compute;reflexivity. Qed.

Lemma start_child_no_return (w last:S) ret:
evaluate(sc_call,w)<>(Some(panSem.Return ret),last).
Proof.
unfold sc_call;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|];[|discriminate].
destruct(clock w=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[res|]z];[destruct res|];try discriminate.
destruct(negb _);discriminate.
Qed.

Definition creation_launch_bank_at base off (en o t:S) ev rec r:=
exists h z w last v,reached gc_body en gc_rest2 h /\qbb o ev rec h /\state_frame t=state_frame z /\
evaluate(gc_rest2,h)=(r,z) /\reached gc_rest2 h sc_call w /\pointer_bank_at base off en o ev rec w /\
evaluate(sc_call,w)=(v,last) /\state_frame t=state_frame last /\
((v=None /\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).

Definition creation_launch_bank (en o t:S) ev rec r:=creation_launch_bank_at ev 112 en o t ev rec r.

Theorem creation_launch_cell base off (en o t:S) ev rec r:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
(pointer_bank_at base off en o ev rec t \/exists h z,reached gc_body en gc_rest2 h /\pointer_bank_at base off en o ev rec h /\
evaluate(gc_rest2,h)=(r,z) /\state_frame t=state_frame z) ->
(forall h,reached gc_body en gc_rest2 h ->bank_calls base off o ev rec prefix h tail_effect) ->
finish_or_error r ->
pointer_bank_at base off en o ev rec t \/creation_launch_bank_at base off en o t ev rec r.
Proof.
intros Me Fr Gap Loc Step0 Sites Flow.
destruct Step0 as[Done|(h & z & At & (Bank & Slot) & Rest & Exit)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->launch_flow v ->pointer_bank_at base off en o ev rec pre).
{ intros pre v Prefix Good.
assert(Step:pointer_bank_at base off h o ev rec pre).
{ refine(creation_checked_pointer_at base off h pre o ev rec _ v tail_effect tail_pointer_check Mh Fr Gap Loc Bank (Sites h At) Prefix Good). }
exact(conj(proj1 Step)(eq_trans(proj2 Step)Slot)). }
assert(Cases:evaluate(prefix,h)=(r,z) \/
exists w last,caller_path sc_mark (Seq sc_call(panLang.Return(panLang.Const(n2w 1)))) w gc_rest2 h /\
reached gc_body en (Seq sc_call(panLang.Return(panLang.Const(n2w 1)))) w /\
evaluate(Seq sc_call(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(checked_prefix_path _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w & last & Path & Visit & _ & Bind).
right;exists w,last;auto.
- exact(throwing_prefix_path _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w & last & Path & Visit & Bind)].
{ left;assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(Check z r Early Go)as(B & E);split;[exact(qbb_frame o z t ev rec Exit B)|].
unfold gas_cell;rewrite(f_equal memory Exit:memory t=memory z);exact E. }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z' & Back & Final);rewrite Rest in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
destruct(Check pre None Exec Logic.I)as(Ipre & Saved).
assert(Iw:pointer_bank_at base off en o ev rec w).
{ split;[exact(qbb_data o pre w ev rec(eq_sym Data)Ipre)|].
unfold gas_cell;rewrite <-(f_equal fst Data:memory pre=memory w);exact Saved. }
pose proof(reached_child _ _ _ _ _ _ (cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;unfold creation_launch_bank_at;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Ret)|(_ & Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as <- <-;
try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+ exfalso;exact(start_child_no_return w last ret Test).
+ change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.

Theorem creation_launch_or_kept input ctxt s0 k lower (a u en o t:S) ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_sources92 ev en ->
(forall h,reached gc_body en gc_rest2 h ->direct_seed prefix h(strlit "increment_nonce") nonce_seed) ->
qbb o ev rec en ->evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
pointer_bank en o ev rec t \/creation_launch_bank en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Sources Tail Init Run Flow.
refine(creation_launch_cell ev 112 en o t ev rec r Me Fr Gap (or_introl(conj eq_refl eq_refl))
(creation_sources_to_nonce input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low Me Fr Gap Sources Init Run Flow) _ Flow).
intros h At.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(path_mapped _ _ _ _ Me At)as Mh.
intros site f args Name Here;unfold tail_effect,create_inc in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(tail_nonce_room (Some h) input ctxt s0 k lower a u h o ev rec site args D U P Site Rh Body Low Mh Fr Gap Here(Tail h At)).
- exact(room_child_message (Some h) input ctxt s0 k lower a u h o ev rec sc_mark gc_rest2 site args D U P Site Rh Body Low Fr Gap Here).
Qed.
End QaWK.

Module Qakf.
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
Import HostMemory.
Import extra.
Import QYc QY Qm6 QaE5 QaFX QUL QaEt QaT Qaq Qa4 QbC QuN Qayj QQ Qab Qai QJ Qac QaWK QaAq Qaa QN QG Q2C Qbjj.
Import Qom.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_pointer_context (d:bool)(e:S) ev rec :=
inputs92 d e ev rec /\
(forall h,reached(creation_handler d)e gc_rest2 h ->
forall w last ex,tail_active h ->reached gc_rest2 h sc_call w ->
evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->indexed_start w) /\
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
launch_target e ev rec pre).

Definition normal_creation_call d (e t:S) ev rec r:=
r=Some(panSem.Return(ValWord(n2w 1))) /\
exists h z w last,reached(creation_handler d)e gc_rest2 h /\qbb e ev rec h /\state_frame t=state_frame z /\
evaluate(gc_rest2,h)=(r,z) /\reached gc_rest2 h sc_call w /\pointer_bank e e ev rec w /\
evaluate(sc_call,w)=(None,last) /\state_frame t=state_frame last.

Theorem creation_run_parent input ctxt s0 k lower (a u e en t:S) d ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->reached(creation_handler d)e gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_pointer_context d e ev rec ->
evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
pointer_bank e e ev rec t \/normal_creation_call d e t ev rec r.
Proof.
intros D start U P Site Handler At Body Low Me Fr Gap ((G & Tail) & Seeds & Setup) Run Flow.
destruct(generic_entry_prefix d e en (proj1 Me) At)as(pre & Exec & Eq).
destruct(Setup pre None Exec Logic.I)as((Banks & Buffer & _) & Entry).
pose proof(qbb_frame e pre en ev rec Eq(conj Banks Buffer))as Init.
assert(Slot:gas_cell en ev 112=gas_cell e ev 112).
{ unfold gas_cell;rewrite(f_equal memory Eq:memory en=memory pre);exact Entry. }
pose proof(reached_trans _ _ _ _ _ _ Handler At)as R.
destruct(creation_launch_or_kept input ctxt s0 k lower a u en e t ev rec r D U P Site R Body Low
(path_mapped _ _ _ _ Me At) Fr Gap (G en At)
(fun h V=>proj1(Tail h(reached_trans _ _ _ _ _ _ At V))) Init Run Flow)
as[(Bt & End)|(h & z & w & last & v & V & Hbank & Zframe & Rest & Call & (Bw & Ptr) & Test & Exit & Cases)].
{ left;exact(conj Bt(eq_trans End Slot)). }
pose proof(reached_trans _ _ _ _ _ _ At V)as Rh.
destruct Cases as[(-> & Ret)|(-> & ex & ->)].
- right;split;[exact Ret|];exists h,z,w,last.
exact(conj Rh(conj Hbank(conj Zframe(conj Rest(conj Call(conj(conj Bw(eq_trans Ptr Slot))(conj Test Exit))))))).
- destruct(indexed_start_throw_parent input ctxt s0 k lower a u w last e ev rec ex
D U P Site (reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ Rh Call))
Body Low Fr Gap (Seeds h Rh w last ex (ex_intro _ ev(ex_intro _ rec(proj1(proj1 Hbank)))) Call Test) Bw Test)as(B & Keep).
left;split;[exact(qbb_frame e last t ev rec Exit B)|].
unfold gas_cell;rewrite(f_equal memory Exit:memory t=memory last);exact(eq_trans Keep(eq_trans Ptr Slot)).
Qed.
End Qakf.

Module Qayl.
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
Import QaFX QaEt.
Import Qmi Qao8 Qj2 QsF BBCall QnG BBCopy QHs QkP QiY QaZq Qb0 Qgu QzC QY Qm6 Qbhe QbEB QaZr Qbji QbtF Qbxd QbNH Qbog QbqT Qa4D QaAp QaBd QavE Qn5 Qav Qdm Qap QaT Qfm Qbf QbF Qaq QcY Qaj Qak QaO Qeq Qtm Qi5 QavC QTc Qavc Qaw1 QbT QgO QNH Qs5 Qb1 Qdg QbA QQ QaR QiR Qoq Qab Qai QaN Qoc Qjg Qjy QhA QJ Qag QAA Qly QeB Qaa QN QSy QAW Qawl QCi Qv7 QG QaF Qzo Qpc Qm7 QM0 QZO QZk QTd Q2C Qbjj Qbhg QbYD QarU.
Import QT Qbu Qjf QcpO QaKe Qa3m QUL Qac Qom Qay QaAM QaEY QQI Q2W Qyz Qb55 QO8 Qdl QcQ QbJg Qcq.
Import Qbab Qadf QcpS QcpT QaE5 QbtC Qtr QuN.
Import Qbxh.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qaf8 QaB7.
Import Qce6 Qakf QY.
Definition watched_launch (watch:option(word 64))(a w:RunState):=
forall anchor,watch=Some anchor ->launch_for w anchor /\gas_cell w anchor 32=gas_cell a anchor 32.

Definition returned_start_at (track:bool) (watch:option(word 64)) (a u:RunState) ev rec :=
exists w mid,watched_launch watch a w /\(track=true ->gas_cell w ev 112=gas_cell a ev 112) /\reached frame_dispatch_call a sc_call w /\qbb a ev rec w /\parent_push_fits w ev /\
launch_index w /\(forall anchor,receipt_contract_site a u anchor ->launch_for w anchor) /\
(exists b,reached frame_dispatch_call a (nonce_tail false)b /\
FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr")) /\
evaluate(sc_call,w)=(None,mid) /\state_frame u=state_frame mid.

Definition returned_start := returned_start_at false None.

Definition creation_tail_publications(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,launch_success_at a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,launch_success_cc a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,launch_success_call a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,launch_success_create a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
guest_arenas(dec_clock x) ->List.In(w2n op)[240;245] ->
forall ev rec tail root stack,current_chain x ev rec tail ->executing_stack_state a ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer a ev ->
forall z,reached_creation a z ev rec (w2n op) ->u=set_locals(locals a)z ->
returned_start a u ev rec ->child_publication start a a u ev rec tail lower /\creation_address a u.


Theorem creation_handler_facts input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->all_creation103 start lower ->
forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->guest_arenas a ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer a ev ->
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->
reached QG.entry_call start(creation_handler d)e ->
state_frame e=state_frame a ->(pair_ready d e ev rec /\
forall h,reached(creation_handler d)e gc_rest2 h ->
direct_seed (before_mark sc_mark gc_rest2) h (strlit "increment_nonce") nonce_seed /\
(forall w,reached gc_rest2 h sc_call w ->parent_push_fits w ev)) /\
creation_pointer_context d e ev rec /\
(forall h,reached(creation_handler d)e gc_rest2 h ->tail_active h ->
forall w last v,reached gc_rest2 h sc_call w ->evaluate(gc_rest2,h)=(Some(panSem.Return v),last) ->marked_launch h w).
Proof.
intros D start U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(all_selected_from_head_fields input ctxt s0 k lower D M U P AWH Src)as H100.
pose proof(all_selected_before_warm start lower M H100)as H99.
pose proof(all_selections_of_warm input ctxt s0 k lower D M U P H99)as H98.
pose proof(all_selections_of_index start lower M H98)as GS.
pose proof(path_mapped _ _ _ _ M Site)as Ma.

assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.

destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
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
destruct(H100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(b1 & p1 & rows1 & n1 & bo1 & arr1 & tx1 & log1 & builder1 & msg1 & fence1 & first1 & _ & _ & _ & Both).
intros d e Op Handler Root Ea.
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(handler_sender_warm input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix & Sender).
destruct(Sites d e Op Handler Ea)as(G & T).
assert(Le:gas_cell e ev 168=gas_cell e msg 152).
{ change(gas_cell(state_frame e)ev 168=gas_cell(state_frame e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(creation_handler d)e gc_body en ->reached gc_body en gc_rest1 w ->
creation_warm_row w ev /\creation_read_entry w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(SourceEntry0 & Warm & Transport & ca & Arg & Owned).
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
assert(Inputs:inputs92 d e ev rec).
{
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
split.
2:{ split;[|exact(proj2(Both d e Op Handler Ea))].
split;[exact Inputs|split].
- intros h AtH;exact(proj2(T h AtH)).
- exact(creation_setup_pointer input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
split.
- split;[exact Prefix|exact(generic_inputs_of_92 input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler Inputs)].
- intros h AtH;split;[exact(proj1(proj2 Inputs h AtH))|].
intros w Sc.
refine(proj2(creation_room_of_inputs input ctxt s0 k lower a u e ev rec d
D U P Site Body Low Fr Gap Handler Inputs _ h w AtH Sc)).
intros en R.
destruct(generic_entry_prefix d e en (proj1 Me) R)as(pre & RunP & Eq).
pose proof(Prefix e None pre (reached_root _ _) I RunP Logic.I)as Ip.
split.
+ exact(qbb_frame e pre en ev rec Eq (conj(proj1 Ip)(proj1(proj2 Ip)))).
+ exact(handler_room_creation input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) en R).
Qed.

Theorem publish_creation_handlers input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->all_creation103 start lower ->
creation_tail_publications start lower ->creation_publications start lower.
Proof.
intros D start U P AWH Src Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Eop:w2n op=240 \/w2n op=245)by(cbn[List.In]in I;intuition congruence).
clear I;assert(NCp:~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[K V];exact(Skip(conj(or_intror K)V))).
pose proof(creation_handler_facts input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb)as Ready.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Start:forall d,w2n op=(if d:bool then 245 else 240) ->
forall z,reached_creation a z ev rec (if d then 245 else 240) ->u=set_locals(locals a)z ->
returned_start a u ev rec).
{ intros d Op z (e & value & t & h & last & Handler & Ea & Hrun & Ez & AtH & Ih & Rlast & Et) Exit.
assert(Decl:function_body(opcode_decl(if d then 245 else 240))=creation_handler d)by(destruct d;reflexivity).
rewrite Decl in Handler,AtH.
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
pose proof(proj2(proj1(Ready d e Op Handler (reached_trans _ _ _ _ _ _ Site Handler) Ea)) h AtH)as(SeedN & Fits).
destruct(tail_return_light input ctxt s0 k lower a u h last a ev rec _ D U P Site Reach Body Low Fr Gap SeedN Ih Rlast)as(w & mid & Sc & Iw & Call & Last).
pose proof(proj2(proj2(Ready d e Op Handler (reached_trans _ _ _ _ _ _ Site Handler) Ea))h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index & b & Rb & Fb).
assert(Row:forall anchor,receipt_contract_site a u anchor ->launch_for w anchor).
{ intros anchor Seed.
assert(Final:state_frame u=state_frame last)by(rewrite Exit;change(state_frame z=state_frame last);now rewrite Ez).
pose proof(Seed d e h ev rec w last Handler Ea AtH Ih Sc Rlast Final)as Contract.
exact(normal_contract_for anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract (proj1(proj1 Ih)) Sc Rlast). }
exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Bad;discriminate Bad|];refine(conj (reached_trans _ _ _ _ _ _ Reach Sc)(conj Iw(conj (Fits w Sc)(conj Index(conj Row(conj _(conj Call _))))))).
{ exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
rewrite Exit;change(state_frame z=state_frame mid);now rewrite Ez,Et. }
destruct Eop as[E|E].
- assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(reached_pair_240 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>proj1(proj1(Ready false e E Rl Re Fe))) Body)as[Ok|(z & Hit & Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start false E z Hit Exit))].
- assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(reached_pair_245 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>proj1(proj1(Ready true e E Rl Re Fe))) Body)as[Ok|(z & Hit & Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start true E z Hit Exit))].
Qed.
End Qayl.

Module QaZs.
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

Import HostMemory.
Import QacC Qnc QY QU Q17 QaT Qaq QFt Qa4 QWo QbC QuN Qs5 QQ QbO Qab Qai QJ Qac Qakf QaAq QVA QN QG Qqd Q2C.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem creation_op_parent input ctxt s0 k lower (a u e t:S) d ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_pointer_context d e ev rec ->
evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
pointer_bank e e ev rec t \/
((exists v,r=Some(panSem.Return v)) /\normal_creation_call d e t ev rec (Some(panSem.Return(ValWord(n2w 1))))).
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Ctx Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(creation_run e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
{ left;destruct(proj2(proj2 Ctx)t _ Early eq_refl)as((B & Pl & _) & Ptr);exact(conj(conj B Pl)Ptr). }
set(en:=set_locals ls(dec_clock caller))in *.
pose proof(fun result=>creation_run_parent input ctxt s0 k lower a u e en mid d ev rec result D U P Site Handler At Body Low Me Fe Gap Ctx)as Step.
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
- destruct(Step _ Throw eq_refl)as[(B & Ptr)|(Bad & _)];[|discriminate Bad].
left;split;[exact(qbb_frame e mid t ev rec Back B)|].
unfold gas_cell;rewrite(f_equal memory Back:memory t=memory mid);exact Ptr.
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:state_frame post=state_frame mid)by exact(Q17.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B & Ptr)|(Eq & h & z & v & last & Visit & Hbank & Zframe & Rest & Reach & W & Test & Exit)].
+ left;pose proof(qbb_frame e mid post ev rec F B)as(Bp & Pp).
assert(Mp:mapped post)by exact(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ Me At)).
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
split.
* apply(qbb_frame e w t ev rec Back).
split;[exact(light_checked_stack_keep post w e ev rec _ 1 _ started_tail_checked Mp Fe Gap Bp Tail Go)|].
exact(proj2(buffered_phrase _ post w ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)Tail Go)).
* destruct(target_slot post ev rec Fe Gap(proj1 Bp))as(Cls & _ & Words & Apart & _).
unfold gas_cell;rewrite(f_equal memory Back:memory t=memory w).
rewrite(stack_phrase_kept _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact Ptr.
+ injection Eq as E;subst val.
assert(Hs:has_word post(strlit "started")(n2w 1))
by(unfold has_word,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return post w _ Hs Tail)as(ret & ->).
right;split;[exists ret;reflexivity|].
split;[reflexivity|];exists h,z,v,last.
assert(Final:state_frame t=state_frame mid).
{ rewrite Back,(QFt.started_skip post w ret Hs Tail);exact F. }
exact(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach(conj W(conj Test(eq_trans Final Exit)))))))).
Qed.
End QaZs.

Module QcZG.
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

Import HostMemory.
Import QY QT QU Q4y Qee Qdm QaT Qaq Qjf Qak QQ QbO Qab Qai QaN QJ Qac Qag QaZs Qakf QVA QmC QN QG QaF Qjt Q2C.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma creation_dispatch_pointer input ctxt s0 k lower (a u:S) op ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=240 \/op=245) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
(forall (d:bool) h,op=(if d then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)h ->
state_frame h=state_frame a ->creation_pointer_context d h ev rec /\
(normal_creation_call d h u ev rec (Some(panSem.Return(ValWord(n2w 1)))) ->gas_cell u ev 112=gas_cell h ev 112)) ->
gas_cell u ev 112=gas_cell a ev 112.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:function_body(opcode_decl op)=creation_handler d)by(rewrite Kind;destruct d;reflexivity).
pose proof(reached_dispatch_entry frame_dispatch_call a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry a(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(dispatch_entry a(n2w op))=guest_table)by exact(proj1 M).
destruct(target_slot a ev rec Fe Gap Sx)as(_ & Hand & _).
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a u (n2w op) kk(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & hnd & Run & Handler & H & _)]).
- destruct(create_handler_return _ a _ z op rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(Ctx & Normal).
assert(Back:state_frame(set_locals(locals a)z)=state_frame t')by exact HEnd.
assert(Slot:gas_cell h ev 112=gas_cell a ev 112)by(unfold gas_cell;now rewrite(f_equal (@memory 64 _)En:memory h=memory a)).
rewrite <-Slot.
destruct(creation_op_parent input ctxt s0 k lower a _ h t' d ev rec _ D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH) Fe Gap Ctx HRun Logic.I)as[(_ & Eq)|(_ & Live)].
+ unfold gas_cell;rewrite(f_equal (@memory 64 _)Back:memory(set_locals(locals a)z)=memory t');exact Eq.
+ apply Normal.
destruct Live as(Ret & b & y & w & last & At & Bh & Ez & Hit & Bw & Start & Test & End).
split;[exact Ret|];exists b,y,w,last.
exact(conj At(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(create_handler_exception _ a _ z op exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
rewrite Decl in AtH,HRun.
destruct(creation_op_parent input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH) Fe Gap (proj1(Ready d h Kind AtH En)) HRun eq_refl)
as[(((St & _) & _) & Keep)|((v & Bad) & _)];[|discriminate Bad].
assert(Slot:gas_cell z ev 112=gas_cell a ev 112).
{ unfold gas_cell in Keep|-*;rewrite(f_equal (@memory 64 _)HEnd:memory z=memory t'),Keep,(f_equal (@memory 64 _)En:memory h=memory a);reflexivity. }
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals HostMemory.HostMemory)HEnd).
pose proof(executing_stack_data t' z ev rec MGz St)as Sz.
pose proof(mapped_preserved _ (dispatch_entry a(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Words).
unfold gas_cell;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End QcZG.

Module QbNJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa9R QkE QT QU Qaj QVi QNC QJ Qac Qag QN QaU Qany.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma normal_to_open (s t:S) ret parent prev msg:
start_bindings s parent prev msg (n2w 2) ->
evaluate(function_body guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists en last z,reached(function_body guestFn_start_child)s open_target en /\
start_bindings en parent prev msg (n2w 2) /\evaluate(open_target,en)=(Some(panSem.Return ret),last) /\
state_frame t=state_frame last /\
reached(function_body guestFn_start_child)s child_prelude (ordinary_entry s) /\
evaluate(child_prelude,ordinary_entry s)=(None,z) /\en=z /\creation_locals s en.
Proof.
intros Bind Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & z & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st) in Body end.
assert(B:start_bindings u parent prev msg (n2w 2)).
{ destruct Bind as(C & Ev & Rec & Msg & Kind);unfold start_bindings,u,has_word;cbn [set_var set_locals code globals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct start_setup_checked as(A & N).
destruct(advance_start_setup _ _ _ _ _ _ _ _ _ A B Body) as (u1 & Step1 & B1 & T1).
destruct(after_raise_guard _ _ _ _ _ _ _ T1) as (Guard & T2).
destruct(advance_start_setup _ _ _ _ _ _ _ _ _ N B1 T2) as (en & Step3 & B3 & T3).
exists en,z,u1;split.
2:{ refine(conj B3(conj T3(conj eq_refl(conj _(conj Step1 _))))).
- eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run].
- change(evaluate(panLang.Skip,u1)=(None,en))in Step3;rewrite evaluate_eqn in Step3;injection Step3 as <-.
split;[reflexivity|].
change(evaluate(child_prelude,set_var(strlit "csnap")(ValWord(n2w 0))s)=(None,u1))in Step1.
apply creation_init_locals;[exact(proj2(proj2(proj2(proj2 Bind))))|].
rewrite evaluate_eqn in Step1;cbn [child_prelude function_body guestFn_start_child body evaluate_body eval set_var set_locals locals] in Step1.
rewrite FLOOKUP_UPDATE,(proj2(proj2(proj2(proj2 Bind)))) in Step1;exact Step1. }
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Step1)]|apply(seq_right_run _ _ u1 u1);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Guard;change(evaluate(panLang.Skip,u1)=(None,u1));rewrite evaluate_eqn;reflexivity]|exact(seq_right_run _ _ _ _ Step3)].
Qed.
End QbNJ.

Module QaQc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaKI QkE Qhb QT QU QaaD QaFX QUL Qdm QbNJ QVi QDW QNC QJ Qac Qag Qbx Qaa QN Qany.
Import Qbab QiY Qjw Qc1.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma normal_sc_open (s t:S) ev rec:
code s=guest_table ->launch_index s ->executing_stack_state s ev rec ->evaluate(sc_call,s)=(None,t) ->
exists msg en z caller last rv,(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals s)key) /\
launch_index en /\has_word en(strlit "kind")(n2w 2) /\
(forall key,key=strlit "cm" \/List.In key resume_args ->FLOOKUP(locals caller)key=FLOOKUP(locals en)key) /\
reached sc_call s child_prelude en /\state_frame en=state_frame s /\
evaluate(child_prelude,en)=(None,z) /\caller=z /\
reached sc_call s open_target caller /\start_bindings caller ev rec msg(n2w 2) /\
evaluate(open_target,caller)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\scalar_locals caller(strlit "csnap"::resume_args).
Proof.
intros C (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & m & ca & sender & sp & fp & T & J & Floor & Cm & Cell & K & From & Read & Ms & Fs & Room & Sp & Fp) ((Ev & Rec & _) & _) Run.
destruct(returning_local_call s t None _ _ Run)as(p & ls & rt & rv & fin & Entry & Body & Exit & _).
assert(At:reached sc_call s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
destruct Entry as(vs & A & L & _).
pose proof(start_scalar_inputs s vs p ls rt C L)as Sc.
change(extra.OPT_MMAP(eval s)QaKI.create_args=Some vs)in A.
cbn[QaKI.create_args extra.OPT_MMAP eval]in A;rewrite Cm,Ms,Fs in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(function_body guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
subst ls.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in * end.
assert(Bind:start_bindings entry ev rec m(n2w 2)).
{ exact(conj C(conj Ev(conj Rec(conj eq_refl eq_refl)))). }
destruct(normal_to_open entry fin rv ev rec m Bind Body)as(caller & last & z & Hit & B & RunO & End & Pre & RunP & Data & Snap & Names).
assert(Keys:scalar_locals caller(strlit "csnap"::resume_args)).
{ intros key [<-|In];[exact Snap|].
destruct(Sc key In)as(w & H);exists w;unfold has_word;rewrite Names by auto;exact H. }
exists m,(ordinary_entry entry),z,caller,last,rv.
split.
{ intros key [-> | ->];rewrite Names by(right;right;cbn;tauto);[symmetry;exact Ms|symmetry;exact Fs]. }
split.
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
destruct(prelude_frame_tables s (ordinary_entry entry) bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts & Ks).
refine(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell(conj Ks(conj From _))))))).
refine(conj _(conj eq_refl(conj eq_refl(conj Room(conj Sp Fp))))).
destruct Read as[Sep|R];[now left|right].
exact(created_key_keep s (ordinary_entry entry) _ _ _ _ _ _ (preserve_reservations_frame s (ordinary_entry entry) bs tx msg fence first eq_refl)R). }
split;[reflexivity|split].
{ intros key In;rewrite Names by tauto.
destruct In as[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity. }
exact(conj(reached_trans _ _ _ _ _ _ At Pre)(conj eq_refl(conj RunP(conj Data
(conj(reached_trans _ _ _ _ _ _ At Hit)(conj B(conj RunO(conj(eq_trans Exit End)Keys)))))))).
Qed.
End QaQc.

Module QaOu.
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
Import Qjw Qc1 QY QU QaaD Qbab Qac Qb56 Qaf8 QN.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma rebind_launch_for (s en:S) anchor:
state_frame en=state_frame s ->launch_index en ->launch_for s anchor ->launch_for en anchor.
Proof.
intros Frame (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & m & _ & _ & sp & fp &
_ & _ & _ & Cm & _ & _ & _ & _ & Ms & Fs & Room & Sp & Fp)
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & cm & ca & sender & _ & _ &
T & J & Floor & _ & Addr & New & Sent & Read & _ & _ & _ & Ptr & _).
pose proof(f_equal globals Frame:globals en=globals s)as G.
pose proof(f_equal memory Frame:memory en=memory s)as W.
rewrite <-G,Sp in Ptr;injection Ptr as <-.
destruct(prelude_frame_tables s en bs pl rows n bo arr tx log builder anchor fence first ca Frame T New)as(Te & Ke).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Te(conj _(conj Floor(conj Cm(conj _(conj Ke(conj _(conj _(conj Ms(conj Fs(conj Room(conj Sp Fp)))))))))))).
- now rewrite G.
- unfold gas_cell;rewrite W;exact Addr.
- unfold gas_cell;rewrite W;exact Sent.
- destruct Read as[Sep|R];[now left|right].
exact(created_key_keep s en _ _ _ _ _ _ (preserve_reservations_frame s en bs tx anchor fence first Frame)R).
Qed.
End QaOu.

Module QbJi.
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
Import QaDb Qb4z Qhb QT QU QaaD Qayl QaT Qaq Qak Qom QuN QQ QaQc Qab Qai QNC QJ Qac Qaa QN QG Qany Qay.
Import Qadf QUL Qbab.
Import Qtr.
Import Qaf8 QaB7 QaOu.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_origin (a caller:S) :=
exists b w,reached frame_dispatch_call a (nonce_tail false)b /\reached frame_dispatch_call a sc_call w /\
FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr") /\
FLOOKUP(globals w)(strlit "frame_mem_ptr")=FLOOKUP(locals w)(strlit "child_mem_mark") /\
(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals w)key).

Import QY.
Definition returned_creation_open_at (track:bool) (watch:option(word 64)) (a u:S) ev rec :=
exists msg caller last rv,watched_launch watch a caller /\(track=true ->gas_cell caller ev 112=gas_cell a ev 112) /\
reached frame_dispatch_call a open_target caller /\start_bindings caller ev rec msg(n2w 2) /\
creation_origin a caller /\(forall anchor,receipt_contract_site a u anchor ->launch_for caller anchor) /\
launch_index caller /\guest_arenas caller /\qbb a ev rec caller /\parent_push_fits caller ev /\
evaluate(open_target,caller)=(Some(panSem.Return rv),last) /\state_frame u=state_frame last /\
exists entry opened frame ready,reached frame_dispatch_call a(function_body guestFn_frame_open)entry /\
has_word entry(strlit "msg")msg /\has_word entry(strlit "kind")(n2w 2) /\state_frame entry=state_frame caller /\
evaluate(function_body guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\
reached frame_dispatch_call a after_open ready /\state_frame ready=state_frame opened /\
scalar_locals ready(strlit "csnap"::resume_args) /\locals ready=locals caller /\
evaluate(after_open,ready)=(Some(panSem.Return rv),last).

Definition returned_creation_open := returned_creation_open_at false None.

Theorem returned_open_at track watch input ctxt s0 k lower (a u:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->returned_start_at track watch a u ev rec ->returned_creation_open_at track watch a u ev rec.
Proof.
intros D start U P Root DRun Cut Fe Gap (w & mid & Tracked & Slot & Rd & Iw & Fits & Index & Tagged & (b & Rb & Fb) & Call & End).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(normal_sc_open w mid ev rec(proj1 Mw)Index(proj1(proj1 Iw))Call)
as(msg & en & z & caller & last & rv & Same & Seed & Kind0 & Names & R & Frame & Pre & Data & At & Bind & RunO & Exit & Keys).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
subst z.
assert(Fit:parent_push_fits en ev)by(change(parent_push_fits(state_frame en)ev);rewrite Frame;exact Fits).
destruct(proj1(launch_forget en) Seed)as(orig & Initial).
pose proof(launch_prelude_for orig input ctxt s0 k lower a u en caller a ev rec D U P Root
(reached_trans _ _ _ _ _ _ Rd R) DRun Cut Fe Gap (path_mapped _ _ _ _ Mw R)
Visit Initial Kind0 Names (qbb_frame a w en ev rec Frame Iw) Pre Fit)as(ForOrig & Room & _).
pose proof(proj2(launch_forget caller)(ex_intro _ orig ForOrig))as Launch.
assert(Base:prelude_indexed en).
{ destruct Seed as(bs & pl & rows & n & bo & arr & tx & log & builder & m & fence & first & cm & ca & sender & sp & fp & T & J & Floor & Cm & Cell & K & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,m,fence,first,cm,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind0(conj Cell K)))))). }
pose proof(indexed_prelude_parent input ctxt s0 k lower a u en caller a ev rec D U P Root
(reached_trans _ _ _ _ _ _ Rd R) DRun Cut Fe Gap (path_mapped _ _ _ _ Mw R)
Base (qbb_frame a w en ev rec Frame Iw) Pre)as(Iz & Keep).
assert(Time:lower<=clock(snd(evaluate(frame_dispatch_call,a))))by(now rewrite DRun).
assert(Origin:creation_origin a caller).
{ exists b,w;refine(conj Rb(conj Rd(conj Fb(conj _ Same)))).
destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & fp &
_ & _ & _ & _ & _ & _ & _ & _ & _ & Fp & _ & _ & FpG).
rewrite FpG,Fp;reflexivity. }
assert(AtCaller:forall anchor,receipt_contract_site a u anchor ->launch_for caller anchor).
{ intros anchor H.
pose proof(rebind_launch_for w en anchor Frame Seed (Tagged anchor H))as StartRows.
exact(proj1(launch_prelude_for anchor input ctxt s0 k lower a u en caller a ev rec D U P Root
(reached_trans _ _ _ _ _ _ Rd R) DRun Cut Fe Gap (path_mapped _ _ _ _ Mw R)
Visit StartRows Kind0 Names (qbb_frame a w en ev rec Frame Iw) Pre Fit)). }
exists msg,caller,last,rv;split.
{ intros anchor Pick.
destruct(Tracked anchor Pick)as(Row & Saved).
pose proof(rebind_launch_for w en anchor Frame Seed Row)as StartRows.
destruct(launch_prelude_for anchor input ctxt s0 k lower a u en caller a ev rec D U P Root
(reached_trans _ _ _ _ _ _ Rd R) DRun Cut Fe Gap (path_mapped _ _ _ _ Mw R)
Visit StartRows Kind0 Names (qbb_frame a w en ev rec Frame Iw) Pre Fit)as(Final & _ & WordKeep).
split;[exact Final|rewrite WordKeep;unfold gas_cell;rewrite(f_equal memory Frame:memory en=memory w);exact Saved]. }
split.
{ intro Yes;rewrite Keep;change(gas_cell(state_frame en)ev 112=gas_cell a ev 112);rewrite Frame;exact(Slot Yes). }
refine(conj Visit(conj Bind(conj Origin(conj AtCaller(conj Launch(conj(creation_open_arenas input ctxt s0 k lower _ a caller D U P Root Visit Time)
(conj Iz(conj Room(conj RunO(conj(eq_trans End Exit)_)))))))))).
destruct Bind as(C & _ & _ & Cm & Kind).
destruct(creation_open_call _ _ _ _ _ _ C Cm Kind Visit RunO)
as(entry & opened & frame & ready & Ro & Msg & K & F & E & Rr & Fr & L & Rest).
exists entry,opened,frame,ready.
refine(conj Ro(conj Msg(conj K(conj F(conj E(conj Rr(conj Fr(conj _(conj L Rest))))))))).
unfold scalar_locals,has_word;rewrite L;exact Keys.
Qed.

Definition returned_open := returned_open_at false None.
End QbJi.

Module QbS6.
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
Import QbqB QY Qhb QT QaW QU Qc6 QaT Qaq Qom QQ Qab QNC QJ Qac Qag QnD QbJi QN QpO Qany Qay.
Import Qbab.
Import Qtr.
Import Qaf8 QaB7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QY.
Import Qayl.
Definition resumed_creation_at (track:bool) (watch:option(word 64)) (a u:S) ev rec :=
exists msg caller last rv,watched_launch watch a caller /\(track=true ->gas_cell caller ev 112=gas_cell a ev 112) /\
reached frame_dispatch_call a open_target caller /\start_bindings caller ev rec msg(n2w 2) /\
creation_origin a caller /\(forall anchor,receipt_contract_site a u anchor ->launch_for caller anchor) /\
launch_index caller /\guest_arenas caller /\qbb a ev rec caller /\parent_push_fits caller ev /\
evaluate(open_target,caller)=(Some(panSem.Return rv),last) /\state_frame u=state_frame last /\
exists entry opened frame ready,reached frame_dispatch_call a(function_body guestFn_frame_open)entry /\
has_word entry(strlit "msg")msg /\has_word entry(strlit "kind")(n2w 2) /\state_frame entry=state_frame caller /\
evaluate(function_body guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\
reached frame_dispatch_call a after_open ready /\state_frame ready=state_frame opened /\
scalar_locals ready(strlit "csnap"::resume_args) /\locals ready=locals caller /\
evaluate(after_open,ready)=(Some(panSem.Return rv),last) /\
exists sp child cr mark mark2 entry0 final out,
FLOOKUP(globals caller)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec /\
frame=ValWord child /\frame_record child /\w2n child+280<=w2n sp /\
FLOOKUP(globals opened)(strlit "cur_cont")=Some(ValWord cr) /\
has_word ready(strlit "child_mark")mark /\has_word ready(strlit "child_mem_mark")mark2 /\
reached frame_dispatch_call a(function_body guestFn_frame_start)entry0 /\mapped entry0 /\
globals entry0=globals opened /\(forall addr,~resume_record_cells cr addr ->memory entry0 addr=memory opened addr) /\
frame_link entry0 cr ev rec (n2w 2) msg /\
gas_cell entry0 cr 48=panSem.Word mark /\gas_cell entry0 cr 56=panSem.Word mark2 /\
evaluate(function_body guestFn_frame_start,entry0)=(Some(panSem.Return out),final) /\
memory_globals u=memory_globals final.

Theorem resume_creation_at track watch (a u:S) ev rec:
mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->returned_creation_open_at track watch a u ev rec ->resumed_creation_at track watch a u ev rec.
Proof.
intros Ma Fe Gap (msg & caller & last & rv & Tracked & Slot & Visit & Bind & Origin & Tagged & Launch & Arena & Q & Room & Run & Exit &
en & opened & frame & ready & Ro & M & K & F & Open & After & AF & Scalars & L & Resumed).
exists msg,caller,last,rv;split;[exact Tracked|];split;[exact Slot|];refine(conj Visit(conj Bind(conj Origin(conj Tagged(conj Launch(conj Arena(conj Q(conj Room(conj Run(conj Exit _)))))))))).
exists en,opened,frame,ready;refine(conj Ro(conj M(conj K(conj F(conj Open(conj After(conj AF(conj Scalars(conj L(conj Resumed _)))))))))).
destruct Bind as(C & Ev & Prev & _).
destruct Arena as(hp & fp & sp & (_ & Fe0 & Se0) & _ & _ & Floor & Low & _).
destruct(executing_scratch_ptr caller ev rec(proj1(proj1 Q)))as(top & H & _ & Le).
rewrite Se0 in H;injection H as <-.
pose proof(f_equal globals F:globals en=globals caller)as G.
rewrite <-G in Ev,Prev,Fe0,Se0.
pose proof(path_mapped _ _ _ _ Ma Ro)as Me.
destruct(frame_open_separation en opened ev fp sp frame (proj1 Me) Ev Fe0 Se0 Floor Low ltac:(lia) Fe Open)as(child & -> & Fr & End & _).
destruct(frame_open_saved_link en opened ev rec(n2w 2)msg _ (proj1 Me) Ev Prev K M Open)
as(c & cr & [= <-] & _ & Cur & OldLink).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Lready:frame_link ready cr ev rec (n2w 2)msg)by(change(frame_link(state_frame ready)cr ev rec(n2w 2)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark & W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2 & W2).
destruct(resume_credit frame_dispatch_call a ready last cr ev rec (n2w 2) msg mark mark2 rv
After (path_mapped _ _ _ _ Ma After) CurR Lready W1 W2 Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Keep & Link & A & B & Body & Fin).
exists sp,child,cr,mark,mark2,entry,final,out.
rewrite G in Se0.
refine(conj Se0(conj Le(conj eq_refl(conj Fr(conj End(conj Cur(conj W1(conj W2(conj LocalStart(conj Men _)))))))))).
refine(conj _(conj _(conj Link(conj A(conj B(conj Body _)))))).
- rewrite Ge;exact(f_equal globals AF).
- intros addr Away;rewrite Keep by assumption;rewrite(f_equal memory AF:memory ready=memory opened);reflexivity.
- change(memory_globals(state_frame u)=memory_globals final);rewrite Exit;exact Fin.
Qed.

Definition resume_creation := resume_creation_at false None.
End QbS6.

Module QcEu.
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
Import QceX.
Import Qjw Qaq0 QiY QxP QY QU QHp Qbab QN Qbk.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_transfer_rows (s en:S) msg hp:
table_heap_frame s en hp hp ->
FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
(forall off,off<=168 ->gas_cell en msg off=gas_cell s msg off) ->
has_word s(strlit "cm")msg ->launch_index s ->
readable_nested_transfer_rows en msg /\exists key,transfer_seed en msg key.
Proof.
intros Frame J Cells Cm (bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & m & recipient & sender & sp & fp &
(R & Ix & Fld & Links) & Log & Mark & Name & Recv & B & Send & A & _).
unfold has_word in Cm,Name;rewrite Cm in Name;injection Name as <-.
pose proof(indexed_table_heap_frame s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
assert(Lift:forall key,readable_key bs tx anchor fence first s key ->readable_key bs tx anchor fence first en key).
{ intros key [K|K];[now left|right].
refine(created_key_keep s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(relocation_heap s en bs tx anchor fence first hp hp Frame X Y)). }
split.
2:{ exists recipient;split;[rewrite Cells by lia;exact Recv|].
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender.
split;[exact Tables|split;[now rewrite J|split;[exact Mark|split;[rewrite Cells by lia;exact Send|split;[exact(Lift sender A)|]]]]].
refine(created_key_keep s en _ _ _ _ _ _ _ B).
intros X Y;exact(proj1(relocation_heap s en bs tx anchor fence first hp hp Frame X Y)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact Tables|].
rewrite J,Cells,Cells by lia;exact(conj Log(conj Send(conj Recv(conj (Lift sender A) (Lift recipient (or_intror B)))))).
Qed.
End QcEu.

Module QcEv.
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
Import ListNotations.
Import Qbn0 Qb5o Qadf Qa12 QY QU QUL QaT QZ Qaq QaK Qcq QNC QJ QaY Qac QbE QbJi Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_capture (start d t s last:S) ev (rec:word 64) child cr sp fp rv lower:
reached QG.entry_call start frame_dispatch_call d ->
evaluate(frame_dispatch_call,d)=(None,t) ->lower<=clock t ->
reached frame_dispatch_call d open_target s ->
evaluate(open_target,s)=(Some(panSem.Return rv),last) ->state_frame t=state_frame last ->
creation_origin d s ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer s ev ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
has_word s(strlit "child_mark")sp ->has_word s(strlit "child_mem_mark")fp ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->
gas_cell t cr 48=panSem.Word sp ->gas_cell t cr 56=panSem.Word fp ->
(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
ready_operand_bank t child cr ->capture_on_switch start d t ev lower.
Proof.
intros Root Run Time Visit Call Exit (b & w & Rb & Rw & Fbw & W & Names) Fr Gap
(p & Ptr & Base & Len & Fit) Fp Sm Fm Cur S48 S56 Upper Ready _ r Cr.
rewrite Cur in Cr;injection Cr as <-.
unfold has_word in Sm,Fm.
rewrite Names in Sm,Fm by auto.
rewrite Fm in W;rewrite W in Fbw;rewrite Fp in Ptr;injection Ptr as <-.
assert(Cut:forall q y,reached frame_dispatch_call d q y ->clock t<=clock y).
{ intros q y Hit;pose proof(reached_return_time _ _ _ _ Hit)as L;rewrite Run in L.
destruct(evaluate(q,y))as[o v]eqn:E;exact(N.le_trans _ _ _ L(evaluate_clock _ _ _ _ E)). }
split.
- exists (nonce_tail false),b,open_target,s,last,rv.
pose proof(reached_return_time _ _ _ _ Visit)as TL;rewrite Run,Call in TL.
refine(conj (or_intror eq_refl)(conj Rb(conj (N.le_trans _ _ _ Time(Cut _ _ Rb))
(conj(or_intror eq_refl)(conj Visit(conj Call(conj (N.le_trans _ _ _ Time TL)(conj(f_equal globals Exit:globals t=globals last) _)))))))).
assert(Mark:load_table(memory t)cr 56=fp)by(change(theWord(gas_cell t cr 56)=fp);now rewrite S56).
rewrite Mark;split;[exact Fbw|split;[exact Fp|]].
assert(Fields:forall i,i<=40 ->load_table(memory t)ev i=load_table(memory s)ev i).
{ intros i Bound;unfold load_table;rewrite Upper;[reflexivity|].
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold saved_buffer;rewrite !Fields by lia;auto.
- split.
+ refine(record_at_exit_run start d t t cr _ _ _ (reached_root _ _) Run eq_refl _).
exists sp,fp;split;[exact S48|split;[exact S56|]].
exists sc_call,w,sc_args;refine(conj (reached_trans _ _ _ _ _ _ Root Rw)(conj _(conj (Cut _ _ Rw)(conj Sm Fm)))).
split;reflexivity.
+ intros c A;pose proof(proj1(proj1 Ready))as B;unfold active_child in A,B;rewrite B in A;now injection A as <-.
Qed.
End QcEv.

Module QbYG.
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
Import ListNotations.
Import Qayg Qbjc QazF Qaq0 QY QT Qah QaW QU QcEu QhB QiZ QdR Qc6 QaT QZ Q8G QbM Qaq Qpr Qbg QaK Qcq Qak QbS Qom QQ QcP Qi7 Qhe QIh Qqu Qab Qai QNC QJ Qqk QbS6 Qjl Qkl Qaa QN QG QgD QGd Qad Qay.
Import Qjw QcEv Qa12 Qbn0 Qac Qag.
Import Qtr Qbxh QceX Qb56 Qaf8 QaB7 Qbk.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_publication_layout track watch input ctxt s0 k lower (d t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call (set_clock k s0) frame_dispatch_call d ->
mapped d ->frame_record ev ->w2n rec+104<=w2n ev ->
unpaired_releases_from QG.entry_call (set_clock k s0) lower ->
saved_pair_words QG.entry_call (set_clock k s0) lower ->lower<=clock t ->
evaluate(frame_dispatch_call,d)=(None,t) ->resumed_creation_at track watch d t ev rec ->
(track=true ->gas_cell t ev 112=gas_cell d ev 112) /\
(forall anchor,watch=Some anchor ->gas_cell t anchor 32=gas_cell d anchor 32) /\
capture_on_switch (set_clock k s0) d t ev lower /\observed_equal d t ev rec /\
(exists caller,reached frame_dispatch_call d open_target caller /\qbb d ev rec caller /\parent_push_fits caller ev /\
(forall i,i<280 ->gas_cell t ev i=gas_cell caller ev i)) /\
creation_address d t /\exists child cr msg,active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\w2n cr+104<=w2n child /\w2n child+280<=w2n rec /\
frame_link t cr ev rec (n2w 2) msg /\placed_frame_buffer t child.
Proof.
intros D Root Md Fr0 Gap0 U Pairs Time Run
(msg & s & last & rv & Tracked & Slot & Visit & (Cs & Ev & Old & Cm & _) & Origin & Tagged & Launch & Arena & Q & Fits & Call & Exit &
en & opened & frame & ready & Ro & M & K & F & Open & After & AF & Scalars & L & Resumed &
sp & child & cr & mark & mark2 & entry & final & out & Sp & Le & -> & Fr & End & Cur & W1 & W2 &
LocalStart & Men & Gentry & Keep & Link & Cell48 & Cell56 & Body & Final).
pose proof(path_mapped _ _ _ _ Md Visit)as Ms.
pose proof(path_mapped _ _ _ _ Md Ro)as Me.
pose proof Launch as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & m & _ & _ & top & _ &
_ & _ & _ & Name & _ & _ & _ & _ & _ & _ & Size & Sc & _).
unfold has_word in Name;rewrite Cm in Name;injection Name as <-.
rewrite Sp in Sc;injection Sc as ->.
destruct Arena as(hp & fp & st & (Hp & Fp & St) & Ord).
rewrite Sp in St;injection St as <-.
pose proof Ord as(_ & Limit & Floor & Low & _).
pose proof(f_equal globals F:globals en=globals s)as Gen.
assert(P:arena_pointers en hp fp msg)by(unfold arena_pointers;rewrite Gen;auto).
pose proof P as(_ & Fe & Se).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt top);lia).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite Gen).
assert(Cont:continuation_word en)by(exists rec;now rewrite Gen).
assert(Em:empty_word en).
{ destruct Q as((((_ & _ & Emp & _) & _) & _) & _);unfold empty_word;rewrite Gen;exact Emp. }
pose proof(returned_frame_open_length en opened ev msg fp msg _ (ValWord child) Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open Post)
as(cc & cr0 & [= <-] & Act & Cur0 & Bottom & Gap & Placed & _).
rewrite Cur in Cur0;injection Cur0 as <-.
destruct(frame_open_disjoint_memory en opened ev(n2w 2)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom(load_cell_word en msg 40)(load_cell_word en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(opening_heap_frame en opened ev (n2w 2) msg hp fp msg _ Me Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[reflexivity|].
intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite (Above a ltac:(lia)),(Preserve Em a A),(f_equal memory F:memory en=memory s);reflexivity. }
assert(Fields:forall i,i<176 ->gas_cell entry msg i=gas_cell s msg i).
{ intros i I;apply HighCell;rewrite frame_slot_offset by lia;lia. }
assert(Ev':active_child entry child)by(unfold active_child;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:gas_cell entry child 112=panSem.Word msg).
{ unfold gas_cell;rewrite Above;[exact Msg|rewrite frame_slot_offset by lia;lia]. }

assert(Registered:forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key).
{ intros key In.
pose proof(proj1(forallb_forall _ _)opening_registered key In)as Qr;apply andb_true_iff in Qr as[C H].
rewrite Gentry,(run_keeps_key key _ C (function_body guestFn_frame_open,en) (proj1 Me) H _ _ Open);exact(f_equal (fun g=>FLOOKUP g key) Gen). }
assert(TableFrame:table_heap_frame s entry hp hp).
{ constructor.
* exact Hp.
* unfold heap_ptr_at;rewrite Gentry;exact Ho.
* exact(proj1(proj2(proj2(proj2(proj2(proj2 Ord)))))).
* exact(conj(N.le_refl _)Limit).
* exact(Registered _ (or_intror(or_introl eq_refl))).
* exact(Registered _ (or_intror(or_intror(or_introl eq_refl)))).
* now rewrite(proj2 Men),(proj2 Ms).
* rewrite(reached_byte_order _ _ _ _ LocalStart),(reached_byte_order _ _ _ _ Visit);reflexivity.
* intros a Small;rewrite Keep,(Heap a ltac:(lia)),(f_equal memory F:memory en=memory s);[reflexivity|].
intros(i & I & ->);rewrite frame_slot_offset in Small by lia;lia. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal")).
{ assert(Check:call_global_check (strlit "journal")(preserves_key (strlit "journal") 10)(function_body guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(full_globals_sound _ _ (preserves_key_sound _ 10) _ Check en opened _ (proj1 Me) Open),Gen;reflexivity. }
pose proof(creation_transfer_rows s entry msg hp TableFrame Journal (fun i I=>Fields i ltac:(lia)) Cm Launch)as Seeds.
destruct Seeds as(Rows & key & Seed).
assert(Paid:readable_start_mode entry child cr msg).
{ split;[exact Rows|]. split.
2:{ destruct(opened_child_handle_layout en opened ev(n2w 2)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3) Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5) Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(fresh_log_fields_memory_frame opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite frame_slot_offset in Later by lia;lia. }
destruct(frame_open_operand_stack en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open)
as(ch & cr0 & base0 & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(readable_paid_start_links input ctxt s0 k lower entry final child cr msg out D U Pairs (N.le_trans _ _ _ Time Cl)
(reached_trans _ _ _ _ _ _ Root LocalStart) Ev' Cur' Fr Bottom Gap Ptr Paid Body)as(Ef & CurF & Watch & _ & Pointer).
assert(Upper:forall a,w2n rec<=w2n a ->memory t a=memory s a).
{ intros a H;rewrite(f_equal fst Final:memory t=memory final),Watch;[apply HighCell;lia|].
split;[right;lia|intro Bad;subst a;rewrite frame_slot_offset in H by lia;lia]. }
pose proof(proj1(proj2 Fr0))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split.
{ intro Yes;unfold gas_cell;rewrite Upper by(rewrite Off by lia;lia);exact(Slot Yes). }
assert(Posted:forall anchor,launch_for s anchor ->
(exists bs tx fence first,created_key t bs tx anchor fence first key) /\gas_cell t anchor 32=gas_cell s anchor 32).
{ intros anchor AtLaunch.
pose proof(launch_for_open s msg anchor Cm AtLaunch)as StartRows.
pose proof(receipt_open_rows s entry msg anchor hp TableFrame Journal (fun i I=>Fields i ltac:(lia)) StartRows)as RowsAtEntry.
pose proof(receipt_start_key input ctxt s0 k lower d t entry final child cr msg key out anchor
D U Pairs Root Run Time LocalStart Ev' Cur' Fr Bottom Gap Ptr
(proj1(proj2 Paid)) (proj2(proj2 Paid)) RowsAtEntry (proj1 Seed) Body Final)as(Key & WordKeep).
split;[exact Key|exact(eq_trans WordKeep(receipt_open_recipient s entry msg anchor hp TableFrame StartRows))]. }
split.
{ intros anchor Pick;destruct(Tracked anchor Pick)as(Row & Saved).
exact(eq_trans(proj2(Posted anchor Row))Saved). }
split.
{ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(opened_operand_bank input ctxt s0 k lower en opened entry final ev(n2w 2)msg fp msg _ child cr out
D Init (reached_trans _ _ _ _ _ _ Root Ro) Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))
Em Ee Cont K M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) CodeRoom Open Gentry Keep
(reached_trans _ _ _ _ _ _ Root LocalStart) Ev' Cur' Fr Ptr (or_intror Paid) U Pairs (N.le_trans _ _ _ Time Cl) Body)as Bank.
unfold has_word in W1,W2;rewrite L in W1,W2.
pose proof Launch as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & saved &
_ & _ & _ & _ & _ & _ & _ & _ & _ & Mk & _ & _ & Fm).
unfold has_word in Mk;rewrite W2 in Mk;injection Mk as <-.
refine(creation_capture _ d t s last ev rec child cr mark mark2 rv lower Root Run Time Visit Call Exit Origin Fr0 Gap0
(proj2 Q) Fm W1 W2 _ _ _ Upper (ready_operand_data final t child cr Final Bank)).
- rewrite(f_equal snd Final:globals t=globals final);exact CurF.
- unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(band_observes_link child cr cr 48 Gap (or_introl eq_refl) ltac:(lia) ltac:(lia)));exact Cell48.
- unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(band_observes_link child cr cr 56 Gap (or_introl eq_refl) ltac:(lia) ltac:(lia)));exact Cell56. }
split.
{ intros a H;rewrite Upper;[exact(proj2(proj1 Q)a H)|].
destruct H as([(i & Small & ->)|Hi] & _);[rewrite Off by lia;lia|lia]. }
split.
{ exists s;refine(conj Visit(conj Q(conj Fits _)));intros i I;apply Upper;rewrite Off by lia;lia. }
split.
{ exists child,cr,msg,key.
split;[unfold active_child;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split.
{ unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(band_observes_link child cr cr 16 Gap (or_introl eq_refl) ltac:(lia) ltac:(lia))).
exact(proj1(proj2(proj2 Link))). }
split.
{ change(gas_cell t child 112=panSem.Word msg).
unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
assert(High:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite frame_slot_offset by lia;lia).
split.
- unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(band_observes_link child cr cr 40 Gap (or_introl eq_refl) ltac:(lia) ltac:(lia))).
exact(proj2(proj2(proj2 Link))).
- split.
+ unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact(proj1 Seed)|].
split;[now right|intro Bad;rewrite Bad,frame_slot_offset in High by lia;lia].
+ split;[exact High|].
intros anchor Site.
exact(proj1(Posted anchor (Tagged anchor Site))). }
exists child,cr,msg.
split;[unfold active_child;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->gas_cell t cr i=gas_cell entry cr i).
{ intros i I Ne;unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(band_observes_link child cr cr i Gap (or_introl eq_refl) I Ne)). }
unfold frame_link;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by lia;lia.
- destruct(frame_open_buffer en opened ev (n2w 2) msg _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Ee Cont K M Open)
as(other & [= <-] & _ & _ & Buffer).
assert(Buf:placed_frame_buffer entry child).
{ refine(buffer_fields_transfer opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold buffer_offset in I;apply Above;rewrite frame_slot_offset by lia;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Hit (or_introl eq_refl))as Emp.
refine(buffer_data_transfer final t child Final _).
assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
exact(proj2(proj2(paid_start_buffer input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs
(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ LocalStart Run Body)) Body Buf))).
Qed.
End QbYG.

Module QaPl.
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
Import Qa19 QbP QlA QaNs QanG Q1W Qjw QUj Qasz QiY Qc1 QfE QT QU Qbhd Qm6 QblD Qbxf Qbxe QbS4 QbtF Qaku Qap QaT QZ Qaq QaK QHp Qi5 QNH QQ QcP Qa6 QbO Qab Qaf7 QawH Qai QJ QaB7 Qaa QN Qha QG Qad Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Local Opaque evaluate guest_table dispatcher guestAst.

Import extra.

Import ListNotations.

Definition deploy_for msg (d s:S):=exists bs pl rows n bo arr tx log builder fence first ca sender ev sp,
w2n sponge_frontier<=w2n bs /\lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\
created_key s bs tx msg fence first ca /\has_word s(strlit "contract_address")ca /\
storage_key_order bs tx /\frame_record ev /\active_child s ev /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
has_word s(strlit "sender_address")sender /\readable_key bs tx msg fence first s sender /\
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).

Lemma receipt_gas_index msg (d s t:S) ev:
deploy_for msg d s ->active_child s ev ->gas_step s t ev ->gas_locals s t ->deploy_for msg d t.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & child & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) Act (G & D & B & W) Names.
unfold active_child in Act,Ev;rewrite Act in Ev;injection Ev as <-.
assert(Outer:outer_frame s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(outer_effect s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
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
Lemma receipt_alive_index msg input ctxt s0 k lower (d s z:S) b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->deploy_for msg d s ->
QJ.entry_call s(strlit "is_account_alive")Q1W.warm_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
deploy_for msg d (set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) (vs & Args & Look & _) Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Q1W.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
destruct(created_alive_post input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post & Pass & Scratch).
pose proof(created_key_keep en z bs tx msg fence first ca Pass
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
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
Lemma receipt_deploy_pass msg input ctxt s0 k lower (d s z:S) b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->deploy_for msg d s ->
QJ.entry_call s(strlit "account_deployable")Q1W.warm_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->
exists child,contract_for(set_var(strlit "deployable")val(set_locals(locals s)z))child msg.
Proof.
intros D start U P At M (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) (vs & Args & Look & _) Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Q1W.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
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
assert(MoveQ:QlA.preserves_regions s q bs tx msg fence first).
{ intros X R;destruct(Move X(Enter X R))as(Y & Ry & Keep).
exists Y;exact(conj(preserve_reservations_frame z q _ _ _ _ _ eq_refl Y Ry)Keep). }
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(indexed_transfer_tables_same_data z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj (eq_trans Jz J)(conj Floor(conj _(created_key_regions s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(readable_key_regions bs tx msg fence first s q sender MoveQ Key).
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.

Theorem receipt_nonce_path msg input ctxt s0 k lower (a u en t:S) branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body en ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped en ->reached gc_body en branch t ->(branch=gc_col \/branch=gc_rest2) ->
(forall w s,reached gc_body en gc_rest1 w ->evaluate(warm_call,w)=(None,s) ->deploy_for msg a s) ->
exists child,contract_for t child msg.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(nonce_branch_path en t branch (proj1 M) At Arms)as(w & Enter & Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite warm_shape,alive_shape in E,Path.
destruct(Qaku.path_seq _ _ _ _ _ _ Path eq_refl)as(s & Warm & Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(mapped_preserved _ _ _ _ Warm Mw)as Ms.
destruct(nonce_bind _ _ _ _ _ _ _ Tail)as(b & ls & rt & v & z & Call & Body & Sh & Ty & Rest).
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(receipt_alive_index msg input ctxt s0 k lower a s z b ls rt v D U P
(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in *.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Body Ms).
pose proof Post as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & ev & sp &
_ & _ & _ & _ & _ & _ & Active & _).
destruct(nonce_after_alive ev q t Mq Active Rest)as(x & Reach & Gas & Names & PathX).
pose proof(receipt_gas_index msg a q x ev Post Active Gas Names)as X.
unfold deploy_site in PathX,Reach.
destruct(nonce_bind _ _ _ _ _ _ _ PathX)as(p & l & ty & val & last & Inp & Check & Shape & Ty2 & End).
pose proof(Qaku.path_at _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(receipt_deploy_pass msg input ctxt s0 k lower a x last p l ty val D U P
(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach) X Inp Check ltac:(lia) _).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After (proj1 journal_globals_fixed)).
Qed.
End QaPl.

Module QaND.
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
Import QkH QbP Q98 Q1W Qjw Qasf Qbs7 QaE0 QiY Qc1 QlG QY QT QU Qm6 QaSR Qan8 QaBD QcpP QaZr Qbji Qa54 QUL QaFE QbJb QavE Qtk Qhx Qap QdR QaT QZ Qaq Q33 QKU QaK Qak QHp Qi5 Qom QNH QwW QQ QcP Qa6 Qab Qaf7 QaxS Qagr QawH Qai Qbz QJ Qac Qag QaB7 QaPl QbE Qaa QN Qha QG Qad Qbk Q2C Qa8.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Definition receipt_entry msg (a s:S) ev:=exists bs pl rows n bo arr tx log builder fence first ca,
frame_record ev /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
gas_cell s ev 168=gas_cell s msg 152 /\linked_slot s msg 152 /\
has_word s(strlit "contract_address")ca /\created_key s bs tx msg fence first ca /\
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
has_word s(strlit "sender_address")sender /\readable_key bs tx msg fence first s sender /\
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).

Lemma receipt_warmed_index msg (a s t:S) ev:mapped s ->receipt_entry msg a s ev ->
evaluate(warm_call,s)=(None,t) ->deploy_for msg a t.
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca &
Fr & Ev & Link & Tr & K & Key & I & Floor & Order & sp & sender & Sp & Low & Name & Read & Fields & J) Run.
destruct(creation_warm_lookup s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names & KeyT & It & Move).
destruct(creation_setter_view s t ev (load_table(memory s)ev 168) ca M K Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Run)
as(en & fin & rv & Entry & Exit & _ & _ & _ & _ & Call).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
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

Theorem receipt_from_sender input ctxt s0 k lower(a u h w:S) ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped h ->named_indexed_sender a h ev bs tx msg fence first ->reached gc_body h gc_rest1 w ->
creation_warm_row w ev /\
(forall ca,has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->
linked_slot h msg 152 ->receipt_entry msg a w ev).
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
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca.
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
- unfold gas_cell;apply Keep;intros i In E;apply Qa8.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in In;lia.
Qed.

Definition receipt_sender_site (a u:S) msg :=
forall (second:bool) e h ev rec w last,
reached frame_dispatch_call a (creation_handler second)e ->state_frame e=state_frame a ->
reached(creation_handler second)e gc_rest2 h ->qbb a ev rec h ->
reached gc_rest2 h sc_call w ->
evaluate(gc_rest2,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->
state_frame u=state_frame last ->
forall en,reached(creation_handler second)e gc_body en ->reached gc_body en gc_rest2 h ->
exists owner bs tx fence first ca,named_indexed_sender a en owner bs tx msg fence first /\
has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152.

Theorem receipt_contract_from_sender input ctxt s0 k lower (a u:S) msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
receipt_sender_site a u msg ->receipt_contract_site a u msg.
Proof.
intros D start U P Site Run Low Sender second e h ev rec w last handler Handler Ea AtH Ih Sc Rlast Final.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
change(reached(creation_handler second)e gc_rest2 h)in AtH.
destruct(handler_nonce_origin second e h (proj1 Me)AtH)as(en & Entry & Path).
pose proof(path_mapped _ _ _ _ Me Entry)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler Entry)as Gc.
destruct(Sender second e h ev rec w last Handler Ea AtH Ih Sc Rlast Final en Entry Path)
as(owner & bs & tx & fence & first & ca & Tables & Addr & K & Link).
assert(Warm:forall b s,reached gc_body en gc_rest1 b ->evaluate(warm_call,b)=(None,s) ->deploy_for msg a s).
{ intros b s Hit Body.
pose proof(proj2(receipt_from_sender input ctxt s0 k lower a u en b owner bs tx msg fence first
D U P Site Gc Run Low Men Tables Hit) ca Addr K Link)as Index.
exact(receipt_warmed_index msg a b s owner (path_mapped _ _ _ _ Men Hit) Index Body). }
destruct(receipt_nonce_path msg input ctxt s0 k lower a u en h gc_rest2 D U P Site Gc Run Low Men Path
(or_intror eq_refl) Warm)as(actual & Contract).
pose proof Contract as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Active & _).
pose proof(proj1(proj1(proj1(proj1 Ih))))as Ev;unfold active_child in Active,Ev;rewrite Active in Ev;injection Ev as <-.
exact Contract.
Qed.
End QaND.

Module QaHx.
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
Import QkH QaJv QRO QbIw QT QU Qap Qak Qq1 Qi5 QQ QcP Qab Qai QJ Qpa Qaa Qbh QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

 
Definition receipt_query {F}(s:state 64 F)bs tx key:=
separated_block_account_key bs key \/
(table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key).

Theorem receipt_getter_record input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
records_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey & BlockKey)].
{ assert(L:lookup_key s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(key_facts_of_lookup s bs tx key (proj2(proj2 Ix)) L)as(Tx & Bl).
exact(account_records_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Tx Bl Ka (proj1 Ix)). }
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(records_effect bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(records_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl) _ _ _ _ Run).
- intros u v E A;exact(records_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(records_frame bs pl rows n bo arr tx log builder msg fence first u v (proj1 A) E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next (proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(records_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(records_heap_words bs pl rows n bo arr tx log builder msg fence first u v hp (proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
exact(records_trans bs pl rows n bo arr tx log builder msg fence first s en last A
(local_resident_records input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit At) U P Opt ltac:(lia) Sponge key
(table_resident_key_frame s en tx 8 20 key Fr TxKey)
(table_resident_key_frame s en bs 72 20 key Fr BlockKey) (Ad key Ka) (proj1 A))).
Qed.
End QaHx.

Module QbYH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QaJv QUZ QaAi QiY Qade QCJ Qc5 QY QT QU Qpy Qdm Qap QaT Qaq QaK Qjf Qcq Qi5 Qa4 QKd QwW QZV QQ Qab Qawn QaVL QaxS Qai Qan QJ Qac QaHx Qpa Qaa QaH QN QG Qao QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma receipt_lookup_word input ctxt s0 k lower (x z:S) bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
w2n sponge_frontier<=w2n bs ->lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
(receipt_query x bs tx key \/ lookup_key x bs tx key) ->has_word(set_locals ls(dec_clock x))(strlit "addr")key ->
gas_cell z msg 32=gas_cell x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg.
destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct Query as[Query|K].
2:{ destruct(key_facts_of_lookup en bs tx key (proj2(proj2 Ien))
(lookup_key_data x en _ _ _ K eq_refl eq_refl eq_refl))as(Tx & Bl).
exact(proj1(proj2(account_records_effect input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Tx Bl Arg (proj1 Ien)))). }
assert(Q:receipt_query en bs tx key).
{ destruct Query as[Low|(Tx & Bl)];[now left|right].
exact(conj(table_resident_key_frame x en _ _ _ _ eq_refl Tx)(table_resident_key_frame x en _ _ _ _ eq_refl Bl)). }
destruct(receipt_getter_record input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Q Arg Ien)as(_ & Kept & _).
exact Kept.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Run).
Qed.

Lemma sender_lookup_word input ctxt s0 k lower op (h x z:S) ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
w2n sponge_frontier<=w2n bs ->
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
reached(funds_setup op)h site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,gas_cell h ev 112=panSem.Word pm /\ operand_safe ev(pm+n2w 32)%w /\
gas_cell h pm 32=panSem.Word addr /\ (op=241 ->gas_cell x pm 32=panSem.Word addr) /\
readable_key bs tx msg fence first x addr) ->
gas_cell z msg 32=gas_cell x msg 32.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(sender_lookup_address op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr & Key & Arg).
exact(receipt_lookup_word input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr
D U P Rp Lz (path_mapped _ _ _ _ M At) Entry Run Fl Floor Ix
(or_introl(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))) Arg).
Qed.

Lemma paid_sender_site_word input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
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
sender_site site=true ->calls_here site(strlit "get_account")args ->
forall x p ls rt r z,reached(funds_setup op)e site x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
gas_cell z msg 32=gas_cell x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(paid_handler_pass input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(cut_invocation_anchor a u e x z funds_mark _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz & Rp).
refine(sender_lookup_word input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz Run Fl (proj1 Lay) Op Me Fr _ At Yes Here En Ix _).
- unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(runtime_readable_sender op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a x addr Reg Key)).
Qed.
End QbYH.

Module QcEw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QYc Qbdc QiY QT QaX8 Qbjh QaMN Qap QaT Qaq QbT QPS QbC QwW QQ Qa6 Qab Qaf7 QbAW QaxS QawH Qai QJ Qbhh QaBF Q7Y QbYH Qaa QN QG Q2C.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_setup_word input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
QaMN.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
launch_cell e ev rec msg 32 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:receipt_root e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
refine(creation_prefix_cell msg 32 start e pre e d ev rec r (or_intror(receipt_root_low e msg Msg)) C Root M Fr Gap _
(creation_pair_cell e ev rec d msg 32 (or_intror(conj Msg eq_refl)) M Scratch Fr Gap) (conj(proj1 Seed)eq_refl) Run Flow).
intros site f args (-> & ->) Here x p ls rt rv z At (Live & Slot0) Enter Body Fl.
destruct Seed as(I & (Idx & Target) & _).
split.
- refine(proj1(readable_above_anch input ctxt s0 k lower a u e e ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(creation_runtime start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret
C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite <-Slot0.
destruct(cut_invocation_anchor a u e x z create_mark (function_body guestFn_op_create) site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
destruct(creation_reached_cells start e x ev rec site args C Root M Fr Gap I At Here)as((Outer & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(outer_effect e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells & Pass).
destruct Outer as(Dom & B & Keys & Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(runtime_readable_sender 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>readable_key_regions bs tx msg fence first e x addr Pass))
as(pm & key & Ptr & Safe & Old & Now & Mode).
destruct(readable_create_argument e x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode))))) Slot)as(addr & Addr & Key).
exact(receipt_lookup_word input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ M At) Enter Body Fl Floor Ix
(or_introl(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))) Addr).
Qed.
End QcEw.

Module QaRW.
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
Import QiY QY QbJe QbJd QaZr Qav Qdm Qtk Qap QaT Qaq Qcq Qak Qtm Qi5 Qavc Qaw1 QbT QNH Qs5 QQ Qab Qai QJ Qac Qag QaB7 QaND Qaa QN Qha QG Qgo Qxt QaS Qay QYc Qm6 Qan8 Qjw QU QbC QcEw QaBF Q2C.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Lemma receipt_handler_sender input ctxt s0 k lower (a u:RunState) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer a ev ->guest_arenas a ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->gas_cell a ev 168=gas_cell a msg 152 ->
linked_slot a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
forall d e,reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->launch_cell e ev rec msg 32 pre) /\
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.

pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(indexed_transfer_tables_same_data a e bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
split.
{ exact(creation_setup_word input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
intros en AtG.
pose proof(handler_indexed_fields input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(handler_sender_indexed input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) Journal G)as(Prefix & Sender).
assert(Le:gas_cell e ev 168=gas_cell e msg 152).
{ change(gas_cell(state_frame e)ev 168=gas_cell(state_frame e)msg 152);rewrite Ea;exact Link. }
destruct(Sender en AtG)as(Src & Warm & Transport & ca & Arg & Owned).
split;[exact(Warm Le)|exists ca;exact(conj Arg(conj Owned (Transport(warm_link_data a e msg Ea Init))))].
Qed.

Lemma receipt_handler_contract input ctxt s0 k lower (a u:RunState) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer a ev ->guest_arenas a ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->gas_cell a ev 168=gas_cell a msg 152 ->
linked_slot a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
receipt_contract_site a u msg.
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
refine(receipt_contract_from_sender input ctxt s0 k lower a u msg D U P Site Body Low _).
intros d e h owner r w last Handler Ea AtH Ih Sc Rlast Final en AtG Hit.
destruct(proj2(receipt_handler_sender input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links d e Handler Ea) en AtG)as(Seed & ca & Rest).
exists ev,bs,tx,fence,first,ca;exact(conj Seed Rest).
Qed.
End QaRW.

Module QaLv.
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
Import HostMemory.
Import extra.
Import Qjw Q8M QU Qm6 Qan8 QUL Qdm Qtk QaT QaK QQ Qab Qai QJ QaB7 QaPl Qaf8 QaND Qaa QN QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem receipt_child_launch input ctxt s0 k lower (a u en h w t:S) ev rec r bs tx msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
reached gc_body en gc_rest2 h ->executing_stack_state h ev rec ->
reached gc_rest2 h sc_call w ->evaluate(gc_rest2,h)=(r,t) ->create_flow r ->
launch_for w msg.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link AtH Stack Sc Run Flow.
assert(Ready:forall w,reached gc_body en gc_rest1 w ->receipt_entry msg a w ev).
{ intros w0 At;exact(proj2(receipt_from_sender input ctxt s0 k lower a u en w0 ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached gc_body en branch h ->(branch=gc_col \/branch=gc_rest2) ->
exists child,contract_for h child msg).
{ intros branch h0 At Kind;refine(receipt_nonce_path msg input ctxt s0 k lower a u en h0 branch
D U P Site R Body Low M At Kind _).
intros w0 s Hit Warm;exact(receipt_warmed_index msg a w0 s ev (path_mapped _ _ _ _ M Hit)(Ready w0 Hit)Warm). }
destruct(Contract _ _ AtH (or_intror eq_refl))as(child & Packet).
pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Named & _).
pose proof(proj1(proj1 Stack))as Active.
unfold active_child in Named,Active;rewrite Active in Named;injection Named as <-.
exact(flow_contract_for msg input ctxt s0 k lower a u h w t ev rec r D U P Site
(reached_trans _ _ _ _ _ _ R AtH) Body Low Packet Stack Sc Run Flow).
Qed.
End QaLv.

Module QcZH.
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
Import HostMemory.
Import extra.
Import QbP Qbl Q1W Qjw Qc1 QbIw QY QT QU Qm6 Qa8z QaAp QavE Qpy QaT Qaq Qbu QNH QwW QQ Qab Qai QlH Qan QJ QaAq QaND QlY Qey Qpa QkA Qaa QPJ QN Qa7 QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma receipt_read_seed msg (a s:S) ev:
receipt_entry msg a s ev ->creation_read_entry s ev.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca &
Fr & Ev & Link & Tr & K & Key & I & Floor & Order & sp & sender & Sp & Low & Name & Read & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
do 9 (split;[assumption|]). exists sp,sender;exact(conj Sp(conj Low(conj Name Read))).
Qed.

Lemma creation_alive_word msg input ctxt s0 k lower (a u s o:S) ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->receipt_entry msg a s ev ->
calls_here site(strlit "is_account_alive")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s(pointer_bank_at msg 32 s o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (Ix0 & Slot) Enter Body Fl.
split;[exact(direct_alive_readable input ctxt s0 k lower a u s o ev rec gc_m2 gc_rest1 site args
D U P Site R DRun Low M Fr Gap Here (creation_alive_seed s ev M (receipt_read_seed msg a s ev Seed))
x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite <-Slot.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Q1W.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & _ & _ & _ & _ & Rest)].
2:{ exfalso;exact(no_call_reach _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct(receipt_warmed_index msg a s w ev M Seed Warm)as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & child & sp & Floor & Ix & Created & K & _).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(no_dispatch_nonfee_error(strlit "is_account_alive")ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock w)) z ex (proj1 Mx) Body). }
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Q1W.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(lookup_indexes_frame w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep w en bs tx msg fence first ca (preserve_reservations_frame w en _ _ _ _ _ eq_refl)Created)as Cx.
destruct(created_key_reads en bs tx msg fence first ca Cx(proj2(proj2 Index)))as(Tx & Bl).
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
cbn[function_body body guestFn_is_account_alive]in V,Body.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ V Body)
as(values & b & l & ty & val & mid & last & Eval & Lk & AtB & Read & Tail & Post & Frame & ClockEq).
cbn[extra.OPT_MMAP eval]in Eval;assert(Ka:has_word en(strlit "addr")ca)by exact Addr;rewrite Ka in Eval;injection Eval as <-.
assert(Fo:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
assert(C:panSem.code en=guest_table)by exact(proj1 Mx).
unfold lookup_code in Lk;rewrite C,Fo in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
lazymatch type of Read with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(evaluate_clock _ _ _ _ Post)as Ct;cbn[set_var set_locals clock]in Ct.
assert(Tm:lower<=clock mid).
{ lia. }
pose proof(local_resident_records input ctxt s0 k y mid val lower bs pl rows n bo arr tx log builder msg fence first
D AtB U P Read Tm Floor ca (table_resident_key_frame en y _ _ _ _ eq_refl Tx)
(table_resident_key_frame en y _ _ _ _ eq_refl Bl) eq_refl
(runtime_tables_data en y _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Index)eq_refl eq_refl eq_refl))as G.
lazymatch type of Post with evaluate(?q,?st)=_=>set(tail:=q)in Post;set(sx:=st)in Post end.
pose proof(mapped_preserved _ _ _ _ Read Mx)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check sx last _ (proj1 My) Post)as Data.
unfold gas_cell;rewrite(f_equal memory Frame:memory z=memory last),(f_equal fst Data:memory last=memory mid).
exact(proj1(proj2 G)).
Qed.
End QcZH.

Module QdxM.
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
Import HostMemory.
Import extra.
Import QyW Qti QY QT Qm6 QaoL QbAT QUL QaEt Qkz Qav QaT Qaq Qbu Qak Qa4 Qom QQ QeT Qab Qai QfH Qan QJ QaWK QcEt QaAq QlY Qaa QN Qa7 QG Qqg.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_child_word msg input ctxt s0 k lower (a u h o:S) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
w2n(msg+n2w 32)%w+8<=scratchStart ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "child_message")args ->
preserves_lexical_invocation(before_mark mark body)h(pointer_bank_at msg 32 h o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Below Fe Gap Here x p ls rt r z Route (Ix & Fits) Enter Body Fl.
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
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct(constructed_child_message_footprint(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
rewrite <-Fits;unfold gas_cell;apply Outside;left;lia.
Qed.

Theorem creation_recipient_launch msg input ctxt s0 k lower (a u en o t:S) ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart ->
creation_bank_writers msg 32 en o ev rec ->
(forall h,reached gc_body en gc_rest2 h ->forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation(before_mark sc_mark gc_rest2)h(pointer_bank_at msg 32 h o ev rec)site(strlit "increment_nonce")args) ->
qbb o ev rec en ->evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
pointer_bank_at msg 32 en o ev rec t \/creation_launch_bank_at msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Below Writers Inc Init Run Flow.
refine(creation_launch_cell msg 32 en o t ev rec r Me Fr Gap (or_intror Below)
(creation_to_nonce_at msg 32 en o ev rec Me Fr Gap (or_intror Below) t r Writers Init Run Flow) _ Flow).
intros h At site f args Name Here;unfold tail_effect,create_inc in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc h At site args Here).
- exact(creation_child_word msg input ctxt s0 k lower a u h o ev rec sc_mark gc_rest2 site args D U P Site
(reached_trans _ _ _ _ _ _ R At) Body Low Below Fr Gap Here).
Qed.
End QdxM.

Module QdxN.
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
Import HostMemory.
Import extra.
Import QbP QaNs Q1W Qjw Qc1 QT Qm6 QaX7 QblD Qbhe QbqR QaAp QavE QaT Qaq Qbu QNH QwW QQ QcP QeT Qab Qai QlH Qan QJ QcZH QaPl QaAq QaND QlY QkA Qaa QN Qa7 QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_deploy_word msg input ctxt s0 k lower (a u s o:S) ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->receipt_entry msg a s ev ->
calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s(pointer_bank_at msg 32 s o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (Ix0 & Slot) Enter Body Fl.
split;[exact(direct_account_deployable input ctxt s0 k lower a u s o ev rec gc_m2 gc_rest1 site args
D U P Site R DRun Low M Fr Gap Here (creation_deploy_seed input ctxt s0 k lower a u s ev D U P Site R DRun Low M (receipt_read_seed msg a s ev Seed))
x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite <-Slot.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Q1W.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite warm_shape,alive_shape in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(receipt_alive_index msg input ctxt s0 k lower a w fin b l ty val D U P
(reached_trans _ _ _ _ _ _ Site Hit)(mapped_preserved _ _ _ _ Warm M)
(receipt_warmed_index msg a s w ev M Seed Warm) E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in *.
pose proof Post as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & f0 & i0 & ca0 & sender0 & child & sp0 & _ & _ & _ & _ & _ & _ & Active & _).
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Call (mapped_preserved _ _ _ _ Warm M)).
destruct(deploy_after_alive child q x site args Mq Active Rest Here)as(G & Names & ->).
destruct(receipt_gas_index msg a q x child Post Active G Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & owner & sp &
Floor & Ix & Created & K & Order & Owner & Ev & Sp & SpLow & _).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Q1W.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in *.
pose proof(preserve_reservations_frame x en bs tx msg fence first eq_refl)as Enter.
exact(proj1(deploy_post_word input ctxt s0 k en z owner sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) U P Body Lz Ev Sp SpLow Floor Order Addr (created_key_keep x en bs tx msg fence first ca Enter Created)
(lookup_indexes_frame x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))).
Qed.
End QdxN.

Module QdxO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbP Q98 QaE0 QiY QT Qm6 QaKe Qa54 Qa4D QaBd QaT Qbu QwW QQ Qab Qaf7 QawH Qai Qan QJ QaAq QbYH QlY Qaa QN Qa7 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma creation_sender_word input ctxt s0 k lower (a u h o:S) ev rec bs tx msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
calls_here site(strlit "get_account")args ->
preserves_lexical_invocation(before_mark gc_m1 gc_body)h(pointer_bank_at msg 32 h o ev rec)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Gap
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & _)
Here x p ls rt r z Route (Ix0 & Slot) Enter Body Fl.
split.
{ refine(direct_get_account input ctxt s0 k lower a u h o ev rec gc_m1 gc_body site args
Decl U P Site R DRun Low M Fr Gap Here (sender_runtime h M _) x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
rewrite <-Slot.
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
pose proof Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct(cut_invocation_anchor a u h x z gc_m1 gc_body site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
exact(receipt_lookup_word input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr
Decl U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ M At) Enter Body Fl Floor Ix
(or_introl(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))) Addr).
Qed.
End QdxO.

Module QdxP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbP QY QT Qm6 QavE QZ Qbu QwW QQ Qbz QlH Qan QaAq QaND QlY QkA QPJ QN Qam Qar Qa7 QbMY.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.
Lemma creation_warm_word a (s o:S) ev rec site args msg:
mapped s ->w2n rec+104<=w2n ev ->receipt_entry msg a s ev ->
calls_here site(strlit "warm_address")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s(pointer_bank_at msg 32 s o ev rec)site(strlit "warm_address")args.
Proof.
intros M Gap (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca &
Fe & Ev & Link & Tr & K & Key & I & _) Here x p ls rt r z Route (Ix & Fits) Enter Body Fl.
split;[exact(creation_warm_invocation s o ev rec site args M Fe Gap
(creation_runtime_row s ev bs pl rows n bo arr tx log builder msg fence first (proj1 I) Link)
Here x p ls rt r z Route Ix Enter Body Fl)|].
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
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body). }
pose proof(runtime_tables_data s en _ _ _ _ _ _ _ _ _ _ _ _ (proj1 I) eq_refl eq_refl eq_refl)as RM.
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & BT & TF & FM & MF & FH & _ & _ & _ & _ & Warm & Gr & _ & Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_ & Slot) & _).
change(gas_cell s msg 152=Word(table_address peer))in Slot.
assert(S168:gas_cell en ev 168=Word(table_address peer))by exact(eq_trans Link Slot).
assert(Member:List.In peer((old++fresh)++(peer::peers)))by(apply in_or_app;right;now left).
pose proof(Bounds fence (w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Lo & Span & Top).
assert(Away:apart_from (fun c len=>c=fence /\len=w2n first-w2n fence)peer).
{ intros c len d n0 (-> & ->) Seg;refine(proj2(proj1 Gr _ Member)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(warm_address_keeps_segment en z ev hp peer addr rv fence (w2n first-w2n fence) M Ev
(conj (scalar_frame_access en ev 168 M Fe ltac:(lia) eq_refl) S168) Addr(proj1(proj1 Gr _ Member))Hp Lim Body
Lo Span Top (proj1(apart_as_segments _ _)Away _ _ (conj eq_refl eq_refl)) _ _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End QdxP.

Module QcZI.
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
Import HostMemory.
Import extra.
Import Qjw QU Qm6 QaoL Qan8 QUL QaBd Qtk QaT Qbu Qa4 Qom QQ Qab Qai Qan QJ QaB7 QcZH QdxM QdxN QaWK QdxO QdxP QaPl QaAq Q7Y QaND QlY Qaa QN QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_nonce_words (en o:S) ev rec msg:=
forall branch h root,(branch=gc_col /\root=gc_col \/branch=gc_rest2 /\root=before_mark sc_mark gc_rest2) ->
reached gc_body en branch h ->(exists child,contract_for h child msg) ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation root h(pointer_bank_at msg 32 h o ev rec)site(strlit "increment_nonce")args.

Theorem indexed_creation_launch input ctxt s0 k lower (a u en o t:S) ev rec r bs tx msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
creation_nonce_words en o ev rec msg ->
qbb o ev rec en ->evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
pointer_bank_at msg 32 en o ev rec t \/creation_launch_bank_at msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Nonce Init Run Flow.
pose proof Seed as(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & Lo & Hi & Aa & _).
assert(Sender:named_sender en ev bs tx msg fence first).
{ exists pl,rows,n,bo,arr,log,builder,sp;do 10 (split;[assumption|]);exact Aa. }
assert(Root:receipt_root en msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Idx)Floor). }
assert(Ready:forall w,reached gc_body en gc_rest1 w ->receipt_entry msg a w ev).
{ intros w At;exact(proj2(receipt_from_sender input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached gc_body en branch h ->(branch=gc_col \/branch=gc_rest2) ->
exists child,contract_for h child msg).
{ intros branch h At Kind;refine(receipt_nonce_path msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(receipt_warmed_index msg a w s ev (path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
refine(creation_recipient_launch msg input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low M Fr Gap
(receipt_root_low en msg Root) _ _ Init Run Flow).
2:{ intros h At;exact(Nonce gc_rest2 h _ (or_intror(conj eq_refl eq_refl)) At (Contract _ _ At (or_intror eq_refl))). }
split;[|split].
- intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
exact(creation_sender_word input ctxt s0 k lower a u en o ev rec bs tx msg fence first site args D U P Site R Body Low M Gap Sender Here).
- intros h At site f args Name Here;unfold create_inc in Name;apply bool_decide_spec in Name;subst f.
exact(Nonce gc_col h gc_col (or_introl(conj eq_refl eq_refl)) At (Contract _ _ At (or_introl eq_refl)) site args Here).
- intros w At site f args Name Here.
pose proof(path_mapped _ _ _ _ M At)as Mw.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rw.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+ apply bool_decide_spec in W;subst f.
exact(creation_warm_word a w o ev rec site args msg Mw Gap (Ready w At)Here).
+ apply bool_decide_spec in A;subst f.
exact(creation_alive_word msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap (Ready w At)Here).
+ apply bool_decide_spec in B;subst f.
exact(creation_deploy_word msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap (Ready w At)Here).
Qed.
End QcZI.

Module QdxQ.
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
Import HostMemory.
Import extra.
Import QbP Q98 Qjw QiY Qc1 QY QT Qm6 QaqC Qa3m QaWJ QaCy QUL QaT QZ Qaq QuN QwW QQ QcP QeT Qab Qai QJ QaB7 QcZI Qaa QN Qam Qha Qa7 QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_nonce_frames input ctxt s0 k lower (a u en o:S) ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_nonce_words en o ev rec msg.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At (child & Packet)
site args Here x p ls rt r z Route (Bank & Slot) Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(lreach_reached _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached frame_dispatch_call a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rh Reach)
(call_site_child x site _ args p ls rt Here Enter)).
- exact(proj2(cut_invocation_anchor a u h x z sc_mark gc_rest2 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit & L).
pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
destruct(nonce_site h x child hit site args Mh Act L Here)as(Gas & Names & ->).
all: destruct(contract_gas_for h x child msg Packet Gas Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender &
Owner & Active & Tables & Sender & Key & J & Floor & _);
destruct Enter as(vs & Args & Lookup & _);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->);
cbn[Q98.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:QiY.readable_key bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(created_key_keep x c _ _ _ _ _ _ (Qc1.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created));
split.
all: try solve[refine(nonce_light input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _ (qbb_data o x c ev rec eq_refl Bank));
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender;
exact(conj Tc(conj Addr(conj Kc(conj J Floor))))].
all: rewrite <-Slot;unfold gas_cell;
refine(proj1(indexed_nonce_words input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time) _ _);
destruct(proj1 Tables)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit & _);
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End QdxQ.

Module QdxR.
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

Import HostMemory.
Import QYc QacC Qjw QY QU Qm6 Qan8 Q17 QUL Qtk QaT Qaq QFt Qa4 QWo QbC Qom QuN QQ QbO Qab Qai QJ Qac QdxQ QcZI QaAq QaBF Q7Y Qaa QN QG Qqd Q2C.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Definition receipt_child_exit d (e t:S) ev rec msg (r:option(result 64)):=
exists en h z w last v mid,
reached(creation_handler d)e gc_body en /\reached gc_body en gc_rest2 h /\
qbb e ev rec h /\state_frame t=state_frame z /\evaluate(gc_rest2,h)=(mid,z) /\
reached gc_rest2 h sc_call w /\pointer_bank_at msg 32 e e ev rec w /\
evaluate(sc_call,w)=(v,last) /\state_frame t=state_frame last /\
((v=None /\mid=Some(panSem.Return(ValWord(n2w 1))) /\exists val,r=Some(panSem.Return val)) \/
(v=r /\mid=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).

Theorem creation_op_recipient input ctxt s0 k lower (a u e t:S) d ev rec r bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart ->
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->launch_cell e ev rec msg 32 pre) ->
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152) ->
evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
gas_cell t msg 32=gas_cell e msg 32 \/receipt_child_exit d e t ev rec msg r.
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Below Setup Sender Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(creation_run e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
{ left;exact(proj2(Setup t _ Early eq_refl)). }
set(en:=set_locals ls(dec_clock caller))in *.
destruct(Setup pre None Pre Logic.I)as((Banks & Buffer & _) & Saved).
assert(Q:qbb e ev rec en)by exact(qbb_data e pre en ev rec (eq_sym Data)(conj Banks Buffer)).
assert(Msg:gas_cell en msg 32=gas_cell e msg 32).
{ unfold gas_cell;rewrite <-(f_equal fst Data:memory pre=memory en);exact Saved. }
destruct(Sender en At)as(Seed & ca & Arg & Key & Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
pose proof(fun result=>indexed_creation_launch input ctxt s0 k lower a u en e mid ev rec result bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link
(creation_nonce_frames input ctxt s0 k lower a u en e ev rec msg D U P Site Rh Body Low Men Fe Gap) Q)as Step.
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
- destruct(Step _ Throw eq_refl)as[(_ & Ptr)|(h & z & v & last & res & Visit & Hbank & Zframe & Rest & Reach & (Bw & Ptr) & Test & Exit & Cases)].
+ left;unfold gas_cell;rewrite(f_equal memory Back:memory t=memory mid);exact(eq_trans Ptr Msg).
+ right;exists en,h,z,v,last,res,(Some(Exception(strlit "EvmErr")err)).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Back Zframe)(conj Rest(conj Reach
(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Back Exit)_))))))))).
destruct Cases as[(_ & Bad)|(E & _)];[discriminate Bad|right;split;[exact E|split;[reflexivity|exists err;reflexivity]]].
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:state_frame post=state_frame mid)by exact(Q17.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B & Ptr)|(h & z & v & last & res & Visit & Hbank & Zframe & Rest & Reach & (Bw & Ptr) & Test & Exit & Cases)].
+ left;pose proof(qbb_frame e mid post ev rec F B)as(Bp & Pp).
assert(Mp:mapped post)by exact(mapped_preserved _ _ _ _ Call Men).
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(below_slot post ev rec _ Fe Gap(proj1 Bp)Below)as(Cls & _ & Words & Apart & _).
unfold gas_cell;rewrite(f_equal memory Back:memory t=memory w).
rewrite(stack_phrase_kept _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact(eq_trans Ptr Msg).
+ destruct Cases as[(-> & Eq)|(_ & err & Bad)];[|discriminate Bad].
injection Eq as E;subst val.
assert(Hs:has_word post(strlit "started")(n2w 1))
by(unfold has_word,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return post w _ Hs Tail)as(ret & ->).
assert(Final:state_frame t=state_frame mid).
{ rewrite Back,(QFt.started_skip post w ret Hs Tail);exact F. }
right;exists en,h,z,v,last,None,(Some(panSem.Return(ValWord(n2w 1)))).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach
(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Final Exit)_))))))))).
left;split;[reflexivity|split;[reflexivity|exists ret;reflexivity]].
Qed.
End QdxR.

Module QdxS.
Import SourceSemantics Parameters SourceAllocation.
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
Import Qaf8 QaFX Qam QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma prelude_recipient msg input ctxt s0 k lower (a u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a child_prelude s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
indexed_start_for s msg ->has_word s(strlit "kind")(n2w 2) ->
(forall m,has_word s(strlit "cm")m ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m)) ->
evaluate(child_prelude,s)=(None,z) ->gas_cell z msg 32=gas_cell s msg 32.
Proof.
intros D start U P Root Rd Body Cut M
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & m & ca & T & J & Floor & Cm & Cell & K) Kind Sp Pre.
pose proof(proj1(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Rd Body Cut M T J Floor Cm Cell K Kind (Sp m Cm) Pre))as Words.
pose proof(proj1 T)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit & Bound & _).
pose proof(w2n_lt hp);unfold gas_cell;apply Words;unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.

Lemma creation_throw_recipient msg input ctxt s0 k lower (a u w last:S) ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped w ->
launch_for w msg ->evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
gas_cell last msg 32=gas_cell w msg 32.
Proof.
intros D start U P Root Rd Body Cut Mw
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & m & ca & sender & sp & fp &
T & J & Floor & Cm & Cell & K & _ & _ & _ & _ & _ & Sp & _) Run.
assert(Seed:indexed_start_for w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(indexed_exception_for msg w last ex(proj1 Mw)Seed Run)as(s & z & (Ready & Kind & Name) & At & Frame & Pre & Data).
assert(Sp0:forall x,has_word s(strlit "cm")x ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord x)).
{ intros x H;unfold has_word in H;rewrite Name,Cm in H;injection H as <-.
rewrite(f_equal globals Frame:globals s=globals w);exact Sp. }
pose proof(prelude_recipient msg input ctxt s0 k lower a u s z D U P Root (reached_trans _ _ _ _ _ _ Rd At)
Body Cut (path_mapped _ _ _ _ Mw At) Ready Kind Sp0 Pre)as Saved.
unfold gas_cell in Saved|-*;rewrite(f_equal fst Data:memory last=memory z),Saved,(f_equal memory Frame:memory s=memory w);reflexivity.
Qed.
End QdxS.

Module QdxT.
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

Import HostMemory.
Import QYc Qjw QY QT QU Qm6 Q4y Qan8 QUL Qee Qdm Qtk QaT Qaq Qjf Qak QbC Qom QQ QbO Qab Qai QaN QJ Qac Qag QaLv QaZs QdxR Qakf QdxS QaAq QaBF Q7Y QmC Qaa QN QG QaF Qjt Q2C.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Definition normal_creation_recipient d (e t:S) ev rec msg:=
exists h z w last,reached(creation_handler d)e gc_rest2 h /\qbb e ev rec h /\state_frame t=state_frame z /\
evaluate(gc_rest2,h)=(Some(panSem.Return(ValWord(n2w 1))),z) /\reached gc_rest2 h sc_call w /\
pointer_bank_at msg 32 e e ev rec w /\evaluate(sc_call,w)=(None,last) /\state_frame t=state_frame last.

Lemma creation_dispatch_recipient input ctxt s0 k lower (a u:S) op ev rec bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=240 \/op=245) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
w2n(msg+n2w 32)%w+8<=scratchStart ->
(forall (d:bool) e,op=(if d then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->creation_pointer_context d e ev rec /\
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->launch_cell e ev rec msg 32 pre) /\
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152) /\
(normal_creation_recipient d e u ev rec msg ->gas_cell u msg 32=gas_cell a msg 32)) ->
gas_cell u msg 32=gas_cell a msg 32.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Below Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:function_body(opcode_decl op)=creation_handler d)by(rewrite Kind;destruct d;reflexivity).
pose proof(reached_dispatch_entry frame_dispatch_call a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry a(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(dispatch_entry a(n2w op))=guest_table)by exact(proj1 M).
destruct(below_slot a ev rec _ Fe Gap Sx Below)as(_ & Hand & _).
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a u (n2w op) kk(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & hnd & Run & Handler & H & _)]).
- destruct(create_handler_return _ a _ z op rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(_ & Setup & Sender & Normal).
assert(Back:state_frame(set_locals(locals a)z)=state_frame t')by exact HEnd.
destruct(creation_op_recipient input ctxt s0 k lower a _ h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH) Fe Gap Below Setup Sender HRun Logic.I)
as[Eq|(en & b & y & w & last & v & mid & Path & At & Bh & Ez & Hit & Bw & Start & Test & End & Cases)].
+ unfold gas_cell in Eq|-*;rewrite(f_equal (@memory 64 _)Back:memory(set_locals(locals a)z)=memory t'),Eq,
(f_equal (@memory 64 _)En:memory h=memory a);reflexivity.
+ destruct Cases as[(-> & -> & _)|(_ & _ & err & Bad)];[|discriminate Bad].
apply Normal;exists b,y,w,last.
exact(conj(reached_trans _ _ _ _ _ _ Path At)(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(create_handler_exception _ a _ z op exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
rewrite Decl in AtH,HRun.
destruct(creation_op_parent input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH) Fe Gap (proj1(Ready d h Kind AtH En)) HRun eq_refl)
as[(((St & _) & _) & _)|((v & Bad) & _)];[|discriminate Bad].
destruct(Ready d h Kind AtH En)as(_ & Setup & Sender & _).
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:gas_cell z msg 32=gas_cell a msg 32).
{ change(gas_cell(state_frame z)msg 32=gas_cell(state_frame a)msg 32);change(state_frame h=state_frame a)in En;rewrite HEnd,<-En.
destruct(creation_op_recipient input ctxt s0 k lower a u h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low
Mh Fe Gap Below Setup Sender HRun eq_refl)
as[Eq|(en & b & y & w & last & v & mid & Path & At & Bh & Ez & Hit & Bw & (Bank & Saved) & Test & End & Cases)].
- exact Eq.
- destruct Cases as[(_ & _ & val & Bad)|(-> & -> & _)];[discriminate Bad|].
destruct(Sender en Path)as(Seed & ca & Arg & Key & Link).
pose proof(reached_trans _ _ _ _ _ _ AtH Path)as R.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ R At) Bw)as Visit.
pose proof(receipt_child_launch input ctxt s0 k lower a u en b w y ev rec _ bs tx msg fence first ca
D U P Root R Call Low (path_mapped _ _ _ _ Mh Path) Gap Seed Arg Key Link At (proj1(proj1 Bh)) Bw Hit
(or_intror(ex_intro _ exn eq_refl)))as Rows.
rewrite End;exact(eq_trans(creation_throw_recipient msg input ctxt s0 k lower a u w last exn
D U P Root Visit Call Low (path_mapped _ _ _ _ M Visit) Rows Test)Saved). }
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals HostMemory.HostMemory)HEnd).
pose proof(executing_stack_data t' z ev rec MGz St)as Sz.
pose proof(mapped_preserved _ (dispatch_entry a(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Words).
unfold gas_cell;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End QdxT.

Module QaLw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QsF BBCopy Qac Qgu QY Qdm QaT Qfm Qbf QbF Qaq QcY Qaj QaK Qcq Qak QaO QJu Qeq Qb1 QbA QQ QcP QaR QiR Qab Qai QaN QJ Qaa QN Qv7 QG QaF Qay.
Import Qayl QcZG Qakf Qyz Qaf8 QaB7 Qbab QUL QaEt QbJi QbS6 QbYG Q2C Qom.
Import Qmi Qc5 QdR Qap Qi5 QiY QaRW QdxT Q7Y Qbhg QaH Qtk Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma payment_creation_recipient input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->all_creation103 start lower ->
forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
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
forall bs pl rows n bo arr tx log builder msg fence first,
active_warm_driver bs pl rows n bo arr tx log builder msg fence first a ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->child_message_links a ev msg ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->gas_cell u msg 32=gas_cell a msg 32.
Proof.
intros D start U P AWH Src
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena
bs pl rows n bo arr tx log builder msg fence first Active Ix Target Links Journal Floor.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).

pose proof(creation_handler_facts input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
destruct(Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & Ix0 & _ & _ & _ & Fields & Rows).
pose proof(proj1 Ix0)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof(proj1 Ix)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
fold a in Ts0;rewrite Ts in Ts0;injection Ts0 as <-.
assert(Link:gas_cell a ev 168=gas_cell a msg 152).
{ rewrite !load_cell_word,(proj1 Links);reflexivity. }
pose proof(creation_active_slot a ev rec msg bs pl rows n bo arr tx log builder msg fence first Active Ex Link)as Init.
assert(Root:receipt_root a msg)by(exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Ix) Floor)).
refine(creation_dispatch_recipient input ctxt s0 k lower a u (w2n op) ev rec bs tx msg fence first D U P Site Body Low Lop Fa Fr Gap Ex
(receipt_root_low a msg Root) _).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler (reached_trans _ _ _ _ _ _ Site Handler) Ea)as((_ & Tail) & Context & Both).
split;[exact Context|].
destruct(receipt_handler_sender input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows d e Handler Ea)as(Setup & Sender).
split;[exact Setup|split;[exact Sender|]].
intros(h & last & w & mid & AtH & Ih & Final & Rlast & Sc & (Iw & Slot) & Call & End).
assert(Mem:memory e=memory a)by exact(f_equal (@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t ((St & Obs) & Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:gas_cell e msg 32=gas_cell a msg 32)by(unfold gas_cell;now rewrite Mem).
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index & b & Rb & Fb).
assert(Row:forall anchor,receipt_contract_site a u anchor ->launch_for w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH (Rebase _ Ih) Sc Rlast Final)as Contract.
exact(normal_contract_for anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract (proj1(proj1 Ih)) Sc Rlast). }
assert(Contract:receipt_contract_site a u msg).
{ exact(receipt_handler_contract input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows). }
assert(Start:returned_start_at false (Some msg) a u ev rec).
{ exists w,mid;split.
{ intros other Eq;injection Eq as <-;exact(conj(Row msg Contract)(eq_trans Slot Ptr)). }
split;[intro Bad;discriminate Bad|].
refine(conj (reached_trans _ _ _ _ _ _ Reach Sc)(conj (Rebase _ Iw)(conj (proj2(Tail h AtH) w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(returned_open_at false (Some msg) input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(resume_creation_at false (Some msg) a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(proj2(creation_publication_layout false (Some msg) input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume))msg eq_refl).
Qed.
End QaLw.

Module QcZJ.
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
Import QUZ QfE QT Qah Qdm Q33 QQ Qai Qdv QJ Qag QN QpO QG Qay.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition optional_account_entry(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account_optional")|_=>false end.

Lemma paid_lookup_arenas (start s:S) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start(function_body guestFn_get_account)s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B U P Site Time.
refine(paired_source_arena optional_account_entry start s (function_body guestFn_get_account) lower
_ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
Qed.

Lemma paid_setup_journal {F} op(h pre:state 64 F):
(op=241 \/op=242) ->mapped h ->evaluate(funds_setup op,h)=(None,pre) ->
FLOOKUP(globals pre)(strlit "journal")=FLOOKUP(globals h)(strlit "journal").
Proof.
intros Op M Run.
refine(run_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) (funds_setup op,h) (proj1 M) _ _ _ Run).
destruct Op as[->| ->];vm_compute;reflexivity.
Qed.

Local Opaque evaluate guestAst guest_table.

Lemma paid_lookup_cursor (s t pre:S) ev rec rv:
mapped s ->guest_arenas s ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->
memory_globals pre=memory_globals t ->executing_stack_state pre ev rec ->w2n rec+104<=w2n ev ->
exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n ev.
Proof.
intros M (hp & fp & sp & (_ & _ & Sp) & _) Run Data Ex Gap.
destruct(executing_scratch_ptr pre ev rec Ex)as(p0 & Ptr & _ & Cap).
rewrite(f_equal snd Data:globals pre=globals t)in Ptr.
pose proof(get_account_returns_scratch s t sp rv M Sp Run)as Eq.
change(FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp))in Eq.
rewrite Eq in Ptr;injection Ptr as <-.
exists sp;split;[exact Sp|lia].
Qed.
End QcZJ.

Module QcZK.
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
Import Qbl QUZ Qade Qjr QT QcyX QwW QaL QQ QcP QahN Qab Qan QJ Qag QN Qao.
Open Scope N_scope.
Import ListNotations.

Lemma sender_suffix_shape op:(op=241 \/op=242) ->
exists sh args tail,prefix_target sender_site [] (funds_setup op)=
Some(DecCall(strlit "sender")sh(strlit "get_account")args tail) /\
arithmetic_read_only(arithmetic_reader 12)tail=true.
Proof.
intros[->| ->];match goal with |- context[prefix_target sender_site nil (funds_setup ?op)] =>
let t:=eval vm_compute in (prefix_target sender_site nil (funds_setup op)) in
lazymatch t with Some (DecCall _ ?sh _ ?args ?tail) =>exists sh,args,tail;split;vm_compute;reflexivity end end.
Qed.
Local Opaque evaluate guestAst guest_table.

Lemma paid_sender_exit {F} op(h pre:state 64 F):
(op=241 \/op=242) ->mapped h ->evaluate(funds_setup op,h)=(None,pre) ->
exists site x args ls rt rv z,
reached(funds_setup op)h site x /\sender_site site=true /\calls_here site(strlit "get_account")args /\
QJ.entry_call x(strlit "get_account")args(function_body guestFn_get_account)ls rt /\
evaluate(function_body guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\
memory_globals pre=memory_globals z /\memaddrs pre=memaddrs z /\be pre=be z /\clock pre<=clock z.
Proof.
intros Op M Run.
destruct(sender_suffix_shape op Op)as(sh & args & tail & Target & Read).
destruct(normal_prefix_path _ _ _ _ Target _ _ _ _ (reached_root _ h) Run)as(x & last & Path & At & _ & Whole).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Whole)as(fin & Back & Frame).
rewrite Run in Back;injection Back as <-.
destruct(normally_returned_binding _ _ _ _ _ _ _ Whole)as(b & ls & rt & rv & z & next & Entry & Call & Edge & Tail & Exit).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Entry as(vs & _ & Lookup & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Lookup)as ->.
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ At Edge))as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Read _ _ _ (proj1 Mt) Tail)as Data.
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
pose proof(reached_child _ _ _ _ _ _ At(call_site_child x (DecCall(strlit "sender")sh(strlit "get_account")args tail) (strlit "get_account") args _ ls rt (conj eq_refl eq_refl) Entry))as Hit.
exists (DecCall(strlit "sender")sh(strlit "get_account")args tail),x,args,ls,rt,rv,z;refine(conj At(conj eq_refl(conj(conj eq_refl eq_refl)(conj Entry(conj Call _))))).
subst last.
refine(conj(eq_trans(f_equal (@memory_globals F) Frame)Data)(conj(eq_trans(f_equal (@memaddrs 64 F)Frame)D)
(conj(eq_trans(f_equal (@be 64 F)Frame)B)_))).
exact(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Call).
Qed.
End QcZK.

Module QcZL.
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
Import QkH QiY QT QU QaSR Qap Qaq Qi5 Qa6 Qbfg QaxS Qagr Qai QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem paid_sender_lookup input ctxt s0 k lower (s t:S) ev bs pl rows n bo arr tx log builder msg fence first addr ret sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
frame_record ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->
sender_pass s t ev bs tx msg fence first /\lookup_indexes t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site U P Run Time Fr Sp Cap Floor Arg Key Ix Order.
assert(Phase:readable_phase true s tx addr).
{ destruct(readable_key_reads bs tx msg fence first s addr Key (proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup s bs tx addr (proj2(proj2 Ix))(band_lookup_key s bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

assert(High:forall q,w2n ev+280<=w2n q ->memory t q=memory s q).
{ intros q H;destruct Fr as(Lo & _);change(scratchStart<=w2n ev)in Lo.
exact(readable_account_high input ctxt s0 k s t ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D Site (proj1 Ix) addr Phase Arg Sp ltac:(lia) ltac:(lia) U P Run Time). }
destruct(creator_getter_cells input ctxt s0 k s t addr lower bs pl rows n bo arr tx log builder msg fence first ret
D Site U P Ix Arg Key Floor Order Run Time)as(Move & Post & Cells & _).
refine(conj(conj(conj (Cells 32 ltac:(lia)) High)_)Post).
intros owns R;exists owns;exact(conj(Move owns R)(fun _ _ X=>X)).
Qed.
End QcZL.

Module QcpU.
Import QbYF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbl QUZ QCJ QyP QY QT QZ Qaq Qb5 Qjf QTM QPL QbC QqL Qao7 Qayj Qs5 Qzn QQ QmN Qea Qab Q6K Qan QJ Qbt QaBF QN QG Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Definition paid_bound op:=if (op=?241)%N then call_bnd else cc_bnd.

Lemma paid_prefix_target_at base off (start e y o:state 64 HostMemory.HostMemory) op ev rec r:
(op=241 \/op=242) ->
panSem.code start=guest_table ->reached QG.entry_call start(function_body(opcode_decl op))e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(funds_setup op)e(launch_cell o ev rec base off)site f args) ->
launch_cell o ev rec base off e ->evaluate(funds_setup op,e)=(r,y) ->launch_flow r ->
launch_cell o ev rec base off y.
Proof.
intros Op Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:checked_extra_effects launch_store(effect_function(paid_bound op)5)(funds_setup op)=true)
by(destruct Op as[->| ->];[exact call_prefix_checked|exact cc_prefix_checked]).
refine(marked_prefix_target_at base off start e y o _ ev rec r funds_mark _ Check Cs Root M Fe Gap Loc _ _ Ie Run Flow).
{ intros site f args _ W;exact(Writers site f args(or_introl W)). }
intros site f args B FalseBase Here.
assert(Extra:f=strlit "u256_is_zero" \/f=strlit "u256_lt" \/f=strlit "get_account" \/
op=241 /\(f=strlit "is_account_alive" \/f=strlit "charge_state_gas")).
{ destruct Op as[->| ->];change(call_bnd f=true)in B || change(cc_bnd f=true)in B;
unfold call_bnd,cc_bnd in B;rewrite FalseBase in B;repeat rewrite Bool.orb_true_iff in B;
repeat rewrite bool_decide_spec in B;intuition congruence. }
destruct Extra as[->|[->|[->|[Op1 [->| ->]]]]].
-
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e (launch_cell o ev rec base off)(strlit "u256_is_zero")Az _ M site args Here).
intros x z E _ _ (H & Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact Slot].
-
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e (launch_cell o ev rec base off)(strlit "u256_lt")Al _ M site args Here).
intros x z E _ _ (H & Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact Slot].

- exact(Writers site _ args(or_intror(or_introl eq_refl))ltac:(discriminate) Here).
- exact(Writers site _ args(or_intror(or_intror(conj Op1 eq_refl)))ltac:(discriminate) Here).
- intros x p ls rt r0 z At (Ix & Slot) Enter Body Fl.
split;[exact(charge_inv_light _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)QTM.charge_lookup Look)as ->.
rewrite <-Slot;unfold gas_cell.
apply(slot3_body_keep (set_locals ls(dec_clock x))z ev _ state_charge_leaves r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I;apply(launch_refund_apart ev base off i Fe Loc);cbn in I;intuition lia.
Qed.
End QcpU.

Module QaQ1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QUZ QiY Qade QCJ Qc5 QY QT Qdm QaT Qaq Qb5 QaK Qjf Qcq QbC QKd Qayj Qs5 QQ QmN Qawn Qb57 Qa4C QblC QaVL QbAW QaxS Qai Qan QJ Qbt Qac Qag QbNI QcpU Qaa QaH QN QG QgD QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QaBF QaFF Qa4.
Definition funds_word {F}(e:state 64 F) op ev rec base off site f args:=
forall x p ls rt r z,reached(funds_setup op)e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
gas_cell z base off=gas_cell x base off.

Lemma above_funds (e o:S) op ev rec base off site f args:
frame_record ev ->
((base=ev /\off=112) \/(o=e /\funds_word e op ev rec base off site f args)) ->
above_launch(funds_setup op)e o ev rec site f args ->
preserves_invocation(funds_setup op)e(launch_cell o ev rec base off)site f args.
Proof.
intros Fr [(-> & ->)|(-> & WordKeep)] W.
- exact(above_target _ _ _ _ _ _ _ _ Fr W).
- intros x p ls rt r z At (Ix & Slot) Enter Body Fl.
exact(conj(proj1(W x p ls rt r z At Ix Enter Body Fl))
(eq_trans(WordKeep x p ls rt r z At Ix Enter Body Fl)Slot)).
Qed.

Lemma paid_target_writers (o:S) base off input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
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
(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->calls_here site f args ->
((base=ev /\off=112) \/(o=e /\funds_word e op ev rec base off site f args)) ->
preserves_invocation(funds_setup op)e(launch_cell o ev rec base off)site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here Mode.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ apply above_funds;[exact Fr|exact Mode|]. exact(warm_above_anch input ctxt s0 k lower a u e o ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>paid_warm_seeds input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ apply above_funds;[exact Fr|exact Mode|]. exact(readable_above_anch input ctxt s0 k lower a u e o ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec (sender_site site) true with
|left Yes=>
let Facts:=paid_handler_pass input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
sender_readable_runtime op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))) R Yes Here En (proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep & Reg);
exact(runtime_readable_sender op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a z addr Reg Key))))
|right No=>readable_rt_old _ (paid_nested_seed input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here (proj1(Bool.not_true_iff_false _)No) z p ls rt R En)
end)). }

destruct Wm as[Wm|[Ga|[Op1 Al]]].
- destruct Mode as[(-> & ->)|(-> & WordKeep)].
+ exact(paid_handler_target o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
+ intros x p ls rt r z At (Ix & Slot) Enter Run Fl.
exact(conj(paid_handler_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here x p ls rt r z At Ix Enter Run Fl)
(eq_trans(WordKeep x p ls rt r z At Ix Enter Run Fl)Slot)).
- contradiction.
- subst op f;apply above_funds;[exact Fr|exact Mode|].
exact(paid_alive_above o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.

Lemma paid_setup_at base off input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:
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
evaluate(funds_setup op,e)=(r,pre) ->launch_flow r ->
launch_location ev base off ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->calls_here site f args ->
(base=ev /\off=112) \/funds_word e op ev rec base off site f args) ->
rjbL e ev rec pre /\gas_cell pre base off=gas_cell a base off.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow Loc Words.
assert(Data:memory_globals e=memory_globals a)by exact(f_equal (@memory_globals HostMemory.HostMemory)Fe).
pose proof(executing_stack_data a e ev rec Data Ex)as Se.
pose proof(buffer_data_transfer a e ev Data Pb)as Be.
assert(Ae:guest_arenas e)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:launch_cell e ev rec base off e)by exact(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))eq_refl).
assert(Slot:gas_cell e base off=gas_cell a base off)by(unfold gas_cell;now rewrite(f_equal fst Data:memory e=memory a)).
rewrite <-Slot;unfold launch_cell in Ie;change(launch_cell e ev rec base off pre).
refine(paid_prefix_target_at base off start e pre e op ev rec r Op(evaluate_decls_functions _ guestAst s0 D)(reached_trans _ _ _ _ _ _ Site Rl)Me Fr Gap Loc _ Ie Run Flow).
intros site f args W Ne H.
refine(paid_target_writers e base off input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne H _).
destruct(Words site f args W Ne H)as[A|B];[left;exact A|right;exact(conj eq_refl B)].
Qed.

Lemma paid_setup_pointer input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:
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
evaluate(funds_setup op,e)=(r,pre) ->launch_flow r ->
rjbL e ev rec pre /\gas_cell pre ev 112=gas_cell a ev 112.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow.
exact(paid_setup_at ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow
(or_introl(conj eq_refl eq_refl))(fun _ _ _ _ _ _=>or_introl(conj eq_refl eq_refl))).
Qed.
End QaQ1.

Module QbYI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QUZ QiY QCJ Qc5 QT Qav Qdm QaT Qaq QaK Qjf Qcq Qak Qi5 QNH QKd QwW QQ Qab Qawn Qbfg QcZJ QaVL QcpK QaxS QcZK QcZL Qai QJ Qac QaQ1 Qaa QaH QN QG QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma paid_sender_result input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first pre:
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
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
evaluate(funds_setup op,e)=(None,pre) ->
sender_pass a pre ev bs tx msg fence first /\
lookup_indexes pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log).
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix.
destruct(paid_sender_exit op e pre Op Me Prefix)as(site & x & args & ls & rt & rv & z & At & Yes & Here & En & Run & Data & Dom & Byte & _).
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(paid_handler_pass input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(cut_invocation_anchor a u e x z funds_mark _ site _ args _ ls rt _ lower Rl Body Low At Here En Run)as(Lz & Rp).
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Hit.
assert(Ev:active_child e ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(sender_lookup_address op e x ev bs pl rows n bo arr tx log builder msg fence first site args _ ls rt
Op Me Fr Ev At Yes Here En Ix
(runtime_readable_sender op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a x addr Reg Key)))
as(addr & Key & Arg).
set(c:=set_locals ls(dec_clock x))in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(paid_lookup_arenas start c lower M (declaration_base _ _ _ D) U P Hit
(N.le_trans _ _ _ Lz(evaluate_clock _ _ _ _ Run)))as Ac.
destruct(paid_setup_pointer input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre None
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix Logic.I)as(((Stack & _) & _) & _).
destruct(paid_lookup_cursor c z pre ev rec rv (path_mapped _ _ _ _ M Hit) Ac Run Data Stack Gap)as(sp & Sp & Cap).
pose proof(pass_frame x c ev bs tx msg fence first eq_refl)as Enter.
pose proof(readable_key_regions bs tx msg fence first x c addr(proj2 Enter) Key)as Kc.
destruct(paid_sender_lookup input ctxt s0 k lower c z ev bs pl rows n bo arr tx log builder msg fence first addr rv sp
D Hit U P Run Lz Fr Sp Cap (proj1 Lay) Arg Kc (lookup_indexes_frame x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (proj1(proj2 Lay)))as(Pass & Tz).
split.
- exact(pass_trans a x pre ev bs tx msg fence first (conj Keep Reg)
(pass_trans x c pre ev bs tx msg fence first Enter
(pass_trans c z pre ev bs tx msg fence first Pass (data_pass z pre ev bs tx msg fence first Data Dom Byte)))).
- split;[exact(lookup_indexes_data z pre _ _ _ _ _ _ _ _ _ _ _ _ Tz Data Dom Byte)|].
rewrite(paid_setup_journal op e pre Op Me Prefix),(f_equal (@globals _ _) Fe:globals e=globals a);exact Log.
Qed.
End QbYI.

Module QaJC.
Import Qha Qi5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QUZ QiY Qc5 QT Qdm Qap QaT Qaq Qjf Qcq Qak QKd QQ Qab QaxS QbYI Qai QJ Qac QavA Qaa QaH QN QG QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma receipt_sender_tables input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
indexed_transfer_tables pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) ->lower<=clock pre ->
indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\readable_current_key h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(paid_sender_result input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))
Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)
as((Cells & Reg) & (R & _ & Reads) & Journal).
destruct(Fields e Rl Fe pre Prefix Time)as(b & p & r & n' & bo' & ar & tx' & lg & tag & m & f & j & R' & _ & Order & Linked).
assert(Tables:indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first).
{ pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct R' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts' & _).
rewrite Ts in Ts';injection Ts' as <-.
exact(conj R(conj Reads(conj Order Linked))). }
destruct(runtime_readable_sender 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Cells)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QaJC.

Module QcZM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QdP.
Import Qbl Qna Qnp PlacedSites Qp1 QnU QoM Qg1 QeK Qiu QiU QiH Qb5 Qbo QaW Qht Qiv Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL QeT QmG QoZ Qo1 Qo3 Qp8 Qig Qgf Qon Qpn.
Import Qkq SiteEm Qn6 Qax.
Local Opaque guest_table guestAst evaluate dispatcher.
 
Definition stmark(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _|panLang.Store32 _ _=>true|_=>false end.
Definition sf_names:=map strlit["alloc";"heap_release";"trap_with"].
Definition sf(f:funname):bool:=memb f sf_names.
End QcZM.

Module QdxU.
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
Import QbP QaK QJ Qaf QN QT QIV Qqk Qaq QZ Qb5 QQ ProtectedGlobal Qah QeT QeM QdM Qbl Qag QgO QdL QeX Qhk QqF QkI QLG QcO Qcm Qa7 Qan Qaa Qbt QbK QkS Qa4 QY QrP.
Import panSem.
Import Qhk Qlh Qcj.
Import Qel QJh Q0D QeR QG.
Import QlY QuT Qbg.
Import Qr7 QMo QKJ QB3 QGY QJP QQf Qbt QbC Qa4 QaK QbM QU QN QT Qaf Qab QQ Qlp QeH QaE QiL QY QaT ProtectedGlobal QIV Qqk Qan Qaw Qas Qb5 Qgc QkI QkS QbS Qbl Qad Qae QaD Qac Qaq.
Import QKj Q4d Q3n QHw QaG Qfv QQm QYi QbE Q2S Q4e Q4f Qvx QI0 Qaj.
Import Qci QaL Qag Q4x QeT Qax Qah QcO Qc8 QjH QdM QSB QJ.
Import Qa7 QYz Qaa Q1F Ql8 QjD QaM QYy Qut.
Import lemmas.
Import QT QN QU QbO Qdd QhJ Qaq QaK QhQ Qec QaR Qbf QJ Qac.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import alist.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import QDw QgU QrH Qmz Qaa QjH Qur QaZ Qpj Qec QGy QBT QsR Qaj.
Import Q0C Qoz Qah.
Import Qeo QaU QcX Qa4 QBs QIw.
Import Qdw Qhg QaQ Qbk Qad Qae QaY.
Import QbS Q3v QZK QSB QJP Qb5 QbK Qgc QkI QkS QdM QGY QX9 Q2r QIV Qqk Qab Qan Qbt QbC QqG Qbg.

Import QI0 Q3y Q4P Q0q QZ0 Qvx QeM.
Import extra.
Import Q3z Q0E.
Import Q2c QkI QiZ QGY QlY.
Import QLG Qnw QlQ Qfc.

Import Q4Q QKL QH0 QJP QrP QH6.


Import QJl QNo Qa7 QxW QdS QAl Qdy Ql8 QjD QnI QsO Qnz Qt9 Qwu QY QmE Qaq QaK Qan QdP QdZ QQ Qct QbM Qad QN QT QJ Ql5 QU Qab Qaa Qci QbE QgD Qac Qag QcO Qah Qau QkS QnU.
Import Qmc Qce QbW.
Import QLU QUY QzB Qn6.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import Quy Qhl QcS QlH Qjj.

Import QbT QlM Qap.
Import QnR.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 Qbi QB2 Qa6 Qbv QaE.
Import QCh QwC QzU QDI QzP QvB Qpt Qoy Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu Qas Qg0.
Import QF8 QBx QFB QAj QcM QCA QCt QCQ Qhw QBg Qrt.
Import QxU.
Import Qar Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL Qb2.
Import QEM.
Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb QuV QFC QqW QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qd4 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG.
Import QHj Qi4 Qlz Qia.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc QiL.
Import Qr7 QMo QZY QKR QKJ Qbt.
Import QdM QeR Qel QJh.
Import Qod Qbk.
Import Qgc QBf Qwz QiG.
Import QXP.
Import QiA Qg1 QdZ QB3.
Import Qeg.
Import Qb5 QbO Qdd QhJ QhQ.


Import QaC Qfo Qi9 QaW QaI.
Import QgH Q2N Qo5 Qjp QHz QpI.
Import Q0L QgE QE2 Q6Q Qt9 QpE.
Import Q5s Qcu Qci.
Import QxW.
Import Q3A.
Import QOy Q6y Q5N QjC QpA.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qay Qat Qbq Qpe Qmb Qlk Qol QhH QeK QhF Qbl Qo1 QoZ Qgf Qon QnP QgV Qe5 Qn1 Qo3 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qdy QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ QvU QmX QiS.
Import Qrk Qyx Qo8 QvK Qw6 Qyd LinDom LinRel Qxx Qes QtN QyG.
Import Q6k QuE.
Import QJl QKj Qrh QmE Qa7 Q7N QbE QdR Qc7 QsO ProtectedGlobal.
Import QaG.
Import QR8 QDP Qcq.
Import Q7u Q87 Q8q Q8r.
Import Q7t Q8I Q8s QH6 QzB.
Import Q6B Q8J QAJ QnI.
Import QbP Q44 Q45 Qnz Qt6 QKS.
Import Q88 QH0 Q6j QyB.
Import QD3 Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ.
Import QtP.
Import Qax QKG QeV.
Import QLh Qgh Qvk.

Import QAs QdL QeX Qdj.
Import QxC Qbs.
Import QeP Qdg Qoh Qav.



Import Q2h QMg Qbg QbC QI7.
Import QDT Qad QYb QZj Q86 Q5M Q9J.
Import QTq Q9K Qd7 QaY.
Import Q8t Q8K QUY QK7.
Import QXd QxG Qab Qae QaT QZ QcZ QbH Qb1 QdF QbA Qak QGb QG6 Qah Qcm QqB Qaa QaR.
Import QcQ Qdl QLf QxL QbD Q67 QjJ QaK Qbz.
Import Qai.
Import Qtc.
Import QU.
Import QpT.
Import QaM.
Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag.
Import QQ QzA QG5 QbM.

Import Ql8 Qc6 Qbo QbK Qno.
Import QxJ.
Import Qkd QLg QjD Qw0.
Import Qaaw Qa4 QrR QbS.
Import Qbf QbF Qau QY QeN Qac Qaj QcX QaB QbQ Qee QgU QmZ QiR Qfm Qi2 Qec QJ QN QG Qmq Qux QcY QaF QaN QT Qaf.
Import Qmz.
Import QGy QaZ Qa0 Qqb QG8 Qur Qpj QjH QDw.
Import ffi.
Import QRr Qjj.
Import Qnb.
Import Qqr QjC QxC.
Import Qaac.
Import QaaQ QJj QSk Qbs Qnj Qt9 QjD.
Import QuM QcX QVz Qrm Qod.
Import QuZ Qeq QdF.
Import Q7u QnU.
Import Qcny.
Import Qaf ProtectedGlobal.
Import QgV Qbp Qdk Qcu QY.
Import Qoe.
Import QlI Qc6.
Import QkE QaI QoY Qfn Qh0 Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ.
Import QGt Qi9.
Import Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN QpW.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP.
Import QCa QeK QPx QaAB Qary Qta QayK QoH Qce QhS.
Import Qeg QaCm.
Import QAS.
Import QBI QOp Qk3.
Import Q5N.
Import QaZ QV0.
Import Q4A QcAF QcAG QC0.
Import Qkq SiteEm Qn6 Qax.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag.

Import Qa4.
Import Qcm Qah Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj Qdl.
Import QlJ QdG Qa9.
Import QbWl Qa1.
Import Qcme Qrh Q3A Qci QhC Qac.
Import QdS Qdy QAl Qa7.
Import QnI QsO Qnz.
Import QLM QKj.
Import QaZZ Qjk QjP QaL QaB QJ Qiw QOM QdQ QU QjL QgS QN.
Import QT QaU Qau QaM Qcy Q0x Qcp Qdf Qat QsG.
Import Qc8 QcAH EndsPush QcZM QJl Q8r Q8q Q6k Q6o Qbo QK7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition fd_if:=match finish_dispatch with Seq a _=>a|_=>panLang.Skip end.
Definition fd_tail:=match finish_dispatch with Seq _ b=>b|_=>panLang.Skip end.
Definition fd_guard:=match fd_if with If g _ _=>g|_=>panLang.Const(n2w 0) end.
Definition fd_kind:=match fd_if with If _ a _=>a|_=>panLang.Skip end.
Definition fd_msg:=match fd_if with If _ _ b=>b|_=>panLang.Skip end.
Definition fd_arms:=match fd_msg with Seq a _=>a|_=>panLang.Skip end.
Example fd_shapes:finish_dispatch=Seq fd_if fd_tail /\fd_if=If fd_guard fd_kind fd_msg /\fd_msg=Seq fd_arms cleanup_copy.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example fd_ends:ends_push fd_kind=true /\ends_push fd_arms=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Definition sfm(f:funname):bool:=memb f[strlit "min"].
Example sfm_table:forallb(excluded_entry stmark sfm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma min_keeps {F}(x z:state 64 F) args p ls rt r a:code x=guest_table ->
QJ.entry_call x(strlit "min")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->memory z a=memory x a.
Proof.
intros C En Run;pose proof(entry_body x _ _ p ls rt C En)as ->.
pose proof(excluded_body _ _ sfm_table _ _ _ _ _ _ C En eq_refl)as Xb.
assert(Ce:code(set_locals ls(dec_clock x))=guest_table)by exact C.
assert(Sep:table_writes_separate(bodyof(strlit "min"))(set_locals ls(dec_clock x))a).
{ split.
- intros e value s dst v R;pose proof(excluded_reach stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N.
- intros e value s dst R;pose proof(excluded_reach stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N. }
exact(run_memory_cell _ _ a Ce Sep(bodyof(strlit "min"),set_locals ls(dec_clock x))(reached_root _ _)ltac:(vm_compute;reflexivity)r z Run).
Qed.

 
Lemma copy_keeps16(fin m w:state 64 HostMemory.HostMemory) child rec parent prev:
finish_entry_facts fin child rec parent prev ->
lreach(function_body guestFn_finish_child)fin cleanup_copy m ->evaluate(cleanup_copy,m)=(None,w) ->
memory w(parent+n2w 16)%w=memory m(parent+n2w 16)%w.
Proof.
intros(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38) P E.
pose proof(path_mapped _ _ _ _ H1(lreach_reached _ _ _ _ P))as Mm.
rewrite cc_eq in E,P.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock m=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock m)))as[[r0|]z]eqn:Run;[destruct r0 as[| | | |val|tag exn|evt]|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate E].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
set(c:=set_var(strlit "actual")val(set_locals(locals m)z))in *.
destruct(evaluate(_,c))as[r' last]eqn:Body in E;injection E as -> <-.
assert(En:QJ.entry_call m(strlit "min")[Var Local(strlit "out_size");child_gas_load 128]b ls rt)by exact(ex_intro _ vs(conj A(conj L Ck))).
assert(Kc:memory c(parent+n2w 16)%w=memory m(parent+n2w 16)%w)by exact(min_keeps m z _ b ls rt _ _(proj1 Mm)En Run).
pose proof(lrs _ _ _ _ _ _ P(l_cont _ _ _ _ _ m b ls rt val z En Run
ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)])))as Pc.
change(memory last(parent+n2w 16)%w=memory m(parent+n2w 16)%w);rewrite <-Kc.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(eval c _)as[[[g]| | ]|]eqn:G;try discriminate Body.
pose proof(lrs _ _ _ _ _ _ Pc(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,Body.
- destruct(discard_none_inv c last _ _ Body)as(vs2 & b2 & ls2 & rt2 & v2 & u2 & A2 & L2 & Ck2 & Run2 & ->).
assert(Cc:code c=guest_table)by(unfold c;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 Mm))).
assert(En2:QJ.entry_call c(strlit "memcpy")_ b2 ls2 rt2)by exact(ex_intro _ vs2(conj A2(conj L2 Ck2))).
destruct(memcpy_entry_words c _ b2 ls2 rt2 Cc En2)as(d & src & n & Av).
destruct(finish_copy_below fin c copy_call _ rec parent prev fp H1 H3 H4 H7 H25 H26 H27 H28 H29 H9 H30 Pb ltac:(split;reflexivity)d src n Av)as(Bd & Nb & Db).
change(memory u2(parent+n2w 16)%w=memory c(parent+n2w 16)%w).
apply(memcpy_wkeep c u2 _ b2 ls2 rt2 _ prev prev d src n Cc En2 Av Nb Db Run2).
destruct H7 as(FpL & FpH & _);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia.
- rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as <-;reflexivity.
Qed.

 
Theorem dispatch_branch_height(fin ds w:state 64 HostMemory.HostMemory) child rec parent prev:
finish_entry_facts fin child rec parent prev ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16 /\gas_cell mid parent 232=gas_cell fin parent 232 /\gas_cell mid parent 8=gas_cell fin parent 8) ->
lreach(function_body guestFn_finish_child)fin fd_if ds ->evaluate(fd_if,ds)=(None,w) ->
exists sp cap,gas_cell fin parent 16=panSem.Word sp /\gas_cell fin parent 232=panSem.Word cap /\w2n sp<w2n cap /\
gas_cell w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr P E.
destruct(facts_push_height fin child rec parent prev EF Cr)as(sp & cap & S & C & Room & Site).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
destruct fd_shapes as(_ & Fi & Fm).
rewrite Fi in P,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval ds fd_guard)as[[[g]| | ]|]eqn:G;try discriminate E.
pose proof(lrs _ _ _ _ _ _ P(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,E.
- exact(ends_push_height _ fin parent sp Site(fd_kind,ds)Pb(proj1 fd_ends)w E).
- rewrite Fm in Pb,E.
destruct(seq_done _ _ _ _ E)as(m1 & Ea & Ec).
pose proof(ends_push_height _ fin parent sp Site(fd_arms,ds)(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))(proj2 fd_ends)m1 Ea)as Hm.
pose proof(lrs _ _ _ _ _ _ Pb(l_seqr _ _ _ _ Ea))as Pc.
unfold gas_cell in *;rewrite(copy_keeps16 fin m1 w child rec parent prev EF Pc Ec);exact Hm.
Qed.
End QdxU.

Module QdxV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import QzT QqQ.
Import QQ.
Import Qay Qae.
Import Parameters.
Import Qc2.
Import Qio QPG.

Import QrP.
Import QET Qrh QnW.
Definition finish_pc_tail:prog 64:=Seq(Call(Some(None,None))(strlit "pc_add")[Const(n2w 1)]) (panLang.Return(Const(n2w 0))).
Definition finish_scratch:=release_call(strlit "scratch_release")(mark_arg(local_mark(strlit "child_mark"))).
Definition finish_frame:=release_call(strlit "frame_mem_release")(mark_arg(local_mark(strlit "child_mem_mark"))).
Example finish_arena_code:cleanup_release=Seq finish_scratch(Seq finish_frame finish_pc_tail).
Proof. reflexivity. Qed.
End QdxV.

Module QalN.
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
Import QbP QaK QJ Qaf QN QT QIV Qqk Qaq QZ Qb5 QQ ProtectedGlobal Qah QeT QeM QdM Qbl Qag QgO QdL QeX Qhk QqF QkI QLG QcO Qcm Qa7 Qan Qaa Qbt QbK QkS Qa4 QY QrP.
Import panSem.
Import Qhk Qlh Qcj.
Import Qel QJh Q0D QeR QG.
Import QlY QuT Qbg.
Import Qr7 QMo QKJ QB3 QGY QJP QQf Qbt QbC Qa4 QaK QbM QU QN QT Qaf Qab QQ Qlp QeH QaE QiL QY QaT ProtectedGlobal QIV Qqk Qan Qaw Qas Qb5 Qgc QkI QkS QbS Qbl Qad Qae QaD Qac Qaq.
Import QKj Q4d Q3n QHw QaG Qfv QQm QYi QbE Q2S Q4e Q4f Qvx QI0 Qaj.
Import Qci QaL Qag Q4x QeT Qax Qah QcO Qc8 QjH QdM QSB QJ.
Import Qa7 QYz Qaa Q1F Ql8 QjD QaM QYy Qut.
Import lemmas.
Import QT QN QU QbO Qdd QhJ Qaq QaK QhQ Qec QaR Qbf QJ Qac.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import alist.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import QDw QgU QrH Qmz Qaa QjH Qur QaZ Qpj Qec QGy QBT QsR Qaj.
Import Q0C Qoz Qah.
Import Qeo QaU QcX Qa4 QBs QIw.
Import Qdw Qhg QaQ Qbk Qad Qae QaY.
Import QbS Q3v QZK QSB QJP Qb5 QbK Qgc QkI QkS QdM QGY QX9 Q2r QIV Qqk Qab Qan Qbt QbC QqG Qbg.

Import QI0 Q3y Q4P Q0q QZ0 Qvx QeM.
Import extra.
Import Q3z Q0E.
Import Q2c QkI QiZ QGY QlY.
Import QLG Qnw QlQ Qfc.

Import Q4Q QKL QH0 QJP QrP QH6.


Import QJl QNo Qa7 QxW QdS QAl Qdy Ql8 QjD QnI QsO Qnz Qt9 Qwu QY QmE Qaq QaK Qan QdP QdZ QQ Qct QbM Qad QN QT QJ Ql5 QU Qab Qaa Qci QbE QgD Qac Qag QcO Qah Qau QkS QnU.
Import Qmc Qce QbW.
Import QLU QUY QzB Qn6.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import Quy Qhl QcS QlH Qjj.

Import QbT QlM Qap.
Import QnR.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 Qbi QB2 Qa6 Qbv QaE.
Import QCh QwC QzU QDI QzP QvB Qpt Qoy Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu Qas Qg0.
Import QF8 QBx QFB QAj QcM QCA QCt QCQ Qhw QBg Qrt.
Import QxU.
Import Qar Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL Qb2.
Import QEM.
Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb QuV QFC QqW QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qd4 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG.
Import QHj Qi4 Qlz Qia.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc QiL.
Import Qr7 QMo QZY QKR QKJ Qbt.
Import QdM QeR Qel QJh.
Import Qod Qbk.
Import Qgc QBf Qwz QiG.
Import QXP.
Import QiA Qg1 QdZ QB3.
Import Qeg.
Import Qb5 QbO Qdd QhJ QhQ.


Import QaC Qfo Qi9 QaW QaI.
Import QgH Q2N Qo5 Qjp QHz QpI.
Import Q0L QgE QE2 Q6Q Qt9 QpE.
Import Q5s Qcu Qci.
Import QxW.
Import Q3A.
Import QOy Q6y Q5N QjC QpA.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qay Qat Qbq Qpe Qmb Qlk Qol QhH QeK QhF Qbl Qo1 QoZ Qgf Qon QnP QgV Qe5 Qn1 Qo3 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qdy QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ QvU QmX QiS.
Import Qrk Qyx Qo8 QvK Qw6 Qyd LinDom LinRel Qxx Qes QtN QyG.
Import Q6k QuE.
Import QJl QKj Qrh QmE Qa7 Q7N QbE QdR Qc7 QsO ProtectedGlobal.
Import QaG.
Import QR8 QDP Qcq.
Import Q7u Q87 Q8q Q8r.
Import Q7t Q8I Q8s QH6 QzB.
Import Q6B Q8J QAJ QnI.
Import QbP Q44 Q45 Qnz Qt6 QKS.
Import Q88 QH0 Q6j QyB.
Import QD3 Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ.
Import QtP.
Import Qax QKG QeV.
Import QLh Qgh Qvk.

Import QAs QdL QeX Qdj.
Import QxC Qbs.
Import QeP Qdg Qoh Qav.



Import Q2h QMg Qbg QbC QI7.
Import QDT Qad QYb QZj Q86 Q5M Q9J.
Import QTq Q9K Qd7 QaY.
Import Q8t Q8K QUY QK7.
Import QXd QxG Qab Qae QaT QZ QcZ QbH Qb1 QdF QbA Qak QGb QG6 Qah Qcm QqB Qaa QaR.
Import QcQ Qdl QLf QxL QbD Q67 QjJ QaK Qbz.
Import Qai.
Import Qtc.
Import QU.
Import QpT.
Import QaM.
Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag.
Import QQ QzA QG5 QbM.

Import Ql8 Qc6 Qbo QbK Qno.
Import QxJ.
Import Qkd QLg QjD Qw0.
Import Qaaw Qa4 QrR QbS.
Import Qbf QbF Qau QY QeN Qac Qaj QcX QaB QbQ Qee QgU QmZ QiR Qfm Qi2 Qec QJ QN QG Qmq Qux QcY QaF QaN QT Qaf.
Import Qmz.
Import QGy QaZ Qa0 Qqb QG8 Qur Qpj QjH QDw.
Import ffi.
Import QRr Qjj.
Import Qnb.
Import Qqr QjC QxC.
Import Qaac.
Import QaaQ QJj QSk Qbs Qt9.
Import QuM QVz Qrm Qod.
Import QuZ Qeq QdF.
Import Q7u QnU.
Import Qcny.

Import Qbp.
Import Qoe.
Import QlI.
Import QoY Qh0.
Import QvM Qe5 Qxv.
Import MessageFields.
Import QGt Qi9.
Import Qkk.
Import QSN.
Import Qex QeN QpW.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP.
Import QCa QeK QPx QaAB Qary Qta QayK QoH Qce QhS.
Import Qeg QaCm.
Import QAS.
Import QBI QOp Qk3.
Import Q5N.
Import QV0.
Import Q4A QcAF QcAG QC0.
Import Qkq SiteEm Qn6.
Import QeV Qbc QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH.

Import Qa4.
Import Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 Qc7 QjJ Qbz Qdl.
Import QlJ QdG Qa9.
Import QbWl.
Import Qcme Q3A Qci Qac.
Import QdS Qdy QAl.
Import QnI QsO.
Import QLM QKj.
Import QaZZ Qjk QjP QaL Qiw QOM QjL QgS.
Import Qcy Q0x Qcp Qdf QsG.
Import Qc8 QcAH EndsPush QcZM QJl Q8r Q8q Q6k Q6o QK7.
Import QlU QaW QkE Qhb Qca QnJ Qfc Qah.
Import Qaf QtT Qq3 Qsr.
Import Qaa Qp0 Qjq QcO QlW QlQ Qne Qss Qw1 Qd7 Qkn QbM QnY Qcv Qax Qu9 QxR Qw2 Qx7 Qhe Qxi QdR Qdk Qcj ProtectedGlobal Quv.
Import QnD Qj0 Qiz QiP.
Import Qcu.
Import QT QN Qk2 Qnj QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import QEA Qu3 QbW.
Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Import QmE.

Import QhI.
Import QY QgW QgQ QgV QaM QfP.
Import Qaq.
Import Qc6.
Import Qcm.
Import Qw0 Ql5 QlD Qbo QbK Qno QJ Qau.
Import QcX Qnz.
Import QV4 Qag.
Import Q8t Qv3 QjD Qczs QyB Qa7.
Import Q8K QLg Ql8 QqB QZ.
Import QzT QqQ.

Import Qay Qae.
Import Qc2.
Import Qio QPG.

Import QrP.
Import QET Qrh QnW.
Import QU QdQ Qg3 QQ Qhv QqU QtF QdV Qlj.
Import Qkv QSD QaB.
Import Qgr Qrv.

Import QN QT Qje.
Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import Q3s QZ3 QayJ QZ Qe2 QbQ.
Import QaQw Qa8.
Import QqH Qag Qce.
Import Q3F QS4 QMd QbfZ QbmC.
Import QfP QaJc QlI QaYA.
Import Qa6z QaI QaC QaU Qay QgW.
Import Qfn Qat.
Import GasLimit.
Import Qaj QHz QaF QaN Qhl.
Import Qah.
Import Qsp Qex.
Import Ql8.
Import Qv3 QdR QbE.
Import QdxU Q4i QdxV Qta Qcm QLU QrP Qrh.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition cr_ev:=match creation_rest with Seq a _=>a|_=>panLang.Skip end.
Definition cr_cur:=match creation_rest with Seq _(Seq b _)=>b|_=>panLang.Skip end.
Example cr_shape:creation_rest=Seq cr_ev(Seq cr_cur finish_dispatch) /\cr_ev=Assign Global(strlit "ev")(Var Local(strlit "parent")) /\
exists e,cr_cur=Assign Global(strlit "cur_cont")e.
Proof. vm_compute;split;[reflexivity|split;[reflexivity|eexists;reflexivity]]. Qed.
Example fh_checks:no_return cr_ev=true /\no_return cr_cur=true /\no_return fd_if=true /\keeps_key(strlit "ev")leaves_active fd_if=true /\fd_tail=cleanup_release.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma tail_keeps16 {F}(w t:state 64 F) rv parent:
code w=guest_table ->FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent) ->
evaluate(fd_tail,w)=(Some(panSem.Return rv),t) ->memory t(parent+n2w 16)%w=memory w(parent+n2w 16)%w.
Proof.
intros C Ev E.
destruct fh_checks as(_ & _ & _ & _ & Tl);rewrite Tl,finish_arena_code in E.
destruct(seq_return_after _ _ _ _ _(frame_statement_exit finish_scratch eq_refl)E)as(u & S & Next).
destruct(seq_return_after _ _ _ _ _(frame_statement_exit finish_frame eq_refl)Next)as(v & Fc & Tail).
destruct(release_call_effect(strlit "scratch_release")(strlit "scratch_ptr")(mark_arg(local_mark(strlit "child_mark")))w u ltac:(vm_compute;reflexivity)C S)as(m1 & _ & G1 & M1 & _).
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ S)C).
destruct(release_call_effect(strlit "frame_mem_release")(strlit "frame_mem_ptr")(mark_arg(local_mark(strlit "child_mem_mark")))u v ltac:(vm_compute;reflexivity)Cu Fc)as(m2 & _ & G2 & M2 & _).
assert(Cv:code v=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Fc)Cu).
unfold finish_pc_tail in Tail.
destruct(call_then_return _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & value & z & Ar & Lr & Cr & Er).
assert(Lp:FLOOKUP guest_table(strlit "pc_add")=Some([(strlit "n",One)],(function_body guestFn_pc_add,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lr;rewrite Cv,Lp in Lr;destruct(_ && _)%bool in Lr;[injection Lr as <- _ _|discriminate Lr].
assert(Evv:FLOOKUP(globals(set_locals ls(dec_clock v)))(strlit "ev")=Some(ValWord parent)).
{ change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord parent));rewrite G2,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|].
rewrite G1,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Ev]. }
destruct(pc_add_keeps_slot _ z parent value 16 ltac:(vm_compute;reflexivity) ltac:(discriminate) Evv Cr)as(Mz & _).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;[injection Er as _ <-|discriminate Er].
cbn[memory set_locals empty_locals];rewrite Mz;change(memory v(parent+n2w 16)%w=memory w(parent+n2w 16)%w);rewrite M2,M1;reflexivity.
Qed.

 
Theorem finish_height(fin t:state 64 HostMemory.HostMemory) rv child rec parent prev:
finish_entry_facts fin child rec parent prev ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16 /\gas_cell mid parent 232=gas_cell fin parent 232 /\gas_cell mid parent 8=gas_cell fin parent 8) ->
evaluate(function_body guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
exists sp cap,gas_cell fin parent 16=panSem.Word sp /\gas_cell fin parent 232=panSem.Word cap /\w2n sp<w2n cap /\
gas_cell t parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr Run.
pose proof EF as(rd' & cp' & hp' & ew' & b' & sp' & cap' & fp' & _ & M & _ & Cur & _ & G0 & _).
destruct(finish_parent_split fin t rv rec parent Cur G0 Run)
as(sn & mid & u & Psn & Msn & Gsn & Fsn & Csn & Pre & Pmid & Rest & Mt & Ct & Gt & Hr & Hp).
assert(Csn':code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Pm:has_word mid(strlit "parent")parent)by(unfold has_word;rewrite(frame_slot_sound(strlit "parent")creation_finish_prefix eq_refl _ _ _ Pre I);exact Hp).
destruct cr_shape as(Sh & Sev & (e8 & Scur)).
destruct fh_checks as(Nev & Ncur & Nif & Kif & _).
rewrite Sh in Rest,Pmid.
destruct(seq_return_after cr_ev _ mid _ _(fun a b x Bad=>no_return_sound(cr_ev,a)Nev _ _ Bad x eq_refl)Rest)as(a1 & A1 & R1).
destruct(seq_return_after cr_cur _ a1 _ _(fun a b x Bad=>no_return_sound(cr_cur,a)Ncur _ _ Bad x eq_refl)R1)as(ds & A2 & R2).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ Pmid(l_seqr _ _ _ _ A1))(l_seqr _ _ _ _ A2))as Pds.
assert(Cds:code ds=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ A2)(eq_trans(evaluate_code_invariant _ _ _ _ A1)Cm)).
rewrite Sev in A1;destruct(global_assign_keys _ _ _ _ A1)as((v1 & V1 & G1) & _).
cbn[eval]in V1;unfold has_word in Pm;rewrite Pm in V1;injection V1 as <-.
rewrite Scur in A2;destruct(global_assign_keys _ _ _ _ A2)as(_ & K2).
assert(Evds:FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent))by(rewrite K2 by(intro X;vm_compute in X;discriminate X);exact G1).
rewrite(proj1 fd_shapes)in R2,Pds.
destruct(seq_return_after fd_if fd_tail ds _ _(fun a b x Bad=>no_return_sound(fd_if,a)Nif _ _ Bad x eq_refl)R2)as(w & Ei & Et).
destruct(dispatch_branch_height fin ds w child rec parent prev EF Cr(lrs _ _ _ _ _ _ Pds(l_seql _ _ _))Ei)as(sp & cap & S & C & Room & Hw).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
assert(Cw:code w=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Ei)Cds).
assert(Evw:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))
by(rewrite(run_keeps_key _ _(proj1 active_writer_table)(fd_if,ds)Cds Kif None w Ei);exact Evds).
unfold gas_cell in *;rewrite Mt,(tail_keeps16 w u rv parent Cw Evw Et);exact Hw.
Qed.
End QalN.

Module QaqD.
Import QaG QZ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QXd QxG Qqb QcX QgU Qtc QG.
Import Qa0 QJ Qab QQ QN QT Qbf.
Import QY Qae Qac QbH Qb1 QbA QbF.
Import QaK QbS Qak QG6 Qah Qcm QqB.
Import Qaa QaR Qaq Qa7 Qad Ql8 QjD.
Import QdP Qd7 Qur QaZ QBT QIw QH0.
Import QzB Qnz QbJ QDP Qcq QyB Q45.
Import Qt6 QKS QSm QC0 QwM.
Import QOm QaeK Qagd QAH QWe.
Import Qabc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import asm.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.

Import extra.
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
Local Opaque evaluate.
Open Scope N_scope.
Lemma timed_epilogue_high_at_prefix input ctxt s0 k lower head pre site fin a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->lower+1<=clock pre ->
reached QG.entry_call start driver head ->Qb1.driver_prefix head pre ->enters_loop frame_guard pre=true ->
reached QG.entry_call start frame_iteration(dec_clock pre) ->
follows_route finish_edges frame_iteration(dec_clock pre)finish_invocation site ->
child_run finish_invocation site QcX.finish_body fin ->
w2n heap_limit<=w2n a ->memory fin a=memory(dec_clock pre)a.
Proof.
intros D start (Live & Restore & _) Late H P On At Route Edge High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mi.
assert(Fin:state_frame fin=state_frame site)by(inversion Edge;reflexivity).
destruct(classic(unchanged_epilogue_entry(dec_clock pre)))as[Same|Dirty].
- pose proof(clean_nested_finish_frame _ site fin(proj1 Mi)Route Fin Same)as E.
change(memory(state_frame fin)a=memory(state_frame(dec_clock pre))a);rewrite E;reflexivity.
- destruct(finish_route_epilogue _ site (proj1 Mi)Route)as(mid & ep & Step & Mid & Run & End).
assert(Mm:mapped mid)by(change(mapped(state_frame mid));rewrite Mid;exact Mi).
change(memory(state_frame fin)a=memory(state_frame(dec_clock pre))a);rewrite Fin,End,<-Mid.
change(memory ep a=memory mid a).
destruct(classic(FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord(n2w 0))))as[Zero|Populated].
+ pose proof(empty_epilogue_state mid ep (proj1 Mm) Zero Run)as Eq.
change(memory(state_frame ep)a=memory(state_frame mid)a);now rewrite Eq.
+ destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_iteration (dec_clock pre)(strlit "ev") D At ltac:(cbn;auto))as(child & Ev).
pose proof(finish_route_reaches_epilogue _ _ _ Route Step)as AtMid.
assert(F:active_child fin child).
{ unfold active_child;change(FLOOKUP(globals(state_frame fin))(strlit "ev")=Some(ValWord child)).
rewrite Fin,End;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child)).
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm) eq_refl _ _ Run).
change(FLOOKUP(globals(state_frame mid))(strlit "ev")=Some(ValWord child));now rewrite Mid. }
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ At (route_reaches _ _ _ _ _ Route)) Edge)as Hit.
pose proof(Live head pre child H P On Late Ev)as Seed.
assert(S:nested_child_rows mid child)by exact(nested_rows_same_heap (dec_clock pre) mid child
(f_equal (@memory _ _)Mid)(f_equal (@memaddrs _ _)Mid)(f_equal (@be _ _)Mid)Seed).
exact(proj1(proj2(live_epilogue mid ep child Mm S(live_replay_data_frame _ _ child Mid
(Restore head pre site fin child H P On Late Route Fin Hit Ev(or_introl Dirty)))Run))a High).
Qed.
Theorem timed_entry_transport input ctxt s0 k lower head(x:state 64 HostMemory.HostMemory) ep en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->lower+1<=clock x ->
reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
reached QG.entry_call start frame_iteration(dec_clock x) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)QcX.finish_body en ->
(forall a,w2n heap_limit<=w2n a ->memory en a=memory(dec_clock x)a) /\
(forall key,List.In key [strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals en)key=FLOOKUP(globals(dec_clock x))key).
Proof.
intros D start Layout Late H Pre On Iter Route Edge.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_child _ _ _ _ _ _(route_reaches _ _ _ _ _ Route)Edge)as Visit.
split.
- intros a Hi;exact(timed_epilogue_high_at_prefix input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Hi).
- intros key Key;destruct Key as[<-|[<-|[<-|[<-|[]]]]].
+ exact(finish_entry_cursor_key _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+ exact(finish_entry_cursor_key _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+ exact(finish_entry_cursor_key _ _(strlit "cur_cont")ltac:(cbn;tauto)(proj1 Mx)Visit).
+ exact(finish_entry_current_key _ _(strlit "ev")ltac:(left;reflexivity)(proj1 Mx)Visit).
Qed.
Theorem timed_finish_entry_from_start input ctxt s0 k lower head(x en ep:state 64 HostMemory.HostMemory) child rec parent prev(rd cp base sp cap fp:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->lower+1<=clock x ->
reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
reached QG.entry_call start frame_iteration(dec_clock x) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)QcX.finish_body en ->
reached QG.entry_call start QcX.finish_body en ->
scratchStart<=w2n rec ->w2n rec+104<=scratchEnd ->
(((forall a,parent_watch parent prev a ->scratch_order(w2n a)(globals (dec_clock x))))) ->
((FLOOKUP(globals (dec_clock x))(strlit "ev")=Some(ValWord child))) ->
((FLOOKUP(globals (dec_clock x))(strlit "cur_cont")=Some(ValWord rec))) ->
((memory (dec_clock x) rec=Word parent)) ->
((gas_cell (dec_clock x) rec 0=panSem.Word parent)) ->
((frame_record child)) ->
((frame_record parent)) ->
((w2n child+280<=w2n prev)) ->
((w2n prev+104<=w2n parent)) ->
((scratchStart<=w2n prev)) ->
((placed_stack (dec_clock x) parent)) ->
((gas_cell (dec_clock x) parent 144=panSem.Word rd)) ->
((gas_cell (dec_clock x) parent 216=panSem.Word cp)) ->
(((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev))) ->
((gas_cell (dec_clock x) parent 8=panSem.Word base)) ->
((gas_cell (dec_clock x) parent 16=panSem.Word sp)) ->
((gas_cell (dec_clock x) parent 232=panSem.Word cap)) ->
((w2n sp<w2n cap)) ->
((w2n cap<=1024)) ->
((w2n base+32*w2n cap<=w2n parent)) ->
(((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base))) ->
((holds(suspended_output parent rec)(memory (dec_clock x)))) ->
((placed_frame_buffer (dec_clock x) parent)) ->
((FLOOKUP(globals (dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp))) ->
((w2n fp<=w2n prev)) ->
(((forall ds a,lreach(function_body guestFn_finish_child)en finish_dispatch ds ->memory ds=memory en ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart))) ->
(((forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell en parent 16))) ->
(((forall ds v a,lreach(function_body guestFn_finish_child)en finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) ->
((rollback_ready en child)) ->
(((forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child))) ->
(((forall x args body ls rt,lreach(function_body guestFn_finish_child)en incorporate_success_call x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
owned_merge_log(set_locals ls(dec_clock x))parent(incorp_watch parent prev) /\repayment_union_sites x(incorp_watch parent prev)))) ->
finish_entry_facts en child rec parent prev.
Proof.
intros D start Layout Late H Pre On Iter Route Edge Ven Rlo Rhi X0 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X18 X19 X20 X21 X22 X23 X24 X26 X27 X28 X29 X32 X33 X35 X36 X37 X38.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct(timed_entry_transport input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi & Keys).
assert(Pk:forall off,off<280 ->memory en(parent+n2w off)%w=memory(dec_clock x)(parent+n2w off)%w)by(intros off O;exact(parent_cell_kept(dec_clock x)en parent rec Hi X7 Rlo Rhi off O)).
assert(R0:memory en(rec+n2w 0)%w=memory(dec_clock x)(rec+n2w 0)%w)by exact(rec_cell_kept(dec_clock x)en rec Hi Rlo Rhi 0 ltac:(lia)).
assert(E0:((forall a,parent_watch parent prev a ->scratch_order(w2n a)(globals en))))by(intros a A;eapply scratch_order_kept;[exact Keys|exact(X0 a A)]).
assert(E2:(FLOOKUP(globals en)(strlit "ev")=Some(ValWord child)))by(rewrite(Keys(strlit "ev"))by(cbn;tauto);exact X2).
assert(E3:(FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact X3).
assert(E28:(FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp)))by(rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact X28).
assert(E4:(memory en rec=Word parent))by(pose proof R0 as R;rewrite(proj1 WORD_ADD_0)in R;rewrite R;exact X4).
assert(E5:(gas_cell en rec 0=panSem.Word parent))by(unfold gas_cell in *;rewrite R0;exact X5).
assert(E12:(gas_cell en parent 144=panSem.Word rd))by(unfold gas_cell in *;rewrite Pk by lia;exact X12).
assert(E13:(gas_cell en parent 216=panSem.Word cp))by(unfold gas_cell in *;rewrite Pk by lia;exact X13).
assert(E18:(gas_cell en parent 8=panSem.Word base))by(unfold gas_cell in *;rewrite Pk by lia;exact X18).
assert(E19:(gas_cell en parent 16=panSem.Word sp))by(unfold gas_cell in *;rewrite Pk by lia;exact X19).
assert(E20:(gas_cell en parent 232=panSem.Word cap))by(unfold gas_cell in *;rewrite Pk by lia;exact X20).
assert(E11:(placed_stack en parent))by exact(placed_stack_kept(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X11).
assert(E26:(holds(suspended_output parent rec)(memory en)))by exact(suspended_kept(dec_clock x)en parent rec Hi X7 Rlo Rhi X26).
assert(E27:(placed_frame_buffer en parent))by exact(placed_buffer_kept(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X27).
exact(finish_entry_reduce input ctxt s0 k en child rec parent prev rd cp base sp cap fp D Ven E0 Men E2 E3 E4 E5 X6 X7 X8 X9 X10 E11 E12 E13 X14 E18 E19 E20 X21 X22 X23 X24 E26 E27 E28 X29 X32 X33 X35 X36 X37 X38).
Qed.
Theorem timed_ready_fin input ctxt s0 k lower(fin:state 64 HostMemory.HostMemory) child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->lower<=clock fin ->reached QG.entry_call start QcX.finish_body fin ->
active_child fin child ->frame_record child ->rollback_ready fin child.
Proof.
intros D start Layout Late Hit Ev Fc.
destruct(proj1(finish_entry_from_head input ctxt s0 k lower fin child D Layout Hit Late Ev))as(hp & a & b & _ & (Ac & St & A20 & S52 & AR & SR & Ap1 & Ap2 & Ap3)).
right;exists heap_limit,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(truncate_row_heap_limit _ _ _ AR)(conj(truncate_row_heap_limit _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n heap_limit)with scratchStart;destruct Fc as(L & _);lia.
Qed.
End QaqD.

Module Qaev.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal QbK Qad Qaa.
Import QeH Qff.
Import Qaj QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QdP.
Import Qbl Qp1 Qg1 QeK Qiu QiU QiH Qb5 Qbo QaW Qht Qiv Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QmG QoZ Qo1 Qo3 Qp8 Qig Qon Qpn.
Import Qkq SiteEm Qn6 Qo6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qgf Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3 QhG Qa9 QiK QoM QoL QeT Qa4 Qpf Qae Qay Qat QbP QoQ Qcj Qbq Qnn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import SourceSemantics.
Import asm.
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk Qcu QY QbO.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx QaAB Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import QBI QOp Qk3.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import Quy Qhl QcS Qbp QlH Qjj.

Import QbT QlM Qap.
Import QnR.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 Qbi QB2 Qa6 Qbv.
Import QCh QwC QzU QDI QzP QvB Qgh Qpt Qoy Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qlu Qg0.
Import QF8 QBx QFB QAj QcM QCA QCt QCQ Qhw QBg Qrt.
Import QxU.
Import Qar Qbn QbU Qbd Qbh.
Import QbL Qb2.
Import QEM.
Import QCz Qbx QiM QaH.
Import Qhr QyX QA8 QxA QfE Qbb QuV QFC QqW QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.
Import QGX.
Import Qa2 Qd4 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG.
Import QHj Qi4 Qlz Qia.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc.
Import QZY QKR.

Import Qod.
Import QBf Qwz Qg1 QiG QiA.
Import QXP.
Import QeM QgO QdL QeX QqF QLG Qcm QrP.
Import Qhk Qlh.
Import Qel QJh Q0D QeR.
Import QlY QuT.
Import Qr7 QMo QKJ QB3 QQf Qlp QeH QaE QiL ProtectedGlobal Qas QaD.
Import QKj Q4d Q3n QHw Qfv QQm QYi QbE Q2S Q4e Q4f Qvx QI0.
Import Qci QaL Q4x Qc8.
Import QYz Q1F Ql8 QjD QaM QYy Qut.
Import QaW QhJ QhQ.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 Qne QlQ QiK QoM QoL QeT Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol QhH QeK QhF Qbl Qo1 QoZ Qgf Qon QnP QgV Qe5 Qn1 Qo3 Qc7 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 Qnn Qbo Qdy QoD.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import QDw QgU QrH Qmz Qaa QjH Qur QaZ Qpj Qec QGy QBT QsR Qaj.
Import Q0C Qoz Qah.
Import Qeo QaU QcX Qa4 QBs QIw.
Import Qdw Qhg QaQ Qbk Qad Qae QaY.
Import QbS Q3v QZK QSB QJP Qb5 QbK Qgc QkI QkS QdM QGY QX9 Q2r QIV Qqk Qab Qan Qbt QbC QqG Qbg.

Import QI0 Q3y Q4P Q0q QZ0 Qvx QeM.
Import Q3z Q0E.
Import Q2c QiZ QGY QlY.
Import QLG Qnw Qfc.

Import Q4Q QKL QJP QrP.
Import QiA Qg1 QB3.



Import QNo QAl Qwu QdP QdZ QbM QgD Qac.
Import Qmc Qce QbW.
Import QLU.
Import Qeg.


Import QaC Qau QaZ QaF QaN Qfo Qi9 QaW QaM QaI.
Import QgH Q2N Qo5 Qjp QHz QpI.
Import Q0L Ql5 QgE QE2 Q6Q Qux Qt9 QpE.
Import Q5s Qcu Qci.
Import QxW.
Import Q3A.
Import QOy Q6y Q5N QjC QpA.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qay Qat Qbq Qpe Qmb Qlk Qol QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ QvU QmX QiS.
Import Qrk Qyx Qo8 QvK Qw6 Qyd LinDom LinRel Qxx Qes QtN QyG.
Import Q6k QuE.
Import QJl QKj Ql8 Qrh QU QmE QaK QZ Qaq Qbz QY Qa7 Q7N QJ QQ QT QN Qaa Qab QbE QdR Qc7 QsO ProtectedGlobal.
Import QaG.
Import QR8 QDP Qcq.
Import Q7u Q87 Q8q Q8r.
Import Q7t Q8I Q8s QH6 QzB.
Import Q6B Q8J QAJ QnI.
Import QbP Q44 Q45 Qnz Qt6 QKS.
Import Q88 QH0 Q6j QyB.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs.
Import Qtc QeP Qdg Qoh Qak Qav Qai.


Import QbS Qaj Qae.
Import Q2h QMg Qbg QbC QI7.
Import QDT Qad QYb QZj Q86 Q5M Q9J.
Import QTq Q9K Qd7 QaY.
Import Q8t Q8K QqB QUY QcX QK7.
Import ffi.
Import QT QN Qaa QJ QRr Qjj.
Import Qnb.
Import Qqr QjC QxC.
Import Qaf Qaac QsO.
Import QaaQ QJj QSk QQ Qaq Qi2 Qdl Qbs QbD QaM Qaj QaC Qnj QY Qt9 QjD.
Import Qc8 QuM QcX QVz Qrm Qod Qa1.
Import Qah QV0 QaB.
Import Qa7 QaZ.
Open Scope N_scope.

Lemma bd_false_contra(P:Prop){d:Decision P}:P ->bool_decide P=false ->False.
Proof. intros H E;rewrite(proj2(bool_decide_spec P)H)in E;discriminate E. Qed.

 
Lemma child_tail_clock {F} p(s:state 64 F) q u:lchild p s q u ->
forall rp zp rq zq,evaluate(p,s)=(rp,zp) ->evaluate(q,u)=(rq,zq) ->clock zp<=clock zq.
Proof.
intros C rp zp rq zq Ep Eq;destruct C.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep.
destruct(bool_decide _)eqn:B in Ep;[|exfalso;refine(bd_false_contra _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
destruct(evaluate(p,_))as[r1 t1]eqn:E1 in Ep.
assert(Same:(r1,t1)=(rq,zq))by(rewrite <-E1,<-Eq;reflexivity);injection Same as -> ->.
injection Ep as _ <-;apply N.eq_le_incl;reflexivity.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite fix_clock_evaluate,Eq in Ep.
destruct rq;[injection Ep as _ <-;apply N.le_refl|exact(evaluate_clock _ _ _ _ Ep)].
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite fix_clock_evaluate,H,Eq in Ep.
injection Ep as _ <-;apply N.le_refl.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep.
cbv beta iota delta[ValWord]in Ep.
destruct(negb(bool_decide(w=n2w 0)))in Ep,Eq;rewrite Eq in Ep;injection Ep as _ <-;apply N.le_refl.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep;cbv beta iota delta[ValWord]in Ep.
destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|cbn[negb]in Ep].
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,Eq in Ep.
destruct rq as[r0|];[destruct r0|];try(injection Ep as _ <-;apply N.le_refl);exact(evaluate_clock _ _ _ _ Ep).
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep;cbv beta iota delta[ValWord]in Ep.
destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|cbn[negb]in Ep].
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H2 in Ep.
destruct H3 as[-> | ->];rewrite Eq in Ep;injection Ep as _ <-;apply N.le_refl.
- destruct H as(vs & A & L & Ck).
rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite A,L in Ep.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H0 in Ep.
destruct(bool_decide(tag=tag))eqn:B in Ep;[|exfalso;refine(bd_false_contra _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
rewrite H1 in Ep;rewrite H3 in Ep.
destruct(bool_decide(shape_of exn=sh))eqn:B2 in Ep;[|exfalso;refine(bd_false_contra _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep;rewrite Eq in Ep;injection Ep as _ <-;apply N.le_refl.
- destruct H as(vs & A & L & Ck).
rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite A,L in Ep.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H0 in Ep.
destruct(bool_decide(shape_of val=sh))eqn:B1 in Ep;[|exfalso;refine(bd_false_contra _ _ B1);first[assumption|reflexivity|(symmetry;assumption)]].
destruct(bool_decide(shape_of val=rt))eqn:B2 in Ep;[|exfalso;refine(bd_false_contra _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep.
destruct(evaluate(q,_))as[r1 t1]eqn:E1 in Ep.
assert(Same:(r1,t1)=(rq,zq))by(rewrite <-E1,<-Eq;reflexivity);injection Same as -> ->.
injection Ep as _ <-;apply N.eq_le_incl;reflexivity.
Qed.

 
Theorem lreach_tail_clock {F} root(s:state 64 F) q u:lreach root s q u ->
forall r z rq zq,evaluate(root,s)=(r,z) ->evaluate(q,u)=(rq,zq) ->clock z<=clock zq.
Proof.
intros R;induction R as[|p0 s0 q0 u0 R IH C];intros r0 z rq zq Er Eq.
- rewrite Er in Eq;injection Eq as _ <-;apply N.le_refl.
- destruct(evaluate(p0,s0))as[rp zp]eqn:Ep.
pose proof(IH r0 z rp zp Er eq_refl)as A1.
pose proof(child_tail_clock _ _ _ _ C _ _ _ _ Ep Eq)as A2.
lia.
Qed.
End Qaev.

Module QZc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg Qtc.
Import SourceSemantics.
Import Qtc QeP Qdg Qoh Qak Qav Qai.

Import lemmas.
Import asm.
Import QJl QzB QLU QKL Qa7 QxW QdS QAl Qdy Ql8 QjD Qrh QnI QsO Qnz Qt9 Qwu QmE QaK Qan QdP QdZ Qct QbM QJ Ql5 Qab Qaa Qci QbE QgD.
Import QNo Qgh Qvx Q23 QAs QNO QFe Qb2 Qar Qia.
Import Qqo QrG.
Import QU Qat QaF QaN Qq8 QgE QQ QdD Qm4 Qfv QY.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qa2.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qcg Qeb.
Import QN6 QNZ Qb2 Qlz.
Import QwG QeQ.
Import QOP QNT QOE QeE QbI Qjz.
Import Q41 QJc Qam Qe9 QPo.
Import QbGZ QbvV QlT Qd4 Qbh QL5.
Import QuG.
Import QbG0 QPj QbE.
Import Qh6.
Import Qagd QyB QqB Qgh.
Import QT QN QU QbO Qdd QhJ QaG Qaq QaK QhQ Qec QaR Qbf QJ Qac.
Import Qaw Qco Qbk QQ ProtectedGlobal QbK Qad Qaa.
Import QeH Qff.
Import Qaj QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QdP.
Import Qbl Qp1 Qg1 QeK Qiu QiU QiH Qb5 Qbo QaW Qht Qiv Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QmG QoZ Qo1 Qo3 Qp8 Qig Qon Qpn.
Import Qkq SiteEm Qn6 Qo6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qgf Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3 QhG Qa9 QiK QoM QoL QeT Qa4 Qpf Qae Qay Qat QbP QoQ Qcj Qbq Qnn.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import QJ Qaf Qbo ProtectedGlobal.
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk Qcu QY QbO.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx QaAB Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import QBI QOp Qk3.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import Quy Qhl QcS Qbp QlH Qjj.

Import QbT QlM Qap.
Import QnR.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 Qbi QB2 Qa6 Qbv.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qlu Qg0.
Import QF8 QBx QFB QaB QAj QcM QCA QCt QCQ Qhw QBg Qrt.
Import QxU.
Import Qar Qbn QbU Qbd Qbh.
Import QbL Qb2.
Import QEM.
Import QCz Qbx QiM QaH.
Import Qhr QyX QA8 QxA QfE Qbb QuV QFC QqW QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.
Import QGX.
Import Qa2 Qd4 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG.
Import QHj Qi4 Qlz Qia.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc.
Import QZY QKR.

Import Qod.
Import QBf Qwz Qg1 QiG QiA.
Import QXP.
Import QeM QgO QdL QeX QqF QLG Qcm QrP.
Import Qhk Qlh.
Import Qel QJh Q0D QeR QG.
Import QlY QuT.
Import Qr7 QMo QKJ QB3 QQf QbM Qaf QQ Qlp QeH QaE QiL ProtectedGlobal Qaw Qas QaD.
Import QKj Q4d Q3n QHw Qfv QQm QYi QbE Q2S Q4e Q4f Qvx QI0.
Import Qci QaL Q4x Qc8.
Import QYz Q1F Ql8 QjD QaM QYy Qut.
Import QT QN QU QaW QbO Qdd QhJ Qaq QZ QY QaK QhQ QaR QaT Qbf QJ Qac.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 Qne QlQ QiK QoM QoL QeT Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaA Qnn Qbo Qdy QoD.
Import QDw QgU QrH Qmz Qaa QjH Qur QaZ Qpj Qec QGy QBT QsR Qaj.
Import Q0C Qoz Qah.
Import Qeo QaU QcX Qa4 QBs QIw.
Import Qdw Qhg QaQ Qbk Qad Qae QaY.
Import QbS Q3v QZK QSB QJP Qb5 QbK Qgc QkI QkS QdM QGY QX9 Q2r QIV Qqk Qab Qan Qbt QbC QqG Qbg.

Import QI0 Q3y Q4P Q0q QZ0 Qvx QeM.
Import Q3z Q0E.
Import Q2c QiZ QGY QlY.
Import QLG Qnw Qfc.

Import Q4Q QKL QJP QrP.
Import QiA Qg1 QB3.



Import QNo QAl QjD Qwu QdP QdZ Qct QbM QgD Qac.
Import Qmc Qce QbW.
Import QLU.
Import Qeg.


Import QaC Qau QaZ QaF QaN Qfo Qi9 QaW QaM QaI.
Import QgH Q2N Qo5 Qjp QHz QpI.
Import Q0L Ql5 QgE QE2 Q6Q Qux Qt9 QpE.
Import Q5s Qcu Qci.
Import QxW.
Import Q3A.
Import QOy Q6y Q5N QjC QpA.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qay Qat Qbq Qpe Qmb Qlk Qol QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ QvU QmX QiS.
Import Qrk Qyx Qo8 QvK Qw6 Qyd LinDom LinRel Qxx Qes QtN QyG.
Import Q6k QuE.
Import QJl QKj Ql8 Qrh QU QmE QaK QZ Qaq Qbz QY Qa7 Q7N QJ QQ QT QN Qan Qaa Qab QbE QdR Qc7 QsO Qah ProtectedGlobal Qcm.
Import QaG.
Import QR8 QDP Qcq.
Import Q7u Q87 Q8q Q8r.
Import Q7t Q8I Q8s QH6 QzB.
Import Q6B Q8J QAJ QnI.
Import QbP Q44 Q45 Qnz Qt6 QKS.
Import Q88 QH0 Q6j QyB.

Import QbS Qaj Qae.
Import Q2h QMg Qbg QbC QI7.
Import QDT Qad QYb QZj Q86 Q5M Q9J.
Import QTq Q9K Qd7 QaY.
Import Q8t Q8K QqB QUY QcX QK7.
Import ffi.
Import QT QN Qaa QJ QRr Qjj.
Import Qnb.
Import Qqr QjC QxC.
Import Qaf Qaac QsO.
Import QaaQ QJj QSk QQ Qaq Qi2 Qdl Qbs QbD QaM Qaj QaC Qnj QY Qt9 QjD.
Import Qc8 QuM QcX QVz Qrm Qod Qa1.
Import Qah QV0 QaB.
Import Qa7 QaZ.
Import Qaev QyB QqB Qgh Qagd.
Open Scope N_scope.

 
Lemma prefix_child {F}(e sn:state 64 F):lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(Qa7.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E & _)|[Rl|(w & _ & _ & Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,creation_finish_prefix<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(lreach_self _ _ _ NW Rl)as ->.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- exfalso;refine(no_reach_sz _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.

 
End QZc.

Module Qb58.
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
Import QaK QJ QN QT Qaq QZ QQ.
Import Qa7 Qaa Qa4 QY Qab Qac QG.
Import QbM QU QbS Qad Qae QbE Ql8.
Import QjD QaR Qbf QdP Qd7 QbF QdF.
Import QbA QgU Qur QBT QcX QIw QH0.
Import QzB QnI QsO Qnz QmE Ql5 QUY.
Import Qak Qai QbJ Qa0 QK7 Qrh QDP.
Import Qcq QyB Q45 Qt6 QKS Qb1 Qqb.
Import QeN QqB Q8t Q8K Qgz Qfm Qi2.
Import QVz Q4i QwM Q3N QuZ Qeq.
Import QC0 QAH QWe Qabc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ffi.
Local Opaque evaluate.
Open Scope N_scope.
Import QaqD Q4i QC0 QaG QZ QZc QbF QbA QbJ QcX Qaa QzB.
Theorem timed_finish_completed_watch input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory) rv child rec parent prev rd cp hp ew base sp cap fp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock t ->reached QG.entry_call start QcX.finish_body fin ->
(forall a,parent_watch parent prev a ->scratch_order(w2n a)(globals fin)) ->
evaluate(function_body guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->gas_cell fin rec 0=panSem.Word parent ->
frame_record child ->frame_record parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
placed_stack fin parent ->
gas_cell fin parent 144=panSem.Word rd ->gas_cell fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
gas_cell fin parent 8=panSem.Word base ->gas_cell fin parent 16=panSem.Word sp ->gas_cell fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\
w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64) ->
holds(suspended_output parent rec)(memory fin) ->placed_frame_buffer fin parent ->
FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
rollback_ready fin child ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child) ->
(forall x args body ls rt,lreach(function_body guestFn_finish_child)fin incorporate_success_call x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
owned_merge_log(set_locals ls(dec_clock x))parent(incorp_watch parent prev) /\repayment_union_sites x(incorp_watch parent prev)) ->
watch_kept fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Time Site Order Run M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB.
destruct(finish_completed_split fin t rv Run)as(sn & mid & u & Psn & Msn & Gsn & Fsn & Csn & Pre & Pmid & Rest & Mt & Ct & Gt).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(Wmid:watch_kept fin mid parent prev).
{ destruct(classic(has_word sn(strlit "kind")(n2w 2)))as[K|NK].
- assert(Csn':code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite Fsn;exact(proj1 M)).
split.
+ intros a A;pose proof(proj1(watch_at_or_above_prev parent prev a FrP Gp A))as Up.
pose proof(Order a A)as Oa;rewrite <-Gsn in Oa.
assert(Child:has_word sn(strlit "child")child)by(unfold has_word;rewrite Csn;exact Ev).
destruct(creation_kept_from_heads input ctxt s0 k lower fin sn mid child rec D Layout Site Ev Cur Rlo FrC
(lreach_reached _ _ _ _ Psn)Fsn Child K Pre ltac:(lia))as(_ & KeepMid & _).
rewrite(KeepMid a ltac:(lia) ltac:(right;lia)),Msn;reflexivity.
+ exists ew;rewrite(creation_empty_kept sn mid None Csn' Pre),Gsn;exact Emp.
- pose proof(noncreation_finish_skip sn mid NK Pre)as ->.
split;[intros a A;rewrite Msn;reflexivity|exists ew;rewrite Gsn;exact Emp]. }
pose proof(suffix_watch_final fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB)as SW.
destruct(SW mid _ u Pmid Wmid Rest Logic.I)as(Wu & (ew' & Eu)).
split;[intros a A;rewrite Mt;exact(Wu a A)|exists ew';rewrite Gt;exact Eu].
Qed.
Lemma timed_finish_completed_from_facts input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory) rv child rec parent prev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock t ->reached QG.entry_call start QcX.finish_body fin ->
finish_entry_facts fin child rec parent prev ->
evaluate(function_body guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->watch_kept fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Low Reach (rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38) Run.
exact(timed_finish_completed_watch input ctxt s0 k lower fin t rv child rec parent prev rd cp hp ew base sp cap fp D Layout Rlo Rch U P Low Reach H0 Run H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38).
Qed.
Theorem timed_finish_parent_globals input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory) rv child rec parent prev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock t ->reached QG.entry_call start QcX.finish_body fin ->mapped fin ->
active_child fin child ->frame_record child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell fin rec 0=panSem.Word parent ->gas_cell fin rec 8=panSem.Word prev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->scratch_order(w2n(rec+n2w 8)%w)(globals fin) ->
evaluate(function_body guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev).
Proof.
intros D start Layout U P Low Reach M Act Fc Cur P0 P8 Rlo Rhi Ord Run.
destruct(finish_parent_split fin t rv rec parent Cur P0 Run)
as(sn & mid & u & Psn & Msn & Gsn & Fsn & Csn & Pre & Pmid & Rest & Mt & Ct & Gt & Hr & Hp).
assert(Csn':code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Rm:has_word mid(strlit "rec")rec)by(unfold has_word;rewrite(frame_slot_sound(strlit "rec")creation_finish_prefix eq_refl _ _ _ Pre I);exact Hr).
assert(Pm:has_word mid(strlit "parent")parent)by(unfold has_word;rewrite(frame_slot_sound(strlit "parent")creation_finish_prefix eq_refl _ _ _ Pre I);exact Hp).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct Fc as(FcL & FcH & FcA).
assert(Mid:gas_cell mid rec 8=panSem.Word prev).
{ destruct(classic(has_word sn(strlit "kind")(n2w 2)))as[K2|NK].
- assert(Ord':scratch_order(w2n(rec+n2w 8)%w)(globals sn))by(rewrite Gsn;exact Ord).
assert(Child:has_word sn(strlit "child")child)by(unfold has_word;rewrite Csn;exact Act).
destruct(creation_kept_from_heads input ctxt s0 k lower fin sn mid child rec D Layout Reach Act Cur Rlo
(conj FcL(conj FcH FcA))(lreach_reached _ _ _ _ Psn)Fsn Child K2 Pre ltac:(lia))as(_ & KeepMid & _).
assert(Off:w2n(rec+n2w 8)%w=w2n rec+8)by(apply frame_slot_offset;lia).
unfold gas_cell;rewrite(KeepMid (rec+n2w 8)%w ltac:(lia) ltac:(left;lia)),Msn;exact P8.
- pose proof(noncreation_finish_skip sn mid NK Pre)as ->.
unfold gas_cell;rewrite Msn;exact P8. }
destruct(rest_parent_globals mid u rec parent prev rv Cm Rm Pm Mid Rest)as(Ev & Cu).
rewrite Gt;exact(conj Ev Cu).
Qed.
Theorem timed_clean_arm_watch input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory) j child rec parent prev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cleanup_step(dec_clock x)y j ->lower<=clock y ->
frame_record parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->scratchStart<=w2n rec ->w2n rec+104<=scratchEnd ->
gas_cell(dec_clock x)rec 8=panSem.Word prev ->w2n rec+104<=w2n child ->scratch_order(w2n(rec+n2w 8)%w)(globals(dec_clock x)) ->
(forall mid ep en r z,reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame(dec_clock x) ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->evaluate(QgU.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)QcX.finish_body en ->
reached QG.entry_call start QcX.finish_body en ->state_frame en=state_frame ep ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
finish_entry_facts en child rec parent prev /\finish_push_room en /\
(forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell en parent 16 /\gas_cell mid parent 232=gas_cell en parent 232 /\gas_cell mid parent 8=gas_cell en parent 8)) ->
(forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\empty_word y /\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56)) /\active_child y parent /\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(load_table(memory x)rec 48)) /\
exists en z rv,evaluate(function_body guestFn_finish_child,en)=(Some(panSem.Return rv),z) /\state_frame y=state_frame z /\
finish_entry_facts en child rec parent prev /\(forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell en parent 16 /\gas_cell mid parent 232=gas_cell en parent 232 /\gas_cell mid parent 8=gas_cell en parent 8) /\
(forall a,w2n heap_limit<=w2n a ->memory en a=memory(dec_clock x)a).
Proof.
intros D start Layout U P H Pre On Run Ony Step Low FrP Gp Sc Rlo Rhi P8x Rch Ord8 Shared.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Loop:reached QG.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ H(buffer_prefix_reached head x Pre)).
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:driver_active y)by(destruct(frame_loop_enter y Ony)as(w' & G' & Pos' & _);exists w';split;assumption).
destruct(continuing_epilogue_trace_timed(dec_clock x)y j(proj1 Mx)Run Act Step)
as(mid & ep & en & AtMid & Frame & Sel & Epi & Route & Edge & Visit & Before & Out).
assert(Ven:reached QG.entry_call start QcX.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct Out as[(rv & z & FRun & Fz & Cz)|(exn & z & Raised & _ & Ck)];
[|exfalso;assert(Lz:lower<=clock z)by lia;destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before Raised eq_refl Lz)as(_ & Room & _);
exact(finish_with_room_cannot_throw en z exn Men Room Raised)].
assert(Lz:lower<=clock z)by lia.
destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before FRun I Lz)as(EF & _ & Cr8).
destruct(timed_finish_completed_from_facts input ctxt s0 k lower en z rv child rec parent prev D Layout Rlo Rch U P Lz Ven EF FRun)as(Wz & (ew & Ez)).
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))
by(destruct EF as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cu & _);exact Cu).
destruct(finish_frame_ptr en z rec rv(proj1 Men)CurEn FRun)as(Fz3 & Fz4).
assert(M56:memory en(rec+n2w 56)%w=memory(dec_clock x)(rec+n2w 56)%w).
{ apply(timed_epilogue_high_at_prefix input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;change(w2n heap_limit)with scratchStart;lia. }
assert(M48:memory en(rec+n2w 48)%w=memory(dec_clock x)(rec+n2w 48)%w).
{ apply(timed_epilogue_high_at_prefix input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;change(w2n heap_limit)with scratchStart;lia. }
assert(Rsp:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(load_table(memory x)rec 48))).
{ change(FLOOKUP(globals(state_frame y))(strlit "scratch_ptr")=Some(ValWord(load_table(memory x)rec 48)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord(load_table(memory x)rec 48)));rewrite Fz4;unfold load_table;rewrite M48;reflexivity. }
assert(R3:FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56))).
{ change(FLOOKUP(globals(state_frame y))(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56)));rewrite Fz3;unfold load_table;rewrite M56;reflexivity. }
assert(Hi:forall a,w2n heap_limit<=w2n a ->memory en a=memory(dec_clock x)a)
by(intros a Ha;exact(timed_epilogue_high_at_prefix input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Ha)).
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(P8en:gas_cell en rec 8=panSem.Word prev).
{ assert(H8:w2n heap_limit<=w2n(rec+n2w 8)%w)by(rewrite frame_slot_offset by lia;change(w2n heap_limit)with scratchStart;lia).
unfold gas_cell;rewrite(Hi _ H8);exact P8x. }
assert(OrdEn:scratch_order(w2n(rec+n2w 8)%w)(globals en)).
{ unfold scratch_order;rewrite(finish_entry_cursor_key _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
rewrite(finish_entry_cursor_key _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit);exact Ord8. }
pose proof EF as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EvEn & _ & _ & G0en & FcEn & _).
destruct(timed_finish_parent_globals input ctxt s0 k lower en z rv child rec parent prev D Layout U P Lz Ven Men EvEn FcEn CurEn G0en P8en Rlo Rch OrdEn FRun)as(Evz & Cuz).
assert(R5:active_child y parent)by(unfold active_child;change(FLOOKUP(globals(state_frame y))(strlit "ev")=Some(ValWord parent));rewrite Fz;exact Evz).
assert(R6:FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev))by(change(FLOOKUP(globals(state_frame y))(strlit "cur_cont")=Some(ValWord prev));rewrite Fz;exact Cuz).
split.
- intros a A;pose proof(proj1(watch_at_or_above_prev parent prev a FrP Gp A))as Up.
change(memory(state_frame y)a=memory(dec_clock x)a);rewrite Fz;change(memory z a=memory(dec_clock x)a);rewrite(Wz a A).
apply(timed_epilogue_high_at_prefix input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge).
change(w2n heap_limit)with scratchStart;lia.
- split;[exists ew;change(FLOOKUP(globals(state_frame y))(strlit "evm_empty")=Some(ValWord ew));rewrite Fz;exact Ez|split;[exact R3|split;[exact R5|split;[exact R6|split;[exact Rsp|exact(ex_intro _ en(ex_intro _ z(ex_intro _ rv(conj FRun(conj Fz(conj EF(conj Cr8 Hi)))))))]]]]].
Qed.
End Qb58.

Module QbNK.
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
Import asm.
Import alignment.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.

Import ffi.
Import QG QT QN QQ Qaq QY QaK.
Import QJ Qaf Qaa QbF QbA Qac QU.
Import QbJ QcX QqB QjD Qak Qai QzB.
Import Qa7 QdP Qad Qae Qagd QyB Qb5.
Import Qd7 QbS QIw Qaev Qa4u QZc.
Import QAH QWe Qabc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Open Scope N_scope.
Import QZc Qaa QqB Qaq.
Theorem timed_ready_creation input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory) r child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall rec,rollback_heads_from start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start QcX.finish_body fin ->
evaluate(function_body guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->
active_child fin child ->frame_record child ->
forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc sn mid Lsn Frame Run.
assert(Lmid:lower<=clock mid)by(pose proof(lreach_tail_clock _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Lfin:lower<=clock fin)by(pose proof(evaluate_clock _ _ _ _ RunAll);lia).
pose proof(proj1(finish_entry_from_head input ctxt s0 k lower fin child D Layout Hit Lfin Ev))as R.
pose proof(nested_rows_same_heap fin sn child(f_equal (@memory _ _)Frame)(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame)R)as Seed.
assert(NR:nested_child_rows mid child).
{ destruct(classic(has_word sn(strlit "kind")(n2w 2)))as[Kind|Other];[|now rewrite(noncreation_finish_skip sn mid Other Run)].
assert(Child:has_word sn(strlit "child")child)by(unfold has_word;rewrite(prefix_child fin sn Lsn);exact Ev).
exact(proj1(creation_kept_from_heads input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc
(lreach_reached _ _ _ _ Lsn)Frame Child Kind Run Lmid)). }
destruct NR as(hp & a & b & _ & (Ac & St & A20 & S52 & AR & SR & Ap1 & Ap2 & Ap3)).
right;exists heap_limit,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(truncate_row_heap_limit _ _ _ AR)(conj(truncate_row_heap_limit _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n heap_limit)with scratchStart;destruct Fc as(L & _);lia.
Qed.
Theorem timed_creation_callback input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory) r(child parent prev:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall rec,rollback_heads_from start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start QcX.finish_body fin ->
evaluate(function_body guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->
active_child fin child ->frame_record child ->frame_record parent ->w2n child+280<=w2n parent ->placed_stack fin parent ->
return_room fin parent prev ->
forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\
gas_cell mid parent 16=gas_cell fin parent 16 /\gas_cell mid parent 232=gas_cell fin parent 232 /\gas_cell mid parent 8=gas_cell fin parent 8.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc Fp Gap Placed Room sn mid Lsn Frame Ch Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|
exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(proj1 M)as C.
pose proof(lreach_reached _ _ _ _ Lsn)as Visit.
assert(Lmid:lower<=clock mid)by(pose proof(lreach_tail_clock _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite Frame;exact(path_code _ _ C _ _ Hit)).
assert(Gsn:globals sn=globals fin)by exact(f_equal(@globals 64 _)Frame).
assert(Msn:memory sn=memory fin)by exact(f_equal(@memory 64 _)Frame).
pose proof Placed as(base & sp & cap & fp & top & C8 & C16 & C232 & Le & Cap & Lb & Fit & Tp & Fpt & Lfp & Ord & Top).
pose proof Fp as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Fields:parent_fields fin mid parent).
{ intros i I;pose proof(field_small i I)as Small.
destruct(classic(has_word sn(strlit "kind")(n2w 2)))as[Kind|Other].
2:{ rewrite(noncreation_finish_skip sn mid Other Run);unfold gas_cell;rewrite Msn;reflexivity. }
assert(A:w2n(parent+n2w i)%w=w2n parent+i)by exact(QzB.frame_offset parent i Fp Small).
assert(O:scratch_order(w2n(parent+n2w i)%w)(globals sn))by(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]]).
assert(High:w2n heap_limit<=w2n(parent+n2w i)%w)by(change(w2n heap_limit)with scratchStart;lia).
assert(After:w2n child+280<=w2n(parent+n2w i)%w)by lia.
assert(Child:has_word sn(strlit "child")child)by(unfold has_word;rewrite Ch;exact Ev).
destruct(creation_kept_from_heads input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc
Visit Frame Child Kind Run Lmid)as(_ & Keep & _).
unfold gas_cell;rewrite(Keep (parent+n2w i)%w ltac:(lia) (or_intror After)),Msn;reflexivity. }
destruct(creation_scratch_order sn mid(w2n parent) Csn ltac:(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]]) Run)
as(fp' & sp' & Fp' & Sp' & Ord').
pose proof Fp' as Fm;rewrite(creation_frame_ptr sn mid None Csn Run),Gsn,Fpt in Fp';injection Fp' as <-.
destruct Ord' as(O1 & O2).
split.
{ exists base,sp,cap,fp,sp';rewrite(Fields 8 ltac:(cbn;tauto)),(Fields 16 ltac:(cbn;tauto)),(Fields 232 ltac:(cbn;tauto)).
refine(conj C8(conj C16(conj C232(conj Le(conj Cap(conj Lb(conj Fit(conj Sp'(conj Fm(conj Lfp(conj O1 O2))))))))))). }
split;[exact(room_transfer fin mid parent prev Fields Room)|].
split;[exact(initialized_creation_heap input ctxt s0 k fin sn mid D Hit Lsn Run)|].
split;[exact(Fields 16 ltac:(cbn;tauto))|split;[exact(Fields 232 ltac:(cbn;tauto))|exact(Fields 8 ltac:(cbn;tauto))]].
Qed.
End QbNK.

Module QaEu.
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
Import QaK QJ QT Qaq QZ QQ Qa7.
Import Qaa Qa4 QY Qab Qac QG QbM.
Import QbS Qad Qae QbE Ql8 QjD QaR.
Import Qbf QdP Qd7 QbF QdF QbA QgU.
Import Qur QBT QcX QIw QH0 QzB Qnz.
Import Qak Qai QbJ QdR Qa0 Qkd QbD.
Import QDP Qcq QyB Q45 Qt6 QKS Qb1.
Import Qqb QeN QqB QcQ QrR Qfm Qi2.
Import QuZ Qeq QOm QabZ Qdm.
Import QnS QuO Qr5 QnF Qgz Qgu.
Import QalN Q4A QG7 QAH QWe Qabc.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import Qb58 QaqD QbNK QC0 QaG QZ QZc QbF QbA QbJ QcX Qaa QzB.
Theorem timed_clean_bank_watch input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory) j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cleanup_step(dec_clock x)y j ->lower<=clock y ->
banked_buffer_head start x ->
(forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) ->
(forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell x rec 8=panSem.Word prev ->w2n(load_table(memory x)rec 48)<=w2n prev) ->
(forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->gas_cell x rec 8=panSem.Word prev ->
(forall mid ep en r z,reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame(dec_clock x) ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->evaluate(QgU.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)QcX.finish_body en ->
reached QG.entry_call start QcX.finish_body en ->state_frame en=state_frame ep ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(((forall ds a,lreach(function_body guestFn_finish_child)en finish_dispatch ds ->memory ds=memory en ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart))) /\
(((forall ds v a,lreach(function_body guestFn_finish_child)en finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\
(((forall x args body ls rt,lreach(function_body guestFn_finish_child)en incorporate_success_call x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
owned_merge_log(set_locals ls(dec_clock x))parent(incorp_watch parent prev) /\repayment_union_sites x(incorp_watch parent prev)))))) ->
exists child rec parent prev rest root stack fp,
executing_stack_state x child rec /\nested_frames root stack((child,rec)::(parent,prev)::rest) /\
spill_chain x child rec((child,rec)::(parent,prev)::rest) /\launch_chain start x root rec stack /\parked_banks(memory x)((parent,prev)::rest)=true /\
placed_frame_buffer x child /\FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\parked_buffers(memory x)fp((child,rec)::(parent,prev)::rest)=true /\
(forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\empty_word y /\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56)) /\active_child y parent /\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\bank_excludes_record y parent prev /\placed_stack y parent.
Proof.
intros D start Layout U P H Pre On Run Ony Step Low Bx SO SM CB.
destruct Bx as(child & rec & tail & root & stack & Ex & N & Ch & L & Pk & PB & fp & Fm & Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Loop:reached QG.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ H(buffer_prefix_reached head x Pre)).
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:driver_active y)by(destruct(frame_loop_enter y Ony)as(w' & G' & Pos' & _);exists w';split;assumption).
destruct(continuing_epilogue_trace_timed(dec_clock x)y j(proj1 Mx)Run Act Step)
as(mid & ep & en & AtMid & Frame & Sel & Epi & Route & Edge & Visit & Before & _).
assert(Ven:reached QG.entry_call start QcX.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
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
as(parent & prev & rest & base & sp & cap & -> & Ord & Ev & Cr & Mr & R8 & G0 & Fc & Fp & Gap & Gp & Sc & PlP & B & S & C & Rm & Lim & Stop & End & PBp & Fpl & Rlo' & Rhi).
pose proof(SO parent rec Cr Mr)as SOx.
assert(RfMake:forall ep en r z,
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)QcX.finish_body en ->
reached QG.entry_call start QcX.finish_body en ->evaluate(QcX.finish_body,en)=(r,z) ->lower<=clock z ->rollback_ready en child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(timed_entry_transport input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
pose proof(evaluate_clock _ _ _ _ Run0)as Bound;apply(timed_ready_fin input ctxt s0 k lower en0 child D Layout ltac:(lia) Ven0);[|exact Fc].
unfold active_child;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(RcMake:forall ep en r z,
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)QcX.finish_body en ->
reached QG.entry_call start QcX.finish_body en ->
evaluate(QcX.finish_body,en)=(r,z) ->lower<=clock z ->
forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(timed_entry_transport input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(timed_ready_creation input ctxt s0 k lower en0 z0 r0 child D rec Layout Cur0' Rlo ltac:(lia) U P Ven0 Run0 L0);[|exact Fc].
unfold active_child;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(Ord8:scratch_order(w2n(rec+n2w 8)%w)(globals x)).
{ pose proof Ex as((_ & _ & _ & (b9 & sp9 & c9 & fp9 & top9 & _ & _ & _ & _ & _ & _ & _ & T9 & F9 & _ & Fo9 & _)) & (bb9 & cc9 & top8 & _ & _ & T8 & Le8 & _) & _).
rewrite T9 in T8;injection T8 as <-.
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
exists fp9,top9;split;[exact F9|split;[exact T9|rewrite frame_slot_offset by lia;lia]]. }
assert(R216:gas_cell x parent 216=panSem.Word(n2w 0))by exact(proj1 SOx).
assert(CrMake:forall ep en r z,
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)QcX.finish_body en ->
reached QG.entry_call start QcX.finish_body en ->
evaluate(QcX.finish_body,en)=(r,z) ->lower<=clock z ->
(forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell en parent 16 /\gas_cell mid parent 232=gas_cell en parent 232 /\gas_cell mid parent 8=gas_cell en parent 8)).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(timed_entry_transport input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(timed_creation_callback input ctxt s0 k lower en0 z0 r0 child parent prev D rec Layout Cur0' Rlo ltac:(lia) U P Ven0 Run0 L0).
- unfold active_child;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
- exact Fc.
- exact Fp.
- lia.
- exact(placed_stack_kept(dec_clock x)en0 parent rec Hi0 Keys0 Fp Rlo Rhi PlP).
- left;unfold gas_cell;rewrite(parent_cell_kept(dec_clock x)en0 parent rec Hi0 Fp Rlo Rhi 216 ltac:(lia));exact R216. }
pose proof(load_cell_word x parent 144)as R144.
destruct(timed_clean_arm_watch input ctxt s0 k lower head x y j child rec parent prev D Layout U P H Pre On Run Ony Step Low Fp Gp Sc Rlo Rhi R8 Rhi1 Ord8
(fun mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz=>
match CB child rec parent prev Ev Cr Mr R8 mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz with
conj Mg(conj CMg IC)=>
let RC:=RcMake ep en r z Route Edge Ven FRun Lz in
let Cr8:=CrMake ep en r z Route Edge Ven FRun Lz in
let RF:=RfMake ep en r z Route Edge Ven FRun Lz in
let Cr2:=fun sn mid L Fr Chd Rn=>match Cr8 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D(conj E8 _))))=>conj A(conj B(conj C0(conj D E8)))end in
let Cr0:=fun sn mid L Fr Chd Rn=>match Cr2 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D _)))=>conj A(conj B(conj C0 D))end in
let EF:=timed_finish_entry_from_start input ctxt s0 k lower head x en ep child rec parent prev _ (n2w 0) base sp cap fp D Layout Late H Pre On Iter Route Edge Ven Rlo Rhi
Ord Ev Cr Mr G0 Fc Fp Gap Gp Sc PlP R144 R216(or_introl eq_refl)B S C Rm Lim Stop End SOx PBp Fm Fpl Mg Cr0 CMg RF RC IC in conj EF(conj(room_from_facts en child rec parent prev EF Cr2)Cr8)end))as(W & E & R3 & R5 & R6 & Rsp & (en' & z' & rv' & FRun' & Fz' & EF' & Cr8' & Hi')).
destruct(finish_height en' z' rv' child rec parent prev EF' Cr8' FRun')as(sp0 & cap0 & S0 & C0 & Room0 & Hz).
pose proof EF' as(_ & _ & _ & _ & _ & sp1 & cap1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S1 & C1 & _ & Lim1 & _).
rewrite C0 in C1;injection C1 as <-.
assert(HBy:exists sp',gas_cell y parent 16=panSem.Word sp' /\w2n sp'<=w2n(load_table(memory x)parent 232)).
{ exists(sp0+n2w 1)%w;split.
- unfold gas_cell;change(memory(state_frame y)(parent+n2w 16)%w=panSem.Word(sp0+n2w 1)%w);rewrite Fz';exact Hz.
- assert(H232:w2n heap_limit<=w2n(parent+n2w 232)%w).
{ pose proof Fp as(FpL & FpH & _);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;change(w2n heap_limit)with scratchStart;lia. }
assert(Cx:load_table(memory x)parent 232=cap0).
{ unfold load_table;change(theWord(memory(dec_clock x)(parent+n2w 232)%w)=cap0);rewrite <-(Hi' _ H232);unfold gas_cell in C0;rewrite C0;reflexivity. }
rewrite Cx,frame_slot_offset by(assert(E1:1024<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(R9:bank_excludes_record y parent prev).
{ exists base,cap,(load_table(memory x)rec 48).
split;[unfold gas_cell;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[unfold gas_cell;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[exact Rsp|split;[exact(SM rec prev Cr R8)|exact End]]. }
assert(R8p:placed_stack y parent).
{ destruct HBy as(sp' & S' & Le').
destruct SW as[Z|SWc];[exfalso;exact(K Z)|].
unfold saved_words_check,frame_order_check in SWc;rewrite !Bool.andb_true_iff,!N.leb_le in SWc.
destruct SWc as((_ & _) & ((Lo56 & Le56) & _)).
pose proof PlP as(b1 & s1 & c1 & f1 & t1 & B1 & _ & _ & _ & _ & Lb1 & _).
rewrite B in B1;injection B1 as <-.
assert(Cx:load_table(memory x)parent 232=cap)by(unfold load_table;unfold gas_cell in C;rewrite C;reflexivity).
rewrite Cx in Le'.
pose proof(SM rec prev Cr R8)as Mp.
exists base,sp',cap,(load_table(memory x)rec 56),(load_table(memory x)rec 48).
split;[unfold gas_cell;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[exact S'|].
split;[unfold gas_cell;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[lia|split;[lia|split;[exact Lb1|split;[exact Stop|split;[exact Rsp|split;[exact R3|split;[lia|split;[lia|lia]]]]]]]]. }
exists child,rec,parent,prev,rest,root,stack,fp;repeat(split;[assumption|]);assumption.
Qed.
End QaEu.

Module QbAX.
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
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.


Import QJ QT Qaq QQ Qa7 Qaa Qa4.
Import QY Qac QG QbS Qad QbE Ql8.
Import QaR Qbf QbF QdF QbA QgU Qur.
Import QBT QcX QIw QzB Qnz Qak Qai.
Import QbJ Qav Qa0 QDP Q45 Qt6 QKS.
Import Qb1 Qqb QeN QqB Qfm.
Import Qr5 QhB Qgz Qgu Q0Q QLV.
Import QAH QWe Qabc.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import QaEu QC0 QaG QZ QZc QbF QbA QbJ QcX Qaa QzB.
Theorem timed_clean_pop input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(lower+1) ->unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
(forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cleanup_step(dec_clock x)y j ->lower+1<=clock y ->
banked_buffer_head start x ->
(forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) /\
(forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell x rec 8=panSem.Word prev ->w2n(load_table(memory x)rec 48)<=w2n prev) /\
(forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->gas_cell x rec 8=panSem.Word prev ->
(forall mid ep en r z,reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame(dec_clock x) ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->evaluate(QgU.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)QcX.finish_body en ->
reached QG.entry_call start QcX.finish_body en ->state_frame en=state_frame ep ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->lower+1<=clock z ->
(((forall ds a,lreach(function_body guestFn_finish_child)en finish_dispatch ds ->memory ds=memory en ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart))) /\
(((forall ds v a,lreach(function_body guestFn_finish_child)en finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\
(((forall x args body ls rt,lreach(function_body guestFn_finish_child)en incorporate_success_call x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
owned_merge_log(set_locals ls(dec_clock x))parent(incorp_watch parent prev) /\repayment_union_sites x(incorp_watch parent prev))))))) ->
bb_clean_res start(lower+1).
Proof.
intros D start Layout U P Res head x y j H Pre On Run Ony Low Bx _ Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(timed_clean_bank_watch input ctxt s0 k(lower+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(evaluate_clock _ _ _ _ Run)as Ck.
assert(Cy:clock y<=clock x)by(change(clock y<=clock(dec_clock x))in Ck;unfold dec_clock in Ck;cbn in Ck;lia).
assert(Lx:lower<=clock x)by lia.
assert(Obs:observed_equal x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(R4:forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory x(parent+n2w i)%w).
{ intros i I;apply(W(parent+n2w i)%w);right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity]. }
exact(pop_reassembly start x y lower child rec parent prev rest root stack fp M B U P Lx N Ch L Pk Fm Buf Cy Obs R3 R4 R5 R6 E R8 R9).
Qed.
End QbAX.

Module QNQ.
Import QAH QaEu QbAX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnG QGL QlA Qr8 QmQ Qgu QY QhB QiZ QaT Qfm Qbf QbF QcY Qaj Qdl Qb1 QbA QaR QiR Qai QaN Qer QJ Qra QaH8 QNY QN QG QaF Qks.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

 
Definition suspended_creation {F}(x:state 64 F):=
exists child top tail p r,current_chain x child top tail /\List.In(p,r)tail /\gas_cell x r 16=panSem.Word(n2w 2).

Lemma payment_cleanup_keys input ctxt s0 k cut head x y j bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from QG.entry_call start(cut+1) ->
saved_pair_words QG.entry_call start(cut+1) ->clean_residuals start cut ->
reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut+1<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->cleanup_step(dec_clock x)y j ->
(suspended_creation x ->preserves_regions x y bs tx msg fence first) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Keys Step Pass.
split;[exact(timed_clean_pop input ctxt s0 k cut D Layout U P Res head x y j H Pre On Run Ony Low Bx Cost Step)|].
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(timed_clean_bank_watch input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(Obs:observed_equal x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:current_chain x child rec ((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
destruct(classic(suspended_creation x))as[Yes|No].
- exact(payment_key_return bs tx msg fence first start x y child rec parent prev rest Bx C R5 R6 Obs (Pass Yes) Keys).
- inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
assert(Ct:current_chain y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl & T);injection T as <- <- <-.
exact(transport_spill_links x y parent prev _ _ More (proj1(nested_link_cells _ _ _ _ _ Sub)) Obs). }
apply(payment_key_chain bs tx msg fence first y parent prev rest Ct).
intros p r I Tag;exfalso;apply No.
exists child,rec,((parent,prev)::rest),p,r;split;[exact C|split;[exact I|]].
rewrite <-Tag; symmetry;apply Obs;exact(proj1(nested_link_cells _ _ _ _ _ Sub) (p,r) I 16 ltac:(cbn;tauto)).
Qed.

Definition payment_cleanup_rule {F}(start head:state 64 F) cut bs tx msg fence first :=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->cleanup_step(dec_clock x)y j ->
(suspended_creation x ->preserves_regions x y bs tx msg fence first) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Definition payment_writer_effects {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j ->suspended_creation x ->preserves_regions x y bs tx msg fence first) /\
(~cleanup_step(dec_clock x)y j ->forall pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
let a:=frame_call_state(before_selection(dec_clock x))pc in
~priced_stack_at a b ->List.In(w2n b)packet_writers ->~read_memory_code a(w2n b) ->
reached driver head frame_dispatch_call a ->
forall u,evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y).

Lemma payment_writer_reduce {F}(start head:state 64 F) cut bs tx msg fence first Live:
payment_cleanup_rule start head cut bs tx msg fence first ->
payment_writer_effects start head cut bs tx msg fence first Live ->
payment_writer_keys start head cut bs tx msg fence first Live.
Proof.
intros Cleanup Effects x y j Pre On Run Next Lx Ly Time W Bank Keys Cases.
destruct(Effects x y j Pre On Run Next Lx Ly Time W Bank Keys)as(Pop & Dispatch).
destruct(classic(cleanup_step(dec_clock x)y j))as[C|NC].
- exact(Cleanup x y j Pre On Run Next Time W Bank Keys C(Pop C)).
- destruct Cases as[C|(pc & b & Pc & Fetch & No & Writer & Bad & Site & u & Call & End)];[contradiction|].
exact(Dispatch NC pc b Pc Fetch No Writer Bad Site u Call End).
Qed.
End QNQ.

Module QNy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qm9 BBCall QaEY QQI QlA Qjw QY QaAM QiZ Qc6 Qdl Qom QO8 QcQ Qra QbD Qks.
Import Qs0 Qbxh QaQ QaK.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition payment_new_key {F}(a u:state 64 F)bs tx msg fence first:=
forall ev rec tail child fresh m,
current_chain a ev rec tail ->current_chain u child fresh ((ev,rec)::tail) ->
frame_link u fresh ev rec (n2w 2) m ->
exists key,gas_cell u m 32=panSem.Word key /\
w2n child+280<=w2n(m+n2w 32)%w /\created_key u bs tx msg fence first key.

 
Definition payment_key_retained {F}(a u:state 64 F)bs tx msg fence first:=
forall key,creation_start_trace a u key ->created_key u bs tx msg fence first key.

Lemma payment_traced_key {F}(a u:state 64 F)bs tx msg fence first:
creation_address a u ->payment_key_retained a u bs tx msg fence first ->
payment_new_key a u bs tx msg fence first.
Proof.
intros (c & r & cm & key & Act & Cur & _ & _ & Slot & Addr & Above & Trace) Hold
ev rec tail child fresh m Ca Cu Link.
pose proof Cu as(E & R & _);unfold active_child in Act.
rewrite E in Act;injection Act as <-.
rewrite R in Cur;injection Cur as <-.
rewrite(proj2(proj2(proj2 Link)))in Slot;injection Slot as <-.
exists key;split;[exact Addr|split;[exact Above|]].
exact(Hold key Trace).
Qed.

Lemma payment_publication_stack (start a u:state 64 HostMemory.HostMemory) lower bs tx msg fence first ev rec tail root stack:
current_chain a ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
qbb a ev rec u \/child_publication start a a u ev rec tail lower /\payment_new_key a u bs tx msg fence first ->
preserves_regions a u bs tx msg fence first ->
payment_key_stack bs tx msg fence first a ->payment_key_stack bs tx msg fence first u.
Proof.
intros C Nest [((Out & Obs) & _)|((Obs & _ & _ & child & fresh & kind & m & Et & Ct & _ & _ & _ & NZ & Link & _) & New)] Pass Keys.
- pose proof(proj1 Out)as(E & R & _).
exact(payment_key_local bs tx msg fence first a u ev rec tail root stack C Nest E R Obs Pass Keys).
- pose proof(proj1(nested_link_cells _ _ _ _ _ Nest))as Links.
pose proof(transport_spill_links a u ev rec _ _ (proj2(proj2 C)) Links Obs)as Old.
assert(Next:current_chain u child fresh ((ev,rec)::tail))
by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
refine(payment_key_push bs tx msg fence first a u ev rec tail root stack child fresh
C Nest Next Obs Pass _ Keys).
intros Tag pm Field.
pose proof Link as(_ & _ & T & Fld).
rewrite T in Tag;injection Tag as Eq;subst kind.
rewrite Fld in Field;injection Field as <-.
exact(New ev rec tail child fresh m C Next Link).
Qed.

Definition payment_launch_at {F}(a u:state 64 F)(v:N):=
List.In v launch_bytes /\
((v=244 \/v=250) ->exists z,launch_success_at a z v /\u=set_locals(locals a)z) /\
(v=242 ->exists z,launch_success_cc a z /\u=set_locals(locals a)z) /\
(v=241 ->exists z,launch_success_call a z /\u=set_locals(locals a)z) /\
((v=240 \/v=245) ->exists z,launch_success_create a z v /\u=set_locals(locals a)z).
End QNy.

Module Qnh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qm9 BBCopy QIs QlA Qr8 QmQ Qgu QAz QAv QiD QaT Qfm Qbf QbF QcY Qaj Qvf Qb1 QbA QaR QiR QaN Qer QwJ QJ Qra QNQ QN Qv7 QaF QvH QyZ Qqx Qs7.
Import QNy.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Lemma payment_writer_exclusions v:List.In v packet_writers ->
v<>86 /\v<>87 /\~List.In v buffer_or_arithmetic_bytes /\v<>81 /\v<>82 /\v<>83 /\
v<>243 /\v<>253 /\~List.In v [55;57;62;94;82;83] /\v<>32.
Proof.
assert(Checked:forallb(fun x=>negb(existsb(N.eqb x)(buffer_or_arithmetic_bytes++[86;87;81;82;83;243;253;55;57;62;94;32])))packet_writers=true)
by(vm_compute;reflexivity).
intros I;pose proof(proj1(forallb_forall _ _)Checked v I)as N.
apply negb_true_iff in N.
assert(Not:~List.In v (buffer_or_arithmetic_bytes++[86;87;81;82;83;243;253;55;57;62;94;32])).
{ intro Yes;apply Bool.diff_false_true;rewrite <-N;apply existsb_exists;exists v;split;[exact Yes|apply N.eqb_refl]. }
rewrite in_app_iff in Not;cbn[List.In]in Not|-*;intuition congruence.
Qed.

Lemma payment_writer_short {F}(x y:state 64 F) j pc (b:word 8):
let a:=frame_call_state(before_selection x)pc in
eval x(gas_load(strlit "ev")0)=Some pc ->eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->
~priced_stack_at a b ->List.In(w2n b)packet_writers ->after_short_cases x y j.
Proof.
intros a Pc Fetch No Writer.
destruct(payment_writer_exclusions _ Writer)as(J & Ji & Ar & LoadN & Wide & Narrow & _).
assert(Bad:extended_bank_byte(w2n b)=false).
{ destruct(extended_bank_byte _)eqn:E;[exfalso;apply No;left;exact(bank_priced b E)|reflexivity]. }
assert(Code:forall v,v<256 ->eval a frame_opcode_fetch=Some(ValWord(n2w v)) ->w2n b=v).
{ intros v Small Fv;unfold w2w in Fetch;rewrite Fv in Fetch;injection Fetch as Eq.
pose proof(w2n_lt b)as B;change(dimword 8)with 256 in B.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;lia. }
assert(Other:forall (c:word 8),eval a frame_opcode_fetch=Some(ValWord(w2w c)) ->w2n b=w2n c).
{ intros c;apply Code;exact(w2n_lt c). }
split;[split;[split;[split|]|]|].
- right;split;[right;exists pc,b;tauto|].
intros(p & c & P & G & I);rewrite Pc in P;injection P as <-;apply Ar;now rewrite(Other c G).
- right;intros(p & P & G);rewrite Pc in P;injection P as <-;exact(LoadN(Code 81 ltac:(lia) G)).
- right;intros((p & P & G) & _);rewrite Pc in P;injection P as <-;exact(Narrow(Code 83 ltac:(lia) G)).
- right;intros((p & P & G) & _);rewrite Pc in P;injection P as <-;exact(Wide(Code 82 ltac:(lia) G)).
- right;intros(p & c & P & G & ev & E & Short);rewrite Pc in P;injection P as <-.
apply No;right;right;exists ev;split;[exact E|].
unfold w2w;rewrite(Other c G);exact Short.
Qed.

Import HostMemory.
Definition payment_light_writer {F}(a:state 64 F)(v:N):=v=71 \/v=255 \/v=93 \/v=84 \/v=85 \/
(v=49 \/v=63) \/v=59 \/ (v=60 /\copy_ready a) \/ (List.In v log_bytes /\copy_ready a).
Definition payment_light_sites (start:state 64 HostMemory.HostMemory) lower:=
dispatch_ready 71 selfbalance_inputs start lower /\
(forall byte,List.In byte log_bytes ->dispatch_ready byte log_fields start lower) /\
dispatch_ready 255 destruct_fields start lower /\
dispatch_ready 93 transient_table start lower /\
dispatch_ready 84 (load_cache_head start) start lower /\
dispatch_ready 85 (store_memory lower) start lower /\
extended_lookup_core [60;59] start lower.

Definition payment_ready_effects {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j ->suspended_creation x ->preserves_regions x y bs tx msg fence first) /\
(~cleanup_step(dec_clock x)y j ->forall pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
let a:=frame_call_state(before_selection(dec_clock x))pc in
~priced_stack_at a b ->List.In(w2n b)packet_writers ->~read_memory_code a(w2n b) ->
reached driver head frame_dispatch_call a ->
forall u,evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
((payment_light_writer a(w2n b) \/List.In(w2n b)launch_bytes) ->preserves_regions a u bs tx msg fence first) /\
(~payment_light_writer a(w2n b) ->banked_buffer_head start y ->
(payment_launch_at a u(w2n b) ->(w2n b=240 \/w2n b=245) ->payment_key_retained a u bs tx msg fence first) /\
(~List.In(w2n b)launch_bytes ->payment_key_stack bs tx msg fence first y))).
End Qnh.

Module Qboi.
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
Import asm.
Import Qb4b QY Qk3 QiD Qdm QZ Qaq QRx Qa4 Qs5 QQ QeT Qab QaBF QbYF QN Qlm Qaci Qay Qa8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma generic_throw_pointer_at {F} base0 off (s t:state 64 F) ev rec err:
mapped s ->frame_record ev ->launch_location ev base0 off ->w2n rec+104<=w2n ev ->guest_arenas s ->child_arena s rec ->
executing_stack_state s ev rec ->
evaluate(begin_generic,s)=(Some(Exception evm_tag err),t) ->gas_cell t base0 off=gas_cell s base0 off.
Proof.
intros M Fr Loc Gap Ga Ar Sx Run.
pose proof Sx as((Ev & Cur & (empty & Empty) & _) & _).
destruct(throwing_call_before_message s t ev empty err(proj1 M)Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:bank_words s u ev rec).
{ apply(light_refund_keep s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
assert(Il:gas_cell last base0 off=gas_cell u base0 off).
{ destruct Cases as[->| ->].
- exact(reject_branch_pointer base0 off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch eq_refl).
- assert(Gu:guest_arenas u)by(unfold guest_arenas,arena_pointers in *;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena in *;rewrite Gl;exact Ar).
apply(proj2(throw_launch_writes u last rec err Mu Gu Au Branch));destruct Loc as[(-> & ->)|Low];[right|left;lia].
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold gas_cell in Il|-*;rewrite(f_equal (@memory 64 _)End:memory t=memory last),Il.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(launch_refund_apart ev base0 off _ Fr Loc);lia.
Qed.

Lemma generic_exit_pointer_at {F} base0 off (s t o:state 64 F) ev rec r:
mapped s ->frame_record ev ->launch_location ev base0 off ->w2n rec+104<=w2n ev ->rjbL o ev rec s ->
evaluate(begin_generic,s)=(r,t) ->finish_or_error r ->
(r=Some(panSem.Return(ValWord(n2w 1))) ->gas_cell t base0 off=gas_cell s base0 off) ->
gas_cell t base0 off=gas_cell s base0 off.
Proof.
intros M Fe Loc Gap ((Sen & _) & _ & Aen) Run Fl Success.
destruct r as[[| | | |flag|tag err|evt]|];try contradiction Fl.
- destruct(classic(flag=ValWord(n2w 1)))as[->|Rej];[apply Success;reflexivity|].
exact(rejected_generic_pointer base0 off s t ev rec flag M Fe Loc Gap Sen Run Rej).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Ca:child_arena s rec).
{ destruct Aen as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Le & _)).
destruct(proj1(proj2 Sen))as(base & cap & top & _ & _ & Top & TR & _).
rewrite Sp in Top;injection Top as <-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
exact(generic_throw_pointer_at base0 off s t ev rec err M Fe Loc Gap Aen Ca Sen Run).
Qed.
End Qboi.

Module Qa8A.
Import QaL.
Import QaBF.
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

Import HostMemory.
Import QaA QUZ QaqX QawF Qb6 QCJ Qjr QY QT Qk3 QU Qdm Qaq Qjf QFt Qa4 QIN QY1 QPL QWo QbC Qao7 Qom Qs5 QaL QQ QeT QbO Qab QaBE QJ Qac Qag QaAq QVA Qboi QN Qqd QYm Qcu.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma paid_op_pointer_at base off (e t:S) ev rec op r:
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
(forall pre rr,evaluate(funds_setup op,e)=(rr,pre) ->launch_flow rr ->
rjbL e ev rec pre /\gas_cell pre base off=gas_cell e base off) ->
paid_ready e (opcode_decl op) ->
evaluate(function_body(opcode_decl op),e)=(r,t) ->finish_or_error r ->
(forall en mid,reached(function_body(opcode_decl op))e(function_body guestFn_generic_call)en ->
rjbL e ev rec en ->readable_launch_rows en ->
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
forall pre v tgt,evaluate(funds_setup op,e)=(None,pre) ->
caller_path funds_mark tgt v(function_body(opcode_decl op))e ->
memory_globals pre=memory_globals v ->memory_globals en=memory_globals v ->paid_addresses v en ->
gas_cell mid base off=gas_cell en base off) ->
gas_cell t base off=gas_cell e base off /\
(forall err,r=Some(Exception evm_tag err) ->executing_stack_state t ev rec).
Proof.
intros Op M Fe Gap Loc Prefix Ready Run Fl Success.
set(p:=function_body(opcode_decl op))in *.
assert(Cut:exists tgt reject pay,prefix_target funds_mark nil p=Some tgt /\
tgt=Seq(If check_funds reject pay)QFt.after_started /\
Qcu.falls_through(If check_funds reject pay)=true /\
(reject=cc_reject \/reject=call_reject) /\(pay=cc_pay \/pay=call_pay)).
{ unfold p;destruct Op as[->| ->].
- exists call_target,call_reject,call_pay;destruct call_cut as(C & Sh & Ft);rewrite call_tail_shape in Sh;auto 7.
- exists cc_target,cc_reject,cc_pay;destruct cc_cut as(C & Sh & Ft);rewrite cc_tail_shape in Sh;auto 7. }
destruct Cut as(tgt & reject & pay & Cut0 & Sh & FT & Kr & Kp).
assert(PathCase:evaluate(funds_setup op,e)=(r,t) \/
exists u last,caller_path funds_mark tgt u p e /\reached p e tgt u /\evaluate(tgt,u)=(r,last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- destruct(checked_prefix_path _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- change(tag=strlit "EvmErr")in Fl;subst tag.
exact(throwing_prefix_path _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run). }
assert(Flow:launch_flow r)by(destruct r;exact Fl ||contradiction).
destruct PathCase as[Early|(u & last & Path & Site & Bind)];[destruct(Prefix t r Early Flow)as((B & _) & Pointer);exact(conj Pointer(fun _ _=>proj1 B))|].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre & Slot).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(K:gas_cell u base off=gas_cell e base off)by(unfold gas_cell;rewrite <-(f_equal fst Data:memory pre=memory u);exact Slot).
rewrite <-K;unfold gas_cell;rewrite(f_equal (@memory 64 _)Exit:memory t=memory last).
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Cases:(exists m,evaluate(If check_funds reject pay,u)=(None,m) /\
evaluate(QFt.after_started,m)=(r,last)) \/
exists err,evaluate(If check_funds reject pay,u)=(Some(Exception evm_tag err),last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- left;exact(returning_sequence _ _ _ _ _ FT Bind).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(seq_split _ _ _ _ _ Bind)as[H|(_ & Throw)];[now left|right;exists err;exact Throw]. }
destruct Cases as[(m & IfRun & TailRun)|(err & IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
assert(Tail:executing_stack_state m ev rec ->gas_cell m base off=gas_cell u base off ->
gas_cell last base off=gas_cell u base off /\ (forall err,r=Some(Exception evm_tag err) ->executing_stack_state t ev rec)).
{ intros St Same;split.
2:{ intros err _;apply(executing_stack_data last t ev rec(f_equal (@memory_globals HostMemory.HostMemory)Exit)).
exact(proj1(light_checked_stack_keep m last m ev rec _ 1 r started_tail_checked Mm Fe Gap (conj St(fun _ _=>eq_refl)) TailRun Flow)). }
rewrite <-Same;destruct(launch_cell_slot m ev rec base off Fe Gap St Loc)as(Cls & _ & Words & Apart & _).
exact(stack_phrase_kept _ m last ev rec 1 _ _ started_tail_checked Mm Fe Gap Words Apart Cls TailRun Flow). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+ pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
refine(Tail _(insufficient_pointer_at base off u m e ev rec _ None Kr Mu Fe Gap Loc Q IfRun Logic.I)).
destruct Kr as[->| ->].
* exact(proj1(proj1(cc_reject_light u m e ev rec Mu Fe Gap Q IfRun))).
* exact(proj1(proj1(call_reject_light u m e ev rec Mu Fe Gap Q IfRun))).
+ destruct(paid_run pay _ _ _ _ Kp(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm & Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
assert(Keep:gas_cell mid base off=gas_cell en base off).
{ apply(generic_exit_pointer_at base off en mid e ev rec _ Men Fe Loc Gap Ien Call Logic.I).
intro One;rewrite One in Call;refine(Success en mid Inner Ien _ Call pre u tgt Exec Path Data MGen Addresses).
exact(handler_readable_launch_rows _ _ e pre u en Exec Inner Data (eq_trans MGen(eq_sym Data)) Addresses(Ready _ _ _ Exec Path Data)). }
assert(Km:gas_cell m base off=gas_cell u base off).
{ unfold gas_cell in Keep|-*;now rewrite(f_equal (@memory 64 _)SFm:memory m=memory mid),Keep,(f_equal fst MGen:memory en=memory u). }
destruct(classic(flag=ValWord(n2w 1)))as[->|Rej].
* assert(Hs:has_word m(strlit "started")(n2w 1))by exact Sm.
destruct(started_tail_return m last _ Hs TailRun)as(v & ->).
split;[rewrite(QFt.started_skip m last v Hs TailRun);exact Km|intros err Bad;discriminate Bad].
* refine(Tail _ Km);apply(executing_stack_data mid m ev rec(f_equal (@memory_globals HostMemory.HostMemory)SFm)).
exact(proj1(proj2(rejected_generic_light en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej))).
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+ split;[exact(insufficient_pointer_at base off u last e ev rec _ _ Kr Mu Fe Gap Loc(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow eq_refl)|].
intros err0 _;apply(executing_stack_data last t ev rec(f_equal (@memory_globals HostMemory.HostMemory)Exit)).
pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
destruct Kr as[->| ->].
* exact(proj1(proj1(cc_reject_throw_light u last e ev rec err Mu Fe Gap Q IfThrow))).
* exact(proj1(proj1(call_reject_throw_light u last e ev rec err Mu Fe Gap Q IfThrow))).
+ assert(H:exists en mid,reached p e(function_body guestFn_generic_call)en /\memory_globals en=memory_globals u /\
evaluate(function_body guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\state_frame last=state_frame mid).
{ destruct Kp as[->| ->];[exact(cc_pay_throw _ _ _ _ err(proj1 Mu)SiteB IfThrow)|exact(call_pay_throw _ _ _ _ err(proj1 Mu)SiteB IfThrow)]. }
destruct H as(en & mid & Inner & MGen & Throw & SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(generic_exit_pointer_at base off en mid e ev rec _ (path_mapped _ _ _ _ M Inner)Fe Loc Gap Ien Throw eq_refl ltac:(intro Bad;discriminate Bad))as Keep.
split.
* unfold gas_cell in Keep;now rewrite(f_equal (@memory 64 _)SF:memory last=memory mid),Keep,(f_equal fst MGen:memory en=memory u).
* intros err0 _;apply(executing_stack_data mid t ev rec(f_equal (@memory_globals HostMemory.HostMemory)(eq_trans Exit SF))).
destruct Ien as((Sen & _) & _ & Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Le & _)).
destruct(proj1(proj2 Sen))as(stkbase & cap & top & _ & _ & Top & TR & _).
rewrite Sp in Top;injection Top as <-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
exact(proj1(generic_throw_light en mid ev rec err (path_mapped _ _ _ _ M Inner) Fe Gap Aen Ca Sen Throw)).
Qed.

Definition paid_op_pointer (e t:S) ev rec op r Op M Fe Gap :=
paid_op_pointer_at ev 112 e t ev rec op r Op M Fe Gap (or_introl(conj eq_refl eq_refl)).
End Qa8A.

Module QbqU.
Import QaL QCJ QaqX.
Import QaBF QUZ QawF QbC Qs5.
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

Import HostMemory.
Import QiY Qc5 QY QT QU Qee Qdm QaT Qaq QaQb Qjf Qcq Qak Qa4 Qahf QKd QQ QcP QeT QbO Qab QaBE Qai QaN QJ Qac Qag Qa8A QaQ1 QVA QmC Qaa QaH QN QG QaF Qjt QoK Qay.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma paid_dispatch_at base off input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->paid_ready h(opcode_decl op)) ->
launch_location ev base off ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre rr,evaluate(funds_setup op,h)=(rr,pre) ->launch_flow rr ->
rjbL h ev rec pre /\gas_cell pre base off=gas_cell a base off) ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall en mid,reached(function_body(opcode_decl op))h(function_body guestFn_generic_call)en ->
rjbL h ev rec en ->readable_launch_rows en ->
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
forall pre v tgt,evaluate(funds_setup op,h)=(None,pre) ->
caller_path funds_mark tgt v(function_body(opcode_decl op))h ->
memory_globals pre=memory_globals v ->memory_globals en=memory_globals v ->paid_addresses v en ->
gas_cell mid base off=gas_cell en base off) ->
gas_cell u base off=gas_cell a base off.
Proof.
intros D start U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready Loc PreKeep Success.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Op:op=241 \/op=242 \/op=244 \/op=250)by tauto.
assert(HandlerCase:forall h t' r,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
evaluate(function_body(opcode_decl op),h)=(r,t') ->finish_or_error r ->
gas_cell t' base off=gas_cell a base off /\
(forall err,r=Some(Exception evm_tag err) ->executing_stack_state t' ev rec)).
{ intros h t' r AtH En Run Fl.
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:gas_cell h base off=gas_cell a base off)by(unfold gas_cell;now rewrite(f_equal (@memory 64 _)En:memory h=memory a)).
rewrite <-Slot.
refine(paid_op_pointer_at base off h t' ev rec op r Test Mh Fe Gap Loc _ (Ready h AtH En) Run Fl _).
- intros pre rr Pre Flow;rewrite Slot.
exact(PreKeep h AtH En pre rr Pre Flow).
- exact(Success h AtH En). }
pose proof(reached_dispatch_entry frame_dispatch_call a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry a(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(dispatch_entry a(n2w op))=guest_table)by exact(proj1 M).
destruct(launch_cell_slot a ev rec base off Fe Gap Sx Loc)as(_ & Hand & _).
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a u (n2w op) kk(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & hnd & Run & Handler & H & _)]).
- destruct(call_handler_return4 _ a _ z op rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
pose proof(proj1(HandlerCase h t' _ AtH En HRun Logic.I))as Slot.
change(gas_cell z base off=gas_cell a base off).
unfold gas_cell;rewrite(f_equal (@memory 64 _)HEnd:memory z=memory t');exact Slot.
- destruct(call_handler_exception4 _ a _ z op exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
destruct(HandlerCase h t' _ AtH En HRun eq_refl)as(Keep & St).
assert(Slot:gas_cell z base off=gas_cell a base off).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _)HEnd:memory z=memory t');exact Keep. }
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals HostMemory.HostMemory)HEnd).
pose proof(executing_stack_data t' z ev rec MGz (St exn eq_refl))as Sz.
pose proof(mapped_preserved _ (dispatch_entry a(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Words).
unfold gas_cell;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.

Lemma paid_dispatch_pointer input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->paid_ready h(opcode_decl op)) ->
gas_cell u ev 112=gas_cell a ev 112.
Proof.
intros D start U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
refine(paid_dispatch_at ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready (or_introl(conj eq_refl eq_refl)) _ _).
- intros h AtH En pre rr Pre Flow.
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
exact(paid_setup_pointer input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Root AtH Call Low Test Mh En Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Pre Flow).
- intros h AtH En en mid Inner Live Rows ReturnG pre v tgt Exec Path Data Same Addresses.
pose proof(reached_trans _ _ _ _ _ _ AtH Inner)as At.
destruct(generic_publication_layout input ctxt s0 k lower en mid ev rec D
(reached_trans _ _ _ _ _ _ Root At)(path_mapped _ _ _ _ M At)(proj2(proj2 Live))Fe Gap(proj1(proj1 Live))(or_intror Rows) U P
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Call ReturnG))ReturnG)
as(child & cr & cm & _ & _ & _ & _ & _ & _ & _ & _ & Parent & _).
exact Parent.
Qed.
End QbqU.

Module QtQ.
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
Import QbS5 QcEp QcpR Qa2a Qbfh QwW.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qtm Qaw1 QJu QjA Qmi QKd QaH Qc5 QoK QaR Qb1 QbA QbF Qbf Qgu QaN QaF QcY Qv7 Qfm BBCopy Qaj QiR Qdm Qaq.
Import ListNotations.


Import QQ2 QazY Qal7 Qao8 Qeq Qrd.

Import QaBc.

Import Qj2 BBCall QaEY QnG BBCopy QQI QkP Qb0 Qgu QzC Qn5 QaAM QAv QaT Qfm Qbf QbF QcY Qaj QgO Qavi Qb1 Qdg QbA QaR QiR Qoq Qai QaN Qoc Qjg Qjy QhA QAA Qly QeB QAW QCi Qv7 QG QaF Qzo Qpc QYJ QyZ Qqx QbtH Qm7 QM0 QTd Qay.
Import Qab QQ Qak QN QJ Qbjl QaSQ QaAL Qac Qdm Qaq.
Import Qs7 Qvf.
Import QbJf QaRS.
Import Qm9 Qcq QUE QO8 Qdl QcQ Qom Qav QHs Qtr QceW QcP.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaEY BBCall Qbu QCJ QZO Qawn QaFF.
Import QZk Qa4C.
Import QwW QblC Qade.
Import QbNE QbtE.
Import QbNG QaQa QUZ Qjf QaK Qi5.
Import Qagr QaxS Q9L QiY QY Qg2.
Import QaVL Qbfg QlA.

Import QxZ.
 
Import QiD QTd Qb57 QbAW QaBE QcZC QawF.
Import Qaa QbJg QavA Qha QaL QlG QJ9.

Definition selected_transfer_targets(start:state 64 HostMemory.HostMemory) lower:=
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
child_message_links a ev msg /\readable_target bs tx msg fence first x ev /\
(placed_frame_buffer a ev ->guest_arenas(dec_clock x) ->
forall h pre,reached frame_dispatch_call a(function_body(opcode_decl(w2n op)))h ->
state_frame h=state_frame(dispatch_entry a(n2w(w2n op))) ->
evaluate(before_mark funds_mark(function_body(opcode_decl(w2n op))),h)=(None,pre) ->
lower<=clock pre ->
sender_pass x pre ev bs tx msg fence first /\
indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log)).

Lemma selected_transfer_legacy start lower:
selected_transfer_targets start lower ->selected_paid_targets start lower.
Proof.
intros All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap.
destruct(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.

Lemma selected_transfer_funds start lower:
mapped start ->selected_transfer_targets start lower ->paid_funds_at start lower.
Proof.
intros M All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb h AtH En pre v tgt Prefix Path Data.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
assert(Op:w2n op=241 \/w2n op=242)by(cbn[List.In]in I;intuition congruence).
destruct(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ & Carry).
assert(Low:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
rewrite Ey in Cut;change(lower<=clock u)in Cut.
destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & L).
rewrite Prefix in RunW;injection RunW as <-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Low)as((Cells & Reg) & Tables & Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mh.
refine(readable_input_rows h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mh Fr _ Path Tables Journal _).
- destruct Op as[->| ->];[left|right];reflexivity.
- unfold active_child;rewrite(f_equal (@globals _ _) En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(runtime_readable_sender 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En
(runtime_msg_state_frame a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Targ (fun _=>Cells)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first x pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QtQ.

Module QdxW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qjw QUZ QaAi QaqX Qay3 QiY Qqo QCJ QY QT Qaq QaK Qjf Qq1 QaL QQ QbO QJ Qag QbtG Qqy QN Qha Qlm Qbs.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition paid_prefix_anchor {F}(h pre:state 64 F) ev root:=
exists bs pl rows n bo arr tx log builder fence first,
sourceBase<=w2n bs /\indexed_transfer_tables pre bs pl rows n bo arr tx log builder root fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
exists pm addr,gas_cell h ev 112=panSem.Word pm /\operand_safe ev(pm+n2w 32)%w /\
gas_cell h pm 32=panSem.Word addr /\gas_cell pre pm 32=panSem.Word addr /\
(separated_block_account_key bs addr \/created_key pre bs tx root fence first addr).

Lemma launch_from_prefix (h pre u en:S) ev op root tgt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
evaluate(funds_setup op,h)=(None,pre) ->
caller_path funds_mark tgt u(function_body(opcode_decl op))h ->
reached(function_body(opcode_decl op))h begin_generic en ->
memory_globals pre=memory_globals u ->memory_globals en=memory_globals u ->paid_addresses u en ->
paid_prefix_anchor h pre ev root ->anchored_launch en root.
Proof.
intros Op M Fr Ev Prefix Path Reach Data Same0 Args
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & Low & Tables & Log & Key).
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
destruct(paid_keys_from_path h pre u en ev _ tgt bs tx root fence first Kind M Fr Ev Path Data Args Key)
as(sender & recipient & From & To & Sender & Recipient).
pose proof(eq_trans Same0(eq_sym Data))as Same.
pose proof(evaluate_invariants _ _ _ _ Prefix)as(D & _ & B & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;split;[exact Low|].
assert(Pass:forall addr,readable_key bs tx root fence first pre addr ->readable_key bs tx root fence first en addr).
{ intros addr [K|K];[now left|right].
refine(created_key_keep pre en bs tx root fence first addr _ K).
intros owns R.
refine(runtime_tables_heap_frame pre en bs tx root fence first owns R _ _ _ _).
- rewrite D;exact(reached_domain _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
split.
- refine(indexed_transfer_tables_same_data pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
+ rewrite D;exact(reached_domain _ _ _ _ Reach).
+ rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- rewrite(f_equal snd Same:globals en=globals pre).
split;[exact Log|];exists sender,recipient;exact(conj From(conj To(conj (Pass sender Sender)(Pass recipient Recipient)))).
Qed.
End QdxW.

Module QaKf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi Qao8 QsF BBCopy QavA QiY Qgu QlG QY Qdm QaT Qfm Qbf QbF Qaq QcY Qaj QaK Qcq Qak QaO QJu Qeq Qb1 QbA QQ QcP QaR QiR Qab QaxS QxZ Qai QaN QJ Qg2 Qnh QbqU QJ9 Qaa QN QtQ Qv7 QG QaF QIQ Qqx QQ2 QTd Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Import QT QU Qac QUZ QawF QbC Qs5 Qjf QaBE QiY QaBF QaQ1 QbO Q7Y QaT.
Import Qjw Qha Qq1.
Import Qb5 QmN Qan Qc5 QoK QaH QKd.
Definition paid_writer_duties {F}(a:state 64 F) (op:N) ev rec root:=
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->calls_here site f args ->
funds_word h op ev rec root 32 site f args.
Definition paid_setup_duties {F}(a:state 64 F) (op:N) root:=
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre rr,evaluate(funds_setup op,h)=(rr,pre) ->launch_flow rr ->
gas_cell pre root 32=gas_cell a root 32).
Import QaQb QbtG.
Import QdxW.
Definition paid_success_duties {F}(a:state 64 F) (op:N) ev lower root:=
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) -> lower<=clock pre ->
paid_prefix_anchor h pre ev root.

Definition paid_root_duties {F}(a:state 64 F) (op:N) ev lower root:=
paid_setup_duties a op root /\paid_success_duties a op ev lower root.

Lemma paid_recipient_setup input ctxt s0 k lower (a u:state 64 HostMemory.HostMemory) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
receipt_root a msg ->paid_writer_duties a op ev rec msg ->paid_setup_duties a op msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Root Writers h AtH En pre rr Exec Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mh.
exact(proj2(paid_setup_at msg 32 input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site AtH Body Low Op Mh En Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Exec Flow
(or_intror(receipt_root_low a msg Root))
(fun site f args W Ne H=>or_intror(Writers h AtH En site f args W Ne H)))).
Qed.

Lemma payment_paid_word input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->selected_transfer_targets start lower ->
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
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->
forall base off,((base=ev /\off=112) \/
(off=32 /\receipt_root a base /\paid_root_duties a (w2n op) ev lower base)) ->
gas_cell u base off=gas_cell a base off.
Proof.
intros D start U P AWH (_ & _ & _ & _ & _ & _ & Lookup) GS
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena base off Mode.
pose proof(lookup_call_part _ _ (lookup_account_part _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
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
assert(Time:lower<=clock pre).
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
destruct Mode as[(-> & ->)|(-> & Root & Pre & Success)].
- exact(paid_dispatch_pointer input ctxt s0 k lower a u (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready).
- refine(paid_dispatch_at base 32 input ctxt s0 k lower a u (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready (or_intror(receipt_root_low a base Root)) _ _).
intros h AtH En pre rr Exec Flow.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as MhSite.
exact(conj(proj1(paid_setup_pointer input ctxt s0 k lower a u h (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site AtH Body Low Lop MhSite En Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Exec Flow))
(Pre h AtH En pre rr Exec Flow)).
intros h AtH En en mid Inner Ien Rows Call pre v tgt Prefix CutPath Data MGen Args.
pose proof(reached_trans _ _ _ _ _ _ AtH Inner)as Path.
pose proof(reached_trans _ _ _ _ _ _ Site Path)as Visit.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ CutPath)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.

destruct(before_mark_clock _ _ _ _ _ CutPath)as(w & RunW & L).
unfold funds_setup in Prefix;rewrite Prefix in RunW;injection RunW as <-.
lia. }
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals _ _) En:globals h=globals a);exact(proj1(proj1 Ex))).
exact(proj1(generic_publication_records input ctxt s0 k lower en mid ev rec
D Visit (path_mapped _ _ _ _ M Visit) (proj2(proj2 Ien)) Fr Gap (proj1(proj1 Ien))
(or_intror Rows) U P (N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Path Body Call)) Call)
base Rows (launch_from_prefix h pre v en ev (w2n op) base tgt Lop
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site AtH)) Fr Ev Prefix CutPath Inner Data MGen Args
(Success h AtH En pre Prefix Time))).
Qed.
End QaKf.

Module QaLx.
Import QaJC.
Import Qha Qi5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QUZ QiY Qc5 QT Qdm Qap QaT Qaq Qjf Qcq Qak QKd QQ Qab QaxS QbYI Qai QJ Qac QaKf Qaa QaH QN QG QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma receipt_sender_fields input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
indexed_transfer_tables pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
paid_success_duties a op ev lower msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
destruct(receipt_sender_tables input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables & Journal & Key).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
assert(Base:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
exact(conj(N.le_trans _ _ _ Base(proj1 Lay))(conj Tables(conj Journal Key))).
Qed.
End QaLx.

Module QdxX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QUZ Qade QCJ Qc5 QY QT Qrd QU Qal7 Qdm QaT Qaq QSl Qjf Qa4 QKd QwW QQ Qab QbND QaFF Qai Qan QJ Qac Qag QbYH Qaa QN QG Qao QamM QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma paid_nested_word input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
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
QJ.entry_call v(strlit "get_account")args b l ty ->
forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->finish_or_error res ->
gas_cell fin msg 32=gas_cell v msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(cut_invocation_anchor a u e v fin funds_mark _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:nested_getter site=true).
{ unfold nested_getter;rewrite No;destruct site;cbn[calls_here]in Here0;try contradiction;destruct Here0 as[-> _];reflexivity. }
destruct(getter_origin _ _ _ _ (proj1 M)(getter_roots op Op)Rv Mk)as(q0 & x & av & ls & rt & At & Here & Enter & ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fc Look)as Eq;subst site.

assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(fixed_paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0 (strlit "ext_code_of") av (function_body guestFn_ext_code_of) ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx (or_introl eq_refl) Here Enter)
as(key & _ & _ & Ien & Addr & Target).
set(en:=set_locals ls(dec_clock x))in *.
refine(receipt_lookup_word input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key
D U Saved (reached_trans _ _ _ _ _ _ Site Rp) Lz Mv Entry Run Fl Floor Ien (or_intror Target) _).
destruct Here0 as(_ & <-).
destruct Entry as(vals & Av & L & _).
change(extra.OPT_MMAP (eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _;reflexivity|discriminate L].
Qed.
End QdxX.

Module QaLy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaAO QUZ QiY Qade QCJ Qc5 QY QT Qrd Qkz Qpy Qal7 Qdm QaT QZ Qaq Qb5 QSl Qjf Qcq Qa4 QNH QKd Qs5 QwW QQ QcP QmN Qab QcEg QaVK Qawn Qai Qaf Qan QJ Qac Qag QdxX QbYH Qaa QaH QN QpO QG Qao QamM QoK Qay Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma paid_alive_word input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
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
forall x p ls rt res fin,reached(funds_setup 241)e site x ->rjbL e ev rec x ->
QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->finish_or_error res ->
gas_cell fin msg 32=gas_cell x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Live Enter Run Fl.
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
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Live)))as(sp & Spen & SpLo & SpRec).
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n heap_limit<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(alive_sender_effect input ctxt s0 k inner fin rv lower ev sp bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) U Saved Run Lz Floor _ Order (proj1 Range)(proj2 Range)
Arg Ien Spen (proj1 Fe) ltac:(lia))as(_ & (Keep & _) & _).
exact Keep.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.

Lemma paid_account_words input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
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
forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->
calls_here site f args ->
forall x p ls rt r z,reached(funds_setup op)e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
gas_cell z msg 32=gas_cell x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site f args Kind Ne Nw Np Nx Here.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct Kind as[W|[->|[-> ->]]].
- destruct(handler_setup_writer f W Ne Nw);contradiction.
- intros x p ls rt r z At _ En Run Fl.
destruct(sender_site site)eqn:Yes.
+ exact(paid_sender_site_word input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl).
+ exact(paid_nested_word input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At En r z Run Fl).
- exact(paid_alive_word input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QaLy.

Module QbtI.
Import QbC.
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

Import HostMemory.
Import QY QT Qdm Qaq Qb5 Qcq QFt Qa4 QWV Qayj Qs5 QaL QQ QmN QbO Qab Qp6 Qan QJ Qbt Qag QaBF QVA QmK QN QG Qqd Qay.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem quiet_handler_after_prefix base off (start e t:S) f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=guest_table ->reached QG.entry_call start(function_body f0)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
(forall pre rr,evaluate(started_prefix(function_body f0),e)=(rr,pre) ->
launch_flow rr ->launch_cell e ev rec base off pre) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body f0,e)=(r,t) ->finish_or_error r ->
(forall en mid flag,reached(function_body f0)e(function_body guestFn_generic_call)en ->
rjbL e ev rec en ->quiet_generic_arguments en ->
evaluate(function_body guestFn_generic_call,en)=(flag,mid) ->finish_or_error flag ->
gas_cell mid base off=gas_cell en base off) ->
gas_cell t base off=gas_cell e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc PrefixCells Sx Bf Ba Run Fl Generic.
assert(K:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))QFt.after_started))
by(destruct Kind as[->| ->];reflexivity).
assert(Prefix:forall pre en:S,evaluate(started_prefix(function_body f0),e)=(None,pre) ->
memory_globals pre=memory_globals en ->launch_cell e ev rec base off en).
{ intros pre en Pre Data.
destruct(PrefixCells pre None Pre Logic.I)as(Ipre & Slot).
split;[exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre)|].
unfold gas_cell;rewrite <-(f_equal fst Data:memory pre=memory en);exact Slot. }
destruct r as[[| | | |ret|tag err|evt]|];try contradiction Fl.
- destruct(checked_call_post op _ e t ret Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & Inner & Call & Qg & One & Fp & Mp & Tail & End).
destruct(Prefix pre en Pre Data)as(Ien & Slot).
rewrite <-Slot,<-(Generic en mid _ Inner Ien Qg Call Logic.I).
destruct(classic(flag=ValWord(n2w 1)))as[Success|Rej].
+ unfold gas_cell;now rewrite(f_equal (@memory 64 _) (One Success):memory t=memory mid).
+ pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(rejected_generic_light en mid ev rec flag Men Fe Gap (proj1(proj1 Ien)) Call Rej)as(_ & Bm).
assert(Sp:executing_stack_state post ev rec)by exact(executing_stack_data mid post ev rec(f_equal (@memory_globals HostMemory.HostMemory)Fp)(proj1 Bm)).
destruct(launch_cell_slot post ev rec base off Fe Gap Sp Loc)as(Cls & _ & Words & Apart & _).
unfold gas_cell;rewrite(f_equal (@memory 64 _)End:memory t=memory fin),<-(f_equal (@memory 64 _)Fp:memory post=memory mid).
exact(stack_phrase_kept _ post fin ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Logic.I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(checked_throw op _ e t err Op Args Cut M Run)as[Early|(pre & en & mid & Pre & Data & Inner & Qg & Throw & End)].
+ exact(proj2(PrefixCells t _ Early eq_refl)).
+ destruct(Prefix pre en Pre Data)as(Ien & Slot).
rewrite <-Slot,<-(Generic en mid _ Inner Ien Qg Throw eq_refl).
unfold gas_cell;now rewrite(f_equal (@memory 64 _)End:memory t=memory mid).
Qed.

Theorem quiet_handler_target_at base off (start e t:S) f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=guest_table ->reached QG.entry_call start(function_body f0)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
(forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(launch_cell e ev rec base off)site f args) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body f0,e)=(r,t) ->finish_or_error r ->
(forall en mid flag,reached(function_body f0)e(function_body guestFn_generic_call)en ->
rjbL e ev rec en ->quiet_generic_arguments en ->
evaluate(function_body guestFn_generic_call,en)=(flag,mid) ->finish_or_error flag ->
gas_cell mid base off=gas_cell en base off) ->
gas_cell t base off=gas_cell e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Sx Bf Ba Run Fl Generic.
assert(Ie:launch_cell e ev rec base off e)by(exact(conj(conj(conj Sx(fun a _=>eq_refl))(conj Bf Ba))eq_refl)).
refine(quiet_handler_after_prefix base off start e t f0 ev rec r Kind Cs Root M Fe Gap Loc _ Sx Bf Ba Run Fl Generic).
intros pre rr Pre Flow.
exact(quiet_prefix_target_at base off start e pre e f0 ev rec rr Kind Cs Root M Fe Gap Loc Writers Ie Pre Flow).
Qed.
End QbtI.

Module QbAY.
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

Import HostMemory.
Import QY QT QU QaAM Qee Qdm QaT Qaq Qb5 Qcq Qa4 Qayj Qs5 QQ QmN QbO QaN Qp6 Q3B Qan QJ Qbt Qac Qag Qboh QaBF QbtI QVA QmK QmC Qaa QN QG QaF QgD Qjt Qay.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem quiet_dispatch_target_at base off (start s t:S) ev rec op:
(op=244 \/op=250) ->panSem.code start=guest_table ->reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call s(function_body f0)e ->reached QG.entry_call start(function_body f0)e ->
state_frame e=state_frame(dispatch_entry s(n2w op)) ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(rjbL e ev rec)site f args) ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call s(function_body f0)e ->reached QG.entry_call start(function_body f0)e ->
state_frame e=state_frame(dispatch_entry s(n2w op)) ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(launch_cell e ev rec base off)site f args) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(forall h en mid flag,reached frame_dispatch_call s(function_body guestFn_generic_call)en ->
quiet_path s en ->memory_globals h=memory_globals s ->rjbL h ev rec en ->quiet_generic_arguments en ->
evaluate(function_body guestFn_generic_call,en)=(flag,mid) ->finish_or_error flag ->
gas_cell mid base off=gas_cell en base off) ->
gas_cell t base off=gas_cell s base off.
Proof.
intros Op Cs Root Fetch M Fe Gap Loc Sx Bf Ba WW WT Call Generic.
pose proof(reached_dispatch_entry frame_dispatch_call s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(dispatch_entry s(n2w op))=guest_table)by exact(proj1 M).
destruct(launch_body_k2 op Op)as(f0 & Kind & Fb).
assert(Tr:forall h,state_frame h=state_frame(dispatch_entry s(n2w op)) ->
memory_globals h=memory_globals s /\mapped h /\executing_stack_state h ev rec /\placed_frame_buffer h ev /\guest_arenas h).
{ intros h En.
assert(MGh:memory_globals h=memory_globals s)by exact(f_equal(@memory_globals HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(state_frame h));rewrite En;exact M|split;[exact(executing_stack_data s h ev rec MGh Sx)|split;[exact(buffer_data_transfer s h ev MGh Bf)|]]]].
unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct(launch_cell_slot s ev rec base off Fe Gap Sx Loc)as(_ & Hand & _).
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w op) k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & hnd & Run & Handler & H & _)]).
- destruct(call_handler_return _ s _ z op rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
assert(Keep:gas_cell t' base off=gas_cell h base off).
{ refine(quiet_handler_target_at base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun Logic.I _).
intros en mid flag Inner;exact(Generic h en mid flag(reached_trans _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:gas_cell z base off=gas_cell s base off).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
exact Slot.
- destruct(call_handler_exception _ s _ z op exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
assert(Keep:gas_cell t' base off=gas_cell h base off).
{ refine(quiet_handler_target_at base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun eq_refl _).
intros en mid flag Inner;exact(Generic h en mid flag(reached_trans _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:gas_cell z base off=gas_cell s base off).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
destruct(launch_throw_light start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St & Ot) & Bt).
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals HostMemory.HostMemory)HEnd).
pose proof(executing_stack_data t' z ev rec MGz St)as Sz.
pose proof(mapped_preserved _ (dispatch_entry s(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Words).
unfold gas_cell;rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Words _ Hand);exact Slot.
Qed.
End QbAY.

Module QbAZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc5 QY QT Qrd QazY Qal7 Qdm QaT QZ Qaq Qb5 Qanm QKd Qayj QwW QQ QmN Qai Qan QJ Qbt Qac QmK QaH QN QG QwA QadB QoK Qbfh Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma quiet_target_writers input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->launch_fn op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body f0))e(setup_prefix op)z ->inner_read_setup (setup_prefix op)z P) ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(launch_target e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Lay Links W1 W2 P Cb W Ne Here.
intros x p ls rt r z At (Ix & Ptr) Enter Body Fl.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
- pose proof(early_handler_warm a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site)as Seeds.
assert(Seed:forall x1 p1 ls1 rt1,reached(started_prefix(function_body f0))e site x1 ->
QJ.entry_call x1(strlit "warm_address")args p1 ls1 rt1 ->warm_seeds rec(set_locals ls1(dec_clock x1)))
by(intros x1 p1 ls1 rt1 Path Inv;exact(Seeds x1 args p1 ls1 rt1 Path Here Inv)).
split.
+ exact(warm_inv_anch input ctxt s0 k lower a u e e ev rec started_mark(function_body f0)site args D U Saved Site Rd DRun Low Fe Gap Here Seed x p ls rt r z At Ix Enter Body Fl).
+ rewrite <-Ptr;unfold gas_cell.
apply(warm_inv_above _ e e ev rec site args M Fe Gap Here Seed x p ls rt r z At (conj(proj1 Ix)(proj1(proj2 Ix))) Enter Body Fl).
destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(early_handler_target input ctxt s0 k lower a u e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl)as(Iz & Slot).
exact(conj Iz(eq_trans Slot Ptr)).
Qed.
End QbAZ.

Module QaKg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc5 QY QT Qrd QazY Qal7 Qdm QaT QZ Qaq Qb5 Qanm QKd Qayj QwW QQ QmN Qai Qan QJ Qbt Qac QmK QaH QN QG QwA QadB QoK Qbfh Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qs5 Qa4 QaBF Q7Y QaQ QbAY QbAZ Qboi Qab Qcq Qak QaQb QaBc QcP QbO QgD Qaa.

Definition quiet_setup_word {F}(a:state 64 F) ev rec msg:=
forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached frame_dispatch_call a(function_body f0)e ->state_frame e=state_frame a ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
forall x p ls rt r z,reached(started_prefix(function_body f0))e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->gas_cell z msg 32=gas_cell x msg 32.

Lemma quiet_launch_word base off input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
((base=ev /\off=112) \/
(base=msg /\off=32 /\receipt_root a msg /\
(exists owns,runtime_tables_owning a bs tx msg fence first owns) /\quiet_setup_word a ev rec msg)) ->
gas_cell u base off=gas_cell a base off.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Mode.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call a(function_body f0)e ->
reached QG.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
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
assert(Loc:launch_location ev base off).
{ destruct Mode as[Ptr|(-> & -> & Root & _)];[left;exact Ptr|right;exact(receipt_root_low a msg Root)]. }
refine(quiet_dispatch_target_at base off start a u ev rec op Lop(proj1 M)Site Fa Ma Fr Gap Loc Ex Pb Arena WWcb _ Body _).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct Mode as[(-> & ->)|(-> & -> & _ & _ & Writer)].
2:{ intros x p ls rt r z At (Ix & Slot) Enter Run Flow.
split;[exact(WWcb e f0 Kind Rl Re Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)|].
exact(eq_trans(Writer e f0 Kind Rl Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)Slot). }
exact(quiet_target_writers input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena RM Lay Links W1 W2 Cbk Wm Ne Here). }
intros h en mid flag At Path _ Live Quiet Run Flow.
pose proof(path_mapped _ _ _ _ Ma At)as Me.
apply(generic_exit_pointer_at base off en mid h ev rec flag Me Fr Loc Gap Live Run Flow).
intros ->.
destruct(generic_publication_layout input ctxt s0 k lower en mid ev rec D
(reached_trans _ _ _ _ _ _ Site At)Me (proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet) U P
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Run))Run)
as(child & cr & cm & _ & _ & _ & _ & _ & _ & _ & RootKeep & Parent & _).
destruct Mode as[(-> & ->)|(-> & -> & _ & (owns & R) & _)].
- exact Parent.
- exact(RootKeep Quiet a (proj1 Ma) Site Path bs tx msg fence first owns R).
Qed.

Lemma quiet_call_pointer input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
gas_cell u ev 112=gas_cell a ev 112.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2.
exact(quiet_launch_word ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 (or_introl(conj eq_refl eq_refl))).
Qed.
End QaKg.

Module QaIZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QavV Qc5 QY QT Qrd QU QazY Qal7 QaNC Qdm QdR QaT QZ Qaq QaK Qa4 QwW Qku QQ QmN Qauq Qab Qbz Qan QJ Qac QbL QmK QaH QzQ QN Qam Qar QwA Qao QadB QbMY QamM QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.


Import alignment.
Lemma setup_warm_recipient {F}(y z:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first addr v:
mapped y ->active_child y ev ->frame_record ev ->
root_driver_memory y bs pl rows n bo arr tx log builder msg fence first ev ->
has_word y(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,y)=(Some(panSem.Return v),z) ->
gas_cell z msg 32=gas_cell y msg 32.
Proof.
intros Mx Act Fr (a & b & RM & (fl & Rows) & Links) Key Run.
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).

pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & _ & Warm & Gr & _ & Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_ & Slot) & _).
change(gas_cell y msg 152=Word(table_address peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(reusable_address_unique y hp hp a peer (proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
pose proof(Bounds fence (w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Low & Span & Top).
assert(Away:apart_from (fun c len=>c=fence /\len=w2n first-w2n fence)a).
{ intros c len d n0 (-> & ->) Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(warm_address_keeps_segment y z ev hp a addr v fence (w2n first-w2n fence) Mx Act
(conj (scalar_frame_access y ev 168 Mx Fr ltac:(lia) eq_refl) S168) Key(proj1 Row)Hp Lim Run
Low Span Top (proj1(apart_as_segments _ _)Away _ _ (conj eq_refl eq_refl)) _ _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.

Theorem quiet_warm_recipient (s e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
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
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
gas_cell t msg 32=gas_cell x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter r t Body Flow.
destruct(early_handler_warm s e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first
Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter)
as(_ & _ & _ & addr & _ & _ & _ & _ & _ & Addr & _).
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
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(message_setup_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
as(_ & _ & (Ev & _) & _ & Root).
exact(setup_warm_recipient (set_locals ls(dec_clock x)) t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(warm_address_no_evm(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.

Import Qcq QgD Qs5 QKd QaKg Qai QG Qak QcP QaBc Qaa.
Definition quiet_code_word {F}(a:state 64 F) ev rec msg:=
forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached frame_dispatch_call a(function_body f0)e ->state_frame e=state_frame a ->
forall site f args,(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->calls_here site f args ->
forall x p ls rt r z,reached(started_prefix(function_body f0))e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->gas_cell z msg 32=gas_cell x msg 32.

Lemma quiet_setup_recipient input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
quiet_code_word a ev rec msg ->quiet_setup_word a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Code e f0 Kind Rl Fe site f args (handler_setup_writer f Wm Ne Nw) Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros x p ls rt r z At _ Invo Run Flow.
exact(quiet_warm_recipient a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Invo r z Run Flow).
Qed.
End QaIZ.

Module QaJD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QUZ QavV Qc5 QY QT Qrd Qal7 Qdm QaT Qaq Qb5 QSl Qjf Qak Qa4 QKd QwW QQ QmN Qauq Qab Qawn Qa4C Qb51 Qai Qan QJ Qac Qag QaQ1 QaKf QaIZ Qaa QaH QN QG QwA Qao QamM QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Theorem funds_warm_recipient (s e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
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
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
gas_cell t msg 32=gas_cell x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter r t Body Flow.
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
destruct(paid_handler_warm s e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl M En Fe Sx Ba RM Links W1 W2 J Cb site x args p ls rt At Here Enter)
as(_ & _ & _ & addr & _ & _ & _ & _ & _ & Addr & _).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(message_setup_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
as(_ & _ & (Ev & _) & _ & Root).
exact(setup_warm_recipient (set_locals ls(dec_clock x)) t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(warm_address_no_evm(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.

Definition paid_read_duties {F}(a:state 64 F) (op:N) ev rec root:=
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->calls_here site f args ->
funds_word h op ev rec root 32 site f args.
Lemma paid_warm_duties input ctxt s0 k lower (a u:state 64 HostMemory.HostMemory) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
paid_read_duties a op ev rec msg ->paid_writer_duties a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Other e Rl En site f args W Ne Nw Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))as Me.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me En Fr Gap Ex Arena Layout Links W1 W2)as Cb.
destruct Layout as(Floor & Order & Ix & Handles).
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
intros x p ls rt r z At _ Invo Run Flow.
exact(funds_warm_recipient a e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Me En Fr Ex Arena(proj1 Ix)Links W1 W2 J Cb site x args p ls rt At Here Invo r z Run Flow).
Qed.
End QaJD.

Module QcEx.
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
Import QaJw QRm QQ QJ QN Qad Qay.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table guestAst.

 
Lemma price_older_word {F}(s t:state 64 F) ret q:
mapped s ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
guest_arenas z /\(exists hp,heap_ptr_at z hp /\w2n q+8<=w2n hp) /\memory z q=memory s q) ->
memory t q=memory s q.
Proof.
intros M Run Code.
set(P:=fun z:state 64 F=>guest_arenas z /\(exists hp,heap_ptr_at z hp /\w2n q+8<=w2n hp) /\memory z q=memory s q).
refine(proj2(proj2(price_suffix s t ret P M Run _ (fun x H=>proj1 H) _ Code))).
- intros x y G _ _ H;unfold P,guest_arenas,arena_pointers,heap_ptr_at in *.
rewrite(f_equal snd G:globals y=globals x),(f_equal fst G:memory y=memory x);exact H.
- intros x y (hp & stop & [H T Al [Lo Hi] _ _ _ _ Keep] & Keys & _)
((p & fp & sp & (Ptr & Fp & Sp) & L & _ & A & B & C & _ & Align) & (v & V & Fit) & Eq).
unfold heap_ptr_at in H,V;rewrite H in Ptr,V;injection Ptr as <-;injection V as <-.
split.
+ exists stop,fp,sp;split.
* unfold arena_pointers;rewrite (Keys(strlit "frame_mem_ptr")), (Keys(strlit "scratch_ptr")) by discriminate;exact(conj T(conj Fp Sp)).
* change(w2n stop<=scratchStart)in Hi.
exact(conj(N.le_trans _ _ _ L Lo)(conj Hi(conj A(conj B(conj C(conj Al Align)))))).
+ split;[exists stop;exact(conj T(N.le_trans _ _ _ Fit Lo))|exact(eq_trans(Keep q Fit)Eq)].
Qed.
End QcEx.

Module QaJE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaP4 Qc5 QY QT Qrd QU Qkz QRm Qax Qdm QaT QZ Qaq QSl Qcq Qak Qi5 QbbU QaBc Qa4 QKd Qa4B Qa8y Qs5 QwW QQ QcP Qab Qai Qawg Qan QJ Qac Qag QbwD QcEx QaIZ QmK Qaa QaH QN QG QwA Qao QadB QamM QoK Qay Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qb5 QmN Qbu QCJ Qjf QaXP Qawn QaJD QaQ1.
Lemma launch_delegation_recipient mark input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(((op=244 \/op=250) /\launch_fn op=f0 /\mark=started_mark) \/
((op=241 \/op=242) /\opcode_decl op=f0 /\mark=funds_mark)) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
forall site x args p ls rt r z,reached(before_mark mark(function_body f0))e site x ->
calls_here site(strlit "calculate_delegation_cost")args ->
QJ.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
gas_cell z msg 32=gas_cell x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Kind M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 site x args p ls rt r z At Here Enter Run Flow.


assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Shapes:forallb(excluded_entry(wrong_price op)outside_price)(functions guestAst)=true /\
excludes_site(wrong_price op)outside_price(before_mark mark(function_body f0))=true).
{ destruct Kind as[(Op & <- & ->)|(Op & <- & ->)];[exact(price_shapes op Op)|exact(paid_shapes op Op)]. }
destruct Shapes as(Closed & Scan).
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)Scan At)as No.
assert(Shape:price_site site=true /\args=[Var Local(masked_operand_name op)]).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[wrong_price]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark & ->).
assert(Price:price_entry_state x ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
has_word x(masked_operand_name op)(ev+n2w 240)%w).
{ destruct Kind as[(Op & <- & ->)|(Op & <- & ->)].
- exact(setup_price_reached op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark).
- exact(paid_price_reached op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark). }
destruct Price as((Px & IxX & _) & Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.

destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(q & Rq & Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(call_site_child x q _ _ _ ls rt Hq Enter))as Cost.
set(en:=set_locals ls(dec_clock x))in *.
pose proof Enter as(vs0 & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(price_error_free en z ex(proj1 Mx)Run). }
refine(price_older_word en z rv (msg+n2w 32)%w Mx Run _).
intros pc l sh v y Ex Body.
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
pose proof(lookup_indexes_data x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)as(Rm & Cache & Idx).
pose proof(reached_ext_records input ctxt s0 k inner y v lower bs pl rows n bo arr tx log builder msg fence first orig
D (reached_trans _ _ _ _ _ _ Site Rx) U Saved ltac:(lia) Floor Rm Cache Idx Order Arg0 (proj1 Range)(proj2 Range) Body)as(Keep & _).
pose proof(inner_ext_setup input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D
(reached_trans _ _ _ _ _ _ Site Rx) U Saved ltac:(lia) Floor Fe ltac:(lia)
(message_setup_same x inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
(lookup_indexes_data x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl) Order Arg0 (proj1 Range)(proj2 Range) Body)
as(Arena & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & _ & _ & Fit & Top & _) & _).
split;[exact Arena|split;[exists hp;split;[exact H|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|exact Keep]].
Qed.

Definition quiet_external_word {F}(a:state 64 F) ev rec msg:=
forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached frame_dispatch_call a(function_body f0)e ->state_frame e=state_frame a ->
forall site args,calls_here site(strlit "ext_code_of")args ->
forall x p ls rt r z,reached(started_prefix(function_body f0))e site x ->rjbL e ev rec x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->gas_cell z msg 32=gas_cell x msg 32.

Lemma quiet_priced_recipient input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
quiet_external_word a ev rec msg ->quiet_code_word a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne.
destruct Wm as[->| ->].
- exact(Code e f0 Kind Rl Fe site args Ne).
- rename Ne into Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(launch_delegation_recipient started_mark input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low (or_introl(conj Op2(conj Lf eq_refl))) Me Fe' Fr Gap Ex Arena Lay Links W1 W2 site x args p ls rt r z At Here Invo Run Flow).
Qed.

Definition paid_unpriced_duties {F}(a:state 64 F) (op:N) ev rec root:=
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->calls_here site f args ->
funds_word h op ev rec root 32 site f args.
Lemma paid_priced_duties input ctxt s0 k lower (a u:state 64 HostMemory.HostMemory) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
paid_unpriced_duties a op ev rec msg ->paid_read_duties a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Nw Here.
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Nprice].
2:{ exact(Other e Rl En site f args W Ne Nw Nprice Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(launch_delegation_recipient funds_mark input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low (or_intror(conj Op(conj eq_refl eq_refl))) Me En Fr Gap Ex Arena Layout Links W1 W2
site x args p ls rt r z At Here Invo Run Flow).
Qed.
End QaJE.

Module QaLz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc5 QT Qpy QazY Qdm QaT Qaq QSl Qcq Qak QaBc QKd QwW QQ Qab Qai QJ Qac Qag QbwD QaJE QmK Qaa QaH QN QG Qao QadB QamM QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QY QauZ Qa4 QaFF Qawn QaQ1 Qjf QCJ QUZ Qb5 QmN Qan Qs5.
Lemma external_site_recipient input ctxt s0 k lower (x z:S) bs pl rows n bo arr tx log builder msg fence first args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first ->
gas_cell z msg 32=gas_cell x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl (key & Floor & Order & (R & C & Idx) & Addr & Lookup).
destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(proj1(reached_ext_key_records input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key
D Rp U P Lz Floor R C Idx Order Addr Lookup Run)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Run).
Qed.

Lemma quiet_external_recipient input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
quiet_external_word a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2
e f0 Kind Rl Fe site args Here x p ls rt r z At Ix Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf);subst f0.
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e _ op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 eq_refl Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(cut_invocation_anchor a u e x z started_mark _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz & Rp).
destruct Lay as(Floor & Order & Ind & Handles).
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Fe)(f_equal memaddrs Fe)(f_equal be Fe)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2)
(conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(external_site_recipient input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ Me At) Enter Run Fl _).
exact(fixed_early_handler_seed input ctxt s0 k lower op' e x ev rec bs pl rows n bo arr tx log builder msg fence first
site (strlit "ext_code_of") args p ls rt D U P Op2 Me Fr Floor Order J Cbk Re At Lx (or_introl eq_refl) Here Enter).
Qed.

Definition paid_account_duties {F}(a:state 64 F) (op:N) ev rec root:=
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->calls_here site f args ->
funds_word h op ev rec root 32 site f args.
Lemma paid_external_duties input ctxt s0 k lower (a u:state 64 HostMemory.HostMemory) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
paid_account_duties a op ev rec msg ->paid_unpriced_duties a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Other e Rl Fe site f args W Ne Nw Np Here.
destruct(classic(f=strlit "ext_code_of"))as[->|Nx].
2:{ exact(Other e Rl Fe site f args W Ne Nw Np Nx Here). }
intros x p ls rt r z At _ Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(cut_invocation_anchor a u e x z funds_mark _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz & Rp).
destruct Lay as(Floor & Order & Ind & Handles).
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Fe)(f_equal memaddrs Fe)(f_equal be Fe)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind) Links W1 W2)
(conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(external_site_recipient input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ Me At) Enter Run Fl _).
exact(fixed_paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first
site (strlit "ext_code_of") args p ls rt D U P Op Me Fr Floor Order J Cbk Re At Lx (or_introl eq_refl) Here Enter).
Qed.
End QaLz.

Module QaOv.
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
Import QkH Qa8s Qa4v QOU QRO QbIw QT QU Qap Qi5 QcP Qxu Qai QJ Qg2 QaHx Qpa Qaa Qbh QaH QN Qam QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem receipt_getter_packet sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey & BlockKey)].
{ assert(L:lookup_key s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(key_facts_of_lookup s bs tx key (proj2(proj2 Ix)) L)as(Tx & Bl).
exact(launch_account_packet sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time (proj1 Ix) Sponge key Tx Bl Ka). }
set(G:=fun u:state 64 HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
assert(Pair:G t /\packet_reservations s t bs tx msg fence first sel).
{ refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(fun u=>G u /\packet_reservations s u bs tx msg fence first sel)
D Visit(reached_root _ _)(conj(proj1 Ix)(packet_reservations_frame s s _ _ _ _ _ sel eq_refl)) _ _ _ _ Run).
- intros u v E (R & A);split.
+ exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E R).
+ exact(packet_reservations_trans s u v _ _ _ _ _ sel A (packet_reservations_frame u v _ _ _ _ _ sel E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next (R & A) Fr;split.
+ exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+ refine(packet_reservations_trans s u v _ _ _ _ _ sel A _).
intros X Ox;split;[exact(owning_heap_frame u v _ _ _ _ _ _ hp next Ox Fr)|].
intros ptr len q I _ _ Cell.
destruct Ox as(q0 & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct Fr as[Ptr _ _ _ _ _ _ _ Keep].
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Fit ptr len I)as(_ & _ & Bound).
apply Keep;unfold contained_word in Cell;lia.
- intros en last v At Fr Ad (R & A) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
pose proof(table_resident_key_frame s en tx 8 20 key Fr TxKey)as Ty.
pose proof(table_resident_key_frame s en bs 72 20 key Fr BlockKey)as By.
split.
+ exact(proj1(local_resident_records input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia) Sponge key Ty By (Ad key Ka) R)).
+ exact(packet_reservations_trans s en last _ _ _ _ _ sel A
(resident_packet sel input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia) Sponge key Ty By (Ad key Ka) R)). }
exact(proj2 Pair).
Qed.
End QaOv.

Module QcpV.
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
Import QaVy QiY QaVA QaBD QfD Qh3 Qdm QaT Qaq Q33 QKU Qak Qi5 Qlo QNH QQ QcP QbO Qab Qaf7 Qagr QawH Qai QJ Qag QaHx Q7Y QadO Qaa QN QpO QaFY QG Qqd Qae.
Import QaOv Qam QaQ Qap QOU.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem selfbalance_cell input ctxt s0 k lower (a u:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
forall addr,kept_class ev rec addr ->handler_outside ev rec addr ->
cellP a ev rec addr(memory a addr) ->(w2n rec<=w2n addr \/(exists root_msg,receipt_root a root_msg /\addr=(root_msg+n2w 32)%w) \/
(w2n sponge_frontier<=w2n bs /\exists owns ptr len,runtime_tables_owning a bs tx msg fence first owns /\
owns ptr len /\w2n msg+176<=w2n ptr /\contained_word ptr len addr)) ->
memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(executing_stack_floor a ev rec St)as Floor.
intros addr Clear Hand LiveCell Mode.
refine(simple_target_cell frame_dispatch_call a a u ev rec 71 addr (or_introl eq_refl) (reached_root _ _) Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _ (f_equal (@memory_globals _) E) LiveCell)as I.
destruct(readable_target_frame bs tx msg fence first a h ev E T)as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & Top & _).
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
destruct(executing_scratch_ptr en ev rec(proj1 Q))as(sp & Sp & Bound & Cap).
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
destruct Mode as[Above|[(root_msg & RootRecord & EqAddr)|(Sponge & owns & ptr & len & R & O & Big & Cell)]].
+ exact(high_cell_step en z ev rec addr _ Fr Gap Above Q Stack High).
+ subst addr.
destruct(receipt_root_indexes a root_msg bs pl rows n bo arr tx log builder msg fence first RootRecord Ix)
as(Sponge & p & rs & count & b0 & ar & lg & tag & f0 & j & RootIx).
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(receipt_root_low a root_msg RootRecord).
pose proof(sender_index_heap ev bs p rs count b0 ar tx lg tag root_msg f0 j a en
(conj A RootIx) Keys (eq_trans Ae(eq_sym A)) Dom B (fun q H=>Words q(or_introl H)))as(_ & Actual).
destruct(receipt_getter_record input ctxt s0 k en z v lower bs p rs count b0 ar tx lg tag root_msg f0 j
D Hit U P Get ltac:(lia) Sponge target Query Arg Actual)as(_ & Kept & _).
exact(below_cell z ev rec _ _ LowWord Stack (eq_trans Kept(proj2(proj2 Q)))).
+ pose proof(outer_tables a en bs tx msg fence first owns R Dom B Keys (fun q H=>Words q(or_introl H)))as Re.
destruct(receipt_getter_packet (fun _ _=>True) input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P Get ltac:(lia) Sponge target Query Arg (proj2 EnIx) owns Re)as(_ & Keep).
destruct R as(hp & _ & _ & _ & _ & _ & HeapTop & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit ptr len O)as(_ & _ & Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold contained_word in Cell;change(w2n heap_limit)with scratchStart in HeapTop;lia).
exact(below_cell z ev rec addr _ LowWord Stack (eq_trans(Keep ptr len addr O Logic.I Big Cell)(proj2(proj2 Q)))).
Qed.
End QcpV.

Module Qaq2.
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
Import QiY QY Qdm QaT QZ Qaq Qi5 QbO Qai QJ Q7Y QcpV QVA QN QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem selfbalance_target input ctxt s0 k lower (a u:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
gas_cell u ev 112=gas_cell a ev 112 /\forall root_msg,receipt_root a root_msg ->gas_cell u root_msg 32=gas_cell a root_msg 32.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
pose proof(selfbalance_cell input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Root Fetch Run Low St Fr Gap Ix T)as Both.
split.
- destruct(target_slot a ev rec Fr Gap St)as(Clear & Hand & LiveCell).
apply(Both _ Clear Hand LiveCell);left.
pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros root_msg RootRecord.
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(receipt_root_low a root_msg RootRecord).
destruct(below_slot a ev rec _ Fr Gap St LowWord)as(Clear & Hand & LiveCell).
apply(Both _ Clear Hand LiveCell);right;left;exists root_msg;auto.
Qed.
End Qaq2.

Module QaMO.
Import QAH QaEu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnG Qgu QhB Qfm Qbf QbF Qdl QaK Qb1 QbA QaR Qai QaN QJ QN QG QaF QY QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

 
Lemma cleanup_parent_target input ctxt s0 k cut head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from QG.entry_call start(cut+1) ->
saved_pair_words QG.entry_call start(cut+1) ->clean_residuals start cut ->
reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut+1<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->
exists child rec parent prev rest,
current_chain x child rec ((parent,prev)::rest) /\active_child y parent /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\
observed_equal x y parent prev /\gas_cell y parent 112=gas_cell x parent 112.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(timed_clean_bank_watch input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(Obs:observed_equal x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:current_chain x child rec ((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
exists child,rec,parent,prev,rest;refine(conj C(conj R5(conj R6(conj Obs _)))).
apply W;right;exists 112;split;[cbn;tauto|reflexivity].
Qed.
End QaMO.

Module QcZN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QiK Qdy QY QT QaT QeN Qi2 Qbf QbF QcY Qaj Qlr QQ Qpw QdS Qaf Qan QJ Qasq QRR QN Qa7 QLf Qn7 QbD QZS.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma cannot_reach_dispatch {F} (s t:state 64 F) p:
allcalls(strlit "op_dispatch")p=[] ->lreach p s frame_dispatch_call t ->False.
Proof.
intros Absent At.
pose proof(allcalls_reach _ _ _ _ _ _ At
(conj eq_refl eq_refl:calls_here frame_dispatch_call(strlit "op_dispatch")[frame_opcode_fetch]))as Here.
now rewrite Absent in Here.
Qed.

Local Lemma reached_false_selection {F}(s t:state 64 F)g tail:
lreach(If g mark_frame_done tail)s frame_dispatch_call t ->
eval s g=Some(ValWord(n2w 0)) /\lreach tail s frame_dispatch_call t.
Proof.
intro At;destruct(lreach_if _ _ _ _ _ _ At)as[(Impossible & _)|(w & Guard & Branch)].
{ discriminate Impossible. }
destruct(bool_decide(w=n2w 0))eqn:Zero in Branch.
- apply bool_decide_spec in Zero;subst w;exact(conj Guard Branch).
- exfalso;exact(cannot_reach_dispatch s t mark_frame_done eq_refl Branch).
Qed.

Local Lemma dispatch_call_stays_at_entry {F}(s t:state 64 F):
lreach frame_dispatch_call s frame_dispatch_call t ->t=s.
Proof.
intro At;destruct(lreach_first _ _ _ _ At)as[(_ & ->)|(p & u & Edge & Rest)];[reflexivity|].
unfold frame_dispatch_call in Edge;inversion Edge;subst.
exfalso;exact(cannot_reach_dispatch _ _ frame_error_call eq_refl Rest).
Qed.

Theorem dispatch_has_iteration_cells {F}(s caller:state 64 F):
lreach frame_iteration s frame_dispatch_call caller ->
memory caller=memory s /\globals caller=globals s /\
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit s ev rec=1).
Proof.
intro At.
change(lreach(Dec(strlit "done")One(Const(n2w 0))(Seq frame_step_select frame_finish_select))s frame_dispatch_call caller)in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Impossible & _)|(value & V & Tail)];[discriminate Impossible|].
change(Some(ValWord(n2w 0:word 64))=Some value)in V;injection V as <-.
set(ready:=before_selection s)in *.
change(lreach(Seq frame_step_select frame_finish_select)ready frame_dispatch_call caller)in Tail.
destruct(lreach_seq _ _ _ _ _ Tail)as[(Impossible & _)|[Selection|(next & _ & Finish)]].
{ discriminate Impossible. }
2:{ exfalso;exact(cannot_reach_dispatch next caller frame_finish_select ltac:(vm_compute;reflexivity)Finish). }
destruct(reached_false_selection ready caller _ _ Selection)as(Done & RunGuard).
destruct(reached_false_selection ready caller _ _ RunGuard)as(Running & PcDecl).
destruct(lreach_dec _ _ _ _ _ _ _ PcDecl)as[(Impossible & _)|(pc & _ & Test)];[discriminate Impossible|].
destruct(reached_false_selection _ _ _ _ Test)as(_ & ErrDecl).
destruct(lreach_dec _ _ _ _ _ _ _ ErrDecl)as[(Impossible & _)|(err & _ & Call)];[discriminate Impossible|].
pose proof(dispatch_call_stays_at_entry _ _ Call)as ->.
split;[reflexivity|split;[reflexivity|]].
intros ev rec Ev Cur.
change(eval ready(zero_guard false(strlit "cur_cont")32)=Some(ValWord(n2w 0)))in Done.
change(eval ready(zero_guard true(strlit "ev")104)=Some(ValWord(n2w 0)))in Running.
change(runnable_bit ready ev rec=1);unfold runnable_bit.
rewrite(guard_read_false ready false _ rec 32 Cur Done),(guard_read_false ready true _ ev 104 Ev Running);reflexivity.
Qed.

Lemma capped_runnable_gas {F}(s:state 64 F) n:
gas_potential s n ->n<=spill_row_cap ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit s ev rec=1) ->
exists ev gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
gas_cell s ev 64=panSem.Word gas /\w2n gas<=200000000.
Proof.
intros Potential Cap Ready.
destruct(potential_head s n Potential)as(ev & rec & tail & Ev & Cur & _ & Rank).
pose proof(Ready ev rec Ev Cur)as Running.
change(n=frame_weight s(ev,rec)+chain_weight s tail)in Rank.
unfold frame_weight in Rank;cbn[fst snd]in Rank;rewrite Running in Rank.
destruct(gas_cell s ev 64)as[gas]eqn:Gas.
unfold cell_nat in Rank;rewrite Gas in Rank;unfold spill_row_cap in Cap.
exists ev,gas;repeat split;try assumption;lia.
Qed.
End QcZN.

Module QaLA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qm9 BBCopy QmQ Qgu QcZN Qkp QdR QaT Qfm Qbf QbF QcY Qaj QaK Qb1 QbA QaR QaN QJ Qac Qra QNY QZN QRR QN QaF QbD QtI QZS.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

 
Definition payment_meter {F}(x:state 64 F):=
(exists n,gas_potential x n /\n<=spill_row_cap) /\
(forall ev,active_child x ev ->len_aligned x ev).

Lemma payment_ready_from_meter {F}(x a:state 64 F):
payment_meter x ->state_frame a=state_frame x ->
(forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit x ev rec=1) ->
copy_ready a /\(forall ev,active_child a ev ->store_range_check(memory a)ev=true) /\
forall op,~packet_range_failure a op.
Proof.
intros ((n & P & Bound) & Al) Frame Ready.
assert(M:memory a=memory x)by exact(f_equal (@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal (@globals 64 _)Frame).
destruct(capped_runnable_gas x n P Bound Ready)as(ev & g & Ev & Gas & Cap).
rewrite load_cell_word in Gas;injection Gas as <-.
destruct(Al ev Ev)as(len & Len & Multiple).
rewrite load_cell_word in Len;injection Len as <-.
assert(Unique:forall e,active_child a e ->e=ev).
{ intros e A;unfold active_child in A;rewrite G,Ev in A;now injection A. }
split;[|split].
- intros e A;rewrite(Unique e A),M;unfold copy_range_check;apply andb_true_iff;split.
+ now apply N.eqb_eq.
+ now apply N.leb_le.
- intros e A;rewrite(Unique e A),M;exact(funded_store_range x ev (Al ev Ev) Cap).
- intros op(e & A & Bad);rewrite(Unique e A),M in Bad;intuition lia.
Qed.

Lemma payment_meter_ranges {F}(x y:state 64 F) j:
evaluate(frame_iteration,dec_clock x)=(None,y) ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->payment_meter x ->
copy_ready x /\forall op,~packet_range_failure x op.
Proof.
intros Run W NC Meter.
destruct(runnable_or_cleanup _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(payment_ready_from_meter x x Meter eq_refl Ready)as(C & _ & Safe).
exact(conj C Safe).
Qed.

Definition payment_meter_sites {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop):=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
~cleanup_step(dec_clock x)y j ->
forall pc(op:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w op)) ->
reached driver head frame_dispatch_call (frame_call_state(before_selection(dec_clock x))pc) ->
(List.In(w2n op)packet_ranges \/w2n op=60 \/List.In(w2n op)log_bytes) ->
payment_meter x.

Lemma payment_metered_keys {F}(start head:state 64 F) cut bs tx msg fence first Live:
payment_meter_sites start head cut bs tx msg fence first Live ->
payment_writer_keys start head cut bs tx msg fence first Live ->
payment_after_rejection start head cut bs tx msg fence first Live.
Proof.
intros Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Step x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(cleanup_step(dec_clock x)y j))as[C|NC];[apply Step;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & No & Writer & Bad & Site & u & Call & End)];[contradiction|].
destruct Writer as[In|(Range & Failure)].
- apply Step;right;exists pc,b;exact(conj Pc(conj Fetch(conj No(conj In(conj Bad(conj Site(ex_intro _ u(conj Call End)))))))).
- exfalso;exact(proj2(payment_meter_ranges x y j Run W NC
(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch Site (or_introl Range)))(w2n b)Failure).
Qed.
End QaLA.

Module Qce7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcw Qaw Qbj QaSE QbnD Qby Qas Qdq QhT QY Qd5 Qde QZ Qdh QQ Qlp Qdw QkL Qbh QaH QN Qam Qar QagG Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem payment_ancestor_registered {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet bytes:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,outside_ancestor bs a ->w2n a+8<=scratchStart ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M ((hp & old & fresh & warm & L) & Cat) Sub (Before & After & Arr & End & Low) Keys Dom Byte W.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
change(w2n hp<=scratchStart)in Max.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
assert(Keep:forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;[assumption|lia]).
assert(G:reusable_instance_group s hp(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R & A);split;[exact R|].
intros b len x y B Seg;exact(A b len x y (Sub b len B) Seg). }
assert(Lay:runtime_lookup_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ exact(conj H(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG(conj TG(conj Block(conj Tx(conj Warm(conj G(conj ND(fun b len B=>Bounds b len(Sub _ _ B))))))))))))))))). }
pose proof(ancestor_group_words s t bs pl rows n bo arr tx log _ fence first hp _ G Keep)as All.
destruct(ancestor_lookup_layout s t bs pl rows n bo arr tx log _ msg fence first hp hp old fresh warm Lay Stop Al
(conj(N.le_refl _)Max) ltac:(apply Keys;cbn;tauto) ltac:(apply Keys;cbn;tauto) Dom Byte Keep)
as(_ & _ & _ & _ & _ & _ & _ & _ & BG1 & TG1 & Block1 & Tx1 & Warm1 & _).
split.
- exists hp,old,fresh,warm.
exact(conj Stop(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG1(conj TG1(conj Block1(conj Tx1(conj Warm1(conj
(runtime_group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte All)(conj ND Bounds))))))))))))))).
- destruct Cat as(h & parts & records & zones & os & fs & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Registered & IndexAway).
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
assert(Full:forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
assert(EqB:os=old).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply(All r b len a);[apply in_or_app;now left|exact S|exact C]. }
assert(Grow:w2n hp<=w2n hp)by lia.
assert(Dt:catalog_directory t hp dir parts records zones).
{ refine(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte Stop Grow (or_introl eq_refl) ltac:(apply Keys;cbn;tauto) _).
intros b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir _ _ _ floor Lists Floor b len Piece).
unfold contained_word in C;apply Keep;[right|];lia. }
exists hp,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|split;[exact Block1|split;[exact Tx1|]]]].
assert(Key:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))by(apply Keys;cbn;tauto).
split;[exact(runtime_group_data_frame s t hp hp _ _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
* intros r I Case;refine(joint_ready_frame s t hp hp r _ Grow Dom Byte (fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Keep;[right|];
assert(i+8<=72)by(cbn in Off;lia);
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- apply(joint_ready_frame s t hp hp index Ready Grow Dom Byte).
intros b len a Seg C;pose proof(instance_span s hp index b len Ready Seg).
unfold contained_word in C;apply Keep;[right|];lia.
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj (N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
End Qce7.

Module Qb59.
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
Import Qaw QMt QaSE Qas Qd5 QaT QQ Qab Qer QJ Qce7 Qq7 Qdw QN QG Qad Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem payment_blockhash start a b:
mapped start ->reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 64)) ->evaluate(frame_dispatch_call,a)=(None,b) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
creation_journal_bounds bs tx log bo arr floor ->L a ->L b.
Proof.
intros M Site Fetch Call Sub Geo ((Reg & Links) & ev & rec & Fr & Small & Gap & Stack).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(w2n hp<=scratchStart)in Max.
destruct(ancestor_sparse_dispatch start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Gap Stack Bs ltac:(lia) Call)
as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split;[split|exists ev,rec;auto].
- exact(payment_ancestor_registered a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
(path_mapped _ _ _ _ M Site) Reg Sub Geo Keys Dom Byte W).
- assert(Top:w2n fence<=w2n hp)by lia.
refine(payment_links_from_index a b bs tx msg fence first hp hp owns hp 0 (w2n bs+72)
(proj1 Reg) H _ (N.le_refl _) (or_introl Top) (or_intror eq_refl) _ _ Dom Byte (N.le_refl _) (or_intror _) _ Links).
+ unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ apply Sub;left;left;right;right;right;right;right;auto.
+ intros x Lw Hi _;apply W;[now right|lia].
Qed.
End Driver.
End Qb59.

Module Qb6a.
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
Import Qa0v QsA QaT QQ Qab Qer QJ Qq7 Qlp Qa0k Qdw QN QjX QG Qad Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Lemma payment_catalog_interval a b:
mapped a ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
memaddrs b=memaddrs a ->be b=be a ->
(forall p,w2n pl<=w2n p ->w2n p+8<=scratchStart ->memory b p=memory a p) ->
G a ->G b.
Proof.
intros M Prefix Low Floor Arr Keys Dom Byte W (Reg & Links).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split.
- refine(registered_heap_above a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (w2n pl)
M Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- assert(Top:w2n fence<=w2n hp)by lia. refine(payment_links_window a b bs tx msg fence first hp hp owns hp 0 (w2n pl)
(proj1 Reg) H _ (N.le_refl _) (or_introl Top) (or_intror eq_refl) _ _ Dom Byte Low (or_intror Prefix) _ Links).
+ unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros x Lw Hi _;apply W;lia.
Qed.
End Driver.

Theorem payment_arithmetic input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes (owns:word 64->N->Prop) a b op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call a ->
read_arithmetic op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->
digit_workspace_before start pl ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
let L:=fun s=>(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s) /\driver_stack_placed s in
L a ->L b.
Proof.
intros D start M Site Ar Fetch Call Digit Prefix Low Floor Arr L (Reg & Stack).
destruct(arithmetic_interval input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(St & Keys & _ & _ & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
exact(conj(payment_catalog_interval bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b
(path_mapped _ _ _ _ M Site) Prefix Low Floor Arr Keys Dom Byte W Reg)St).
Qed.
End Qb6a.

Module Qb6b.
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

Import Qlp.
Import Qaw Qfy Qbj Qh4 Qby Qas Qdq Qah QbMe Qd5 Qde QaT Qbb Qasv QSC Qdh QQ Qab Qer QJ Qq7 Qdw Qads Qnq QIl Qbh QaH QN Qam QG Qaz Qbv Qej Qad Qaay Qdp.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Theorem payment_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
(forall hp,heap_ptr_at s hp ->w2n hp<=scratchStart ->driver_stack_placed s ->driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->
w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
let Live:=fun u=>(registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links u) /\driver_stack_placed u in
Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub End (_ & _ & _ & TxEnd & Low) Live ((Reg & Links) & Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(block_key_address bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
split;[split|exact Post].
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

Theorem payment_tload input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 92)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
let Live:=fun u=>(registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links u) /\driver_stack_placed u in
Live s ->Live t.
Proof.
intros D start M0 Site Fetch Call Sub End Geo Live State.
refine(payment_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes
D M0 Site _ Call Sub End Geo State).
intros hp H Max (ev & rec & Fr & Small & Gap & Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct State as(((G & _) & _) & _).
destruct G as(h & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first h old fresh warm owns)in L.
destruct L as(Ptr & _ & HeapMax & BL & TL & MF & Fst & Limit & Bs & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Geo as(_ & _ & _ & TxEnd & Low).
assert(Lower:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia) ltac:(lia) Call)as(St1 & Keys & W).

split;[exists ev,rec;exact(conj Fr(conj Small(conj Gap St1)))|split;[exact Keys|]].
intros a X Y Z;apply W;[unfold tload_keep;lia|lia].
Qed.
End Qb6b.

Module QVB.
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

Import Qaw QlA QsA Qas QQQ Qd5 QaT QQ Qer QJ Qb59 Qb6a Qb6b Qdw QN QjX QG Qaz Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Payment.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation Live s P := ((registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first P packet bytes /\caller_table_links s) /\driver_stack_placed s).

 
Lemma payment_read_frame (s t:state 64 F):
Live s owns ->
(forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
Live s wide ->Live t wide) ->
preserves_regions s t bs tx msg fence first.
Proof.
intros (((Tables & Packet) & Links) & Stack) Pass extra Other.
set(wide:=fun p len=>owns p len \/extra p len).
pose proof(combine_runtime_regions s bs tx msg fence first owns extra Tables Other)as Both.
exists wide;split;[|intros p len H;now right].
exact(proj1(proj1(proj1(Pass wide (fun _ _ I=>or_introl I)
(conj(conj(conj Both Packet)Links)Stack))))).
Qed.
End Payment.

Theorem payment_read_reservations input ctxt s0 k a b (op:word 8)
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->
(read_arithmetic op \/w2n op=64 \/w2n op=92) ->
digit_workspace_before start pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(registered_heap a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links a) /\
driver_stack_placed a ->
preserves_regions a b bs tx msg fence first.
Proof.
intros D start M Site Fetch Call Code Digit Bl Floor Arr Sub End Geo Live.
refine(payment_read_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
destruct Code as[Ar|[Hash|Temp]].
- exact(payment_arithmetic input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op
D M Site Ar Fetch Call Digit ltac:(apply Incl,Sub;left;left;right;right;right;right;right;auto) Bl Floor Arr Init).
- unfold w2w in Fetch;rewrite Hash in Fetch.
exact(payment_blockhash bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide start a b M Site Fetch Call
(fun p len H=>Incl p len(Sub p len H)) Geo Init).
- unfold w2w in Fetch;rewrite Temp in Fetch.
exact(payment_tload input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes
D M Site Fetch Call (fun p len H=>Incl p len(Sub p len H)) End Geo Init).
Qed.
End QVB.

Module QWf.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qit QY QT QU Qee QvO QaT Qaq QaXJ Qa4 QQ QEW QbO QaN Qct QJ Qac Qag QtJ Qlp Qdw Qhg QmC QN QbQx QalC QaF Qxl Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Variables ev rec:word 64.
Let observe:=fun s=>G s /\startup_stack s ev rec.
Lemma payment_stack_frame s t:state_frame t=state_frame s ->observe s ->observe t.
Proof.
intros Frame ((R & Links) & St);split;[split|].
- exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exact(caller_table_links_frame s t Frame Links).
- exact(startup_stack_data s t ev rec (f_equal (@memory_globals F) Frame) St).
Qed.
Local Abbreviation keep:=(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).
Theorem payment_dispatch_frame s t op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->observe z) ->
evaluate(frame_dispatch_call,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- eapply payment_stack_frame with (s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R & (Ez & Cz & Bz & Sz)).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Wu).
pose proof(proj1 (proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
eapply payment_stack_frame with (s:=u);[exact End|].
exact(conj(keep z u hp Mz Owned Room Dom Byte Ptr Keys (fun p B=>Wu p ltac:(lia)) R)Su).
Qed.

Theorem payment_balance_dispatch s t current target:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
w2n current+40<=scratchStart ->gas_cell s ev 112=Word current ->gas_cell s current 32=Word target ->
(forall x u v,reached frame_dispatch_call s (function_body guestFn_get_account)x ->
has_word x(strlit "addr")target ->observe x ->evaluate(function_body guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->
observe s ->evaluate(frame_dispatch_call,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Fetch Fit Ptr Target Getter Live Call.
pose proof(reached_dispatch_entry frame_dispatch_call s s t (n2w 71) (proj1 M) (reached_root _ _) Fetch Call)as At.
set(en:=dispatch_entry s(n2w 71))in *.
eapply payment_dispatch_frame;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct balance_route as(cost & Route).
pose proof(selected_opcode_reached frame_dispatch_call s en (n2w 71) eq_refl dispatcher cost _ Route At)as Leaf.
eapply(nullary_dispatch_frame en fin (n2w 71) selfbalance_name (function_body guestFn_op_selfbalance) r observe
(payment_stack_frame)
(ex_intro _ cost Route) balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)selfbalance_name (@nil(panSem.v 64))=Some(function_body guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached frame_dispatch_call s(function_body guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists [];auto. }
eapply(selfbalance_body_preserves _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x (_ & St);exact(proj1 St).
- intros x y E;now apply payment_stack_frame.
- intros stmt x y o0 fuel Check Mx (R & St) Run0 Flow0.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o0 Check Mx Fr St Run0 Flow0)as(St1 & Keys & Low0).
pose proof(proj1(proj1 R))as(hp & os & fs & warm & Ptr0 & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run0)as(Dom & _ & Byte & _).
exact(conj(keep x y hp Mx Owned Room Dom Byte Ptr0 (fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(fun p B=>Low0 p(N.le_trans _ _ _ B Max)) R)St1).
- eapply payment_stack_frame with (s:=s);[reflexivity|exact Live].
Qed.
End Driver.
End QWf.

Module Qbfi.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QU QaT Qa4 QbC QQ QbO QaN Qer Qct QJ QaY Qac QWf Qdw QmC QN QbQx QaF Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition payment_opcode_leaf (s:state 64 F)(byte:word 8) lower:=
let entry:=dispatch_entry s(w2w byte) in
forall steps dest fn args ret,dispatch_route(w2w byte)dispatcher=Some(steps,Some(Seq (panLang.Call dest fn args)(panLang.Return ret))) ->
reached frame_dispatch_call s (panLang.Call dest fn args) entry ->
forall res z,evaluate(panLang.Call dest fn args,entry)=(res,z) ->launch_flow res ->lower<=clock z ->L entry ->L z.

Lemma payment_leaf_frame s t:state_frame t=state_frame s ->L s ->L t.
Proof.
intros Same (Reg & ev & rec & Fr & Small & Gap & Stack).
destruct(payment_stack_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same (conj Reg Stack))as(G0 & S0).
split;[exact G0|exists ev,rec;auto].
Qed.

Lemma payment_leaf_result s (byte:word 8) lower cost p r z:
let en:=dispatch_entry s(w2w byte) in
payment_opcode_leaf s byte lower ->dispatch_route(w2w byte)dispatcher=Some(cost,Some p) ->
dispatcher_leaf p=true ->reached frame_dispatch_call s p en ->
evaluate(p,en)=(r,z) ->finish_or_error r ->lower<=clock z ->L en ->L z.
Proof.
intros en Leaf R Check Here Exec Flow Cut Start.
destruct p;try discriminate Check.
- destruct p1;try discriminate Check;destruct p2;try discriminate Check.
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec;rewrite fix_clock_evaluate in Exec.
lazymatch type of Exec with context[evaluate(?q,en)]=>set(call:=q)in * end.
assert(At:reached frame_dispatch_call s call en)by(eapply reached_child;[exact Here|constructor]).
destruct(evaluate(call,en))as[[x|]u]eqn:E in Exec.
+ injection Exec as <- <-;exact(Leaf _ _ _ _ _ R At _ _ E Flow Cut Start).
+ assert(T:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
apply(payment_leaf_frame u z);[|exact(Leaf _ _ _ _ _ R At _ _ E Logic.I T Start)].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(eval u _) in Exec;[destruct(_<=?_)in Exec|];injection Exec as _ <-;reflexivity.
- apply(payment_leaf_frame en z);[|exact Start].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(FLOOKUP _ _),(eval en e);try destruct(andb _ _)in Exec;injection Exec as _ <-;reflexivity.
Qed.

Theorem payment_selected_dispatch s t (byte:word 8) lower:
eval s frame_opcode_fetch=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->
w2n msg+176<=w2n packet ->payment_opcode_leaf s byte lower ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->L s ->L t.
Proof.
intros Fetch M Own Room Leaf Call Time (Reg & ev & rec & Fr & Small & Gap & Stack).
set(en:=dispatch_entry s(w2w byte)).
assert(In:List.In(N.to_nat(w2n byte))opcode_bytes)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in *;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold route_ceiling in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(dispatch_route (w2w byte) dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(dispatch_route_sound _ _ _ R en (eq_refl:has_word en(strlit "op")(w2w byte)))as(_ & Route & _).
pose proof(reached_dispatch_entry frame_dispatch_call s s t _ (proj1 M) (reached_root _ _) Fetch Call)as At.
assert(Here:reached frame_dispatch_call s p en)by exact(selected_opcode_reached _ _ en (w2w byte) eq_refl dispatcher cost _ R At).
destruct(evaluate(dispatcher,en))as[r z]eqn:Run.
assert(Flow:finish_or_error r).
{ destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (w2w byte) k (proj1 M) Fetch Call W)as(y & j & J & [(rv & Ret & _)|(exn & h & Throw & _)]).
- fold en in Ret;rewrite Run in Ret;injection Ret as -> _;exact Logic.I.
- fold en in Throw;rewrite Run in Throw;injection Throw as -> _;reflexivity. }
assert(Cut:lower<=clock z).
{ pose proof(reached_return_time _ _ _ _ At)as T;fold en in T;rewrite Call,Run in T;exact(N.le_trans _ _ _ Time T). }
assert(Start:L en).
{ destruct(payment_stack_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s en eq_refl (conj Reg Stack))as(G0 & S0).
split;[exact G0|exists ev,rec;auto]. }
pose proof(eq_sym Route)as Exec.
apply Bool.andb_true_iff in Check as[Shape _].
destruct(payment_leaf_result s byte lower cost p r z Leaf R Shape Here Exec Flow Cut Start)as(Gz & next & cursor & Record & Low & Fits & Sz).
assert(Transfer:forall y o,evaluate(dispatcher,en)=(o,y) ->finish_or_error o ->G y /\startup_stack y next cursor).
{ intros y o Eq _;rewrite Run in Eq;injection Eq as <- <-;exact(conj Gz Sz). }
destruct(payment_dispatch_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns next cursor s t (w2w byte)
Fetch M Record Low Fits Own Room Transfer Call)as(End & S1).
split;[exact End|exists next,cursor;auto].
Qed.
End Driver.
End Qbfi.

Module QGf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlA Qr8 QmQ QsA Qgu QY QaT Qfm Qbf QbF QcY Qaj QaK QAR Qb1 QbA QQ QaR QiR Qab QaN Qer QJ Qag QtJ Qra QNQ QNY QVB Qbfi Qnh Qqt Qdw QN QaF QbD Qdp.
Import QNy Qm9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Definition payment_other_keys {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j ->suspended_creation x ->preserves_regions x y bs tx msg fence first) /\
(~cleanup_step(dec_clock x)y j ->forall pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
let a:=frame_call_state(before_selection(dec_clock x))pc in
~priced_stack_at a b ->List.In(w2n b)packet_writers ->~read_memory_code a(w2n b) ->
reached driver head frame_dispatch_call a ->
forall u,evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
(~payment_light_writer a(w2n b) ->
banked_buffer_head start y ->
(payment_launch_at a u(w2n b) ->(w2n b=240 \/w2n b=245) ->payment_key_retained a u bs tx msg fence first) /\
(~List.In(w2n b)launch_bytes ->payment_key_stack bs tx msg fence first y))).

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

 
Definition payment_framed_leaf (a:state 64 F) (op:word 8) lower:=
forall wide:word 64->N->Prop,(wide=owns \/payment_light_writer a(w2n op) \/
List.In(w2n op)launch_bytes) ->
(forall p len,owns p len ->wide p len) ->
payment_opcode_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower.

Definition payment_balance_protected (s:state 64 F) lower:=forall a u (op:word 8),
reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
w2n op=71 ->balance_target_owned owns a ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
L a ->preserves_regions a u bs tx msg fence first.

 
Definition payment_writer_reservations (s:state 64 F) lower:=
forall a b (op:word 8),reached driver s frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~priced_stack_at a op ->
List.In(w2n op)packet_writers ->evaluate(frame_dispatch_call,a)=(None,b) ->
lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
(payment_light_writer a(w2n op) \/List.In(w2n op)launch_bytes) ->
preserves_regions a b bs tx msg fence first.

Lemma payment_writer_at_origin (s:state 64 F) lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->balance_target_owned owns s ->
payment_balance_protected s lower ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
List.In(w2n op)packet_writers ->payment_framed_leaf a op lower) ->
payment_writer_reservations s lower.
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch a b op At Fetch No Writer E Time Origin Live Light.
destruct(classic(w2n op=71 /\balance_target_owned owns a))as[(Byte & Identified)|Missing].
{ exact(Balance a b op At Fetch Byte Identified E Time Live). }
destruct(payment_writer_exclusions _ Writer)as(_ & _ & Ar & _).
assert(Info:~read_arithmetic op /\w2n op<>64 /\w2n op<>74).
{ unfold read_arithmetic;cbn in Ar|-*;intuition congruence. }
destruct Info as(NotAr & Hash & Ne).
assert(Operands:forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(unpriced_operands a op ev No Active)as(Enough & Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Blob|[]]];congruence]. }
assert(Different:memory_globals a<>memory_globals s).
{
intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,active_child a ev ->active_child s ev)by(unfold active_child;now rewrite Gl).
pose proof Live as(_ & ev & rec & Fr & Small & Gap & St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold cell_nat,gas_cell;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current & target & Fit & Link & Field & Q).
exists current,target;unfold gas_cell in *;now rewrite Mem. }
pose proof(Dispatch a b op At Fetch No NotAr Hash (or_introl Writer) Missing Operands Different E Time Origin Live Writer)as Leaf.
refine(payment_read_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
exact(payment_selected_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op lower Fetch
(path_mapped _ _ _ _ M At) (Incl packet bytes Owned) Room (Leaf wide (or_intror Light) Incl) E Time Init).
Qed.

Lemma payment_frame_writers (start s:state 64 F) lower (I:state 64 F->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->balance_target_owned owns s ->
payment_balance_protected s lower ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
List.In(w2n op)packet_writers ->payment_framed_leaf a op lower) ->
payment_other_keys start s (lower+1) bs tx msg fence first (fun x=>payment_history L s x /\I x) ->
payment_ready_effects start s (lower+1) bs tx msg fence first (fun x=>payment_history L s x /\I x).
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop & Other).
destruct Lx as(Lx & _).
split;[exact Pop|].
intros NC pc op Pc Fetch a No Writer Bad At b E End.
split;[intro Light|exact(Other NC pc op Pc Fetch No Writer Bad At b E End)].
assert(Time:lower<=clock b)by(rewrite End in Cut;change(lower+1<=clock b)in Cut;lia).
assert(Live:L a)by exact(payment_leaf_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a eq_refl (proj1 Lx)).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(TimeX:lower+1+1<=clock x)by lia.
assert(Origin:payment_origin L s a (lower+1))by(exists x;exact(conj Past(conj On(conj TimeX(conj eq_refl(proj2 Lx)))))).
exact(payment_writer_at_origin s lower M Owned Room EmptyHead TargetHead Balance Dispatch
a b op At Fetch No Writer E Time Origin Live Light).
Qed.
End Driver.

Lemma previous_payment_origin {F}(Live:state 64 F->Prop) s a lower:
payment_origin Live s a (lower+1) ->payment_origin Live s a lower.
Proof.
intros(x & Past & On & Time & Eq & Hist).
exists x;exact(conj Past(conj On(conj (N.le_trans _ _ _ (N.le_add_r _ _) Time)(conj Eq Hist)))).
Qed.
End QGf.

Module QdxY.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw Qjw QY Qa2 QkL QaH QOC QaQ QN Qar QaJ Qad.
Open Scope N_scope.

 
Lemma receipt_creation_rebase {F}(s:state 64 F)bs tx msg fence first owns other_bs other_tx f lo key:
runtime_tables_owning s bs tx msg fence first owns ->
created_key s other_bs other_tx msg f lo key ->
created_key s bs tx msg fence first key.
Proof.
intros (hp & _ & _ & _ & P & _ & _ & _ & Lower & Middle & Upper & End & B & T & _)
(Al & Floor & X & (h & os & fs & ws & H & A & Max & Fit & _ & _ & _ & _ & Bs & Ts & Rest) & Held).
rewrite B in Bs;injection Bs as <-.
rewrite T in Ts;injection Ts as <-.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
split;[exact Al|split;[exact Floor|exists X;split;[|exact Held]]].
exists h,os,fs,ws.
exact(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj B(conj T Rest)))))))))).
Qed.
End QdxY.

Module QaB8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qm9 BBCopy QlA Qr8 QmQ Qgu QaT Qfm Qbf QbF QcY Qaj Qb1 QbA QaR QiR QaN Qer QJ Qra QaLA QNQ QNy QGf Qnh QN QaF.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import Qbxh QdxY QaB7 QaQ Qdl Qc6 QY Qac Qc1 QaK.

Definition payment_creation_keys {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j ->suspended_creation x ->preserves_regions x y bs tx msg fence first) /\
(~cleanup_step(dec_clock x)y j ->forall pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
let a:=frame_call_state(before_selection(dec_clock x))pc in
~priced_stack_at a b ->List.In(w2n b)packet_writers ->~read_memory_code a(w2n b) ->
reached driver head frame_dispatch_call a ->
forall u,evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
banked_buffer_head start y ->
(w2n b=240 \/w2n b=245) ->payment_launch_at a u(w2n b) ->receipt_contract_site a u msg).

Lemma heavy_writer_range {F}(a:state 64 F) v:
List.In v packet_writers ->~payment_light_writer a v ->~List.In v launch_bytes ->
(v=60 \/List.In v log_bytes) /\~copy_ready a.
Proof.
intros In Heavy Outside.
assert(Range:v=60 \/List.In v log_bytes).
{ unfold payment_light_writer in Heavy;unfold packet_writers in In;unfold launch_bytes in Outside.
unfold log_bytes;cbn[List.In]in In,Outside|-*.
repeat destruct In as[Eq|In];try contradiction;subst v;tauto. }
split;[exact Range|intro Ready;apply Heavy;unfold payment_light_writer;tauto].
Qed.

Lemma payment_creation_keys_sound {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop):
(forall y,Live y ->exists owns,runtime_tables_owning y bs tx msg fence first owns) ->
payment_meter_sites start head cut bs tx msg fence first Live ->
payment_creation_keys start head cut bs tx msg fence first Live ->
payment_other_keys start head cut bs tx msg fence first Live.
Proof.
intros Tables Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop & New).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad At u Body End Heavy By.
split.
- intros Launch Create key Trace.
pose proof(New NC pc b Pc Fetch No Writer Bad At u Body End By Create Launch)as Contract.
destruct(Tables y Ly)as(owns & Rt).
assert(Ru:runtime_tables_owning u bs tx msg fence first owns)
by exact(preserve_reservations_frame y u bs tx msg fence first ltac:(rewrite End;reflexivity) owns Rt).
destruct(Trace msg Contract)as(b0 & tx0 & f & lo & K).
exact(receipt_creation_rebase u bs tx msg fence first owns b0 tx0 f lo key Ru K).
- intro Outside;destruct(heavy_writer_range a _ Writer Heavy Outside)as(Range & Fail).
exfalso;apply Fail;exact(proj1(payment_meter_ranges x y j Run W NC
(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch At(or_intror Range)))).
Qed.
End QaB8.

Module QBa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qm9 BBCopy QmQ QY QbpP QcZN QaT Qbf QbF QcY QaK Qa0 Qb1 QbA QaR QJ Qac QmD QaLA QNY QN Qa7 QG QbD QtI.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma payment_dispatch_lexical {F}(s t:state 64 F):
follows_route dispatch_edges frame_iteration s frame_dispatch_call t ->
lreach frame_iteration s frame_dispatch_call t.
Proof.
intros R.
assert(L:lreach frame_iteration s frame_iteration s)by constructor.
do 7 (
let q:=fresh "q" in let u:=fresh "u" in
destruct R as(q & u & D & Edge & R);injection D as <-;
destruct(child_cases _ _ _ _ Edge)as[Step|(f & args & ls & rt & Bad & _)];
[pose proof(lrs _ _ _ _ _ _ L Step)as More;clear L Step Edge;rename More into L|contradiction]).
destruct R as(_ & ->);exact L.
Qed.

Lemma payment_dispatch_ranges {F}(start a x:state 64 F):
code start=guest_table ->reached QG.entry_call start frame_dispatch_call a ->
state_frame a=state_frame x ->payment_meter x ->
copy_ready a /\forall ev,active_child a ev ->store_range_check(memory a)ev=true.
Proof.
intros Code Site Frame Meter.
destruct(recover_route _ _ _ _ start a dispatch_iteration_route Code Site)as(iter & _ & Route).
destruct(dispatch_has_iteration_cells iter a (payment_dispatch_lexical _ _ Route))as(Mem & Gl & Flag).
assert(M:memory a=memory x)by exact(f_equal (@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal (@globals 64 _)Frame).
assert(Run:forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit x ev rec=1).
{ unfold runnable_bit,cell_nat,gas_cell;rewrite <-M,<-G,Mem,Gl;exact Flag. }
destruct(payment_ready_from_meter x a Meter Frame Run)as(C & S & _).
exact(conj C S).
Qed.

Definition payment_meter_origin {F}(head:state 64 F) lower (Live:state 64 F->Prop):=
forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
lower+1<=clock x ->live_history Live head x ->
forall a(op:word 8),state_frame a=state_frame x ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(List.In(w2n op)packet_ranges \/w2n op=60 \/List.In(w2n op)log_bytes) ->payment_meter x.

Lemma payment_origin_sites {F}(start head:state 64 F) lower bs tx msg fence first Live:
payment_meter_origin head lower Live ->
payment_meter_sites start head (lower+1) bs tx msg fence first (payment_history Live head).
Proof.
intros Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc op Pc Fetch Site Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Meter x Past On ltac:(lia) (proj2 Lx) (frame_call_state(before_selection(dec_clock x))pc) op eq_refl Site Fetch Range).
Qed.
End QBa.

Module Qb6c.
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
Import BBCall QaEY BBCopy QQI Qgu Qayl QaAM Qdm QaT Qfm Qbf QbF QcY Qaj Qdl Qcq QO8 Qb1 QbA QaR QcQ QiR Qai QaN Qb55 QJ QbJi QN Qv7 QG QaF Qay.
Import Qbxh.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition creation_open_publications(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,launch_success_at a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,launch_success_cc a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,launch_success_call a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,launch_success_create a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
guest_arenas(dec_clock x) ->List.In(w2n op)[240;245] ->
forall ev rec tail root stack,current_chain x ev rec tail ->executing_stack_state a ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer a ev ->
forall z,reached_creation a z ev rec (w2n op) ->u=set_locals(locals a)z ->
returned_start a u ev rec ->returned_creation_open a u ev rec ->child_publication start a a u ev rec tail lower /\creation_address a u.

Theorem open_creation_handlers input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
creation_open_publications start lower ->creation_tail_publications start lower.
Proof.
intros D start U P Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
intros z Hit Exit Start.
exact(Use z Hit Exit Start(returned_open input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)).
Qed.
End Qb6c.

Module Qa7h.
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
Import BBCall QaEY BBCopy QQI Qbn0 QbSz Qgu Qb6c Qayl QbYG QaAM Qdm QaT Qfm Qbf QbF QcY Qaj Qdl Qcq Qak Qom Qb1 QbA QQ QaR QcQ QiR Qab Qai QaN Qb55 QNC QJ Qtr QbS6 QbJi QN Qv7 QG QaF Qay.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Theorem buffer_creation_handlers input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
creation_open_publications start lower.
Proof.
intros D start U P.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
intros z Hit Exit Start Open.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as Ma.
pose proof(resume_creation a u ev rec Ma Fr Gap Open)as Resume.
destruct(creation_publication_layout false None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)
as(_ & _ & Capture & Obs & (caller & V & Q & Fits & Fields) & Address & child & cr & msg & Act & C & Fc & G & L & Link & B).
split;[|exact Address].
refine(conj Obs(conj (popped_bank caller u ev rec tail root stack Nest (proj1(proj1 Q)) Fits (fun i InSlot=>Fields i ltac:(cbn in InSlot;intuition lia)))(conj Capture _))).
exists child,cr,(n2w 2),msg.
assert(NZ:(n2w 2:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link B))))))).
Qed.
End Qa7h.

Module Qb6d.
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
Import QbS5 QcEp QcpR Qa2a Qbfh QwW.
Import QceY.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qtm Qaw1 QJu QjA Qmi QKd QaH Qc5 QoK QaR Qb1 QbA QbF Qbf Qgu QaN QaF QcY Qv7 Qfm BBCopy Qaj QiR Qdm Qaq.
Import ListNotations.


Import QQ2 QazY Qal7 Qao8 Qeq Qrd.

Import QaBc.

Import Qj2 BBCall QaEY QnG BBCopy QQI QkP Qb0 Qgu QzC Qn5 QaAM QAv QaT Qfm Qbf QbF QcY Qaj QgO Qavi Qb1 Qdg QbA QaR QiR Qoq Qai QaN Qoc Qjg Qjy QhA QAA Qly QeB QAW QCi Qv7 QG QaF Qzo Qpc QYJ QyZ Qqx QbtH Qm7 QM0 QTd Qay.
Import Qab QQ Qak QN QJ Qbjl QaSQ QaAL Qac Qdm Qaq.
Import Qs7 Qvf.
Import QbJf QaRS.
Import Qm9 Qcq QUE QO8 Qdl QcQ Qom Qav QHs Qtr QceW QcP.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem publish_quiet_complete input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
active_lookup_handles start lower ->bb_aw_head start lower ->paid_publications start lower ->published_launches start lower.
Proof.
intros D start U P B AWH Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(w2n op=244 \/w2n op=250))as[Lop|NLop].
2:{ refine(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ ev rec tail root stack Chain Ex Nest Pb).
unfold launch_bytes in I;cbn[List.In]in I|-*;intuition congruence. }
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM & Links & W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop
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
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call a(function_body f0)e ->
reached QG.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w(w2n op))) ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\launch_fn op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':state_frame e=state_frame(dispatch_entry a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(inner_dispatch_read input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(early_handler_room input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0 (Ix0 & Fits0) En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(warm_inv_fits _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0
(conj(proj1 Ix0)(proj1(proj2 Ix0))) En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(early_handler_warm a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
destruct(dispatch_room_success start a u ev rec(w2n op)Lop(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena WWcb WRcb Body)
as[Ok|(z & (en & mid & Reach & ReturnG & Quiet & Origin & Operand & Live & Fits & End) & Exit)].
- left;exact Ok.
- right.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(generic_publication_kind (w2n op) input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest
(proj1(proj1 Live))(proj2 Live) Fits
(proj2(proj1 Live))(or_introl Quiet) ReturnG (N.le_trans _ _ _ Low Time)
ltac:(rewrite Exit;exact End) ltac:(intuition congruence) Ex (fun _=>conj Quiet(conj Origin Operand)) ltac:(intro Contra;contradiction)).
Qed.
End Qb6d.

Module QbbV.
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
Import SourceSemantics Parameters.
Import QaX6 Qtm Qaw1 Qom QiD Qak QG.
Import Qvf QbR4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst guest_table.

Theorem destruct_target_dispatch input ctxt s0 k s t ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
destruct_fields s ev rec ->placed_frame_buffer s ev ->gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros D start U P Site Fetch Run Time
(root & stack & tail & l & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & B & Loc & Init & Journal & Log & Apart) Pb.
pose proof(proj1 Init)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k s D Site)as(block & Hb & Floor).
rewrite Bs in Hb;injection Hb as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
pose proof(readable_destruct_read_words input ctxt s0 k frame_dispatch_call s s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms (reached_root _ _) Fetch B Loc Floor Order Cut Init Journal)as Read.
refine(proj1(proj2(Read _ Run))).
clear Read.
rename Site into Sys,Ms into Mlocal,M into BootMap,Cut into Time0.
pose proof(reached_root frame_dispatch_call s)as Site.
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Watch.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[|lia].
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Name as[<-|[<-|[]]].
- pose proof(readable_emit_branch_covered input ctxt s0 k frame_dispatch_call s h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P Mlocal Site Fetch Eq B Loc Floor Order Time0 Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
exact(upper_emit_call input ctxt s0 k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Packet Header
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call p Above).
- destruct(indexed_readable_destruct_deletion_input input ctxt s0 k frame_dispatch_call s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Mlocal Site Fetch B Loc Order Floor Time0 Init Journal Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt s0 k frame_dispatch_call s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P Mlocal Site Fetch E B Loc Floor Order Time0 Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp2 & _ & _ & _ & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ Mlocal Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ Mlocal Site)as Ms.
destruct(deletion_call_records s h x z ev rec tail bs tx msg fence first hp2 site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
Qed.
End QbbV.

Module QbbW.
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
Import Qmi Qpu QaK Q1M QgM QjA QxZ.
Import Qdm QWp QaT Qaq Qcq Qak Qtm Qaw1 QSa QMV Qom Qbxi QQ QcP QbO Qab Qai QJ Qaa QN Q0F QEg QG.
Import QadO QVA Qh3 QY Qac.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Theorem account_target_dispatch input ctxt s0 k lower (a u:S) ev rec op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->(op=49 \/op=63 \/op=59) ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
account_head a ev rec ->gas_cell u ev 112=gas_cell a ev 112.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & L & LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op simple_ops)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(target_slot a ev rec Fr Gap St)as(_ & Hand & _).
pose proof(executing_stack_floor a ev rec St)as Floor0.
refine(simple_target_cell frame_dispatch_call a a u ev rec op _ Byte (reached_root _ _) Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(light_bal_inv_frame h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t /\gas_cell t ev 112=gas_cell h ev 112).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct Which as[->|[->| ->]].
- exact(account_tail_light input ctxt s0 k _ bal_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape (proj1 account_tails_checked) Site Bh U P Body Good ltac:(lia)).
- exact(account_tail_light input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape (proj2 account_tails_checked) Site Bh U P Body Good ltac:(lia)).
- pose proof(proj1(proj2 L))as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Root)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct & Cc & Ka & Kc).
exact(ext_tail_light input ctxt s0 k _ size_charge size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D
op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia)). }
destruct Final as(((Stack & Obs) & Buf) & Slot).
destruct(target_slot t ev rec Fr Gap Stack)as(_ & _ & Cells).
unfold gas_cell in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
now rewrite <-Slot.
Qed.
End QbbW.

Module QUl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi Qao8 QsF BBCopy Qgu QAz QAv QaHc QiD Qdm QaT Qfm Qbf QbF Qaq QcY Qaj QaK Qcq Qak QaO Qeq QSa Qayk Qvf QaSQ QaX9 QaMa QaRS Qavi Qb1 QbA QQ QaR QiR Qab Qai QaN QJ Qnh QN QaFY Qv7 QG QaF QvH QIQ Qqx Qay.
Import Qm9 QbbV QadO Qaq2 QbbW QY Qom.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma payment_light_targets input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->
forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
payment_light_writer a(w2n op) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->qbb a ev rec u /\
(~List.In(w2n op)log_bytes ->gas_cell u ev 112=gas_cell a ev 112).
Proof.
intros D start U P Warm (Self & Log & Destr & Transient & Storage & Writes & Core)
head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
intros ev rec Ex Pb Fr Gap Arena.
assert(Keep:(qbb a ev rec u /\gas_cell u ev 112=gas_cell a ev 112) ->
qbb a ev rec u /\(~List.In(w2n b)log_bytes ->gas_cell u ev 112=gas_cell a ev 112))
by(intros (Q & Ptr);split;[exact Q|intros;exact Ptr]).
destruct Light as[E|[E|[E|[E|[E|[Acc|[E|[(E & Buf)|(I & Buf)]]]]]]]].
- destruct(Self head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)
as(bs0 & pl & rows & n & bo & arr & tx0 & lg & builder & msg0 & fence0 & first0 & Ix & T).
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(proj1(selfbalance_target input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fetch Body Time Ex Fr Gap Ix T)). }
exact(selfbalance_light input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fetch Body Time Ex Pb Fr Gap Ix T).
- pose proof(Destr head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Fields.
unfold w2w in Fetch;rewrite E in Fetch.
split;[exact(light_destruct_dispatch input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb)|].
intros _;exact(destruct_target_dispatch input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb).
- pose proof(Transient head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Tab.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(transient_target input ctxt s0 k a u ev rec D Site Fetch Body Ex Fr Gap
(transient_table_bounds input ctxt s0 k a ev rec D Site Tab)). }
exact(transient_initialized input ctxt s0 k a u ev rec D Site Fetch Body Ex Pb Fr Gap
(transient_table_bounds input ctxt s0 k a ev rec D Site Tab)).
- pose proof(Storage head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Head.
pose proof(dispatch_cache_of_head input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Fr Head)as Cache.
pose proof(dispatch_cache_frames input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Cache)as Frames.
destruct Head as(bs0 & pl & rows & n & bo & arr & tx0 & lg & builder & msg0 & fence0 & first0 & aa & ak & Linked & _).
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(storage_load_target input ctxt s0 k a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 aa ak
D Site Fetch Body Ex Pb Fr Gap Linked Frames).
- assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW)
as(e & r & aa & ak & _ & _ & _ & (Act & _) & L).
pose proof Ex as((Act2 & _) & _).
unfold active_child in Act,Act2;rewrite Act2 in Act;injection Act as <-.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Cells.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(store_initialized_target input ctxt s0 k a u ev rec lower D Site Fetch Body Time Ex Pb Fr Gap
(store_sites_warm input ctxt s0 k a ev rec lower bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 aa ak D Site Ex Fr L Cells)).
- pose proof(account_dispatch_ready _ _ _ Warm (lookup_account_part _ _ _ Core) Acc
head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap)as AccHead.
split.
2:{ intros _;exact(account_target_dispatch input ctxt s0 k lower a u ev rec (w2n b) D U P Site
ltac:(tauto) Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(light_account_dispatch input ctxt s0 k lower a u ev rec (w2n b) D U P Site Acc Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(extended_dispatch_ready [60;59] _ _ 59 Warm Core (or_intror(or_introl eq_refl))
head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(account_target_dispatch input ctxt s0 k lower a u ev rec 59 D U P Site
(or_intror(or_intror eq_refl)) Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(light_size_dispatch input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(extended_dispatch_ready [60;59] _ _ 60 Warm Core (or_introl eq_refl)
head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(light_copy_dispatch_target input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap Buf AccHead).
- destruct(Log _ I head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap Buf)as(l & Logs).
assert(Range:160<=w2n b<=164)by(destruct I as[H|[H|[H|[H|[H|[]]]]]];lia).
split;[|intros No;contradiction].
exact(light_log_dispatch _ a u ev rec l (w2n b) M Site Range Fetch (path_mapped _ _ _ _ M Site)
Fr Gap Ex Logs Pb Arena Buf Body).
Qed.

Lemma payment_light_watch input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->
forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
payment_light_writer a(w2n op) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->bank_words a u ev rec /\placed_frame_buffer u ev.
Proof.
intros D start U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena.
exact(proj1(payment_light_targets input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena)).
Qed.
End QUl.

Module QRW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qyz QsF BBCopy QJ3 Qa7h Qb6c Qayl Qav Qdm QaT Qbf QbF QYI QcY Qak Qeq QQ QaR QcQ QiR QsZ QbJg Qai Qdv Qb6d Qaf Qan QJ Qra QaH8 QNQ Qnh QUl Qaa QN QtQ QG QIQ Qqx QUE QZk QTd Qay.
Import QNy Qdl.
Import Qom QO8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Lemma payment_launches input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->extended_lookup_core [60;59] start lower ->
selected_transfer_targets start lower ->all_creation103 start lower ->published_launches start lower.
Proof.
intros D start U P Head Core Paid Cr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(lookup_call_part _ _ (lookup_account_part _ _ _ Core))as Calls.
exact(publish_quiet_complete input ctxt s0 k lower D U P (priced_handles _ _ (core_handles _ _ Calls)) Head
(publish_paid_calls input ctxt s0 k lower D U P Calls Head (selected_transfer_legacy _ _ Paid)
(selected_transfer_funds _ _ M Paid)
(publish_creation_handlers input ctxt s0 k lower D U P Head Cr
(open_creation_handlers input ctxt s0 k lower D U P
(buffer_creation_handlers input ctxt s0 k lower D U P))))).
Qed.

Import Qm9 Qfm Qb1 Qv7 QbA QaF QaN QiR Qaj Qcq Qaq Qgu.

Definition payment_rejected (start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
guest_arenas(dec_clock x) ->List.In(w2n op)launch_bytes ->~payment_launch_at a u(w2n op) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.

Lemma payment_ready_reduce input ctxt s0 k head lower bs tx msg fence first Live:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->bb_aw_head start lower ->payment_light_sites start lower ->
published_launches start lower ->bb_disp_res4 start lower /\payment_rejected start lower ->payment_ready_effects start head lower bs tx msg fence first Live ->
payment_writer_effects start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Warm Sites Launch (Dispatch & Reject) Effects x y j Past On Run Next CutL CutR Cut W Bank Keys.
destruct(Effects x y j Past On Run Next CutL CutR Cut W Bank Keys)as(Pop & Disp).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad Here u Body End.
destruct(Disp NC pc b Pc Fetch No Writer Bad Here u Body End)as(Pass & Other).
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[I _];contradiction).
pose proof(reached_trans _ _ _ _ _ _ At Here)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Arena:guest_arenas a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl
(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))ltac:(lia)). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:fp_floor(w2n fp)(globals(frame_call_state(before_selection(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached frame_dispatch_call(frame_call_state(before_selection(dec_clock x))pc)p s ->
calls_here p(strlit "frame_mem_alloc")args ->lower<=clock s ->guest_arenas s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(alloc_arenas start s p lower M(declaration_base _ _ _ D)U P Al(Qaa.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(dispatch_fp_mono _ u(w2n fp)lower None(path_code _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
pose proof(Dispatch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch P2 Arena)as By.
split;[exact By|].
destruct(classic(payment_light_writer a(w2n b)))as[Light|Heavy];[specialize(Pass(or_introl Light))|].
2:{ destruct(Other Heavy By)as(New & Outside).
destruct(classic(List.In(w2n b)launch_bytes))as[I|Not];[|exact(Outside Not)].
specialize(Pass(or_intror I)).
pose proof Bank as(ev & rec & tail & root & stack & L & Nest & Spill & _ & _ & Buf & _).
pose proof(proj1 L)as(E & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
assert(Step:Qom.qbb a ev rec u \/QO8.child_publication start a a u ev rec tail lower /\
payment_new_key a u bs tx msg fence first).
{ destruct(classic(payment_launch_at a u(w2n b)))as[Success|Not].
2:{ left;destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena
I Not ev rec(executing_stack_data x a ev rec eq_refl L)Buf Fr Gap). }
specialize(New Success);destruct Success as(_ & L44 & L42 & L41 & LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x))).
{ intros([Q|Q] & C);[|exact(NCp(conj Q C))].
apply Heavy;unfold payment_light_writer;do 7 right;left;exact(conj (eq_sym Q) C). }
pose proof(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch
L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain (executing_stack_data x a ev rec eq_refl L) Nest Buf)as Pub.
destruct Pub as[Keep|(Published & Kind)];[now left|right;split;[exact Published|]].
intros parent top fs child fresh m Ca Cu Link.
pose proof Link as(_ & _ & Tag & _).
destruct(proj1(Kind fresh (proj1(proj2 Cu))) Tag)as(Create & Address).
exact(payment_traced_key a u bs tx msg fence first Address (New Create)
parent top fs child fresh m Ca Cu Link). }
rewrite End;refine(payment_key_frame u (leave_dispatch(dec_clock x)u pc) bs tx msg fence first eq_refl _).
exact(payment_publication_stack start a u lower bs tx msg fence first ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest Step Pass
(payment_key_frame x a bs tx msg fence first eq_refl Keys)). }
pose proof(payment_light_watch input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light)as Watch.
subst y.
destruct Bank as(ev & rec & tail & root & stack & L & Nest & Spill & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl L)as Entry.
destruct(Watch ev rec Entry Buf Fr Gap Arena)as((Out & Obs) & _).
pose proof(proj1 Out)as(Et & Ct & _);pose proof(proj1 Entry)as(E & Cur & _).
refine(payment_key_frame u (leave_dispatch(dec_clock x)u pc) bs tx msg fence first eq_refl _).
exact(payment_key_local bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest Et Ct Obs Pass
(payment_key_frame x a bs tx msg fence first eq_refl Keys)).
Qed.
End QRW.

Module QMx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QY Qdl Qra Qq1 Qjw QbD Qc6.
Open Scope N_scope.
Definition receipt_readable_target {F} bs tx msg fence first (s:state 64 F) ev :=
exists pm addr,gas_cell s ev 112=panSem.Word pm /\gas_cell s pm 32=panSem.Word addr /\
(separated_block_account_key bs addr \/created_key s bs tx msg fence first addr) /\
(pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).

 
Definition saved_target {F}(s:state 64 F) ev rec tail :=
(gas_cell s rec 16=panSem.Word(n2w 2) /\gas_cell s ev 112=gas_cell s rec 40) \/
exists (p:word 64) r m pm,List.In(p,r)tail /\gas_cell s r 16=panSem.Word(n2w 2) /\
gas_cell s r 40=panSem.Word m /\gas_cell s ev 112=panSem.Word pm /\
w2n ev+280<=w2n(pm+n2w 32)%w /\gas_cell s pm 32=gas_cell s m 32.

Lemma saved_target_readable {F}(s:state 64 F) bs tx msg fence first ev rec tail:
current_chain s ev rec tail ->payment_key_stack bs tx msg fence first s ->
saved_target s ev rec tail ->receipt_readable_target bs tx msg fence first s ev.
Proof.
intros C Keys [ (Tag & Pointer) | (p & r & m & pm & I & Tag & Slot & Pointer & Gap & Same) ].
- assert(M:exists m,gas_cell s rec 40=panSem.Word m).
{ destruct C as(_ & _ & Chain).
inversion Chain as[? ? Root|? ? parent prev kind m rest NZ Link More];subst.
- rewrite Root in Tag;discriminate Tag.
- exists m;exact(proj2(proj2(proj2 Link))). }
destruct M as(m & Slot).
destruct(Keys ev rec tail C ev rec (or_introl eq_refl) Tag m Slot)as(key & Addr & Gap & K).
exists m,key;exact(conj(eq_trans Pointer Slot)(conj Addr(conj(or_intror K)(or_intror Gap)))).
- destruct(Keys ev rec tail C p r (or_intror I) Tag m Slot)as(key & Addr & _ & K).
exists pm,key;exact(conj Pointer(conj(eq_trans Same Addr)(conj(or_intror K)(or_intror Gap)))).
Qed.
End QMx.

Module QcZO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qee Qdm Qrb QIY Qx9 QFY QaT QZ Qaq Qa4 Qqn QbC QQ QbO QaN Qag QVA QjC QN QaF Qqd QJ0 QDb Qjt.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Import SourceSemantics.

Definition slot_state {F}(origin x:state 64 F) ev rec:=executing_stack_state x ev rec /\gas_cell x ev 112=gas_cell origin ev 112.
Lemma slot_state_data {F}(origin x y:state 64 F)ev rec:
memory_globals y=memory_globals x ->slot_state origin x ev rec ->slot_state origin y ev rec.
Proof.
intros D (S & K);split;[exact(executing_stack_data x y ev rec D S)|].
unfold gas_cell;rewrite(f_equal fst D:memory y=memory x);exact K.
Qed.

Lemma target_dispatch_run {F}(s t:state 64 F) ev rec op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->slot_state s z ev rec) ->
gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros Fetch M Fr Gap St Call Action.
destruct(target_slot s ev rec Fr Gap St)as(Cls & Hand & Live).
set(a:=(ev+n2w 112)%w)in *;unfold gas_cell;fold a.
set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.

Lemma target_positions {F}(s t:state 64 F)ev rec i j sp rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->executing_stack_state s ev rec ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
executing_stack_state t ev rec /\gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros M Fr Gap I J Height Li Lj Live Run.
split;[exact(proj1(swap_positions_executing s t ev rec i j sp rv M Fr Gap I J Height Li Lj Live Run))|].
destruct Live as((Ev & R & Empty & Placed) & Bank & Record).
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fp & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct(swap_positions_memory s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
assert(Flds:forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off).
{ intros off Bound;apply Keep;right;rewrite frame_slot_offset by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
apply Flds;lia.
Qed.
Theorem target_swap_body {F} b(s t:state 64 F)ev rec r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
executing_stack_state t ev rec /\gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>executing_stack_state x ev rec /\gas_cell x ev 112=gas_cell s ev 112).
refine(swap_dispatch_invariant ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D (S & K);split;[exact(executing_stack_data x y ev rec D S)|].
unfold gas_cell;rewrite(f_equal fst D:memory y=memory x);exact K.
- intros x (S & _);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx (S & Words) E Good.
destruct S as(St & Bk & R);split;[exact(executing_stack_phrase stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
(destruct(target_slot x ev rec Fx Gap (conj St(conj Bk R)))as(Cls & _ & _ & Apart & _);
exact(eq_trans(stack_phrase_kept stmt x y ev rec fuel rr _ Checked Mx Fx Gap (conj St(conj Bk R)) Apart Cls E Good) Words)).
- intros x y i j sp rv Mx Fx I J H Li Lj (S & W) E.
destruct(target_positions x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy & K).
exact(conj Sy(eq_trans K W)).
- exact(conj Live eq_refl).
Qed.

Lemma target_positioned_call {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
w2n rec+104<=w2n ev ->mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
slot_state origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
slot_state origin t ev rec.
Proof.
intros Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(slot_state_data origin u (set_locals(locals s)u) ev rec eq_refl).
destruct Live as(L & W).
destruct(target_positions en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N & K).
exact(conj N(eq_trans K W)).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

Theorem target_extended_swap {F} exchange(s t:state 64 F) ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->slot_state s z ev rec).
{ intros z r Run Good;destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>slot_state s x ev rec) r Route Look eq_refl M
(fun x y=>slot_state_data s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:slot_state s entry ev rec)by(exact(conj Live eq_refl)).
destruct exchange;
[refine(op_exchange_preserves ev rec (fun x=>slot_state s x ev rec) _ _ _ _ entry u out M Fr S Body Flow)|
refine(op_swapn_preserves ev rec (fun x=>slot_state s x ev rec) _ _ _ _ entry u out M Fr S Body Flow)];
first [exact(fun x (w:slot_state s x ev rec)=>proj1(proj1 w))
|exact(fun x y=>slot_state_data s x y ev rec)
|exact(fun x y a b i j sp r=>target_positioned_call s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx ((St & Bk & R) & W) E Fw;split;
[exact(executing_stack_phrase stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:(destruct(target_slot x ev rec Fx Gap (conj St(conj Bk R)))as(Cls & _ & _ & Apart & _);
exact(eq_trans(stack_phrase_kept stmt x y ev rec fuel rr _ Checked Mx Fx Gap (conj St(conj Bk R)) Apart Cls E Fw) W)). }
exact(target_dispatch_run s t ev rec _ Fetch M Fr Gap Live Call Action).
Qed.

Theorem target_swap {F}(s t:state 64 F)ev rec b:
144<=b<=159 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros Range Fetch M Fr Gap Live Call.
apply(target_dispatch_run s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(target_swap_body b (dispatch_entry s(n2w b)) z ev rec r Range eq_refl M Fr Gap Live Run Good).
Qed.
End QcZO.

Module QdxZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT Qah QU QTi QSW Qh3 Qdm Qrb QaT QZ Qaq QEi QEc Qj6 QCm QDC QQF Qa4 Qa1 QbC QQ Qa9 QbO QFg Qag QVA QcZO QN Qqd Qae.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Theorem target_push_suffix {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
executing_stack_state s ev rec ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
slot_state s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:executing_stack_state u ev rec).
{ apply(executing_stack_high_data s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n heap_limit)with scratchStart in Fit;lia]. }
assert(Flow:launch_flow r)by(destruct r;exact Good ||exact Logic.I).
destruct(target_slot u ev rec Fr Gap Lu)as(Cls & _ & _ & Apart & _).
pose proof(stack_phrase_kept immediate_push_end u z ev rec 2 r _ immediate_tail_checked Mu Fr Gap Lu Apart Cls Tail Flow)as Cells.
split.
- exact(proj1(executing_immediate_suffix s t ev rec hp nbytes r M Fr Low Gap Hp Hi Arg Size Live Run Good)).
- unfold gas_cell;rewrite(f_equal fst (eq_trans End Last):memory t=memory z), Cells.
rewrite Outside;[now rewrite Mem|right];change(w2n heap_limit)with scratchStart in Fit.
destruct Fr as(_ & HiEv & _);change(w2n ev+280<=2965299200)in HiEv.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma target_push_body {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
executing_stack_state s ev rec ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->slot_state s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size (Stack & Bank & Packet) Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
destruct(target_slot s ev rec Fr Gap (conj Stack(conj Bank Packet)))as(Cls & _ & _ & Apart & _).
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;split.
+ exact(executing_stack_phrase (push_charge nbytes) s u ev rec 1 _ (push_charge_checked nbytes) M Fr Stack Bank Packet E Good).
+ exact(stack_phrase_kept _ s u ev rec 1 _ _ (push_charge_checked nbytes) M Fr Gap (conj Stack(conj Bank Packet)) Apart Cls E Good).
- pose proof(executing_stack_phrase (push_charge nbytes) s u ev rec 1 _ (push_charge_checked nbytes) M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(stack_phrase_kept _ s u ev rec 1 _ _ (push_charge_checked nbytes) M Fr Gap (conj Stack(conj Bank Packet)) Apart Cls E Logic.I)as Before.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
destruct(target_push_suffix u t ev rec hp nbytes r (mapped_preserved _ _ _ _ E M) Fr Low Gap (eq_trans Ptr Hp) Hi A Size Lu Run Good)as(Next & After);split;[exact Next|].
exact(eq_trans After Before).
Qed.
Theorem target_push_dispatch {F} b (s t:state 64 F)ev rec hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
slot_state s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
unfold routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:has_word en(strlit "nbytes")(n2w(b-95)))by(unfold has_word,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(function_body guestFn_op_push,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(push_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(push_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
destruct(target_push_body en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next & Keep).
split;[exact(executing_stack_data u t ev rec End Next)|unfold gas_cell;rewrite(f_equal fst End:memory t=memory u);exact Keep].
Qed.

Theorem target_push {F}(s t:state 64 F)ev rec hp b:
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros Range Fetch M Fr Low Gap Hp Hi Live Call.
apply(target_dispatch_run s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(target_push_dispatch b (dispatch_entry s(n2w b)) z ev rec hp r Range eq_refl M Fr Low Gap Hp Hi Live Run Good).
Qed.
End QdxZ.

Module QaEv.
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
Import QFZ QI1 QY QfD QiD Qiy QaT QZ QaK QLw Qqn Qlo QQ QcQ QbO QuD Qer QJ QN QG Qqd QpN.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.



Import Qdm Qrb Qaq Qbf QaN QaF Qee Qjt Qac QcY Qea QdZ Qa4.

Import QVA QdxZ QcZO QMj Qae Qcnh Q2u Qh3 QrS.
Local Opaque opcode_effect_check stack_effect.

Theorem priced_target input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail (op:word 8) hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->executing_stack_state a ev rec ->
FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(frame_dispatch_call,a)=(None,out) ->
bank_words a out ev rec /\gas_cell out ev 112=gas_cell a ev 112.
Proof.
intros D start Site Price Fetch M N Sx Hp Hi Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
assert(B:extended_bank_byte(w2n op)=true ->bank_words a out ev rec)
by(intro Test;exact(extended_bank_byte_frame a out ev rec hp _ Test Fetch M Fe Low Gap Hp Hi Sx Call)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[Jump|[ex E]]]]]]|Short].
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check|].
exact(target_checked_dispatch a out ev rec _ _ Check Fetch M Fe Gap Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push|].
exact(target_push a out ev rec hp _ Push Fetch M Fe Low Gap Hp Hi Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap|].
exact(target_swap a out ev rec _ Swap Fetch M Fe Gap Sx Call).
- exact(target_load_dispatch input ctxt s0 k a out root stack ev rec tail op D Site (or_introl LoadOp) Fetch M N Sx Call).
- exact(target_load_dispatch input ctxt s0 k a out root stack ev rec tail op D Site (or_intror Jump) Fetch M N Sx Call).
- split;[apply B;rewrite E;destruct ex;reflexivity|].
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite E in Fetch.
exact(target_extended_swap ex a out ev rec Fetch M Fe Gap Sx Call).
- split;[|exact(proj1(proj2(short_target_words a out ev rec op Short Fetch M Fe Gap Sx Call)))].
destruct Short as[E|(other & Active & Test)].
+ exact(early_bank a out ev rec op E Fetch M Fe Gap Sx Call).
+ unfold active_child in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as <-.
exact(short_operand_dispatch_bank a out ev rec op M Fe Gap Sx Test Fetch Call).
Qed.
End QaEv.

Module QaFZ.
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
Import QbI QcT Qam Qjw QaQ QOC Qbh Qar QVG Qad.
Open Scope N_scope.

Lemma owned_address_words (owns:word 64->N->Prop) key:
aligned 3 key ->owned_query 20 owns key ->
forall j,j=0 \/j=8 \/j=16 ->
exists b n,owns b n /\w2n b<=w2n key+j /\w2n key+j+8<=w2n b+n.
Proof.
intros Al (Size & Cover) j J.
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
assert(Small:j<20)by lia.
destruct(Cover _ (ex_intro _ j(conj Small eq_refl)))as(b & n & O & Fit).
unfold contained_word in Fit;rewrite(query_cell_address key 20 j Size Small)in Fit.
exists b,n;split;[exact O|lia].
Qed.

 
Lemma owned_created_key {F}(s:state 64 F)bs tx msg fence first owns key:
runtime_tables_owning s bs tx msg fence first owns ->
aligned 3 key ->w2n msg+176<=w2n key ->owned_query 20 owns key ->
created_key s bs tx msg fence first key.
Proof.
intros R Al Floor Cover.
destruct(owned_address_words owns key Al Cover 0 (or_introl eq_refl))as(b0 & n0 & O0 & L0 & H0).
destruct(owned_address_words owns key Al Cover 8 (or_intror(or_introl eq_refl)))as(b1 & n1 & O1 & L1 & H1).
destruct(owned_address_words owns key Al Cover 16 (or_intror(or_intror eq_refl)))as(b2 & n2 & O2 & L2 & H2).
split;[exact Al|split;[exact Floor|]].
exists(fun b len=>owns b len \/b=key /\len=24);split;[|right;auto].
apply(runtime_tables_extend s bs tx msg fence first owns (fun b len=>b=key /\len=24) R).
- intros hp old fresh warm P Bl Tx Wa G r I b n c k (-> & ->) Seg.
destruct(proj1 G r I)as((Base & _ & Wide & Contents) & Away).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide c k Seg)as(_ & Size & _).
pose proof(Away b0 n0 c k O0 Seg)as A0.
pose proof(Away b1 n1 c k O1 Seg)as A1.
pose proof(Away b2 n2 c k O2 Seg)as A2.
clear -A0 A1 A2 L0 L1 L2 H0 H1 H2 Size;unfold segment_apart in *;lia.
- intros b len (-> & ->).
destruct R as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds b0 n0 O0)as(B & _).
pose proof(Bounds b2 n2 O2)as(_ & _ & T).
split;[lia|split;[reflexivity|intros hp P]].
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;lia.
Qed.
End QaFZ.

Module Qqa.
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
Import QaFZ QMx QcT QaQ Qq1 QY Qaq QZ.
Open Scope N_scope.

Definition receipt_root_query {F}(head:state 64 F) msg owns:=
forall key,gas_cell head msg 32=panSem.Word key ->owned_query 20 owns key.

 
Definition receipt_target_origin {F}(head x:state 64 F) bs msg ev:=
exists pm key,gas_cell x ev 112=panSem.Word pm /\gas_cell x pm 32=panSem.Word key /\
(pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w) /\
(separated_block_account_key bs key \/
gas_cell head msg 32=panSem.Word key /\aligned 3 key /\w2n msg+176<=w2n key).

Lemma receipt_origin_readable {F}(head x:state 64 F)bs tx msg fence first ev owns:
receipt_root_query head msg owns ->
runtime_tables_owning x bs tx msg fence first owns ->
receipt_target_origin head x bs msg ev ->
receipt_readable_target bs tx msg fence first x ev.
Proof.
intros Root R (pm & key & Link & Field & Place & Origin).
exists pm,key;refine(conj Link(conj Field(conj _ Place))).
destruct Origin as[Sep|(At & Al & Low)];[now left|right].
exact(owned_created_key x bs tx msg fence first owns key R Al Low (Root key At)).
Qed.

Lemma receipt_masked_origin {F}(head x:state 64 F)bs msg ev pm parent:
frame_record parent ->
gas_cell x ev 112=panSem.Word pm ->
gas_cell x pm 32=panSem.Word(parent+n2w 240)%w ->
w2n ev+280<=w2n(pm+n2w 32)%w ->
receipt_target_origin head x bs msg ev.
Proof.
intros(Low & High & _) Link Key Upper.
exists pm,(parent+n2w 240)%w;refine(conj Link(conj Key(conj(or_intror Upper)(or_introl _)))).
right;change(w2n parent+280<=2965299200)in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(2952790016<=w2n parent)in Low.
change(2952790016<=w2n parent+240 /\w2n parent+240+20<=18446744073709551616);lia.
Qed.
End Qqa.

Module Qacn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QaQS QY QhB QiZ QZ QcQ Qra QMx Qqa Qks Ql7.
Open Scope N_scope.
Local Opaque evaluate.

Section Frames.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).

 
Definition target_frames (s:S) (frames:list(word 64*word 64)) :=
forall prefix p r rest,frames=List.app prefix ((p,r)::rest) ->
receipt_target_origin head s bs msg p \/ saved_target s p r rest.

Lemma target_frames_cons s p r rest:
target_frames s ((p,r)::rest) <->
(receipt_target_origin head s bs msg p \/ saved_target s p r rest) /\target_frames s rest.
Proof.
split.
- intro All;split;[exact(All nil p r rest eq_refl)|].
intros pre q u xs E;apply(All ((p,r)::pre));cbn;now rewrite <-E.
- intros(H & T) [|a pre] q u xs E;cbn in E.
+ injection E as <- <- <-;exact H.
+ injection E as _ E;exact(T pre q u xs E).
Qed.

Lemma target_frames_observed (s t:S) ev rec tail root stack tx fence first:
nested_frames root stack ((ev,rec)::tail) ->observed_equal s t ev rec ->
gas_cell t ev 112=gas_cell s ev 112 ->gas_cell t msg 32=gas_cell s msg 32 ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->payment_saved_key bs tx msg fence first s p r) ->
target_frames s ((ev,rec)::tail) ->target_frames t ((ev,rec)::tail).
Proof.
intros N Obs Active Root Keys Old pre p r rest E.
pose proof(proj1(nested_link_cells _ _ _ _ _ N))as Links.
assert(Keep:forall q u,List.In(q,u)((ev,rec)::tail) ->
forall i,List.In i link_offsets ->gas_cell t u i=gas_cell s u i)
by(intros q u I i W;exact(Obs _ (Links (q,u) I i W))).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a).
{ intros a A;apply Obs;split;[now right|intro Eq].
pose proof(nested_pair_gap _ _ _ N ev rec (or_introl eq_refl)).
rewrite Eq in A;rewrite frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Above:forall q u,List.In(q,u)((ev,rec)::tail) ->w2n ev<=w2n q).
{ intros q u [Eq|I];[injection Eq as <- <-;lia|].
pose proof(proj1(nested_records_above _ _ _ _ _ N q u I)).
pose proof(nested_pair_gap _ _ _ N q u (or_intror I));lia. }
assert(I:List.In(p,r)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now left).
pose proof(Above p r I)as Low.
assert(Field:gas_cell t p 112=gas_cell s p 112).
{ destruct I as[Eq|J];[injection Eq as <- <-;exact Active|].
destruct(nested_records_above _ _ _ _ _ N p r J)as(B & _ & Roof & _).
pose proof(nested_pair_gap _ _ _ N p r (or_intror J)).
change scratchEnd with 2965299200 in Roof.
apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Old pre p r rest E)as[(pm & k & A & B & Place & Src)|[(Tag & Ptr)|(q & u & m & pm & J & Tag & Slot & Ptr & Gap & Same)]].
- left;exists pm,k;rewrite Field;refine(conj A(conj _ (conj Place Src))).
destruct Place as[->|G];[now rewrite Root|].
unfold gas_cell;rewrite High by lia;exact B.
- right;left;rewrite Field, (Keep p r I) by(cbn;tauto).
rewrite (Keep p r I 40) by(cbn;tauto);auto.
- assert(J0:List.In(q,u)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now right).
destruct(Keys q u J0 Tag m Slot)as(k & _ & Bound & _).
pose proof(Above q u J0).
right;right;exists q,u,m,pm.
rewrite Field, (Keep q u J0 16), (Keep q u J0 40) by(cbn;tauto).
refine(conj J(conj Tag(conj Slot(conj Ptr(conj Gap _))))).
unfold gas_cell;rewrite !High by lia;exact Same.
Qed.

Lemma target_inherit (s:S) ev rec tail child top cm pm:
target_frames s ((ev,rec)::tail) ->
gas_cell s child 112=panSem.Word cm ->
gas_cell s ev 112=panSem.Word pm ->
gas_cell s cm 32=gas_cell s pm 32 ->
w2n child+280<=w2n(cm+n2w 32)%w ->
target_frames s ((child,top)::(ev,rec)::tail).
Proof.
intros Frames Link Parent Copy High.
apply target_frames_cons;split;[|exact Frames].
destruct(proj1(proj1(target_frames_cons s ev rec tail) Frames))as
[(p & k & A & B & _ & Src)|[(Tag & Ptr)|(q & r & m & p & I & Tag & Slot & Ptr & _ & Same)]].
- rewrite Parent in A;injection A as <-.
left;exists cm,k;exact(conj Link(conj(eq_trans Copy B)(conj(or_intror High)Src))).
- right;right;exists ev,rec,pm,cm.
exact(conj(or_introl eq_refl)(conj Tag(conj(eq_trans(eq_sym Ptr)Parent)(conj Link(conj High Copy))))).
- rewrite Parent in Ptr;injection Ptr as <-.
right;right;exists q,r,m,cm.
exact(conj(or_intror I)(conj Tag(conj Slot(conj Link(conj High(eq_trans Copy Same)))))).
Qed.
End Frames.
End Qacn.

Module Qrz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QY QhB Qdl QaK QcQ Qra QMx Qacn Qqa QeB QbD.
Open Scope N_scope.
Local Opaque evaluate.

Import alignment.

Section Stack.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).

Definition target_stack (s:S):=forall ev rec tail,current_chain s ev rec tail ->
target_frames head bs msg s ((ev,rec)::tail).

Lemma target_stack_seed:
root_structure head ->
(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg) ->
(exists key,gas_cell head msg 32=panSem.Word key /\aligned 3 key=true /\w2n msg+176<=w2n key) ->
target_stack head.
Proof.
intros(e & r & E & R & Tag) Pointer (key & Cell & A & Floor) ev rec tail (X & Y & Ch).
rewrite E in X;injection X as <-;rewrite R in Y;injection Y as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root head e r Tag))as Eq.
injection Eq as ->.
apply target_frames_cons;split.
- left;exists msg,key;exact(conj(Pointer e E)(conj Cell(conj(or_introl eq_refl)(or_intror(conj Cell(conj A Floor)))))).
- intros [|i pre] p q rest Bad;discriminate Bad.
Qed.

Lemma target_from_stack (s:S) ev rec tail:
target_stack s ->current_chain s ev rec tail ->~saved_target s ev rec tail ->
receipt_target_origin head s bs msg ev.
Proof.
intros Old Chain Miss.
destruct(proj1(proj1(target_frames_cons head bs msg s ev rec tail)(Old ev rec tail Chain)))as[Result|Bad];tauto.
Qed.

Lemma target_stack_intro (s:S) ev rec tail:
current_chain s ev rec tail ->target_frames head bs msg s ((ev,rec)::tail) ->target_stack s.
Proof.
intros (A & B & Chain) Good e r fs (E & R & Other).
rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Chain _ Other)as Eq;injection Eq as <-;exact Good.
Qed.

Lemma target_stack_move (s t:S) ev rec tail root stack tx fence first:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
observed_equal s t ev rec ->gas_cell t ev 112=gas_cell s ev 112 ->
gas_cell t msg 32=gas_cell s msg 32 ->
payment_key_stack bs tx msg fence first s ->target_stack s ->
target_frames head bs msg t ((ev,rec)::tail).
Proof.
intros C N O A M Keys Old.
exact(target_frames_observed head bs msg s t ev rec tail root stack tx fence first N O A M
(Keys ev rec tail C)(Old ev rec tail C)).
Qed.

Lemma target_stack_pop (s t:S) child top ev rec tail root stack tx fence first:
current_chain s child top ((ev,rec)::tail) ->nested_frames root stack ((ev,rec)::tail) ->
current_chain t ev rec tail ->observed_equal s t ev rec ->
gas_cell t ev 112=gas_cell s ev 112 ->gas_cell t msg 32=gas_cell s msg 32 ->
payment_key_stack bs tx msg fence first s ->target_stack s ->target_stack t.
Proof.
intros C N Ct O A M Keys Old.
apply(target_stack_intro t ev rec tail Ct).
exact(target_frames_observed head bs msg s t ev rec tail root stack tx fence first N O A M
(fun p r I=>Keys child top _ C p r (or_intror I))
(proj2(proj1(target_frames_cons head bs msg s child top _)(Old child top _ C)))).
Qed.
End Stack.
End Qrz.

Module QaKP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QGL QaO9 QYQ QacC Qccz Qadf QaB3 Qgu QY QU QhB QiZ QZ Qdl QaK QcQ QJ Qra QMx Qacn Qqa Qrz QbD Qks.
Open Scope N_scope.
Local Opaque evaluate.

Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (head:S)(bs tx msg fence first:word 64).
Local Abbreviation T:=(target_stack head bs msg).
Local Abbreviation Keys:=(payment_key_stack bs tx msg fence first).









Lemma target_return (start s t:S) child top parent prev tail:
banked_buffer_head start s ->current_chain s child top ((parent,prev)::tail) ->
active_child t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
observed_equal s t parent prev ->gas_cell t parent 112=gas_cell s parent 112 ->
gas_cell t msg 32=gas_cell s msg 32 ->Keys s ->T s ->T t.
Proof.
intros (ev & r & fs & root & stack & Ex & N & Spill & _) Chain.
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.

intros Act Cur Obs Ptr Cell Old Targets.
refine(target_stack_pop head bs msg s t child top parent prev tail root stack0 tx fence first Chain Sub _ Obs Ptr Cell Old Targets).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest & L);injection L as <- <- <-.
exact(transport_spill_links s t parent prev _ _ More (proj1(nested_link_cells _ _ _ _ _ Sub)) Obs).
Qed.

Lemma target_dispatch (start s t:S):
banked_buffer_head start s ->
(forall ev rec,active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\observed_equal s t ev rec /\gas_cell t ev 112=gas_cell s ev 112) ->
gas_cell t msg 32=gas_cell s msg 32 ->Keys s ->T s ->T t.
Proof.
intros(ev & rec & tail & root & stack & ((Act & Cur & _) & _) & Nest & Ch & _) Same Cell Old Targets.
destruct(Same ev rec Act Cur)as(A & C & Obs & Ptr).
apply(target_stack_intro head bs msg t ev rec tail).
- exact(conj A(conj C(transport_spill_links s t ev rec _ _ Ch (proj1(nested_link_cells _ _ _ _ _ Nest)) Obs))).
- exact(target_stack_move head bs msg s t ev rec tail root stack tx fence first
(conj Act(conj Cur Ch)) Nest Obs Ptr Cell Old Targets).
Qed.
End Switch.
End QaKP.

Module QaFG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgu QY Qh3 Qdm QaT QZ Qfm Qbf QbF QcY QaK Qeq Qb1 QbA QQ QaR QcQ QdF Qab QaN Qer QrD QJ Qac Qag QaD0 Qra QaEv Qrz QaKP Qaa QaQ QN QG QaF.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Import Qaj QiR Qsz.

Definition target_path {F}(x y u:state 64 F) j pc:=
~cleanup_step(dec_clock x)y j /\
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
y=leave_dispatch(dec_clock x)u pc.

Section Driver.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(target_stack head bs msg).

Definition target_word_steps :=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->T x ->
T y /\gas_cell y msg 32=gas_cell x msg 32.

Definition target_remaining :=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->T x ->
(cleanup_step(dec_clock x)y j \/
(exists pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
target_path x y u j pc /\reached driver head frame_dispatch_call a /\
reached QG.entry_call start frame_dispatch_call a /\
eval a frame_opcode_fetch=Some(ValWord(w2w op)) /\ ~priced_stack_at a op /\
evaluate(frame_dispatch_call,a)=(None,u) /\ state_frame y=state_frame u)) ->T y /\gas_cell y msg 32=gas_cell x msg 32.
End Driver.

Theorem target_iteration input ctxt s0 k head cut bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns) ->
target_remaining start head cut bs tx msg fence first Live ->
target_word_steps start head cut bs tx msg fence first Live.
Proof.
intros D start M At Heap Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct(classic(cleanup_step(dec_clock x)y j))as[Clean|NC];[apply Rest;now left|].
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(QdF.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(frame_iteration_split _ _ _ (proj1 Mi) Run W)as[Finish|(pc & u & byte & cost & Pc & Fetch & Call & _ & End & _)];[contradiction|].
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w Guard NZ Cl))as LocalBody.
pose proof(reached_iteration_dispatch _ head(dec_clock x)y j pc(proj1 Mi)LocalBody Run W NC Pc)as Here.
pose proof(reached_trans _ _ _ _ _ _ At Here)as Site.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(classic(priced_stack_at a byte))as[Test|No].
2:{ assert(Path:target_path x y u j pc).
{ split;[exact NC|split;[exact Pc|]].
destruct(normal_iteration_output (dec_clock x)y(proj1 Mi) Run)as[(mid & fin & Sel & Done & Fm & FinRun & ->)|(q & v & Q & E & Y)].
- exfalso;apply NC.
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';exact(conj Sel(conj Done(conj Fm(conj FinRun(conj J'(conj eq_refl(or_introl eq_refl))))))).
- rewrite Pc in Q;injection Q as <-;fold a in E;rewrite Call in E;injection E as <-;exact Y. }
apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj No(conj Call End)))). }
destruct(Heap x Lx)as(owns & hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & Msg & Bound & _).
pose proof Bank as(ev & rec & tail & root & stack & LiveX & Nest & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl LiveX)as Entry.
destruct(priced_target input ctxt s0 k a u root stack ev rec tail byte hp D Site Test Fetch Mi Nest Entry H Hi Call)
as((EndStack & Obs) & Ptr).
destruct(priced_dispatch_footprint a u ev rec hp byte Test Fetch Mi Fr (executing_stack_floor a ev rec Entry)
Gap (proj1 Entry) H Hi Call)as(_ & _ & Keep).
pose proof(f_equal (@memory 64 HostMemory.HostMemory) End:memory y=memory u)as Mem.
split;[|unfold gas_cell;rewrite Mem;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
refine(target_dispatch head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E & C & _).
unfold active_child in Ac,E;rewrite E in Ac;injection Ac as <-;rewrite C in Cur;injection Cur as <-.
pose proof(proj1(executing_stack_data u y ev rec (f_equal (@memory_globals _)End) EndStack))as(A & R & _).
refine(conj A(conj R(conj _ _))).
+ intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+ unfold gas_cell;rewrite Mem;exact Ptr.
- unfold gas_cell;rewrite Mem;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaFG.

Module QaE6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QMt QamL QamK Q51 QEE QsE QWL QXT QY Qah QfD QiD Qh3 Qdm QaT QZ Qaq Qvw Qasv QSC Qlo QQ QbO Qab QJ QazH QVA QaQ QN QG Qqd Qaz Qbv Qej QLD Qaay.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Import SourceSemantics.
Import ListNotations.
Import HostMemory.

Lemma low_target {F}(s:state 64 F) ev rec a:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n a+8<=scratchStart ->
kept_class ev rec a /\handler_outside ev rec a /\cellP s ev rec a(memory s a).
Proof.
intros Fr Gap L Small.
pose proof(executing_stack_floor s ev rec L)as Low.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(A:forall i,i<=232 ->a<>(ev+n2w i)%w).
{ intros i I E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split;[left;exact Small|intros i I;apply A;cbn in I;lia]|split].
- split;[intros i I;apply A;cbn in I;lia|].
intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact L|split;[|reflexivity]].
intros bank c B C;destruct(proj2(proj2(proj2(proj1 L))))as(base & h & cap & fp & top & B' & _ & _ & _ & _ & Fit & _).
rewrite B in B';injection B' as <-;left;lia.
Qed.

Lemma target_read input ctxt s0 k s t ev rec (op:word 8) bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->payment_read_byte op ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
runtime_tables_owning s bs tx msg fence first owns ->w2n(block_key_address bs)+64<=w2n tx ->
evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec /\gas_cell t ev 112=gas_cell s ev 112 /\gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start M0 Site Fetch Byte Fr Gap Live
(hp & old & fresh & warm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & Bs & _) End Call.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
change(w2n hp<=scratchStart)in Max.
pose proof(executing_stack_floor s ev rec Live)as Small.
pose proof(proj1 Live)as Stack.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
set(addr:=(ev+n2w 112)%w).
assert(High:scratchStart<=w2n addr)by(unfold addr;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct(target_slot s ev rec Fr Gap Live)as(Class & Hand & Cell).
set(key:=(msg+n2w 32)%w).
assert(Off:w2n key=w2n msg+32)by(unfold key;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
destruct(low_target s ev rec key Fr Gap Live ltac:(lia))as(Ck & Hk & Lk).
change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Byte as[Ar|[B64|B92]].
- destruct(initialized_dispatch_after_digits input ctxt s0 k s D Site)as(q & ws & B & W & Digits).
rewrite Bs in B;injection B as <-.
destruct Ar as[A|A].
+ assert(C:division_dispatch_check(w2w op)=true /\priced_arithmetic_byte(w2w op)=true).
{ change(division_dispatch_check(n2w(w2n op))=true /\priced_arithmetic_byte(n2w(w2n op))=true).
destruct A as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;split;reflexivity. }
split;[exact(arithmetic_frame_banks input ctxt s0 k s t ev rec _ D Site (proj2 C) Fetch M Fr Gap Live Call)|split].
* exact(arith_dispatch_cell input ctxt s0 k s t ev rec addr ws _ D Site (proj1 C) Fetch Fr Gap Class Hand W ltac:(lia) Cell Call).
* exact(arith_dispatch_cell input ctxt s0 k s t ev rec key ws _ D Site (proj1 C) Fetch Fr Gap Ck Hk W ltac:(lia) Lk Call).
+ destruct(arith2_byte_checks _ A)as(C & Pr).
split;[exact(arithmetic_frame_banks input ctxt s0 k s t ev rec _ D Site Pr Fetch M Fr Gap Live Call)|split].
* exact(arith_dispatch_cell2 input ctxt s0 k s t ev rec addr ws _ D Site C Fetch Fr Gap Class Hand W ltac:(lia) Cell Call).
* exact(arith_dispatch_cell2 input ctxt s0 k s t ev rec key ws _ D Site C Fetch Fr Gap Ck Hk W ltac:(lia) Lk Call).
- rewrite B64 in Fetch.
split;[exact(arithmetic_frame_banks input ctxt s0 k s t ev rec (n2w 64) D Site ltac:(vm_compute;reflexivity) Fetch M Fr Gap Live Call)|split].
+ exact(anc_dispatch_cell start s t ev rec addr bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Class Hand Bs ltac:(lia) ltac:(right;lia) Cell Call).
+ exact(anc_dispatch_cell start s t ev rec key bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Ck Hk Bs ltac:(lia) ltac:(right;lia) Lk Call).
- rewrite B92 in Fetch.
split;[exact(tload_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Call)|split].
+ exact(tload_dispatch_cell input ctxt s0 k s t ev rec addr D Site Fetch M Fr Gap Class Hand High Cell Call).
+ destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)ProofBatch0084.Qaay.tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia) ltac:(lia) Call)as(St1 & Keys & W).
apply(W key);[unfold tload_keep;lia|lia].
Qed.
End QaE6.

Module QaLB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgu QY Qh3 Qdm QaT QZ Qfm Qbf QbF QcY QaK Qeq Qb1 QbA QQ QaR QcQ QdF Qab QaN Qer QrD QJ Qac Qag QaD0 Qra QaEv Qrz QaKP Qaa QaQ QN QG QaF.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Import QaFG QaE6 QazH QiD Qaq Qak Qc1 Qaz.
Section Driver.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Context (start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(target_stack head bs msg).

Definition target_filter (other:S->word 8->Prop) :=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->T x ->
(cleanup_step(dec_clock x)y j \/
(exists pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
target_path x y u j pc /\reached driver head frame_dispatch_call a /\
reached QG.entry_call start frame_dispatch_call a /\
eval a frame_opcode_fetch=Some(ValWord(w2w op)) /\ other a op /\
evaluate(frame_dispatch_call,a)=(None,u) /\ state_frame y=state_frame u)) ->T y /\gas_cell y msg 32=gas_cell x msg 32.
End Driver.


Definition after_local_read {F}(a:state 64 F)(op:word 8):=
~priced_stack_at a op /\ ~payment_read_byte op.

Theorem target_read_steps input ctxt s0 k head cut bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->w2n(block_key_address bs)+64<=w2n tx ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns) ->
target_filter start head cut bs tx msg fence first Live after_local_read ->
target_word_steps start head cut bs tx msg fence first Live.
Proof.
intros D start At Bound Heap Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
refine(target_iteration input ctxt s0 k head cut bs tx msg fence first Live D M At Heap _).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc & u & byte & Path & Here & Site & Fetch & No & Call & End)].
{ apply Rest;now left. }
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(classic(payment_read_byte byte))as[Test|Other].
2:{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj(conj No Other)(conj Call End)))). }
destruct(Heap x Lx)as(owns & Rt).
pose proof Bank as(ev & rec & tail & root & stack & LiveX & Nest & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl LiveX)as Entry.
destruct(target_read input ctxt s0 k a u ev rec byte bs tx msg fence first owns D M Site Fetch Test Fr Gap Entry (preserve_reservations_frame x a bs tx msg fence first eq_refl owns Rt) Bound Call)
as((EndStack & Obs) & Ptr & Msg).
pose proof(f_equal (@memory 64 HostMemory.HostMemory) End:memory y=memory u)as Mem.
split;[|unfold gas_cell;rewrite Mem;exact Msg].
refine(target_dispatch head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E & C & _).
unfold active_child in Ac,E;rewrite E in Ac;injection Ac as <-;rewrite C in Cur;injection Cur as <-.
pose proof(proj1(executing_stack_data u y ev rec (f_equal (@memory_globals _)End) EndStack))as(A & R & _).
refine(conj A(conj R(conj _ _))).
+ intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+ unfold gas_cell;rewrite Mem;exact Ptr.
- unfold gas_cell;rewrite Mem;exact Msg.
Qed.
End QaLB.

Module Qdx0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QY QhB QiZ Qdl Qom QO8 QcQ Qra Qacn Qqa Qrz QbD Qks.
Open Scope N_scope.
Local Opaque evaluate.

Section Published.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (head:S)(bs tx msg fence first:word 64).

 
Definition child_address (t:S) ev child fresh :=
(gas_cell t fresh 16=panSem.Word(n2w 2) /\gas_cell t child 112=gas_cell t fresh 40) \/
exists cm,gas_cell t child 112=panSem.Word cm /\w2n child+280<=w2n(cm+n2w 32)%w /\
(gas_cell t cm 32=panSem.Word(ev+n2w 240)%w \/
exists pm,gas_cell t ev 112=panSem.Word pm /\gas_cell t cm 32=gas_cell t pm 32).

Lemma publication_targets (start a u:S) lower ev rec tail root stack:
current_chain a ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
qbb a ev rec u \/ child_publication start a a u ev rec tail lower ->
gas_cell u ev 112=gas_cell a ev 112 ->gas_cell u msg 32=gas_cell a msg 32 ->
(forall child fresh,current_chain u child fresh ((ev,rec)::tail) ->child_address u ev child fresh) ->
payment_key_stack bs tx msg fence first a ->target_stack head bs msg a ->target_stack head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
pose proof(proj1(nested_link_cells _ _ _ _ _ N))as Links.
assert(More:observed_equal a u ev rec ->target_frames head bs msg u ((ev,rec)::tail)).
{ intro Obs;exact(target_stack_move head bs msg a u ev rec tail root stack tx fence first C N Obs Ptr Root Keys Targets). }
destruct Cases as[((Out & Obs) & _)|(Obs & _ & _ & child & fresh & kind & m & Et & Ct & _ & _ & _ & NZ & Link & _)].
- pose proof(proj1 Out)as(E & R & _).
apply(target_stack_intro head bs msg u ev rec tail);[|exact(More Obs)].
exact(conj E(conj R(transport_spill_links a u ev rec _ _ (proj2(proj2 C)) Links Obs))).
- pose proof(transport_spill_links a u ev rec _ _ (proj2(proj2 C)) Links Obs)as Old.
assert(Next:current_chain u child fresh ((ev,rec)::tail))
by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
apply(target_stack_intro head bs msg u child fresh _ Next).
destruct(Address child fresh Next)as[Tag|(cm & Site & Gap & [Mask|(pm & Parent & Copy)])].
+ apply target_frames_cons;split;[right;now left|exact(More Obs)].
+ apply target_frames_cons;split;[left|exact(More Obs)].
exact(receipt_masked_origin head u bs msg child cm ev (proj1(proj1(nested_frame_geometry _ _ _ N))) Site Mask Gap).
+ exact(target_inherit head bs msg u ev rec tail child fresh cm pm (More Obs) Site Parent Copy Gap).
Qed.
End Published.
End Qdx0.

Module QaMP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QY QhB QiZ Qdl Qom QO8 QcQ Qra Qacn Qqa Qrz QbD Qks.
Open Scope N_scope.
Local Opaque evaluate.

Import QaAi QaQS QU QMx QZ QaT Qlm QJ QN Qag QceY Qbxh QaK Qdx0 Qgu.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition caller_arguments {F}(a en:state 64 F) ev :=
exists sender recipient,has_word en(strlit "caller")sender /\has_word en(strlit "to")recipient /\
(recipient=(ev+n2w 240)%w \/
exists pm,gas_cell a ev 112=panSem.Word pm /\gas_cell a pm 32=panSem.Word recipient).

Import QaQ Qae Qaq.
Lemma root_operand_safe (head:S) bs tx msg fence first ev:
(exists owns,runtime_tables_owning head bs tx msg fence first owns) ->
Qaq.frame_record ev ->operand_safe ev(msg+n2w 32)%w.
Proof.
intros (owns & hp & old & fresh & warm & _ & _ & Max & _ & _ & _ & Size & Room & _)
(Floor & Limit & _).
change(w2n heap_limit)with 2952790016 in Max.
change(scratchStart)with 2952790016 in Floor.
change(scratchEnd)with 2965299200 in Limit.
assert(Off:forall p:word 64,w2n p<=2965299200 ->forall i,i<=32 ->
w2n(p+n2w i)%w=w2n p+i).
{ intros p Hi i Le;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity. }
split.
- intro E;apply(f_equal (@w2n 64))in E;rewrite !Off in E by lia;lia.
- left;rewrite Off by lia;lia.
Qed.

Lemma published_call_address (head a u:S) bs tx msg fence first ev rec tail root stack child fresh op:
current_chain a ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
observed_equal a u ev rec ->gas_cell u ev 112=gas_cell a ev 112 ->
gas_cell u msg 32=gas_cell a msg 32 ->payment_key_stack bs tx msg fence first a ->
target_stack head bs msg a ->active_child u child ->
published_call a u op ->(exists owns,runtime_tables_owning a bs tx msg fence first owns) ->child_address u ev child fresh.
Proof.
intros C N Obs Ptr Root Old Targets Active
(en & mid & ch & cm & At & Run & Exit & Act & Link & Above & Args & Supply) (owns & Rt).
unfold active_child in Act;rewrite Active in Act;injection Act as <-.
assert(Bound:forall pm,gas_cell a ev 112=panSem.Word pm ->pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
{ intros pm Parent;destruct(proj1(proj1(target_frames_cons head bs msg a ev rec tail)(Targets ev rec tail C)))as
[(q & key & Eq & _ & Place & _)|Saved].
- rewrite Parent in Eq;injection Eq as <-;exact Place.
- destruct(saved_target_readable a bs tx msg fence first ev rec tail C Old Saved)as(q & key & Eq & _ & _ & Place).
rewrite Parent in Eq;injection Eq as <-;exact Place. }
assert(Keep:forall z:S,observed_equal a z ev rec ->
forall pm,gas_cell a ev 112=panSem.Word pm ->
(gas_cell a ev 112=panSem.Word msg ->gas_cell z msg 32=gas_cell a msg 32) ->
gas_cell z pm 32=gas_cell a pm 32).
{ intros z Watch pm Parent Low.
destruct(Bound pm Parent)as[->|High];[exact(Low Parent)|].
apply Watch;split;[now right|intro Eq].
pose proof(nested_pair_gap _ _ _ N ev rec (or_introl eq_refl)).
rewrite Eq in High;rewrite frame_slot_offset in High by(pose proof(w2n_lt ev);lia);lia. }
pose proof(root_operand_safe a bs tx msg fence first ev (ex_intro _ owns Rt) (proj1(proj1(nested_frame_geometry _ _ _ N))))as Safe.
destruct(Supply ev rec (proj1 C)(proj1(proj2 C)))as(Watch & ParentSlot & Quiet & Paid).
assert(Actual:caller_arguments a en ev).
{ destruct(classic(op=244 \/op=250))as[Q|Other].
2:{ destruct(Paid Other)as(sender & recipient & Caller & To & Kind).
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|(pm & Parent & Read)];[now left|right].
exists pm;split;[exact Parent|apply Read].
destruct(Bound pm Parent)as[->|High];[exact Safe|].
split;[intro Eq|right;lia].
pose proof(proj1(proj1(nested_frame_geometry _ _ _ N)))as(_ & Limit & _).
change(w2n ev+280<=2965299200)in Limit.
rewrite Eq in High;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Quiet Q)as(Preserved & pm & Parent & sender & recipient & Caller & To & Kind).
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|Inherited];[now left|right].
exists pm;split;[exact Parent|].
rewrite <-(Keep en Watch pm Parent (fun _=>eq_trans(eq_sym(Preserved bs tx msg fence first owns Rt)) Root));exact Inherited. }
destruct Actual as(sender & recipient & Caller & To & Kind).
pose proof(proj2(Args sender recipient Caller To))as Field.
right;exists cm;refine(conj Link(conj Above _)).
destruct Kind as[->|(pm & Parent & Same)];[now left|right].
exists pm;split;[exact(eq_trans Ptr Parent)|].
symmetry;rewrite Field,<-Same.
exact(Keep u Obs pm Parent (fun _=>Root)).
Qed.

 
Lemma publication_targets_kind (head start a u:S) bs tx msg fence first lower ev rec tail root stack op:
current_chain a ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
qbb a ev rec u \/ child_publication start a a u ev rec tail lower /\publication_kind a u op ->
gas_cell u ev 112=gas_cell a ev 112 ->gas_cell u msg 32=gas_cell a msg 32 ->
(exists owns,runtime_tables_owning a bs tx msg fence first owns) ->
payment_key_stack bs tx msg fence first a ->target_stack head bs msg a ->target_stack head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
refine(publication_targets head bs tx msg fence first start a u lower ev rec tail root stack C N _ Ptr Root _ Keys Targets).
- destruct Cases as[LocalCase|(New & _)];auto.
- intros child fresh Next.
destruct Cases as[((Ex & Obs) & _)|(New & Kind)].
+ destruct Next as(A & B & Ch).
destruct(proj1 Ex)as(Act & Cur & _).
unfold active_child in Act;rewrite A in Act;injection Act as ->.
rewrite B in Cur;injection Cur as ->.
pose proof(transport_spill_links a u ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Old.
pose proof(chain_determined _ _ _ _ Old _ Ch)as E.
apply(f_equal (@List.length _))in E;cbn in E;lia.
+ specialize(Kind fresh (proj1(proj2 Next))).
destruct(classic(gas_cell u fresh 16=panSem.Word(n2w 2)))as[Tag|Other].
2:{ assert(NC:~(op=240 \/op=245))by(intro Cr;exact(Other(proj1(proj2 Kind)Cr))).
exact(published_call_address head a u bs tx msg fence first ev rec tail root stack child fresh op
C N (proj1 New) Ptr Root Keys Targets (proj1 Next) (proj2(proj2 Kind)NC) Address). }
destruct(proj1 Kind Tag)as(_ & ch & cr & m & key & Act & Cur & _ & Link & Slot & _).
destruct Next as(A & B & _);unfold active_child in Act.
rewrite A in Act;injection Act as <-.
rewrite B in Cur;injection Cur as <-.
left;exact(conj Tag(eq_trans Link(eq_sym Slot))).
Qed.
End QaMP.

Module QaE7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qr8 QY Qxe Qav QiD Qh3 Qdm Qap QaT QZ Qaq Qcq QHr QFr QQ QHk Qx6 Qeg QqO Qab QJ QbEA QVA QaQ QN QG QtI QzM Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma target_memory input ctxt s0 k a u v ev rec bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call a ->
read_memory_code a v ->eval a frame_opcode_fetch=Some(ValWord(n2w v)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->guest_arenas a ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
runtime_tables_owning a bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
bank_words a u ev rec /\gas_cell u ev 112=gas_cell a ev 112 /\gas_cell u msg 32=gas_cell a msg 32.
Proof.
intros D start M Site Test Fetch Body Arena L Buf Fr Gap
(hp & old & fresh & warm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _) S.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(executing_stack_floor a ev rec L)as Lo.
pose proof(keccak_ready_at_dispatch start a M (declaration_base guestAst _ s0 D) Site)as ReadyK.
split;[exact(proj1(payment_memory_bank input ctxt s0 k a u v ev rec D M Site Test Fetch Body Ma Arena L Buf Fr Gap))|split].
2:{ destruct(memory_read_interval input ctxt s0 k a u v ev rec hp D Site Test ReadyK Ma Arena L Buf Fetch Fr Lo Gap Ptr Max Body)
as(_ & _ & Keep).
apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(target_slot a ev rec Fr Gap L)as(C & H & P).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
set(x:=(ev+n2w 112)%w)in *.
assert(O:w2n x=w2n ev+112)by(unfold x;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n rec<=w2n x)by lia.
assert(N32:x<>(ev+n2w 32)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(N40:x<>(ev+n2w 40)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia).
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy & Ready)|[->|[(rev & ->)|(Store & Check)]]]].
- exact(keccak_dispatch_cell input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(copy_cells a ev Buf Arena(Ready ev E))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Copy as[->|[->|[->| ->]]].
+ exact(copy_dispatch_cell input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+ exact(copy_dispatch_cell input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+ exact(rdc_dispatch_cell input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+ exact(mcopy_dispatch_cell input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- exact(mload_dispatch_cell a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- refine(output_dispatch_cell input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 _ Buf Arena P Body).
intros i I;unfold outside_interval;cbn[five_out List.In]in I;lia.
- destruct(checked_store_fields a ev rec Fr(proj1 L)Buf(Check ev E))as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct Store as[->| ->].
+ exact(wide_store_dispatch_cell a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+ exact(byte_store_dispatch_cell a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End QaE7.

Module QaNE.
Import QaFG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qr8 Qc1 QY Qav QiD Qdm Qap QaT Qbf QbF Qaq QcY QaK Qcq Qak Qeq QQ QaR QcQ Qai Qdv QJ Qac Qag QaD0 QaLB QaE7 Qrz QaKP Qaa QaQ QN QG Qaz Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma target_drop input ctxt s0 k head cut bs tx msg fence first (Live:S->Prop)
(before after:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start cut ->
saved_pair_words QG.entry_call start cut ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns) ->
(forall x a u ev rec op owns,Live x ->state_frame a=state_frame x ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->before a op ->~after a op ->
evaluate(frame_dispatch_call,a)=(None,u) ->guest_arenas a ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
runtime_tables_owning a bs tx msg fence first owns ->
bank_words a u ev rec /\gas_cell u ev 112=gas_cell a ev 112 /\gas_cell u msg 32=gas_cell a msg 32) ->
target_filter start head cut bs tx msg fence first Live after ->
target_filter start head cut bs tx msg fence first Live before.
Proof.
intros D start At U P Heap Step Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc & u & byte & Path & Here & Site & Fetch & No & Call & End)].
{ apply Rest;now left. }
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(classic(after a byte))as[Test|Other].
{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj Test(conj Call End)))). }
destruct(Heap x Lx)as(owns & Rt).
pose proof Bank as(ev & rec & tail & root & stack & LiveX & Nest & _ & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl LiveX)as Entry.
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:guest_arenas a)by exact(consumer_arenas start x frame_loop cut M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(Step x a u ev rec byte owns Lx eq_refl Site Fetch No Other Call Arena Entry Buf Fr Gap
(preserve_reservations_frame x a bs tx msg fence first eq_refl owns Rt))
as((EndStack & Obs) & Ptr & Msg).
pose proof(f_equal (@memory 64 HostMemory.HostMemory) End:memory y=memory u)as Mem.
split;[|unfold gas_cell;rewrite Mem;exact Msg].
refine(target_dispatch head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E & C & _).
unfold active_child in Ac,E;rewrite E in Ac;injection Ac as <-;rewrite C in Cur;injection Cur as <-.
pose proof(proj1(executing_stack_data u y ev rec (f_equal (@memory_globals _)End) EndStack))as(A & R & _).
refine(conj A(conj R(conj _ _))).
+ intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+ unfold gas_cell;rewrite Mem;exact Ptr.
- unfold gas_cell;rewrite Mem;exact Msg.
Qed.

Definition after_memory_read {F}(a:state 64 F)(op:word 8):=
after_local_read a op /\ ~read_memory_code a (w2n op).

Theorem target_memory_steps input ctxt s0 k head cut bs tx msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start cut ->
saved_pair_words QG.entry_call start cut ->
w2n(block_key_address bs)+64<=w2n tx ->w2n sponge_frontier<=w2n bs ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns) ->
target_filter start head cut bs tx msg fence first Live after_memory_read ->
target_word_steps start head cut bs tx msg fence first Live.
Proof.
intros D start At U P Bound Low Heap Rest.
refine(target_read_steps input ctxt s0 k head cut bs tx msg fence first Live D At Bound Heap _).
refine(target_drop input ctxt s0 k head cut bs tx msg fence first Live after_local_read after_memory_read D At U P Heap _ Rest).
intros x a u ev rec op owns Lx Same Site Fetch Prev After Call Arena Entry Buf Fr Gap Rt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
refine(target_memory input ctxt s0 k a u (w2n op) ev rec bs tx msg fence first owns D M Site _ Fetch Call Arena Entry Buf Fr Gap Rt Low).
apply NNPP;intro Miss;apply After;exact(conj Prev Miss).
Qed.
End QaNE.

Module Qavj.
Import QaFG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QmQ QsA Qap Qbf QcY QaK QaR Qai QJ QaD0 QBa QNY QaLB QaNE Qrz QaQ QN QG Qaz QtI.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Definition target_writer {F}(a:state 64 F)(op:word 8):=
after_local_read a op /\ List.In(w2n op)packet_writers.

Lemma target_memory_complete {F}(a:state 64 F)(op:word 8):
after_memory_read a op ->
(List.In(w2n op)packet_ranges ->copy_ready a /\forall ev, active_child a ev ->store_range_check(memory a)ev=true) ->
target_writer a op.
Proof.
intros (Prev & No) Ranges;split;[exact Prev|].
destruct Prev as(P & Other).
assert(N:~read_arithmetic op)by(intro Ar;apply Other;now left).
assert(B:w2n op<>64)by(intro H;apply Other;right;now left).
assert(T:w2n op<>92)by(intro H;apply Other;right;now right).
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

Theorem target_writer_steps input ctxt s0 k head lower bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start (lower+1) ->
saved_pair_words QG.entry_call start (lower+1) ->
w2n(block_key_address bs)+64<=w2n tx ->w2n sponge_frontier<=w2n bs ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns) ->
payment_meter_origin head lower Live ->
target_filter start head (lower+1) bs tx msg fence first (payment_history Live head) target_writer ->
target_word_steps start head (lower+1) bs tx msg fence first (payment_history Live head).
Proof.
intros D start At U P Bound Low Heap Meter Rest.
refine(target_memory_steps input ctxt s0 k head (lower+1) bs tx msg fence first (payment_history Live head)
D At U P Bound Low (fun x H=>Heap x(proj1 H)) _).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc & u & byte & Path & Here & Site & Fetch & No & Call & End)].
{ apply Rest;now left. }
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
apply Rest;right;exists pc,u,byte;split;[exact Path|];refine(conj Here(conj Site(conj Fetch(conj _ (conj Call End))))).
apply(target_memory_complete a byte No);intro Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(payment_dispatch_ranges start a x (evaluate_decls_functions _ guestAst s0 D) Site eq_refl
(Meter x Past On ltac:(lia) (proj2 Lx) a byte eq_refl Here Fetch (or_introl Range))).
Qed.
End Qavj.

Module QaLC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao8 QUi QsF BBCopy Qgu QY Qdm QaT Qfm Qbf QbF Qaq QcY Qaj Qcq QaO QJu Qeq Qb1 QbA QaR QiR Qai QaN QJ Qnh QaKg QN Qv7 QG QaF QIQ Qqx QQ2 QZk QTd Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma payment_quiet_pointer input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->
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
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->gas_cell u ev 112=gas_cell a ev 112.
Proof.
intros D start U P AWH (_ & _ & _ & _ & _ & _ & Core)
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
pose proof(priced_handles _ _ (core_handles _ _ (lookup_call_part _ _ (lookup_account_part _ _ _ Core))))as B.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM & Links & W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
exact(quiet_call_pointer input ctxt s0 k lower a u (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2).
Qed.
End QaLC.

Module QaLD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QsF BBCopy Qac Qgu QY Qdm QaT Qfm Qbf QbF Qaq QcY Qaj QaK Qcq Qak QaO QJu Qeq Qb1 QbA QQ QcP QaR QiR Qab Qai QaN QJ Qaa QN Qv7 QG QaF Qay.
Import Qayl QcZG Qakf Qyz Qaf8 QaB7 Qbab QUL QaEt QbJi QbS6 QbYG Q2C Qom.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma payment_creation_pointer input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->all_creation103 start lower ->
forall head x y j,reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->gas_cell u ev 112=gas_cell a ev 112.
Proof.
intros D start U P AWH Src
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).

pose proof(creation_handler_facts input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
refine(creation_dispatch_pointer input ctxt s0 k lower a u (w2n op) ev rec D U P Site Body Low Lop Fa Fr Gap Ex _).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler (reached_trans _ _ _ _ _ _ Site Handler) Ea)as((_ & Tail) & Context & Both).
split;[exact Context|].
intros(_ & h & last & w & mid & AtH & Ih & Final & Rlast & Sc & (Iw & Slot) & Call & End).
assert(Mem:memory e=memory a)by exact(f_equal (@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t ((St & Obs) & Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:gas_cell e ev 112=gas_cell a ev 112)by(unfold gas_cell;now rewrite Mem).
rewrite Ptr.
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index & b & Rb & Fb).
assert(Row:forall anchor,receipt_contract_site a u anchor ->launch_for w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH (Rebase _ Ih) Sc Rlast Final)as Contract.
exact(normal_contract_for anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract (proj1(proj1 Ih)) Sc Rlast). }
assert(Start:returned_start_at true None a u ev rec).
{ exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Yes;exact(eq_trans Slot Ptr)|].
refine(conj (reached_trans _ _ _ _ _ _ Reach Sc)(conj (Rebase _ Iw)(conj (proj2(Tail h AtH) w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(returned_open_at true None input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(resume_creation_at true None a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(creation_publication_layout true None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)eq_refl).
Qed.
End QaLD.

Module QaI0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qmi QY QT QBA QajR Qh3 Qdm Qap QaT QZ Qaq QaK Qcq Qak Qtm QSC QuN Qa3l QQ QcP Qab QJ Q7Y QadO Qaa QN QG Qaz Qbv Qbfe Qac QvH.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem store_dispatch_word input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
w2n msg<=w2n watch ->w2n watch+8<=scratchStart ->store_memory lower s ev rec ->
(forall h,reached frame_dispatch_call s (function_body guestFn_op_sstore) h ->state_frame h=state_frame s ->
store_table_word s h ev rec lower watch) ->
memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap (e & rr & aa & ak & _ & _ & _ & (E0 & _) & L) Low Below Memory Extra.
pose proof St as((A0 & _) & _).
unfold active_child in E0,A0;rewrite A0 in E0;injection E0 as <-.
pose proof(store_sites_warm input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left & Right).
destruct(below_slot s ev rec _ Fr Gap St Below)as(_ & Hand & _).
refine(routed_target_cell frame_dispatch_call s s t ev rec 85 _ _ _ sstore_route sstore_fn
(reached_root _ _) Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:store_field s ev rec watch h).
{ split;[exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
rewrite(f_equal memory E:memory h=memory s);reflexivity. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(function_body guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in Hb;injection Hb as <-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal (@globals _ _) E:globals h=globals s)).
destruct(store_light_word s h z ev rec kb bs lower r watch (or_intror Below)
ltac:(lia) ltac:(lia) (Extra h At E) Mh Fr Gap K ltac:(lia) ltac:(lia) All (Frames h At E) Live Body Flow ltac:(lia))
as(((Stack & Obs) & Bz) & Slot).
exact(below_cell z ev rec _ _ Below Stack Slot).
Qed.

Theorem store_dispatch_recipient input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n bs ->store_memory lower s ev rec ->store_recipient_calls lower s ev rec msg ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap (e & rr & aa & ak & _ & _ & _ & (E0 & _) & L) Sponge Memory Cells.
pose proof St as((A0 & _) & _).
unfold active_child in E0,A0;rewrite A0 in E0;injection E0 as <-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(receipt_root_low s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
pose proof(store_recipient_frames input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Cells)as Extra.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Size & First & _).
refine(store_dispatch_word input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first (msg+n2w 32)%w
D Site Fetch Run Time St Buf Fr Gap _ _ Below Memory Extra).
- exists ev,rec,aa,ak. split;[exact Fr|].
split;[exact(executing_stack_floor s ev rec St)|].
exact(conj Gap(conj (proj1 St)L)).
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Import Qef Qaro Qhf Qi0 Qam.

Theorem store_dispatch_packets input ctxt s0 k (s t:S) ev rec tail lower bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->store_memory lower s ev rec ->
forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,relocated_segment s p base len ->
forall watch,contained_word base len watch ->store_packet_calls lower s ev rec watch ->
memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap L (X & Rt & All) Memory p r In base len Seg watch Cell Calls.
destruct(All p r In base len Seg)as(Own & Floor).
assert(Pw:packet_word s bs tx msg fence first watch)by(exists X,base,len;exact(conj Rt(conj Own(conj Floor Cell)))).
refine(store_dispatch_word input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first watch
D Site Fetch Run Time St Buf Fr Gap _ _ _ Memory
(store_packet_frames input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch
D Site St Fr L Pw Calls)).
- exists ev,rec,a,b. split;[exact Fr|].
split;[exact(executing_stack_floor s ev rec St)|exact(conj Gap(conj (proj1 St)L))].
- unfold contained_word in Cell;lia.
- destruct Rt as(top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold contained_word in Cell;lia.
Qed.
End QaI0.

Module QOt.
Import QAH.
Import QayF.
Import QtK QaHv QavZ Qi0 Qhf.
Import QatC QaH9 QUD QmD.
Import Qdp.
Import QaLu QaLw.
Import QaLx.
Import QaLy.
Import QaJD.
Import Q7Y.
Import QaLz QaJE QaIZ QaKg QQ2 QUi.
Import QadO Qaq2 QAz.
Import QaDi Qc1 Qab.
Import QaAi QaQ QZ Qae Qag Qlm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qm9 QsF QnG BBCopy Qgu QY QaMO Qav Qdm QaT Qfm Qbf QbF QYI QcY Qdl QaK Qak Qeq Qom Qb1 QbA QQ QaR QcQ QsZ Qai Qdv QaN Qaf Qan QJ Qac QaB8 QBa Qra QaH8 QNy QNY QRW Qnh QUl QMx QaLB Qacn QaFG Qqa Qrz QaKP QaMP Qavj Qaa QN QG QaF QUE Qay.
Import QaLC QaKf QtQ QaLD Qyz Q7Y Qaq2 Qd5 QaH QaE Qap.
Import QavY QaAR QiY QavD QaCx QaI0 QvH QaIX Qayk QaHw Qmi QxZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma stack_same_frame (head x y:S) bs msg:
state_frame y=state_frame x ->target_stack head bs msg x ->target_stack head bs msg y.
Proof.
intros Frame Keep ev rec tail (A & B & Ch).
pose proof(f_equal (@memory _ _)Frame:memory y=memory x)as Mem.
rewrite(f_equal (@globals _ _)Frame:globals y=globals x)in A,B.
pose proof(spill_chain_memory y x _ _ _ (eq_sym Mem) Ch)as Sp.
specialize(Keep ev rec tail (conj A(conj B Sp))).
unfold target_frames,receipt_target_origin,saved_target,gas_cell;now rewrite Mem.
Qed.

Section Duties.
Context {F:Type}(start head:state 64 F)(cut:N)(bs tx msg fence first:word 64)(Live:state 64 F->Prop).

Definition target_edges rp rs rn ro ra rl rg :=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->target_stack head bs msg x ->
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
target_path x y u j pc ->reached driver head frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->target_writer a op ->
evaluate(frame_dispatch_call,a)=(None,u) ->
forall ev rec tail,current_chain x ev rec tail ->
(w2n op=85 ->store_source a bs rp rs rn ro ra tx rl rg msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail)) /\
(reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->high_cache_gap a msg ((ev,rec)::tail)))).
End Duties.

Definition receipt_journal {F}(a:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
active_warm_driver bs pl rows n bo arr tx log builder msg fence first a /\
live_lookup_core a /\caller_table_links a /\creation_journal_names a log.

Theorem target_edges_steps input ctxt s0 k head cut bs tx msg fence first Live rp rs rn ro ra rl rg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from QG.entry_call start(cut+1) ->
saved_pair_words QG.entry_call start(cut+1) ->clean_residuals start cut ->
reached QG.entry_call start driver head ->bb_aw_head start(cut+1) ->payment_light_sites start(cut+1) ->
selected_transfer_targets start(cut+1) ->all_creation103 start(cut+1) ->published_launches start(cut+1) ->payment_rejected start(cut+1) ->
payment_meter_origin head cut Live ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->Live x ->forall a,state_frame a=state_frame x ->receipt_journal a bs rp rs rn ro ra tx rl rg msg fence first) ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns /\receipt_root_query head msg owns) ->
target_edges start head (cut+1) bs tx msg fence first (payment_history Live head) rp rs rn ro ra rl rg ->
load_packet_site start head (cut+1) bs rp rs rn ro ra tx rl rg msg fence first
(fun x=>payment_history Live head x /\payment_key_stack bs tx msg fence first x /\target_stack head bs msg x) ->
receipt_packet_steps start head (cut+1) bs tx msg fence first Live
(fun x=>payment_key_stack bs tx msg fence first x /\target_stack head bs msg x) ->
target_filter start head (cut+1) bs tx msg fence first (payment_history (packet_live Live start bs tx msg fence first) head) target_writer.
Proof.
intros D start Layout U P Res At Warm Sites Paid CreateFacts Launch Reject Meter RootAt Heap Edges LoadAt Steps
x y j Past On Run Next ((Hx & Full & Stack & Own & Order) & Hpx) ((Hy & _) & Hpy) Cut W Bank Keys Targets Cases.
assert(Lx:payment_history Live head x)by exact(conj Hx(packet_history_forget Live start bs tx msg fence first head x Hpx)).
assert(Ly:payment_history Live head y)by exact(conj Hy(packet_history_forget Live start bs tx msg fence first head y Hpy)).
pose proof(Edges x y j Past On Run Next Lx Ly Cut W Bank Keys Targets)as Disp.
destruct Cases as[Step|(pc & u & b & Path & Here & Site & Fetch & WriterTest & Body & Frame)].
{ destruct(cleanup_parent_target input ctxt s0 k cut head x y j D Layout U P Res At Past On Run Next Cut W Bank Step)
as(child & rec & parent & prev & rest & Chain & Active & Cur & Obs & Ptr).
split;[|exact(proj1(proj1(Steps x y j Past On Run Next Hx (proj2 Lx) Hy Cut W (conj Keys Targets) Bank Full Stack Own Order) Step))].
exact(target_return head bs tx msg fence first start x y child rec parent prev rest Bank Chain Active Cur
Obs Ptr (proj1(proj1(Steps x y j Past On Run Next Hx (proj2 Lx) Hy Cut W (conj Keys Targets) Bank Full Stack Own Order) Step)) Keys Targets). }
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
pose proof Path as(NC & Pc & End).
pose proof WriterTest as((No & _ ) & Writer).
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[I _];contradiction).
set(lower:=cut+1)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Arena:guest_arenas a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl
(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))ltac:(lia)). }
pose proof Bank as(ev & rec & tail & root & stack & L & Nest & Spill & _ & _ & Buf & _).
pose proof(proj1 L)as(E & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
pose proof(Disp pc u b Path Here Fetch WriterTest Body ev rec tail Chain)as StoreCalls.
pose proof(Stack ev rec tail Chain ev rec (or_introl eq_refl))as Packet.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl L)as Entry.
assert(TimeX:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk;unfold lower in *;lia).
destruct(RootAt x Past On TimeX (proj1 Lx) a eq_refl)as(Tables & FloorR & LeftJ & RightJ & ActWarm & IxLive & CallerLinks & Jname & Jcap).
destruct(Heap x (proj1 Lx))as(owns & RuntimeAtX & RootQuery).
assert(Watch:payment_light_writer a(w2n b) ->
qbb a ev rec u /\(~List.In(w2n b)log_bytes ->gas_cell u ev 112=gas_cell a ev 112)).
{ intro Light;exact(payment_light_targets input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Entry Buf Fr Gap Arena). }
assert(Classify:payment_light_writer a(w2n b) \/(~payment_light_writer a(w2n b) /\List.In(w2n b)launch_bytes)).
{ destruct(classic(payment_light_writer a(w2n b)))as[Light|Heavy];[now left|right;split;[exact Heavy|]].
destruct(classic(List.In(w2n b)launch_bytes))as[I|Not];[exact I|].
destruct(heavy_writer_range a _ Writer Heavy Not)as(Range & Bad).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exfalso;apply Bad;apply(proj1(payment_dispatch_ranges start a x(proj1 M)Site eq_refl
(Meter x Past On ltac:(unfold lower in *;lia)(proj2 Lx)a b eq_refl Here Fetch (or_intror Range)))). }
assert(Fields:gas_cell u ev 112=gas_cell x ev 112 /\gas_cell u msg 32=gas_cell x msg 32).
{ destruct(classic(List.In(w2n b)log_bytes))as[InLog|Outside].
2:{ destruct(classic(w2n b=71))as[Self|NotSelf].
{ destruct(proj1 Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Self ev rec Entry Fr Gap)
as(bs0 & pl & rows & n & bo & arr & tx0 & lg & builder & msg0 & fence0 & first0 & Ix & T).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 71)))by(rewrite Fetch;unfold w2w;now rewrite Self).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
destruct(selfbalance_target input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fa Body Time Entry Fr Gap Ix T)as(Pointer & Field).
refine(conj Pointer(Field msg _));exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR). }
split.
2:{ destruct(classic(w2n b=93))as[Store|OtherStore].
2:{ destruct(N.eq_dec (w2n b) 60)as[CopyOp|OtherCopy].
{ assert(Copy:copy_ready a).
{ exact(proj1(payment_dispatch_ranges start a x(proj1 M)Site eq_refl
(Meter x Past On ltac:(unfold lower in *;lia)(proj2 Lx)a b eq_refl Here Fetch (or_intror(or_introl CopyOp))))). }
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 60)))by(rewrite Fetch;unfold w2w;now rewrite CopyOp).
exact(copy_recipient_dispatch input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Copy Fa Body ltac:(rewrite End in Cut;exact Cut) Entry Buf Fr Gap ActWarm IxLive FloorR). }
destruct(N.eq_dec (w2n b) 84)as[LoadOp|OtherLoad].
{ assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 84)))by(rewrite Fetch;unfold w2w;now rewrite LoadOp).
destruct(packet_owner_reserved start x bs tx msg fence first Full Stack Own)as(Resv & _).
assert(Ra:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Resv ev rec tail Chain)as(reg & Rt & All).
exists reg;split;[exact(preserve_reservations_frame x a bs tx msg fence first eq_refl reg Rt)|exact All]. }
destruct(LoadAt x Past On TimeX (conj Lx(conj Keys Targets)) a u eq_refl Site Fa Body
ltac:(rewrite End in Cut;exact Cut) ev rec tail Chain Ra)as(Cache & _).
pose proof ActWarm as(e & r & aa & ak & _ & _ & _ & Link).
pose proof(proj1(proj1 Link))as Event;unfold active_child in Event.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e))in Event.
rewrite E in Event;injection Event as <-.
destruct(receipt_load_from_owner input ctxt s0 k a ev rec bs rp rs rn ro ra tx rl rg msg fence first aa ak
D Site (proj2 Link) Cache)as(Head & CacheGap).
exact(sload_cache_recipient input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first
D Site Fa Body Entry Buf Fr Gap ActWarm FloorR U P ltac:(rewrite End in Cut;exact Cut) Head CacheGap). }
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(receipt_origin_readable head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(target_from_stack head bs msg x ev rec tail Targets Chain Missing). }
pose proof(active_warm_frame bs rp rs rn ro ra tx rl rg msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(companion_from_active x pc ev rec bs rp rs rn ro ra tx rl rg msg fence first Ax Entry)
as(_ & Links & W1 & W2).
pose proof(initialized_handler_layout input ctxt s0 k a bs rp rs rn ro ra tx rl rg msg fence first
D Site (handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
destruct(N.eq_dec (w2n b) 85)as[WriteOp|OtherWrite].
{ pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(dispatch_store_duties input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) U P (path_mapped _ _ _ _ M Site)
FloorR LeftJ RightJ
(store_driver_from_source input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive CallerLinks
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) U P (path_mapped _ _ _ _ M Site)
Jname ltac:(rewrite Body;rewrite End in Cut;exact Cut) (proj1(StoreCalls WriteOp))))as Duties.
exact(store_dispatch_recipient input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first
D Site Fa Body ltac:(rewrite End in Cut;exact Cut) Entry Buf Fr Gap ActWarm FloorR Cells
(store_calls_from_layout input ctxt s0 k lower a ev rec msg D Site U P
ltac:(rewrite Body;rewrite End in Cut;exact Cut) (handler_table_duties input ctxt s0 k lower a ev rec msg D Site U P
ltac:(rewrite Body;rewrite End in Cut;exact Cut) (path_mapped _ _ _ _ M Site) (ordinary_store_duties start lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail)) Duties)))). }
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|NotQuiet].
{ assert(TimeU:lower<=clock u)by(rewrite End in Cut;exact Cut).
pose proof(quiet_external_recipient input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2)as External.
pose proof(quiet_priced_recipient input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 External)as Priced.
pose proof(quiet_setup_recipient input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 Priced)as Setup.
refine(quiet_launch_word msg 32 input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 _).
right;refine(conj eq_refl(conj eq_refl(conj _(conj _ Setup)))).
- exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR).
- exists owns;exact(preserve_reservations_frame x a bs tx msg fence first eq_refl owns RuntimeAtX). }
destruct(classic(w2n b=241 \/w2n b=242))as[ValueCall|OtherPaid].
{ refine(payment_paid_word input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch ValueCall ev rec Entry Buf Fr Gap Arena msg 32 _).
assert(Root:receipt_root a msg)by(exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR)).
assert(Success:paid_success_duties a (w2n b) ev lower msg).
{ refine(receipt_sender_fields input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut) ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) Jname _).
intros h AtH En pre Prefix Time.
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch
ValueCall ev rec Entry Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & _ & _ & _ & Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buf Arena h pre AtH En Prefix Time))). }
assert(Writers:paid_account_duties a (w2n b) ev rec msg).
{ intros h AtH En.
exact(paid_account_words input ctxt s0 k lower a u h (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site AtH Body ltac:(rewrite End in Cut;exact Cut) ValueCall
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH)) En Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables
(readable_target_frame bs tx msg fence first x a ev eq_refl Target)). }
right;refine(conj eq_refl(conj Root(conj _ Success))).
exact(paid_recipient_setup input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut) ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) Root
(paid_warm_duties input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut) ValueCall Fr Gap Entry Arena CallLayout Links W1 W2
(paid_priced_duties input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut) ValueCall Fr Gap Entry Arena CallLayout Links W1 W2
(paid_external_duties input ctxt s0 k lower a u (w2n b) ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut) ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Writers)))). }
destruct(N.eq_dec (w2n b) 255)as[Suicide|OtherByte].
{ pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Suicide ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Suicide).
assert(Floors:destruct_floors a ev msg).
{ destruct Fields255 as(rt & stk & rest & l & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & c & d & Bal & _).
exact(packet_destruct_bounds x a ev msg rec eq_refl Packet
(proj1(proj1(proj2(proj1(proj1(proj2 Bal))))))). }
exact(destruct_root_recipient input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Fa Body ltac:(rewrite End in Cut;exact Cut) CallLayout Links
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) Jname Fields255 Floors). }
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|OtherAcc].
2:{ assert(Creation:w2n b=240 \/w2n b=245).
{ clear - Classify OtherByte OtherAcc OtherPaid NotQuiet Outside NotSelf OtherStore OtherCopy OtherLoad OtherWrite.
unfold payment_light_writer,launch_bytes in Classify;cbn[List.In]in Classify;intuition congruence. }
exact(payment_creation_recipient input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Creation ev rec Entry Buf Fr Gap Arena
bs rp rs rn ro ra tx rl rg msg fence first ActWarm (proj1(proj2(proj2 CallLayout)))
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) Links Jname FloorR). }
exact(recipient_dispatch input ctxt s0 k lower a u ev rec (w2n b) bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Acc Fetch Body ltac:(rewrite End in Cut;exact Cut) Entry Buf Fr Gap ActWarm IxLive FloorR). }
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 93)))by(rewrite Fetch;unfold w2w;now rewrite Store).
exact(transient_observe input ctxt s0 k a u ev rec bs rp rs rn ro ra tx rl rg msg fence first (msg+n2w 32)%w
D Site Fa Body Entry Fr Gap Tables LeftJ RightJ Jname Jcap (or_intror eq_refl)). }
destruct Classify as[Light|(_ & LaunchOp)];[exact(proj2(Watch Light)Outside)|].
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
- exact(payment_quiet_pointer input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Quiet ev rec Entry Buf Fr Gap Arena).
- destruct(classic(w2n b=241 \/w2n b=242))as[Two|Rest].
+ exact(payment_paid_word input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Two ev rec Entry Buf Fr Gap Arena ev 112 (or_introl(conj eq_refl eq_refl))).
+ refine(payment_creation_pointer input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch _ ev rec Entry Buf Fr Gap Arena).
unfold launch_bytes in LaunchOp;cbn[List.In]in LaunchOp|-*;intuition congruence. }
assert(Copy:copy_ready a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(proj1(payment_dispatch_ranges start a x(proj1 M)Site eq_refl
(Meter x Past On ltac:(unfold lower in *;lia)(proj2 Lx)a b eq_refl Here Fetch (or_intror(or_intror InLog))))). }
pose proof(proj1(proj2 Sites))as Log.
destruct(Log _ InLog head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Entry Fr Gap Copy)as(l & Logs).
assert(Range:160<=w2n b<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
destruct(log_target_cells start a u ev rec l (w2n b) bs tx msg fence first owns M Site Range Fetch
(path_mapped _ _ _ _ M Site) Fr Gap Entry Logs Buf Arena Copy Body
(preserve_reservations_frame x a bs tx msg fence first eq_refl owns RuntimeAtX))as(Pointer & Field).
exact(conj Pointer(Field(packet_log_target x a ev msg rec l eq_refl Packet Logs))). }
destruct Fields as(Ptr & Msg).
split;[|unfold gas_cell;rewrite(f_equal (@memory _ _) Frame:memory y=memory u);exact Msg].
apply(stack_same_frame head u y bs msg Frame).
assert(LocalMove:qbb a ev rec u ->target_stack head bs msg u).
{ intros((Out & Obs) & _).
refine(target_dispatch head bs tx msg fence first start x u Bank _ Msg Keys Targets).
intros p r Ap Cr;unfold active_child in Ap,E;rewrite E in Ap;injection Ap as <-.
rewrite Cur in Cr;injection Cr as <-;pose proof(proj1 Out)as(Et & Rt & _).
exact(conj Et(conj Rt(conj Obs Ptr))). }
destruct Classify as[Light|(Heavy & I)];[exact(LocalMove(proj1(Watch Light)))|].
destruct(classic(payment_launch_at a u(w2n b)))as[Success|Not].
2:{ apply LocalMove;exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena
I Not ev rec Entry Buf Fr Gap). }
refine(publication_targets_kind head start a u bs tx msg fence first lower ev rec tail root stack (w2n b)
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest _ Ptr Msg _
(payment_key_frame x a bs tx msg fence first eq_refl Keys)(stack_same_frame head x a bs msg eq_refl Targets)).
2:{ exact(ex_intro _ owns (preserve_reservations_frame x a bs tx msg fence first eq_refl owns RuntimeAtX)). }
destruct Success as(_ & L44 & L42 & L41 & LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x))).
{ intros([Q|Q] & C);[|exact(NCp(conj Q C))].
apply Heavy;unfold payment_light_writer;do 7 right;left;exact(conj (eq_sym Q) C). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:fp_floor(w2n fp)(globals(frame_call_state(before_selection(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached frame_dispatch_call(frame_call_state(before_selection(dec_clock x))pc)p s ->
calls_here p(strlit "frame_mem_alloc")args ->lower<=clock s ->guest_arenas s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(alloc_arenas start s p lower M(declaration_base _ _ _ D)U P Al(Qaa.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(dispatch_fp_mono _ u(w2n fp)lower None(path_code _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
exact(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch
L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Entry Nest Buf).
Qed.
End QOt.

Module QSd.
Import QayF Qb3E Qcx.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhU Qc1 Qgu QpJ QaT QbF Qdl Qb1 QbA QaR QJ Qac Qkf Qra QmD QNY QaHv QaVJ QOt QaFG Qrz QavY Qhf Qaa QaH QG Qdo.
Open Scope N_scope.
Import ListNotations.

Section Storage.
Context {F:Type}(start head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64) (Live:state 64 F->Prop).

 
Definition access_evidence (a:state 64 F) frames (byte:N) :=
(exists ws item,witness_storage_cache a bs ws item /\sourceBase<=w2n ws /\cache_placed a ws bs /\
(byte=85 ->exists floor kb address lo inner,write_guard a bs tx msg fence first frames address inner /\
floored_rows a bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner)) \/
((byte=84 ->receipt_cache_owner a bs pl rows n bo arr tx log builder msg fence first /\load_packet_gap a frames) /\
(byte=85 ->store_source a bs pl rows n bo arr tx log builder msg fence first (write_guard a bs tx msg fence first frames) /\
(reserved_chain a bs tx msg fence first frames ->high_cache_gap a msg frames))).

Definition receipt_access_sites :=
forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->
Live x ->live_history Live head x ->payment_key_stack bs tx msg fence first x ->target_stack head bs msg x ->
forall a u byte,state_frame a=state_frame x ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w byte)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
forall ev rec tail,current_chain x ev rec tail ->
((byte=84 /\reserved_chain a bs tx msg fence first ((ev,rec)::tail)) \/
(byte=85 /\exists y j pc, target_path x y u j pc /\banked_buffer_head start x /\
live_history Live head x /\enters_loop frame_guard y=true /\Live y)) ->
access_evidence a ((ev,rec)::tail) byte.

Lemma access_at_dispatch:
reached QG.entry_call start driver head ->w2n bs<=w2n log ->
(forall x,Live x ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first) ->
receipt_access_sites ->
load_packet_site start head lower bs pl rows n bo arr tx log builder msg fence first
(fun x=>payment_history Live head x /\payment_key_stack bs tx msg fence first x /\target_stack head bs msg x) /\
target_edges start head lower bs tx msg fence first (payment_history Live head) pl rows n bo arr log builder.
Proof.
intros At Gap Tables Sites;split.
- intros x Past On Time ((L & H) & Keys & Targets) a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(Sites x Past On Time L H Keys Targets a u 84 Eq Visit Fetch Call Low ev rec tail Chain
(or_introl(conj eq_refl R)))as[(ws & item & W & B & P & _)|(Read & _)].
+ refine(load_from_low_cache _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P _ R).
exact(preserve_reservations_frame x a bs tx msg fence first Eq _ (Tables x L)).
+ exact(Read eq_refl).
- intros x y j Past On Run Next (L & H) (Ly & _) Cut Work Bank Keys Targets
pc u op a Path Here Fetch Writer Body ev rec tail Chain Byte.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Bound:lower<=clock u)by(destruct Path as(_ & _ & End);rewrite End in Cut;exact Cut).
destruct(Sites x Past On ltac:(lia) L H Keys Targets a u 85 eq_refl
(Qaa.reached_trans _ _ _ _ _ _ At Here) Fa Body Bound ev rec tail Chain
(or_intror(conj eq_refl(ex_intro _ y(ex_intro _ j(ex_intro _ pc
(conj Path(conj Bank(conj H(conj Next Ly))))))))))as[(ws & item & W & B & P & Rows)|(_ & Store)].
+ destruct(Rows eq_refl)as(floor & kb & address & lo & inner & OK & Facts).
split;[exact(store_from_low_cache _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (write_guard a bs tx msg fence first ((ev,rec)::tail)) W B P Gap Facts OK)|].
intros ReservedAt w q (hp & _ & _ & _ & _ & Cache) p r I base len Rel d size Seg _.
pose proof(proj2(load_from_low_cache _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P
(preserve_reservations_frame x a bs tx msg fence first eq_refl _ (Tables x L)) ReservedAt))as Apart.
exact(Apart hp w q (cache_transfer a (state_frame a) hp w q eq_refl eq_refl eq_refl Cache)
base len d size (ex_intro _ p(ex_intro _ r(conj I Rel))) Seg).
+ exact(Store eq_refl).
Qed.
End Storage.
End QSd.

Module Qdx1.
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
Import QkF Qcx QkM QhU QhY QbzO QHG Qb3E Qre QpJ QoW QaE Qac QbL QSd Qkf Qb5U QayF QavY Qhf Qeh Qam Qar Qad.
Open Scope N_scope.
Import ListNotations.

Lemma access_mixed_cache {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames byte:
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
(forall ws item,live_cache s ws item ->forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(reserved_chain s bs tx msg fence first frames ->high_cache_gap s msg frames) ->
(byte=84 ->reserved_chain s bs tx msg fence first frames) ->
(byte=85 ->exists floor kb address lo,w2n log<=lo /\
(exists inner,floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner /\
(forall q,List.In q inner ->lo<=w2n(table_address q)) /\
write_guard s bs tx msg fence first frames address inner /\
forall ws item,live_cache s ws item ->forall r,List.In r inner ->
forall b len c k,instance_segments item b len ->instance_segments r c k ->
lo<w2n b+len ->segment_apart b len c k)) ->
access_evidence bs pl rows n bo arr tx log builder msg fence first s frames byte.
Proof.
intros Head Before High Read Write.
pose proof Head as(ws & item & Gaps & _ & Cache & _).
right;split;intro Byte.
- split;[exact Head|].
pose proof(High(Read Byte))as GapHigh.
destruct(Read Byte)as(owns & (hp & old & fresh & warm & _ & _ & _ & _ & TF & FM & _) & Above).
intros h w q Witness b len c k (p & r & I & Rel) Seg.
pose proof(proj2(Above p r I b len Rel))as Gap.
pose proof(cache_transfer (state_frame s) s h w q eq_refl eq_refl eq_refl Witness)as W.
destruct W as(K & (_ & Sl) & _ & _ & B & V & Str & T).
pose proof Cache as(top & _ & _ & _ & _ & K' & (_ & Sl') & _ & _ & B' & V' & Str' & T').
rewrite K in K';injection K' as <-.
assert(E:q=item).
{ refine(reusable_address_unique s h top q item
(conj B(conj V(conj Str(fresh_contents_reusable _ _ _ _ _ _ T))))
(conj B'(conj V'(conj Str'(fresh_contents_reusable _ _ _ _ _ _ T')))) _).
congruence. }
subst q;destruct(proj2(proj2(Gaps c k Seg)))as[New|Old].
+ exact(GapHigh w item Cache p r I b len Rel c k Seg New).
+ right;lia.
- split;[|exact High].
split;[exact Head|].
destruct(Write Byte)as(floor & kb & address & lo & Low & inner & Rows & Registered & OK & Clear).
exists ws,item,kb;split;[exact Cache|split].
+ exact(Before ws item Cache).
+ exists floor,address,lo,inner;split;[exact OK|split;[exact Rows|]].
intros r I b len c k Seg S.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & o & f & a & Lay) & _ & Ext & _) & _).
destruct(Ext hp o f a Lay)as(Group & _).
pose proof(proj1(proj1 Group r (in_or_app _ _ _ (or_introl I))))as Ready.
pose proof(reusable_segment_above_address s hp r c k Ready S).
pose proof(Registered r I).
destruct(N.le_gt_cases (w2n b+len) lo)as[Below|Above];[left;lia|].
exact(Clear ws item Cache r I b len c k Seg S Above).
Qed.

 



 
End Qdx1.

Module QZF.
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
Import Qcx Qavd Qas QDu Qre QpJ Qanl QoW QaE Qahd QSd Qkf QayF QYS Qdx1 QaVJ Qhf Qi0 QaH Qam Qar Qad.
Open Scope N_scope.
Import ListNotations.

 



 
Definition registered_gap {F}(s:state 64 F) prior (region:word 64->N->Prop):=
forall hp q,heap_ptr_at s hp ->reusable_instance_ready s hp q ->
registered_storage_table prior(table_address q) ->
apart_from region q.

Definition storage_observed {F}(s:state 64 F) (frames:list(word 64*word 64)) bs tx msg fence first lo b len:=
(reserved_chain s bs tx msg fence first frames /\exists p r,List.In(p,r)frames /\relocated_segment s p b len) \/
(lo<w2n b+len /\exists ws item,live_cache s ws item /\instance_segments item b len).

Lemma gap_rows {F}(s:state 64 F) bs pl rows n bo arr tx log buf address msg fence first lo prior:
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor lo prior ->
exists inner,floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo inner /\
(forall q,List.In q inner ->registered_storage_table prior(table_address q)).
Proof.
intros (rn & all & N & Cap & Dir & T & Rt & O & Ext & Cv) Floor.
destruct(registry_subset prior all)as(L & Spec).
exists L;split.
- exists prior;split;[|exact Floor].
exists rn;refine(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj _ _))))))).
+ intros hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
split.
* refine(group_sub s hp _ _ _ _ Gr);intros r J;apply in_app_or in J;apply in_or_app.
destruct J as[J|J];[left;exact(proj1(proj1(Spec r)J))|now right].
* intros r q J;exact(Ne r q(proj1(proj1(Spec r)J))).
+ intros p R;destruct(Cv p R)as(q & J & Eq);exists q;split;[apply Spec;now rewrite Eq|exact Eq].
- intros r J;exact(proj2(proj1(Spec r)J)).
Qed.

Theorem access_registered {F}(s:state 64 F) (frames:list(word 64*word 64)) bs pl rows n bo arr tx log buf msg fence first byte:
receipt_cache_owner s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall ws item,live_cache s ws item ->forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(reserved_chain s bs tx msg fence first frames ->high_cache_gap s msg frames) ->
(byte=84 ->reserved_chain s bs tx msg fence first frames) ->
(byte=85 ->exists address lo prior,w2n log<=lo /\
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\pointer_floor lo prior /\
registered_gap s prior (storage_observed s frames bs tx msg fence first lo)) ->
access_evidence bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s frames byte.
Proof.
intros Owner Loc High Read Write.
refine(access_mixed_cache _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Owner Loc High Read _).
intro Byte;destruct(Write Byte)as(address & lo & prior & Low & Live & Floor & Gap).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(inner & Rows & Reg).
exists first,(n2w 0),address,lo;split;[exact Low|].
exists inner;split;[exact Rows|split;[intros q I;exact(Floor _ (Reg q I))|]].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & o & f & a & Lay) & _ & Ext & _) & _).
destruct(Ext hp o f a Lay)as(Group & _).
assert(Clear:forall q,List.In q inner ->apart_from(storage_observed s frames bs tx msg fence first lo)q).
{ intros q I;exact(Gap hp q (proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)). }
split.
- intro R.
intros p r I base len Rel q Hit b k c m (-> & ->) Seg.
apply(Clear q Hit base len c m);[left;split;[exact R|exists p,r;auto]|exact Seg].
- intros ws item Cache r I b len c k Seg S Above.
apply(Clear r I b len c k);[right;split;[exact Above|exists ws,item;auto]|exact S].
Qed.

Lemma registered_parked {F}(s:state 64 F) (frames:list(word 64*word 64)) bs pl rows n bo arr tx log buf address msg fence first lo prior:
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor lo prior ->
reserved_chain s bs tx msg fence first frames ->
registered_gap s prior (storage_observed s frames bs tx msg fence first lo) ->
parked_journal s frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Live Floor R Gap.
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(inner & Rows & Reg).
refine(rows_parked s frames bs pl rows n bo arr tx log buf address msg fence first lo inner Rows _).
destruct Rows as(_ & (_ & _ & _ & _ & _ & (hp & o & f & a & Lay) & _ & Ext & _) & _).
destruct(Ext hp o f a Lay)as(Group & _).
intros q I b len c k Rel Seg.
exact(Gap hp q (proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)
b len c k (or_introl(conj R Rel)) Seg).
Qed.
End QZF.

Module QaVM.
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
Import QmO QGL QaLg Qavd Qi0 QY QhB QiZ Qyb QZ Qih Qdl QaK QcQ Qro Qct Q4j QFm QtK QIC QaQ QN QbD Qks Qad Ql7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Section Cleanup.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Definition pop_origin (u t:S) parent (hp:word 64):Prop:=
(forall b len,relocated_segment t parent b len ->relocated_segment u parent b len \/w2n hp<=w2n b) /\
exists l,gas_cell u parent 88=panSem.Word l /\gas_cell t parent 88=panSem.Word l /\
forall top,heap_ptr_at t top ->vector_origin u t l (w2n hp) top.



 
Definition pop_reservations (s t:S) ev bs tx msg fence first:=
forall owns,runtime_tables_owning s bs tx msg fence first owns ->
packet_segments s owns ->
exists more,runtime_tables_owning t bs tx msg fence first more /\
(forall b len,owns b len ->more b len) /\
(forall b len,packet_allocations t ev b len ->~packet_allocations s ev b len ->more b len).

Lemma pop_packet_state (s t:S) child top ev rec tail root stack bs tx msg fence first hp stop:
current_chain s child top ((ev,rec)::tail) ->
nested_frames root stack ((child,top)::(ev,rec)::tail) ->
packet_state s child top ((ev,rec)::tail) ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->receipt_order s ->
heap_ptr_at s hp ->heap_ptr_at t stop ->startup_stack t ev rec ->observed_equal s t ev rec ->
pop_origin s t ev hp ->pop_reservations s t ev bs tx msg fence first ->
receipt_packet_stack t msg /\packet_owner t bs tx msg fence first /\receipt_order t.
Proof.
intros Current Nested (_ & All & _) Floor (owns & Reg & Seg) Old Ptr Stop (Et & Ct & _) Obs Origin Move.
destruct(Move owns Reg Seg)as(more & New & Sub & Add).
destruct Reg as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & Room & Limit & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Advance:forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b).
{ destruct Origin as(Del & v & Pre & Post & Vec).
intros b len [I|(l & cap & Slot & Data & Size & Small & Low & Eq)].
- destruct(Del b len I);[left;now left|now right].
- rewrite Post in Slot;injection Slot as <-.
destruct(Vec stop Stop b cap Data Size Small)as[(D & C)|(Above & _)];[|now right].
left;right;exists v,cap;auto 8. }
destruct Origin as(_ & l & Slot & End & Vec).
destruct(Old child top _ Current)as(_ & (Big & Prior & Before) & _).
pose proof(proj2(proj2 Current))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(C:spill_chain s ev rec ((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(rest & Eq);injection Eq as <- <- <-;exact Rest. }
assert(Full:tail_full s tail)by exact(fun p r I=>All p r(or_intror I)).
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ C
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

assert(Only:forall e q rest,current_chain t e q rest ->e=ev /\q=rec /\rest=tail).
{ intros e q rest(E & R & Chain).
unfold active_child in Et,E;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-;auto. }
assert(Back:forall p r,List.In(p,r)tail ->forall b len,packet_allocations t p b len ->packet_allocations s p b len).
{ intros p r I;destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(parked_allocations_high s t ev p r High Fr Above (Full p r I)). }
split.
- intros e q rest Next p r I b len Item.
destruct(Only _ _ _ Next)as(-> & -> & ->).
destruct I as[Pair|I].
+ injection Pair as <- <-;destruct(Advance b len Item)as[A|Fresh];[|lia].
exact(Floor child top _ Current ev rec (or_intror(or_introl eq_refl)) b len A).
+ exact(Floor child top _ Current p r (or_intror(or_intror I)) b len (Back p r I b len Item)).
- split.
+ exists more;split;[exact New|].
intros e q rest Next p r I b len Item.
destruct(Only _ _ _ Next)as(-> & -> & ->).
destruct I as[Pair|I].
* injection Pair as <- <-;destruct(classic(packet_allocations s ev b len))as[A|Fresh].
-- exact(Sub b len(Seg child top _ Current ev rec (or_intror(or_introl eq_refl)) b len A)).
-- exact(Add b len Item Fresh).
* exact(Sub b len(Seg child top _ Current p r (or_intror(or_intror I)) b len (Back p r I b len Item))).
+ intros e q rest Next;destruct(Only _ _ _ Next)as(-> & -> & ->).
split.
* intros v d V D Cap;rewrite End in V;injection V as <-.
assert(Small:1<dimword 64)by reflexivity.
destruct(Vec stop Stop d 1 D Cap Small)as[(D0 & C0)|(_ & _ & Size & _)];[exact(Big l d Slot D0 C0)|lia].
* split.
-- refine(packet_order_back s t tail Prior _ Back).
intros p r I;destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(ample_parked s t ev p r High Fr Above (Full p r I)).
-- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|].
pose proof(Bounds a n(Seg child top _ Current p r (or_intror(or_intror I)) a n Back));lia.
Qed.
End Cleanup.
End QaVM.

Module Qboj.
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
Import Qa90 Qa8q Qc1 QbNf Qa9Z Q25 QY QU Qnz QZ Qaq Qih Qmg QKc QQ QNG QaVM Qhf Qi0 QN Qatw Qad.
Import Qpg Qyb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Definition pop_headers {F}(x y:state 64 F) ev:=
gas_cell y ev 136=gas_cell x ev 136 /\gas_cell y ev 88=gas_cell x ev 88 /\
(forall tab,gas_cell y ev 136=panSem.Word tab ->forall i,i<=80 ->gas_cell y tab i=gas_cell x tab i) /\
(forall l,gas_cell y ev 88=panSem.Word l ->forall i,i=0 \/i=16 ->gas_cell y l i=gas_cell x l i).

Lemma owned_pop_headers {F}(x y:state 64 F) ev rec:
full_packet x ev rec ->
(forall q,owned_packet_cell x ev q ->memory y q=memory x q) ->
pop_headers x y ev.
Proof.
intros(tab & k & n & o & c & z & w & Pub & _ & (_ & _ & _ & _ & Top) & _) Keep.
assert(D:gas_cell y ev 136=gas_cell x ev 136)by(apply Keep;left;exists tab;split;[exact Pub|right;now left]).
assert(L:gas_cell y ev 88=gas_cell x ev 88)by(apply Keep;left;exists tab;split;[exact Pub|now left]).
refine(conj D(conj L(conj _ _))).
- intros t Slot i Hi;rewrite D,Pub in Slot;injection Slot as <-.
apply Keep;left;exists tab;split;[exact Pub|right;right;left].
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
- intros l Slot i I;rewrite L in Slot.
apply Keep;right;exists l;split;[exact Slot|exists i;split;[destruct I as[->| ->];cbn;auto|reflexivity]].
Qed.

Lemma pop_headers_deletion {F}(x y:state 64 F) ev:
pop_headers x y ev ->
forall b len,relocated_segment y ev b len ->relocated_segment x ev b len.
Proof.
intros(Pub & _ & Copy & _) b len (d & k & n & o & c & S0 & K & N & O & C & Rest).
rewrite (Copy d S0) in K,N,O,C by lia.
exists d,k,n,o,c;rewrite <-Pub;auto 8.
Qed.

Lemma pop_headers_back {F}(x y:state 64 F) ev:
pop_headers x y ev ->
(forall b len,packet_allocations y ev b len ->packet_allocations x ev b len) /\
forall v d cap,gas_cell y ev 88=panSem.Word v ->gas_cell y v 0=panSem.Word d ->
gas_cell y v 16=panSem.Word(n2w cap) ->
gas_cell x ev 88=panSem.Word v /\gas_cell x v 0=panSem.Word d /\gas_cell x v 16=panSem.Word(n2w cap).
Proof.
intros H;pose proof H as(_ & Slot & _ & Copy).
assert(Log:forall v d cap,gas_cell y ev 88=panSem.Word v ->gas_cell y v 0=panSem.Word d ->
gas_cell y v 16=panSem.Word(n2w cap) ->
gas_cell x ev 88=panSem.Word v /\gas_cell x v 0=panSem.Word d /\gas_cell x v 16=panSem.Word(n2w cap)).
{ intros v d c S0 D C;rewrite <-Slot,<-(Copy v S0 0),<-(Copy v S0 16) by auto;auto. }
split;[|exact Log].
intros b len [I|(v & c & S0 & D & Size & More)].
- left;exact(pop_headers_deletion x y ev H b len I).
- destruct(Log v b c S0 D Size)as(A & B & C);right;exists v,c;auto 8.
Qed.

Lemma pop_between (s u z t:T) ev rec (hp h endhp:word 64) bs tx msg fence first:
frame_record ev ->full_packet u ev rec ->full_packet t ev rec ->
pop_headers s u ev ->
pop_headers z t ev ->
heap_ptr_at z endhp ->w2n hp<=w2n h ->
(forall top,heap_ptr_at t top ->w2n endhp<=w2n top) ->
collection_origin u z ev h ->return_reservation u z bs tx msg fence first ev ->
preserves_reservations z t bs tx msg fence first ->
pop_origin s t ev hp /\return_reservation s t bs tx msg fence first ev.
Proof.
intros Fr Before After Prefix Suffix Stop Floor Grow (Del & v & Open & Close & Vec) Add Pass.
destruct(pop_headers_back s u ev Prefix)as(Past & Pre).
destruct(pop_headers_back z t ev Suffix)as(Back & Post).
split.
- split.
+ intros b len D.
destruct(Del b len (pop_headers_deletion z t ev Suffix b len D))as[Old|New].
* left;exact(pop_headers_deletion s u ev Prefix b len Old).
* right;lia.
+ destruct Before as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (p & d & n & c & P & (D & _ & C) & _) & _).
destruct After as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (q & e & m & k & Q & (E & _ & K) & _) & _).
rewrite Open in P;injection P as <-.
pose proof(proj1(Post q e k Q E K))as H;rewrite Close in H;injection H as <-.
exists v;split;[exact(proj1(Pre v d c Open D C))|split;[exact Q|]].
intros top Ptr b cap Data Size Small.
destruct(Post v b cap Q Data Size)as(_ & B & L).
destruct(Vec endhp Stop b cap B L Small)as[(D0 & C0)|(A & Z & Min & Extra)].
* left;exact(proj2(Pre v b cap Open D0 C0)).
* right;specialize(Grow top Ptr);split;[lia|split;[lia|split;[exact Min|]]].
destruct Extra as[Big|One];[now left|right;exact(proj2(proj2(Pre v d 1 Open D One)))].
- intros b len A Min.
destruct(reservation_suffix u z t bs tx msg fence first ev Add Pass Back b len A Min)as[Old|New].
+ left;exact(Past b len Old).
+ now right.
Qed.

Lemma pop_same (s t:T) ev rec hp bs tx msg fence first:
frame_record ev ->full_packet t ev rec ->
pop_headers s t ev ->
pop_origin s t ev hp /\return_reservation s t bs tx msg fence first ev.
Proof.
intros Fr Packet Same.
destruct(pop_headers_back s t ev Same)as(Back & Header).
split;[|intros b len A Size;left;exact(Back b len A)].
split;[intros b len A;left;exact(pop_headers_deletion s t ev Same b len A)|].
destruct Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (q & d & n & c & P & (D & _ & C) & _) & _).
exists q;split;[exact(proj1(Header q d c P D C))|split;[exact P|]].
intros top Ptr b cap Data Size Small;left;exact(proj2(Header q b cap P Data Size)).
Qed.

Theorem pop_merge (s u z t:T) child parent previous bs pl rows n bo arr tx log builder msg fence first frames (hp:word 64):
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(incorporate_success_call,u)=(None,z) ->
full_packet t parent previous ->
pop_headers s u parent ->
pop_headers z t parent ->
(forall h,heap_ptr_at u h ->w2n hp<=w2n h) ->
(forall endhp top,heap_ptr_at z endhp ->heap_ptr_at t top ->w2n endhp<=w2n top) ->
preserves_reservations z t bs tx msg fence first ->
pop_origin s t parent hp /\return_reservation s t bs tx msg fence first parent.
Proof.
intros C In Pk M Fr Above Ch Ev I Logs Floor Run Final Prefix Suffix Low Grow Pass.
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _).
destruct(success_heap_growth u z h M Ptr Al Limit Run)as(top & P & A & Span).
exact(pop_between s u z t parent previous hp h top bs tx msg fence first Fr Pk Final Prefix Suffix
P (Low h Ptr) (fun last=>Grow top last P)
(return_collection u z parent previous h child M Fr Above Ev Ch Ptr Limit Al Pk Run)
(merge_reservation u z child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor Run) Pass).
Qed.
End Qboj.

Module QcEy.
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
Import QlA Qa90 Qc1 QGm QcAV QY QU Qnz Qyb Qaq Qih Qdl Qmg QKc QQ QtK QaVM Qboj QIC Qhf QN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Lemma pop_merge_inputs (s u:T) child top parent prev rest bs tx msg fence first:
current_chain s child top ((parent,prev)::rest) ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
frame_record parent ->full_packet u parent prev ->
pop_headers s u parent ->
preserves_regions s u bs tx msg fence first ->
reserved_chain u bs tx msg fence first [(parent,prev)] /\
reserved_log u bs tx msg fence first parent.
Proof.
intros C Floor (owns & R & Seg) Fr Full Same Pass.
destruct(Pass owns R)as(more & Ru & Sub).
destruct(pop_headers_back s u parent Same)as(Back & _).
assert(Both:forall b len,packet_allocations u parent b len ->more b len /\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[apply Sub;exact(Seg child top _ C parent prev (or_intror(or_introl eq_refl)) b len Old)|
exact(Floor child top _ C parent prev (or_intror(or_introl eq_refl)) b len Old)]. }
split.
- exists more;split;[exact Ru|].
intros p r [Eq|[]] b len Part;injection Eq as <- <-;exact(Both b len (or_introl Part)).
- intros l data cap Slot Data Size Small Low.
assert(A:packet_allocations u parent data (8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item & High);split;[exact High|exists more;auto].
Qed.

Theorem pop_merge_effect (s u z t:T) child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:
current_chain s child top ((parent,prev)::rest) ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
frame_record parent ->w2n child+280<=w2n parent ->
full_packet u parent prev ->full_packet t parent prev ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(incorporate_success_call,u)=(None,z) ->
pop_headers s u parent ->
pop_headers z t parent ->
(forall hp h,heap_ptr_at s hp ->heap_ptr_at u h ->w2n hp<=w2n h) ->
(forall endhp stop,heap_ptr_at z endhp ->heap_ptr_at t stop ->w2n endhp<=w2n stop) ->
preserves_regions s u bs tx msg fence first ->preserves_reservations z t bs tx msg fence first ->
preserves_regions s t bs tx msg fence first /\
(forall i,List.In i [32;152;160] ->gas_cell z msg i=gas_cell u msg i) /\
(forall hp,heap_ptr_at s hp ->pop_origin s t parent hp) /\
return_reservation s t bs tx msg fence first parent.
Proof.
intros C Floor Own Fr Gap Full Next M Ch I Run Prefix Suffix Low Grow Pass End.
destruct(pop_merge_inputs s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)
as(Chain & LogSpace).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & FM & MF & FH & _).
change(w2n h<=scratchStart)in Limit.
destruct(reserved_log_facts u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia) LogSpace)
as(Logs & Base).
destruct(success_reservations u z child parent prev bs pl rows n bo arr tx log builder msg fence first [(parent,prev)]
Chain (or_introl eq_refl) Full M Fr Gap Ch I Logs Base Run)as(Move & Words).
split.
- intros owns R;destruct(Pass owns R)as(more & U & Sub).
exists more;exact(conj(End more (Move more U))Sub).
- split;[exact Words|].
assert(H:forall hp,heap_ptr_at s hp ->pop_origin s t parent hp /\return_reservation s t bs tx msg fence first parent).
{ intros hp P;exact(pop_merge s u z t child parent prev bs pl rows n bo arr tx log builder msg fence first [(parent,prev)] hp
Chain (or_introl eq_refl) Full M Fr Gap Ch (proj1(proj1 I)) I Logs Base Run Next Prefix Suffix
(fun p=>Low hp p P) Grow End). }
destruct Own as(_ & (hp & _ & _ & _ & P & _) & _).
exact(conj(fun x Q=>proj1(H x Q))(proj2(H hp P))).
Qed.
End QcEy.

Module QblF.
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
Import QlA QbAm Qbi8 Qyb Qih Qdl Qul QFm QaVM QaQ QN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

 
Lemma reserve_pop_growth {F}(s t:state 64 F) ev rec bs tx msg fence first hp stop:
full_packet s ev rec ->full_packet t ev rec ->heap_ptr_at t stop ->ample_log s ev ->
pop_origin s t ev hp ->
preserves_regions s t bs tx msg fence first ->
(forall b len,packet_allocations t ev b len ->24<=len ->
packet_allocations s ev b len \/
(w2n msg+176<=w2n b /\exists owns,runtime_tables_owning t bs tx msg fence first owns /\owns b len)) ->
pop_reservations s t ev bs tx msg fence first.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (q & d0 & count & cap0 & Slot0 & (Data0 & _) & _) & _) (tab & k & n & o & c & z & w & Pub & Ready & _) Ptr Big
(_ & l & Pre & Post & Vec) Pass Growth owns R Seg.
destruct(Pass owns R)as(more & T & Sub).
exists(fun b len=>more b len \/(packet_allocations t ev b len /\~packet_allocations s ev b len)).
split;[|split;[intros b len H;left;exact(Sub b len H)|intros b len A Miss;right;exact(conj A Miss)]].
refine(collect_reservations t bs tx msg fence first more _ T _).
intros b len [I|(A & New)];[exists more;auto|].
assert(Room:24<=len).
{ destruct A as[D|(v & cap & Slot & Data & Size & Small & Low & ->)].
- exact(proj1(ready_extent t ev tab k n o c z w Pub Ready stop Ptr b len D)).
- rewrite Post in Slot;injection Slot as <-.
destruct(Vec stop Ptr b cap Data Size Small)as[(D & C)|(_ & _ & _ & [Min|One])].
+ exfalso;apply New;right;exists l,cap;auto 8.
+ lia.
+ rewrite Pre in Slot0;injection Slot0 as <-;exfalso;exact(Big l d0 Pre Data0 One). }
destruct(Growth b len A Room)as[Old|(_ & Back)];[contradiction|exact Back].
Qed.
End QblF.

Module Q6W.
Import QAH QaEu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnG QIP QGL QlA Qa90 QaBC QbgV Qa9Y Qa0J Qgu QY Qav QhB QiZ QZ Qfm Qbf QbF Qaq Qih Qdl Qak Qeq Qb1 QbA QQ QaR QcQ Qab Qul Qai Qct QJ QFm QtK QblF QaVM QIC Qi0 Qsb Qaa QN QG Qks Qad Ql7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma receipt_order_for_sep (y:T) frames:
packet_order y frames ->packets_ordered y frames.
Proof.
induction frames as[|[ev rec] tail IH];[exact(fun h=>h)|].
intros(_ & Old & High);exact(conj(IH Old)High).
Qed.

Definition receipt_pop_effect (x y:T) bs tx msg fence first parent prev (rest:list(word 64*word 64)):=
full_packet y parent prev /\
(forall p r,List.In(p,r)rest ->parked_words x y p) /\

preserves_regions x y bs tx msg fence first /\
(forall hp,heap_ptr_at x hp ->pop_origin x y parent hp) /\
return_reservation x y bs tx msg fence first parent.

Lemma receipt_pop_resume input ctxt s0 k cut head bs tx msg fence first (x y:T) j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from QG.entry_call start(cut+1) ->
saved_pair_words QG.entry_call start(cut+1) ->clean_residuals start cut ->
reached QG.entry_call start driver head ->
Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut+1<=clock y ->banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
(forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
frame_record parent ->w2n child+280<=w2n parent ->
startup_stack y parent prev ->observed_equal x y parent prev ->
gas_cell y msg 32=gas_cell x msg 32 /\receipt_pop_effect x y bs tx msg fence first parent prev rest) ->
gas_cell y msg 32=gas_cell x msg 32 /\packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order Effect.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(timed_clean_bank_watch input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(Obs:observed_equal x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:current_chain x child rec ((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(nested_records_above _ _ _ _ _ N parent prev (or_introl eq_refl))as(Above & Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(nested_frame_geometry _ _ _ Sub)as((_ & Gap & _) & _).
assert(St:startup_stack y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia) St Obs)as(Target & Parent & Keep & Pass & Origin & New).
split;[exact Target|].
pose proof Own as(_ & (hp & _ & _ & _ & Hp & _) & _).
specialize(Origin hp Hp).
destruct(proj2 Full _ _ _ C)as((old & _ & Packet & _) & (l & Place & Slot) & _).
assert(Placed:bank_placement y parent prev l /\gas_cell y parent 88=panSem.Word l).
{ split.
- intros base cap B Size.
apply(Place base cap).
+ rewrite <-B;unfold gas_cell;symmetry;apply W;right;exists 8;split;[now left|reflexivity].
+ rewrite <-Size;unfold gas_cell;symmetry;apply W;right;exists 232;split;[cbn;auto 6|reflexivity].
- destruct Origin as(_ & v & Open & Close & _);rewrite Slot in Open;injection Open as <-;exact Close. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Ct:current_chain y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl & T0);injection T0 as <- <- <-.
exact(transport_spill_links x y parent prev _ _ More (proj1(nested_link_cells _ _ _ _ _ Sub)) Obs). }
pose proof Own as(owns & R & _).
destruct(Pass owns R)as(_ & (stop & _ & _ & _ & Stop & _) & _).
destruct(Order child rec _ C)as(_ & (Big & _) & _).
pose proof(reserve_pop_growth x y parent prev bs tx msg fence first hp stop
(proj1(proj2 Packet) parent prev (or_introl eq_refl)) Parent Stop Big Origin Pass New)as Move.
pose proof(pop_packet_state x y child rec parent prev rest root _ bs tx msg fence first hp stop
C N Packet Floor Own Order Hp Stop St Obs Origin Move)as Post.
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M
(reached_trans _ _ _ _ _ _ H (buffer_prefix_reached head x Pre))).
assert(Tail:tail_full y rest).
{ refine(tail_full_reserved x y root stack0 parent prev rest hp Sub
(fun p r I=>proj1(proj2 Packet) p r (or_intror I)) Hp
(proj1(evaluate_invariants _ _ _ _ Run)) _ _ (fun p r b len I=>Keep p r I b len)).
- intros low A.
refine(resuming_marked_heap_floor frame_iteration (dec_clock x) y low _ (proj1 Mx) _ _ _ A Run Logic.I);
vm_compute;reflexivity.
- intros q Hi;apply Obs;split;[now right|];intro Eq;subst q.
rewrite frame_slot_offset in Hi by(pose proof(w2n_lt parent);lia);lia. }
pose proof(receipt_order_for_sep y _ (proj2(proj2 Post) parent prev rest Ct))as Ord.
pose proof(ordered_active_sep y parent prev rest Ord Parent Tail)as Sep.
split;[|exact Post].
exact(resume_packet start x y (cut+1) child rec parent prev rest M (declaration_base _ _ _ D)
U P ltac:(lia) ltac:(lia) Full C Obs St R9 (conj Parent(conj Tail Sep)) (ex_intro _ l Placed)).
Qed.
End Q6W.
