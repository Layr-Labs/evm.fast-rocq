From Candidate Require Import ProofBatch0097 ProofBatch0006 ProofBatch0000 ProofBatch0106 ProofBatch0023 ProofBatch0030 ProofBatch0029 ProofBatch0036 ProofBatch0013 ProofBatch0002 ProofBatch0004 ProofBatch0044 ProofBatch0022 ProofBatch0010 ProofBatch0073 ProofBatch0075 ProofBatch0088 ProofBatch0053 ProofBatch0101 ProofBatch0035 ProofBatch0025 ProofBatch0094 ProofBatch0091 ProofBatch0040 ProofBatch0102 ProofBatch0063 ProofBatch0065 ProofBatch0056 ProofBatch0057 ProofBatch0064 ProofBatch0012 ProofBatch0089 ProofBatch0021 ProofBatch0081 ProofBatch0078 ProofBatch0007 ProofBatch0014 ProofBatch0059 ProofBatch0069 ProofBatch0054 ProofBatch0098 ProofBatch0011 ProofBatch0031 ProofBatch0080 ProofBatch0055 ProofBatch0045 ProofBatch0096 ProofBatch0034 ProofBatch0038 ProofBatch0071 ProofBatch0070 ProofBatch0077 ProofBatch0092 ProofBatch0024 ProofBatch0041 ProofBatch0043 ProofBatch0103 ProofBatch0076 ProofBatch0003 ProofBatch0084 ProofBatch0095 ProofBatch0062 ProofBatch0001 ProofBatch0082 ProofBatch0058 ProofBatch0028 ProofBatch0050 ProofBatch0051 ProofBatch0052 ProofBatch0066 ProofBatch0060 ProofBatch0039 ProofBatch0099 ProofBatch0067 ProofBatch0032 ProofBatch0048 ProofBatch0027 ProofBatch0090 ProofBatch0005 ProofBatch0083 ProofBatch0086 ProofBatch0100 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src Require list.
From Stdlib Require ZArith.
From Galette.cakeml.semantics Require ast.

Module Qz2800.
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
Import Qz233b Qzd4 Qz3 Qz27ff Qz2ec Qz3d1 Qz18 Qz3d2 Qz5 Qz3be Qz3b9 Qz3c3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma raised_credit {F}(en z:state 64 F) child rec tail err:
mapped en ->current_chain en child rec tail ->separated_records child rec tail ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->
spendable z child<=spendable en child.
Proof.
intros M Ch Geo Run.
pose proof(proj2(create_finish_raised_meter child rec tail Geo en z err M Ch Run))as Bound.
destruct(caught_fee_frame en child z err M (proj1 Ch) Run)as(_ & _ & _ & Keep).
pose proof(proj1(placed_basic _ _ _ Geo))as Roof.
destruct Geo as(Fr & Gap & Old).
assert(Same:chain_weight z tail=chain_weight en tail).
{ apply(total_footprint en z tail _ Old).
intros a (Sep & _);apply Keep;intros i I;apply separated_live_slot;[exact Sep|exact Roof|cbn in I;lia]. }
assert(Bit:runnable_bit z child rec=runnable_bit en child rec).
{ unfold runnable_bit,cell_nat,gas_cell.
rewrite !Keep;[reflexivity| |].
all:intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_address in Eq by lia;lia. }
change(spendable z child+1+runnable_bit z child rec+chain_weight z tail<=
spendable en child+1+runnable_bit en child rec+chain_weight en tail)in Bound.
lia.
Qed.
End Qz2800.

Module Qz2801.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz2341 Qz48b Qzd4 Qz3 Qz1 Qz2340 Qz1ae Qz3c4 Qz493 Qzde Qz51 Qz50 Qz8c Qz8b1 Qz2dd Qz18 Qz3d2 Qz5 Qz3b9 Qz3c3 Qz3c7 Qz149 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import SourceSemantics.
Local Opaque guestAst.
Import alignment.
Import lemmas.
Import asm.
Import panLang.
Local Opaque guestAst guest_table evaluate.

Theorem refill_credit {F}(s t:state 64 F)child:
mapped s ->frame_record child ->active_child s child ->evaluate(deposit_refill,s)=(None,t) ->
spendable t child<=spendable s child.
Proof.
intros M Fr Ev Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(gas_cell en child 64)as[reg]eqn:R;destruct(gas_cell en child 192)as[spill]eqn:S.
pose proof(frame_slot_read en child 64 reg Ev (scalar_frame_access en child 64 M Fr ltac:(lia) eq_refl)R)as G.
pose proof(frame_slot_read en child 192 spill Ev (scalar_frame_access en child 192 M Fr ltac:(lia) eq_refl)S)as D.
change(spendable z child<=spendable en child).
rewrite(measured_fields en child reg spill R S);exact(refill_no_gain en z child reg spill rv Ev G D Body).
Qed.

Theorem halt_credit {F}(s t:state 64 F)child err:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "err")err ->evaluate(deposit_halt,s)=(None,t) ->
spendable t child<=spendable s child.
Proof.
intros M Fr Ev Err Run.
assert(Fn:FLOOKUP(code s)(strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _ (Var Local(strlit "err")) err _ Fn Err Run)as(rv & z & Body & ->).
set(en:=unary_entry s(strlit "err")err)in *.
destruct(gas_cell en child 64)as[reg]eqn:R;destruct(gas_cell en child 184)as[spent]eqn:S.
pose proof(frame_slot_read en child 64 reg Ev (scalar_frame_access en child 64 M Fr ltac:(lia) eq_refl)R)as G.
pose proof(frame_slot_read en child 184 spent Ev (scalar_frame_access en child 184 M Fr ltac:(lia) eq_refl)S)as D.
change(spendable z child<=spendable en child).
destruct(halt_exception_slots en z child spent reg err rv Ev eq_refl D G Body) as(Zero & _).
pose proof(halt_keeps_spill en z child spent reg err rv Ev eq_refl D G Body) as Spill.
unfold spendable,cell_nat;change(memory z(child+n2w 64)%w) with (gas_cell z child 64) in Zero;rewrite Zero,Spill,R;cbn;lia.
Qed.

Theorem recovery_credit {F}(s t:state 64 F) child err empty:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "err")err ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(recovery_suffix,s)=(None,t) ->
spendable t child<=spendable s child.
Proof.
intros M Fr Ev Err Empty Run.
destruct(sequence_normal_parts _ _ _ _ Run)as(v & Refill & End).
destruct(sequence_normal_parts _ _ _ _ End)as(w & Halt & Clear).
destruct(refill_frame s v child M Fr Ev Refill)as(Gv & Wv).
assert(Ev':active_child v child)by(unfold active_child;now rewrite Gv).
assert(Errv:has_word v(strlit "err")err).
{ unfold has_word;rewrite(frame_slot_sound _ deposit_refill eq_refl _ _ _ Refill Logic.I);exact Err. }
destruct(halt_frame v w child err (mapped_preserved _ _ _ _ Refill M) Fr Ev' Errv Halt)as(Gw & Flag & Ww).
assert(Ew:active_child w child)by(unfold active_child;now rewrite Gw,Gv).
assert(EmptyW:FLOOKUP(globals w)(strlit "evm_empty")=Some(ValWord empty))by(now rewrite Gw,Gv).
destruct(sequence_normal_parts _ _ _ _ Clear)as(z & A & B).
destruct(store_keeps_bindings _ _ _ _ A)as(_ & G).
destruct(store_keeps_bindings _ _ _ _ B)as(_ & J).
assert(Ez:active_child z child)by(unfold active_child;rewrite G;exact Ew).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval _ _ _ 120 Ew) (EmptyW:eval w (Var Global(strlit "evm_empty"))=_) A)as(_ & _ & X).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval _ _ _ 128 Ez) (eq_refl:eval z (panLang.Const(n2w 0))=_) B)as(_ & _ & Y).
pose proof(refill_credit s v child M Fr Ev Refill)as A1.
pose proof(halt_credit v w child err (mapped_preserved _ _ _ _ Refill M) Fr Ev' Errv Halt)as A2.
assert(Keep:spendable t child=spendable w child).
{ unfold spendable,cell_nat,gas_cell;rewrite !Y,!X by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity. }
lia.
Qed.
End Qz2801.

Module Qz2802.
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
Import Qz2342 Qz233e Qz1736 Qz182c Qz2800 Qz2801 Qz8b7 Qzd4 Qz3 Qz1 Qz1e83 Qz2340 Qz499 Qz493 Qz4a Qzde Qz3df Qz3d1 Qz8b1 Qz2dd Qzd52 Qz18 Qz3d2 Qz54 Qz55 Qz5 Qz3b9 Qz3c3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Theorem caught_deposit_credit(s en z h last t:state 64 F) child err empty rec tail:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
current_chain s child rec tail ->separated_records child rec tail ->
spendable t child<=spendable s child.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Chain Geo.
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
pose proof(recovery_credit u last child err empty Mu Fr Au Erru Eu Tail)as Deb.
assert(U:spendable u child=spendable h child).
{ unfold spendable,cell_nat,gas_cell;destruct Fr as(L & Roof & _).
change(w2n child+280<=2965299200)in Roof.
pose proof(proj1 High)as Hhi;change(forall a,scratchStart<=w2n a ->memory u a=memory h a)in Hhi;rewrite !Hhi by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Pre;exact M).
assert(Eq:memory_globals en=memory_globals s)by(change(memory_globals(state_frame en)=memory_globals(state_frame s));now rewrite Pre).
pose proof(proj1(same_memory_chain s en child rec tail Eq Chain))as Ce.
pose proof(raised_credit en z child rec tail _ Me Ce Geo Run)as R.
change(spendable(state_frame t)child<=spendable(state_frame s)child).
rewrite End,<-Pre.
change(spendable last child<=spendable en child).
change(spendable u child=spendable(state_frame h)child)in U;rewrite Caught in U.
change(spendable u child=spendable z child)in U;lia.
Qed.
End Handler.
End Qz2802.

Module Qz2803.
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
Import Qz2802 Qz2542 Qz2543 Qz2544 Qz1736 Qz182c Qz8b7 Qzd4 Qz1 Qz467 Qz325 Qz4a Qzde Qz3d1 Qz8b1 Qzd52 Qz18 Qz3d2 Qz81 Qz5 Qz3b9 Qz3c3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Prefix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Theorem deposit_credit (s en mid:state 64 F)child message empty rec tail:
code s=guest_table ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s creation_finish_prefix en ->has_word en(strlit "kind")(n2w 2) ->
has_word en(strlit "child")child ->has_word en(strlit "msg")message ->
evaluate(creation_finish_prefix,en)=(None,mid) ->
current_chain en child rec tail ->separated_records child rec tail ->
returned_deposit s en mid child message \/ spendable mid child<=spendable en child.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Chain Geo.
destruct(classic(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(creation_failed_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)
as((Gm & Pres) & (High & Keys & _) & Replay & Records & Pass).
pose proof High as Hhi.
change(forall a,scratchStart<=w2n a ->memory mid a=memory en a)in Hhi.
destruct Fr as(L & Roof & _);change(w2n child+280<=2965299200)in Roof.
unfold spendable,cell_nat,gas_cell;rewrite !Hhi by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
destruct(deposit_frames _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(caught_deposit_credit head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en d done h last mid child err empty rec tail Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Chain Geo).
Qed.
End Prefix.
End Qz2803.

Module Qz2804.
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
Import Qz21de Qz2541 Qz2545 Qz2803 Qz2544 Qz1736 Qz182c Qz2540 Qz200d Qz2343 Qz2344 Qz182f Qz184b Qz253f Qz253d Qz21f7 Qz8b7 Qzd4 Qz1 Qz467 Qz325 Qz148 Qz4a Qz3df Qz3d1 Qz8b1 Qzd52 Qz18 Qz487 Qz3d2 Qz81 Qz54 Qz55 Qz6f5 Qz5 Qz3c3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context (head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Definition metered_transition (s z:S) child rec parent prev message result:Prop:=
exists en mid,reached finish_body s creation_finish_prefix en /\state_frame en=state_frame s /\
has_word en(strlit "kind")(n2w 2) /\has_word en(strlit "child")child /\has_word en(strlit "msg")message /\
evaluate(creation_finish_prefix,en)=(None,mid) /\Live en /\G en /\
(~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->
spendable mid child<=spendable s child /\G mid /\recovery_safe en mid child /\call_records en mid tx msg /\gas_cell mid child 160<>panSem.Word(n2w 0) /\
preserves_reservations en mid bs tx msg fence first /\replay_extension en mid bs tx msg /\
exists u last,reached finish_body s finish_dispatch u /\
has_word u(strlit "child")child /\ has_word u(strlit "kind")(n2w 2) /\ has_word u(strlit "msg")message /\
state_frame u=state_frame(switch_parent mid parent prev) /\
evaluate(finish_dispatch,u)=(Some result,last) /\ state_frame last=state_frame z /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\
saved_exit s u parent prev bs tx msg fence first).

Theorem metered_switch (before s z:S) child rec parent prev message result rest:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
evaluate(finish_body,s)=(Some result,z) ->
current_chain s child rec ((parent,prev)::rest) ->separated_records child rec ((parent,prev)::rest) ->
metered_transition s z child rec parent prev message result.
Proof.
intros M Gs Ls Fit Before After Low Ord (J & ev & r & p & pr & k & m & (_ & _ & (empty & Empty) & _) & _) (_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link) Flow Run Chain Geo.
destruct(creation_cut s z child rec parent prev message result (proj1 M) Flow Cur A Link Run)
as(en & mid & Path & Frame & K & Ch & Ms & Pre & Next).
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s en Frame Ls)as Le.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge _)))))))).
intro Fail.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
pose proof(f_equal (@memory _ _)Frame:memory en=memory s)as Mem.
assert(Ae:active_child en child)by(change(active_child(state_frame en)child);rewrite Frame;exact A).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty))by(rewrite(f_equal (@globals _ _)Frame:globals en=globals s);exact Empty).
assert(Eq:memory_globals en=memory_globals s)by(change(memory_globals(state_frame en)=memory_globals(state_frame s));now rewrite Frame).
pose proof(proj1(same_memory_chain s en child rec _ Eq Chain))as Ce.
split.
{ destruct(deposit_credit head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en mid child message empty rec _ (proj1 M) Me Ge Le Fit Before After Low Ord Fc Ae Ee Path K Ch Ms Pre Ce Geo)
as[Normal|Pay].
- exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))).
- change(spendable mid child<=spendable(state_frame s)child);rewrite <-Frame;exact Pay. }
destruct(deposit_outcome head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en mid child message empty (proj1 M) Me Ge Le Fit Before After Low Ord Fc Ae Ee Path K Ch Ms Pre)
as[Normal|(Gm & High & Records & Flag & Pres & Replay)].
{ exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))). }
refine(conj Gm(conj High(conj Records(conj Flag(conj Pres(conj Replay _)))))).
assert(Hi:forall a,scratchStart<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite <-Mem;exact(proj1 High a H(recovery_away child a Fc L)). }
destruct Fp as(Lp & Roof & _).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:gas_cell mid rec 8=panSem.Word prev).
{ rewrite <-(proj1(proj2 Link));unfold gas_cell;apply Hi;rewrite frame_slot_offset by lia;lia. }
destruct(Next R8)as(u & last & At & Ev & Rc & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer).
exists u,last;refine(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _))))))))).
assert(Mu0:memory u=memory mid)by exact(f_equal (@memory _ _) U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a ([(i & Small & ->)|HighA] & _);rewrite Mu0;apply Hi;try rewrite frame_slot_offset by lia;lia.
- refine(preserve_reservations_trans s en u _ _ _ _ _ (preserve_reservations_frame _ _ _ _ _ _ _ Frame) _).
refine(preserve_reservations_trans en mid u _ _ _ _ _ Pres _).
exact(preserve_reservations_trans _ _ _ _ _ _ _ _ (proj1(switch_keeps_reservations mid parent prev bs tx msg fence first))
(preserve_reservations_frame _ _ _ _ _ _ _ U)).
- intros i I;unfold gas_cell;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
pose proof(joint_to_reads s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first J)as Reads.
exact(proj2(Replay(proj1(replay_frame s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold gas_cell;rewrite Mu0;apply Hi;rewrite frame_slot_offset by lia;lia.
Qed.
End Switch.
End Qz2804.

Module Qz2805.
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
Import Qz25ac Qz2545 Qz27fb Qz27fd Qz2804 Qz2540 Qz200d Qz2344 Qz184b Qz253f Qz2548 Qz25a9 Qz21f7 Qz8b7 Qzd4 Qz4a Qz8b1 Qz127b Qz1305 Qz133e Qz18 Qz1311 Qz487 Qze93 Qz54 Qzf0d Qz5 Qz3b9 Qz3c3 Qz12c1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem failed_creation_meter (before s z head:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:
mapped s ->return_bank s parent prev ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
metered_transition head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
saved_exit s z parent prev bs tx msg fence first /\
gas_cell z parent 32=gas_cell s parent 32 /\ spendable z parent<=spendable s parent+spendable s child.
Proof.
intros M0 B0 E0 R0 F0 T0 N0;split.
{ refine(proj1(failed_creation_saved before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M0 B0 E0 R0 F0 _ N0)).
destruct T0 as(en & mid & Path & Frame & K & Ch & Ms & Pre & Le & Ge & Failed).
exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(fun H=>proj2(Failed H)))))))))). }
revert M0 B0 E0 R0 F0 T0 N0.
intros M Bank (Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & _)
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
set(Credit:=fun y:S=>gas_cell y parent 32=gas_cell s parent 32 /\spendable y parent<=spendable s parent+spendable s child).
change(Credit(state_frame z));rewrite <-End;change(Credit last).
refine(meter_failed_creation parent prev Gap Credit _ u last child ew result Um Ku Cu Eu Fu Fr (proj1 Initial) _ Flow Dispatch).
{ intros a b Same;unfold Credit,spendable,cell_nat;rewrite !Same by(cbn;tauto);auto. }
intros x y o Eq Name Arm Ok.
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
destruct(failed_arm_meter mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Above)as(_ & Len & Pay).
unfold Credit;split.
- rewrite Len;unfold gas_cell;rewrite MemX;apply Slot;lia.
- assert(P:spendable x parent=spendable s parent).
{ unfold spendable,cell_nat;rewrite <-(Slot 64 ltac:(lia)),<-(Slot 192 ltac:(lia));unfold gas_cell;now rewrite MemX. }
assert(C:spendable x child=spendable mid child)by(unfold spendable,cell_nat,gas_cell;now rewrite MemX).
lia.
Qed.
End Qz2805.

Module Qz2806.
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
Import Qz18d Qz1f46 Qz1279 Qzd4 Qz3 Qz136a Qz1365 Qz1 Qz6c0 Qz1273 Qz1366 Qz2b2 Qz4a Qzde Qz1376 Qz8b1 Qz1305 Qz1323 Qz18 Qz136b Qz135a Qz1350 Qz136c Qz2ac Qz136f Qz10 Qz1364 Qz3d2 Qz1353 Qz81 Qz6f5 Qz1b3e Qz1981 Qze3 Qz5 Qz489 Qz2038 Qzc Qz3b9 Qz3c3 Qz486 Qz159 Qz1c7 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

(* Refund stores may touch both balance words. Only the suffix starting
   after repayment must preserve them while merging logs and deletions. *)
Definition paid_slots (parent a:word 64):Prop:=
a=(parent+n2w 88)%w \/a=(parent+n2w 64)%w \/a=(parent+n2w 192)%w.
Theorem paid_scratch_merge {F}(s t:state 64 F) parent child hp:
let P:=paid_slots parent in
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->active_child s parent ->has_word s(strlit "child")child ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
P(parent+n2w 88)%w ->(forall a,P a ->a<>(parent+n2w 96)%w) ->
owned_merge_log s parent P ->repayment_union_sites s P ->
evaluate(incorporate_success_call,s)=(None,t) ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros P M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(success_call_entered incorporate_success_call s s t child None (proj1 M) Ch (reached_root _ _) Run (or_introl eq_refl))as Visit.
destruct(source_work_total statement_steps incorporate_success_call s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & -> & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(en:=success_entry s child)in *;change(evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof Ev as Evc;change(active_child en parent)in Evc.
assert(Ch0:has_word en(strlit "child")child)by reflexivity.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:separate_child parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(success_merge_cut en z parent child rv (proj1 Me) Evc Ch0 Sep)as(u & last & Cut & Back & Cu & Credit & At & Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(scalar_frame_access en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(repayment_keeps_owned_log en u parent P Fr Prefix Own)as Owned.
pose proof(owned_log_repayment_scratch s u last parent hp rv P M Fr Ev Hp Hi Band Pub Away Union (reached_trans _ _ _ _ _ _ Visit At) Owned Cut)as Keep.
assert(Same:spendable z parent=spendable u parent).
{ unfold spendable,cell_nat,gas_cell;rewrite Back,(Keep _ (or_intror(or_introl eq_refl))),(Keep _ (or_intror(or_intror eq_refl)));reflexivity. }
change(spendable z parent<=spendable en parent+spendable en child);rewrite Same;exact Credit.
Qed.

Theorem successful_repayment_meter {F}(u t:state 64 F) child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(incorporate_success_call,u)=(None,t) ->
spendable t parent<=spendable u parent+spendable u child.
Proof.
intros C In Pk Low Gap Mu Fr Above Ch I Logs Floor Run.
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & _ & Limit & _).
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
set(P:=paid_slots parent).
assert(Where:forall a,P a ->w2n parent<=w2n a /\w2n a<>w2n parent+96).
{ intros a [->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:forall a,P a ->scratchStart<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->a<>(parent+n2w 96)%w).
{ intros a A Eq;specialize(Where a A);subst a;rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Pk as(tab & kk & nn & oo & cc & sz & st & Htab & Ready & Order0 & OwnLog & Bound & Later & Clear).
pose proof Order0 as(_ & O0 & N0 & K0 & Tb).
assert(Log:owned_merge_log u parent P).
{ destruct OwnLog as(l & data & count & cap & Slot & Vec & Ll & Top & Pos & Fit & Span & Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a A [(j & J & ->)|Cell];specialize(Where _ A).
- cbn in J;rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- lia. }
assert(Union:repayment_union_sites u P).
{ pose proof(pair_owned u parent previous(full_pair u parent previous Pk))as Own0.
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold gas_cell in Htab;now rewrite Htab).
assert(D0:Qz136a.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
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
assert(Re:deletion_ready en tab kk nn oo cc sz st).
{ refine(bounded_deletion_frame u en tab kk nn oo cc sz st Ready(reached_domain _ _ _ _ At)_ _).
- intros low(h & H & B & _);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists kk,nn,oo,cc,sz,st;split;[exact Re|].
intros a A;specialize(Where _ A).
split;[change(w2n heap_limit)with scratchStart;lia|unfold table_apart,seg_apart;lia]. }
exact(paid_scratch_merge u t parent child hp Mu Fr Above (proj1(proj1 I)) Ch Ptr Limit
(fun a A=>or_intror(High a A)) (or_introl eq_refl) Away Log Union Run).
Qed.
End Qz2806.

Module Qz2807.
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
Import Qz182c Qz2806 Qz27fa Qz253f Qz2548 Qz25a9 Qz25b0 Qz1f45 Qz1f46 Qz8b7 Qzd4 Qz492 Qz1 Qz131b Qz2b4 Qz2b2 Qzde Qz1376 Qz1305 Qz18 Qz494 Qz1364 Qz1981 Qz5 Qz3c3 Qz134d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem returned_arm_meter (head u v:state 64 HostMemory.HostMemory) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
return_bank u parent previous ->gas_cell u parent 216=Word(n2w 0) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(returned_message_arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
saved_exit u v parent previous bs tx msg fence first /\
gas_cell v parent 32=gas_cell u parent 32 /\spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
split.
{ exact(returned_arm_saved head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok). }
unfold returned_message_arm in Arm.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(ZeroC:gas_cell c parent 216=Word(n2w 0))by(rewrite Fields by(unfold success_parent_fields;cbn;tauto);exact Zero).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
destruct(result_meter bs pl rows n bo arr tx log builder msg fence first c v cleanup_result parent previous o
(or_intror eq_refl) (mapped_preserved _ _ _ _ Succ Mu) Fr Low Gap Bc Ic ZeroC Tail Ok)as(Len & Pay).
rewrite Len,Pay;split;[apply Fields;unfold success_parent_fields;cbn;tauto|].
exact(successful_repayment_meter u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ).
Qed.
End Qz2807.

Module Qz2808.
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
Import Qz27fb Qz27fc Qz182c Qz2540 Qz182f Qz2807 Qz253f Qz25ad Qz253d Qz2548 Qz25aa Qz25a9 Qz2546 Qz21f7 Qz1f46 Qz107e Qz8b7 Qzd4 Qz325 Qz1376 Qz8b1 Qz127b Qz1305 Qz18 Qz1311 Qz204f Qz487 Qz494 Qz48c Qz1364 Qz81 Qz54 Qz1576 Qz1981 Qz5 Qz1314 Qzdde Qz3b9 Qz3c3 Qz12c1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem message_finish_meter (head before s t:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
child rec parent previous kind message rest result:
return_parent before s child rec parent previous kind message rest ->
kind<>n2w 2 ->return_bank s parent previous ->mapped s ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_body,s)=(Some result,t) ->
saved_exit s t parent previous bs tx msg fence first /\
gas_cell t parent 32=gas_cell s parent 32 /\ spendable t parent<=spendable s parent+spendable s child.
Proof.
intros Head Kind Bank M Pl Bo Gs Ready Flow Run.
pose proof Head as(C & L & _ & _ & _ & _ & Ahead & _ & _ & A & R & EnLink).
set(builder:=BuilderKeyBuffer buf)in *.
set(G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
destruct Ready as(Joint & e & r & p0 & prev & k & m & Stack & Link &
Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & Floor & Rlog).
pose proof Stack as(Ev0 & Cur0 & _);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & P16 & P40).
pose proof EnLink as(L0 & L8 & L16 & L40).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
rewrite L16 in P16;injection P16 as <-;rewrite L40 in P40;injection P40 as <-.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words s t child rec parent previous kind message result OK (proj1(proj2 Stack))(proj1 Stack) EnLink Kind Run)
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
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(BankU:return_bank u parent previous).
{ apply(return_bank_frame s u parent previous);[intros;unfold gas_cell;now rewrite Mem|exact Bank]. }
assert(Initial:saved_exit s u parent previous bs tx msg fence first).
{ refine(conj Ev(conj Cur(conj _(conj _(conj _ _))))).
- intros a H;now rewrite Mem.
- exact(preserve_reservations_trans s (switch_parent s parent previous) u _ _ _ _ _
(proj1(switch_keeps_reservations s parent previous bs tx msg fence first))
(preserve_reservations_frame _ _ _ _ _ _ _ Frame)).
- intros;unfold gas_cell;now rewrite Mem.
- intros;unfold gas_cell;now rewrite Mem. }

set(Credit:=fun z:S=>gas_cell z parent 32=gas_cell s parent 32 /\ spendable z parent<=spendable s parent+spendable s child).
assert(Arms:forall p v o,(p=failed_message_arm \/p=returned_message_arm) -> reached finish_body s p u ->
evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
(saved_exit s v parent previous bs tx msg fence first /\ Credit v) /\(o=None ->selected_output_range v scratchStart(w2n previous))).
{ intros p v o Which LocalSite Arm Ok;split.
2:{ intro Eq;subst o;exact(saved_output_range head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf). }
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
assert(H:saved_exit u v parent previous bs tx msg fence first /\ gas_cell v parent 32=gas_cell u parent 32 /\
spendable v parent<=spendable u parent+spendable u child).
{ destruct Which as[->| ->].
- exact(failed_arm_meter s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu BankU Zero View Arm Ok Above).
- exact(returned_arm_meter head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu BankU Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Ok).
}
destruct H as(Out & Len & Pay);split;[exact(saved_exit_trans s u v _ _ _ _ _ _ _ Initial Out)|].
unfold Credit;unfold spendable,cell_nat,gas_cell in Len,Pay |- *;rewrite Mem in Len,Pay;auto. }
assert(SizeP:w2n parent+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- refine(saved_exit_frame s last t _ _ _ _ _ _ _ (eq_sym End) _).
refine(saved_message_dispatch s bs tx msg fence first parent previous Low Gap Limit finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
intros p v o W J E F;destruct(Arms p v o W J E F)as((H & _) & D);auto.
- change(Credit(state_frame t));rewrite <-End.
change(Credit last).
refine(meter_message_dispatch parent previous Gap Credit _ finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
+ intros x y Same;unfold Credit,spendable,cell_nat;rewrite !Same by(cbn;tauto);auto.
+ intros p v o W J E F;destruct(Arms p v o W J E F)as((_ & H) & D);auto.
Qed.
End Qz2808.

Module Qz2809.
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
Import Qz238c Qz182c Qz2806 Qz27fa Qz2548 Qz25a9 Qz1f45 Qz1f46 Qz8b7 Qzd4 Qz492 Qz1 Qz131b Qz495 Qz2b2 Qz4a Qzde Qz1376 Qz8b1 Qz1305 Qz18 Qz1364 Qze93 Qz1981 Qz5 Qz3b9 Qz3c3 Qz134d Qz238b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_result_slots (s t:S) ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,List.In i [32;64;192] ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr (Act & Cur & (empty & Emp) & Stack) Low Gap Bank Run Flow.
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
intros i I;unfold gas_cell;rewrite(f_equal (@memory _ _)End:memory t=memory z).
fold (gas_cell z ev i);rewrite(discard_push_meter_slots x z [Var Local(strlit "av")] ev rec r Mx Fr Sx Gap Bk Push Flow i ltac:(cbn in I;lia)).
apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
Theorem normal_arm_credit (head u v:state 64 HostMemory.HostMemory) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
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
gas_cell v parent 32=gas_cell u parent 32 /\spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(cleanup_step_then incorporate_success_call create_success_tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
pose proof(creation_result_slots c v parent previous o (mapped_preserved _ _ _ _ Succ Mu)
Fr (proj1 Ic) Low Gap Bc Tail Ok)as Slots.
split;[rewrite Slots by(cbn;tauto);apply Fields;unfold success_parent_fields;cbn;tauto|].
pose proof(successful_repayment_meter u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)as Pay.
unfold spendable,cell_nat in Pay|-*;rewrite !Slots by(cbn;tauto);exact Pay.
Qed.
End Qz2809.

Module Qz280a.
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

Import Qz27fc Qzd4 Qzd2 Qz17c Qz1 Qz495 Qz3e4 Qz148 Qz2b4 Qzde Qz8b1 Qz48a Qz18 Qz54 Qz5 Qzf0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context (KeepGood:forall s t, (forall i,List.In i [32;64;192] ->gas_cell t parent i=gas_cell s parent i) -> Good s -> Good t).
Local Lemma good_frame(s t:S):state_frame t=state_frame s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold gas_cell;now rewrite(f_equal (@memory _ _)Eq:memory t=memory s). Qed.
Lemma normal_creation_choice (s t:S) child empty o:
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160=panSem.Word(n2w 0) ->
(forall x u,state_frame x=state_frame s ->has_word x(strlit "child")child ->
has_word x(strlit "empty")empty ->evaluate(successful_create_result,x)=(o,u) ->Good u) ->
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
eapply good_frame with (s:=v);[reflexivity|exact(Arm x v eq_refl Cx Ex Choice)].
Qed.

Theorem meter_normal_creation (s t:S) child empty r:
mapped s ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160=panSem.Word(n2w 0) ->
frame_record parent ->active_child s parent ->
(forall x u o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
has_word x(strlit "empty")empty ->evaluate(successful_create_result,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(dispatch_before_release,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(normal_creation_choice s u child empty o K Ch Empty Flag
(fun x z E C Emp R=>Arms x z o E C Emp R F) B F). }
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
End Qz280a.

Module Qz280b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4b0 Qz233b Qz1aed Qz48b Qzd4 Qz3 Qz1 Qz88c Qz201e Qzde Qz49b Qze50 Qz8b1 Qz2dd Qz18 Qz2ac Qz1e84 Qz27fe Qz81 Qz6e3 Qz55 Qz497 Qz5 Qz3b9 Qz3c3 Qz8f.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import extra.
Local Opaque evaluate guest_table.
Lemma product_fee_credit {F} fee op args (s t:state 64 F) ev:
mapped s ->frame_record ev ->active_child s ev ->
evaluate(unary_statement(gas_fee_name fee)(Panop op args),s)=(None,t) ->
spendable t ev<=spendable s ev.
Proof.
intros M Fr Ev Run.
destruct(panop_fee_argument fee op args s t None Run (or_introl eq_refl))as(amount & A).
pose proof(gas_fee_lookup fee)as Fn;rewrite <-(proj1 M)in Fn.
destruct(unary_return s t _ _ _ _ _ Fn A Run)as(ret & z & Call & ->).
set(en:=unary_entry s(strlit "amount")amount)in *.
change(spendable z ev<=spendable en ev).
assert(Amt:has_word en(strlit "amount")amount)by reflexivity.
destruct fee.
- destruct(gas_cell en ev 64)as[reg]eqn:R;destruct(gas_cell en ev 72)as[bank]eqn:B;destruct(gas_cell en ev 192)as[spill]eqn:S.
exact(saturated_charge_credit en z ev reg bank spill amount ret (proj1 M) Ev Amt
(frame_gas_slot_access en ev M Fr)(conj R(conj B S)) Call).
- pose proof(charge_spendable en z ev amount ret M Fr Ev Amt Call);lia.
Qed.
Theorem normal_install_credit {F}(s t:state 64 F) child message ret:
frame_record child ->mapped s ->active_child s child ->has_word s(strlit "child")child ->has_word s(strlit "msg")message ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
exists n c last,reached body s creation_install_tail c /\has_word c(strlit "n")n /\w2n n<=65536 /\
gas_cell s child 128=panSem.Word n /\has_word c(strlit "msg")message /\active_child c child /\
spendable c child<=spendable s child /\child_fee_frame s c child /\evaluate(creation_install_tail,c)=(Some(panSem.Return ret),last) /\
memory_globals last=memory_globals t.
Proof.
intros Fr M A Kid Msg Run.
destruct(returned_deposit_message s t child ret Kid Run)as(n & x & u & Length & Message & Size & Nx & Cx & Dx & Same & End & Site & Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ps:child_fee_frame s s child)by(repeat split;intros;reflexivity).
pose proof(ProofBatch0097.Qz233b.Move s child s x M Same Dx (Qze50.reached_byte_order _ _ _ _ Site) Ps)as Px.
unfold create_deposit_tail in Tail;cbn [function_body guestFn_create_finish panLang.body] in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs & p & ls & rt & val & z & last & Args & Look & _ & Words & At & Fees & ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(arithmetic_read_env (strlit "words_of")eq_refl _ _ _ _ Look (set_locals ls(dec_clock x)) z _ (proj1 Mx) Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D & _ & B & _).
assert(Pa:child_fee_frame s a child)by(exact(ProofBatch0097.Qz233b.Move s child x a Mx Read D B Px)).
assert(Aa:active_child a child)by(unfold active_child;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:has_word a(strlit "n")n)by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest a _ _ (frame_statement_exit q eq_refl) Fees)as(b & Reg & Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest b _ _ (frame_statement_exit q eq_refl) Fees')as(c & Bank & Install)end.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(ProofBatch0097.Qz233b.fee_fields s child q eq_refl a None b Ma (conj Pa Aa) Reg I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(ProofBatch0097.Qz233b.fee_fields s child q eq_refl b None c (mapped_preserved _ _ _ _ Reg Ma) Pb Bank I)as Pc end.
assert(Visit:reached body s creation_install_tail c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:has_word c(strlit "n")n).
{ unfold has_word;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
pose proof(product_fee_credit false _ _ a b child Ma Fr Aa Reg)as Pay1.
pose proof(product_fee_credit true _ _ b c child (mapped_preserved _ _ _ _ Reg Ma) Fr (proj2 Pb) Bank)as Pay2.
assert(Eq:spendable a child=spendable s child).
{ change(spendable z child=spendable s child);unfold spendable,cell_nat,gas_cell.
rewrite(f_equal fst Read:memory z=memory x),(f_equal fst Same:memory x=memory s);reflexivity. }
assert(Pay:spendable c child<=spendable s child)by lia.
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj Length(conj _(conj (proj2 Pc)(conj Pay(conj(proj1 Pc)(conj Install End))))))))).
unfold has_word;rewrite McSlot;exact Msg.
Qed.
End Qz280b.

Module Qz280c.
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
Import Qz21de Qz233b Qz2544 Qz280b Qz2345 Qz2346 Qz1736 Qz182c Qz2343 Qz182f Qz184b Qz25bb Qz8b7 Qzd4 Qz3 Qz1 Qz325 Qz4a Qzde Qze50 Qz8b1 Qzd52 Qz18 Qz2ac Qz81 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz3b9 Qz3c3 Qz159 Qzddd Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Opaque evaluate guest_table guestAst.

(* Retain the reached setter rather than assuming a particular location
   for the nested message. *)
Theorem returned_setter_credit {F}(s en mid:state 64 F) child message hp:
frame_record child ->mapped en ->active_child en child ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
returned_deposit s en mid child message ->
exists c x y rv n key,
reached finish_body s (function_body guestFn_set_code)x /\
spendable x child<=spendable en child /\mapped c /\mapped x /\child_fee_frame en c child /\
gas_cell en child 128=panSem.Word n /\w2n n<=65536 /\
has_word x(strlit "code")hp /\has_word x(strlit "code_len")n /\has_word x(strlit "addr")key /\
gas_cell x message 32=panSem.Word key /\
w2n hp+w2n n<=w2n heap_limit /\
table_heap_frame c x hp (heap_next hp (n+n2w 8)%w) /\
globals x=globals c |+ (strlit "heap_ptr",ValWord(heap_next hp (n+n2w 8)%w)) /\
(forall a,scratchStart<=w2n a ->memory x a=memory c a) /\
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
memory_globals mid=memory_globals y /\memaddrs mid=memaddrs y /\be mid=be y.
Proof.
intros Fr M A H Cap (_ & d & done & ret & At & Ch & Ms & Pre & Run & End).
assert(Md:mapped d)by(change(mapped(state_frame d));rewrite Pre;exact M).
assert(Ad:active_child d child)by(change(active_child(state_frame d)child);rewrite Pre;exact A).
destruct(normal_install_credit d done child message ret Fr Md Ad Ch Ms Run)
as(n & c & last & Visit & Narg & Small & Size & Msg & Active & Pay & Fee & Install & Back).
pose proof(path_mapped _ _ _ _ Md Visit)as Mc.
assert(C:child_fee_frame en c child)by(change(child_fee_frame(state_frame d)c child)in Fee;rewrite Pre in Fee;exact Fee).
assert(Hc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(proj1 C);exact H).
destruct(install_target c last hp n ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Heap & Globals & Body & Close & (m & key & LocalMsg & Addr & Cell) & High).
unfold has_word in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Enter.
exists c,x,y,rv,n,key.
assert(Deb:spendable x child<=spendable en child).
{ change(spendable c child<=spendable(state_frame d)child)in Pay;rewrite Pre in Pay.
assert(Same:spendable x child=spendable c child).
{ destruct Fr as(Lo & Roof & _);change(w2n child+280<=2965299200)in Roof.
unfold spendable,cell_nat,gas_cell;rewrite !High by(change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
now rewrite Same. }
split;[exact(reached_trans _ _ _ _ _ _ At Enter)|split;[exact Deb|]].
refine((conj Mc(conj(path_mapped _ _ _ _ Md Enter)
(conj C(conj _(conj Small(conj Code(conj Len(conj Addr(conj Cell(conj Limit(conj Heap(conj Globals(conj High(conj Body _))))))))))))))).
- change(gas_cell(state_frame d)child 128=panSem.Word n)in Size;rewrite Pre in Size;exact Size.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
rewrite(f_equal (@memory_globals _)End:memory_globals mid=memory_globals done),<-Back,
(f_equal (@memory_globals _)Close:memory_globals last=memory_globals y).
split;[reflexivity|split].
+ rewrite(f_equal (@memaddrs _ _)End:memaddrs mid=memaddrs done),D,
<-(f_equal (@memaddrs _ _)Close:memaddrs last=memaddrs y),Di,(proj2 Mc),(proj2 Md);reflexivity.
+ rewrite(f_equal (@be _ _)End:be mid=be done),B,
<-(f_equal (@be _ _)Close:be last=be y),Bi,(reached_byte_order _ _ _ _ Visit);reflexivity.
Qed.

Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Theorem deposit_heap_credit (s en mid:state 64 F) child message:
mapped en ->active_child en child ->frame_record child ->G en ->Live en ->
returned_deposit s en mid child message ->
exists x y rv hp len key,
reached finish_body s (function_body guestFn_set_code)x /\
spendable x child<=spendable en child /\table_heap_frame en x hp (heap_next hp (len+n2w 8)%w) /\mapped x /\G x /\Live x /\active_child x child /\
heap_ptr_at x (heap_next hp (len+n2w 8)%w) /\
has_word x(strlit "code")hp /\has_word x(strlit "code_len")len /\has_word x(strlit "addr")key /\
gas_cell x message 32=panSem.Word key /\w2n len<=65536 /\w2n hp+w2n len<=w2n heap_limit /\
preserves_reservations en x bs tx msg fence first /\call_records en x tx msg /\replay_extension en x bs tx msg /\
recovery_safe en x child /\gas_cell x child 160=panSem.Word(n2w 0) /\
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
memory_globals mid=memory_globals y /\memaddrs mid=memaddrs y /\be mid=be y.
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp & os & fs & ws & H & Al & Cap & _).
destruct(returned_setter_credit s en mid child message hp Fr M A H Cap Ret)
as(c & x & y & rv & len & key & At & Pay & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(setter_heap head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor en x _ _ M Ge Le Step (eq_trans Gl (f_equal (fun g=>g |+ (strlit "heap_ptr",ValWord(heap_next hp (len+n2w 8)%w))) (proj1 Fee))))as(Gx & Lx).
destruct(install_resources en x bs pl rows n bo arr tx log builder msg fence first _ _ Step
(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge))))as(P & C & R).
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:gas_cell x child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Pay|split;[exact Step|]]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step)
(conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Back)))))))))))))))))).
Qed.
End Install.
End Qz280c.

Module Qz280d.
Import Qz8e9 Qz927.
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
Import Qz25bd Qz229a Qz280c Qz2544 Qz1736 Qz182c Qz22eb Qz2344 Qz25b6 Qz25de Qz25bc Qz25df Qzd4 Qz3 Qz325 Qz44f Qz4a Qzde Qzd52 Qz18 Qzdf7 Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz3b9 Qz3c3 Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem deposit_completed_credit input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped en ->G en ->Live en ->setter_child en child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first en child ->gas_cell en child 112=panSem.Word message ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->
returned_deposit s en mid child message ->
spendable mid child<=spendable en child.
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Loc Msg Fr Rlo Gap Sp Low Ret.
destruct Child as((A & Cur & (ew & Empty) & Stack) & Buf & Links & Reads).
destruct(deposit_heap_credit head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) s en mid child message M A Fr Ge Le Ret)
as(x & y & rv & hp & len & key & At & Pay & Heap & Mx & Gx & Lx & Ax & H & Code & Len & Addr & Cell & _ & _ & Res & Calls & R & Safe & Zero & Body & Back & Dom & Byte).
assert(Sep:readable_key bs tx msg fence first x key).
{ destruct Loc as(pm & addr & Ptr & Field & Held & Where).
rewrite Msg in Ptr;injection Ptr as <-.
assert(E:gas_cell x message 32=gas_cell en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold gas_cell;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(recovery_away _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as <-.
destruct Held as[K|K];[now left|right;exact(created_key_keep en x bs tx msg fence first addr Res K)]. }
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(setter_sponge start x y rv Map Base (reached_trans _ _ _ _ _ _ Sys Hit) Body)as Scratch.
destruct(R Reads)as(Rx & Cells).
assert(Cx:setter_child x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(recovery_stack en x child child Safe Fr(or_introl eq_refl) Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl) Buf).
- split;[exact(recovery_links en x child child Safe Fr(or_introl eq_refl) msg Cells Links)|exact Rx]. }
pose proof(setter_complete input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key
sponge_state_address sponge_pad_address sponge_frontier rv D Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch (conj Sponge (N.le_refl _)) Body)as(Effect & Wxy).
pose proof Effect as(Gy & Ly & _).
pose proof(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia) Array ltac:(lia)
y mid (mapped_preserved _ _ _ _ Body Mx) Gy Ly Back Dom Byte)as End.
destruct(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y mid Effect End)
as(Gm & Lm & Prot & Pr & Ca & Rep).
pose proof(setter_child_frame x mid child rec bs tx msg Fr Prot Rep Cx)as Cm.
destruct(Prot sp ltac:(rewrite(proj2 Safe)by(cbn;tauto);exact Sp))as(W & K & Dt & Grow).
assert(Same:spendable mid child=spendable x child).
{ unfold spendable,cell_nat,gas_cell.
destruct Fr as(_ & Roof & _);assert(B:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite !W by(rewrite frame_slot_offset by lia;lia);reflexivity. }
now rewrite Same.
Qed.
End Qz280d.

Module Qz280e.
Import Qz8e9 Qz927.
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
Import Qz1597 Qz21de Qz2545 Qz25e1 Qz280d Qz2544 Qz2341 Qz1736 Qz182c Qz2540 Qz200d Qz22eb Qz2344 Qz182f Qz184b Qz253f Qz253d Qz21f7 Qz25b6 Qz252d Qz252e Qz8b7 Qzd4 Qz3 Qz1 Qz467 Qz325 Qz148 Qz44f Qz4a Qz8b1 Qzd52 Qz18 Qz487 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qz3ab Qz6f5 Qze3 Qz5 Qz1e Qz3c3 Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_switch_credit input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
exists mid u last,spendable mid child<=spendable s child /\(exists sn,reached finish_body s creation_finish_prefix sn /\state_frame sn=state_frame s /\
has_word sn(strlit "kind")(n2w 2) /\has_word sn(strlit "child")child /\has_word sn(strlit "msg")message /\
evaluate(creation_finish_prefix,sn)=(None,mid) /\returned_deposit s sn mid child message) /\
setter_words s mid bs tx msg fence first /\
memaddrs mid=memaddrs s /\(forall low,allocated_through low(globals s) ->allocated_through low(globals mid)) /\
G mid /\Live mid /\setter_child mid child rec bs tx msg /\gas_cell mid child 160=panSem.Word(n2w 0) /\
mapped mid /\call_records s mid tx msg /\replay_extension s mid bs tx msg /\
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory s a) /\
(forall name,List.In name [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\
reached finish_body s finish_dispatch u /\
has_word u(strlit "child")child /\has_word u(strlit "kind")(n2w 2) /\has_word u(strlit "msg")message /\
state_frame u=state_frame(switch_parent mid parent prev) /\
evaluate(finish_dispatch,u)=(Some result,last) /\state_frame last=state_frame z /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\
saved_exit s u parent prev bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
(_ & _ & sp & _ & _ & Sp & Low & _)
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
(en & mid & Site & Frame & Kind & Ch & Ms & Pre & Le & Ge & Ret & Next).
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
pose proof(deposit_completed_credit input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi ltac:(rewrite Gl;exact Sp) Low Ret)as Pay.
destruct(deposit_complete input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi ltac:(rewrite Gl;exact Sp) Low Ret)
as(Kept & Dm & Grow & Gm & Lm & Cm & Zero & Pres & Records & Replay & High & Keys).
assert(Hi:forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite <-Mem;exact(High a H(recovery_away child a Fc L)). }
destruct Fp as(Lp & Roof & _).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:gas_cell mid rec 8=panSem.Word prev).
{ rewrite <-(proj1(proj2 Link));unfold gas_cell;apply Hi;rewrite frame_slot_offset by lia;lia. }
destruct(Next R8)as(u & last & At & Ev & Rc & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer).
exists mid,u,last.
split;[change(spendable mid child<=spendable(state_frame s)child);rewrite <-Frame;exact Pay|].
split. { exists en;do 6(split;[assumption|]);exact Ret. }
split.
{ refine(setter_words_trans s en mid bs tx msg fence first (preserve_reservations_frame _ _ _ _ _ _ _ Frame) _ Kept).
intros owns Rt b size Own L a C;now rewrite Mem. }
split;[exact(eq_trans Dm(f_equal (@memaddrs _ _)Frame))|].
split;[rewrite Gl in Grow;exact Grow|].
refine(conj Gm(conj Lm(conj Cm(conj Zero(conj (mapped_preserved _ _ _ _ Pre Me)
(conj (call_records_trans s en mid tx msg (call_records_frame s en tx msg Frame) Records)
(conj (replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay)
(conj _(conj _(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _)))))))))))))))))).
{ intros a B Out;rewrite(High a B Out);exact(f_equal(fun z=>z a)Mem). }
{ intros name I;rewrite(Keys name I),Gl;reflexivity. }
assert(Mu0:memory u=memory mid)by exact(f_equal (@memory _ _) U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a ([(i & Small & ->)|HighA] & _);rewrite Mu0;apply Hi;try rewrite frame_slot_offset by lia;lia.
- refine(preserve_reservations_trans s en u _ _ _ _ _ (preserve_reservations_frame _ _ _ _ _ _ _ Frame) _).
refine(preserve_reservations_trans en mid u _ _ _ _ _ Pres _).
exact(preserve_reservations_trans _ _ _ _ _ _ _ _ (proj1(switch_keeps_reservations mid parent prev bs tx msg fence first))
(preserve_reservations_frame _ _ _ _ _ _ _ U)).
- intros i I;unfold gas_cell;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
exact(proj2(Replay(proj1(replay_frame s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold gas_cell;rewrite Mu0;apply Hi;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz280e.

Module Qz280f.
Import Qz8e9 Qz927.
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
Import Qz1597 Qz2809 Qz25b3 Qz2545 Qz1736 Qz280a Qz25e3 Qz280e Qz182c Qz2540 Qz200d Qz22eb Qz2344 Qz1f47 Qz253f Qz2548 Qz25a9 Qz21f7 Qz107e Qz8b7 Qzd4 Qz3 Qz325 Qz44f Qz4a Qz8b1 Qz1305 Qzd52 Qz18 Qz1311 Qz487 Qzdf7 Qz5d5 Qz81 Qz54 Qz3ab Qz1576 Qzf0d Qz5 Qzdde Qz1e Qz3b9 Qz3c3 Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_finish_meter input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
saved_exit s z parent prev bs tx msg fence first /\
gas_cell z parent 32=gas_cell s parent 32 /\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
split.
{ exact(proj1(normal_finish input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow)). }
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
set(Credit:=fun y:state 64 HostMemory.HostMemory=>gas_cell y parent 32=gas_cell s parent 32 /\spendable y parent<=spendable s parent+spendable s child).
change(Credit(state_frame z));rewrite <-End;change(Credit last).
refine(meter_normal_creation parent prev Gap Credit _ u last child ew result Um Ku Cu Eu Fu Fr (proj1 Initial) _ Flow Dispatch).
{ intros a b Same;unfold Credit,spendable,cell_nat;rewrite !Same by(cbn;tauto);auto. }
intros x y o Eq Name _ Arm Ok.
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
destruct(normal_arm_credit head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok)as(Len & Pay).
unfold Credit;split.
- rewrite Len;unfold gas_cell;rewrite MemX;apply Slot;lia.
- assert(EqParent:spendable x parent=spendable s parent).
{ unfold spendable,cell_nat;rewrite <-(Slot 64 ltac:(lia)),<-(Slot 192 ltac:(lia));unfold gas_cell;now rewrite MemX. }
assert(C:spendable x child=spendable mid child)by(unfold spendable,cell_nat,gas_cell;now rewrite MemX).
lia.
Qed.
End Qz280f.

Module Qz2810.
Import Qz8e9 Qz927.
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
Import Qz21de Qz2545 Qz1736 Qz280f Qz182c Qz2540 Qz22eb Qz182f Qz184b Qz253f Qz2548 Qz21f7 Qz1f4d Qzd4 Qz3 Qz325 Qz44f Qz4a Qz8b1 Qzd52 Qz18 Qzdf7 Qz5d5 Qz81 Qz5 Qz1e Qz3c3 Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_selection_meter input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
saved_exit s z parent prev bs tx msg fence first /\
gas_cell z parent 32=gas_cell s parent 32 /\spendable z parent<=spendable s parent+spendable s child.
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
refine(normal_finish_meter input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg) _ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End Qz2810.

Module Qz2811.
Import Qz8e9 Qz927.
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
Import Qz21de Qz2545 Qz27f8 Qz2805 Qz1736 Qz2808 Qz2804 Qz2810 Qz182c Qz2540 Qz22eb Qz182f Qz184b Qz253f Qz2548 Qz21f7 Qz1f4d Qzd4 Qz3 Qz325 Qz44f Qzd52 Qz18 Qzdf7 Qz5d5 Qz81 Qz5 Qz1e Qz3c3 Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem selected_finish_credit input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
saved_exit s z parent prev bs tx msg fence first /\
gas_cell z parent 32=gas_cell s parent 32 /\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ exact(message_finish_meter head before s z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
child rec parent prev kind message rest result Return Other Room M Pl Bo Gs Parked Flow Run). }
destruct(classic(normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target & Msg).
exact(normal_selection_meter input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
Target Msg Parked Return Normal Room Pl Bo Flow).
- pose proof Return as(Chain & _ & _ & _ & Lo & _).
destruct(epilogue_chain start before s child rec _ Bank Chain Lo Protection)as(Cs & Geo).
refine(failed_creation_meter before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M Room Parked Return Flow _ Fail).
exact(metered_switch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qz2811.

Module Qz2812.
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
Import Qz1959 Qz2545 Qz1833 Qz2011 Qz1736 Qz20b3 Qz2060 Qz205f Qz2012 Qz182c Qz204b Qz2540 Qz182f Qz184b Qz22e0 Qz2548 Qz21f7 Qz1838 Qz1f4d Qz8b7 Qzf0c Qzd4 Qz464 Qz1bc Qz4a Qz1b3 Qz31b Qzd52 Qz133e Qz18 Qz2ac Qz81 Qz54 Qz71b Qzf0d Qz5 Qz3b9 Qz86b Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64).

Theorem finish_credit_entry (start head pre x ep en:S) cell dir floor packet stop child0 rec0 p0 prev0 k0 msg0 tail:
mapped (dec_clock pre) ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock pre) ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
banked_buffer_head start pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) ->
(forall rec p,parked_edge pre rec p ->parent_ready pre bs tx msg fence first p rec) ->
reached frame_iteration(dec_clock pre)frame_finish_select x ->state_frame x=state_frame pre ->
evaluate(epilogue_call,x)=(None,ep) ->state_frame en=state_frame ep ->
eval ep kind_test=Some(ValWord(n2w 0)) ->
return_parent pre en child0 rec0 p0 prev0 k0 msg0 tail ->
return_bank en p0 prev0 /\parked_return_entry bs pl rows n bo arr tx log buf msg fence first en /\
preserves_reservations pre en bs tx msg fence first /\
beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) en.
Proof.
intros Mp Gp Lp Fit Before After Low Addr Pl Bo Sep Buffer Joint Old Site X Epi Same Test HeadParent.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock pre) x X Gp)as Gx.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre x X Lp)as Lx.
assert(Cut:clock x<=clock pre)by(pose proof(path_clock_bound _ _ _ _ Site)as P;change(clock x<=clock pre-1)in P;lia).
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi M)).
pose proof(epilogue_trans x ep en High(epilogue_frame ep en Same))as Hentry.
pose proof(selected_buffer start pre x X Cut Buffer)as Bank.
pose proof HeadParent as(Chain & Link0 & _ & Fc & _ & _ & Above & Fp & Gap & Child & Cont & EnLink).
pose proof(proj1(proj2 Chain))as Cur0.
split.
{ pose proof(child_has_parked_bank start pre child0 rec0 p0 prev0 tail
(proj1(proj1(proj1 Sep))) Chain)as Bk.
destruct(proj1(suspended_bank_exact pre p0 prev0 tail)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))
as((base & sp & cap & B & _ & K & _ & _ & Side) & Room).
assert(Slot:forall i,i<=232 ->gas_cell en p0 i=gas_cell pre p0 i).
{ intros i Small;unfold gas_cell;rewrite(proj1 Hentry).
- now rewrite(f_equal (@memory _ _) X:memory x=memory pre).
- destruct Fp as(LowP & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- unfold parent_push_fits,cell_nat;rewrite !Slot by lia;exact Room.
- intros a c Ab Ac.
rewrite Slot,B in Ab by lia;injection Ab as <-.
rewrite Slot,K in Ac by lia;injection Ac as <-;exact Side. }
assert(Reservations0:preserves_reservations pre en bs tx msg fence first).
{ exact(preserve_reservations_trans _ x _ _ _ _ _ _ (preserve_reservations_frame _ _ _ _ _ _ _ X)
(preserve_reservations_trans x ep en _ _ _ _ _ Pres(preserve_reservations_frame _ _ _ _ _ _ _ Same))). }
split.
2:{ split;[exact Reservations0|exact(entry_live head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep en M Lx Before After Low Addr Epi Same)]. }
pose proof(Old rec0 p0(ex_intro _ child0(ex_intro _ rec0(ex_intro _ ((p0,prev0)::tail)
(conj Chain(or_introl eq_refl))))))as Ready.
destruct(separated_selection start start pre x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
X Bank Sep)as(Head & _ & All).
assert(Saved:parked_return_fields bs pl rows n bo arr tx log buf msg fence first x).
{ split;[exact(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) x X Joint)|].
intros child rec parent prev kind message rest Current Link.
pose proof(proj1(proj2 Current))as Rc.
pose proof(f_equal (@memory _ _)X:memory x=memory pre)as Mem.
rewrite(f_equal (@globals _ _)X:globals x=globals pre),Cur0 in Rc;injection Rc as <-.
pose proof(proj1 Link)as P;rewrite Mem,(proj1 Link0)in P;injection P as <-.
destruct Ready as(L & O & R).
split;[exact(child_message_links_frame _ _ _ _ Mem L)|split;[now rewrite Mem|]].
split;[exact(reserved_log_transfer _ _ _ _ _ _ _ _ X R)|].
intros b len Seg;left;exact(packet_journal x p0 bs pl rows n bo arr tx log address (BuilderKeyBuffer buf)
msg fence first (w2n packet+96) b len (All child rec0 _ Current p0 prev(or_introl eq_refl))(or_introl Seg)). }
pose proof(replay_trans x ep en bs tx msg Replay(replay_frame ep en bs tx msg Same))as Ext.
pose proof(runtime_tables_with_packet en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(preserve_reservations_trans x ep en bs tx msg fence first Pres(preserve_reservations_frame ep en bs tx msg fence first Same))as Reservations.
pose proof(undo_words_frame x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:packet_seed bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(group_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) owns b len Lx RT O S). }
exact(parked_return bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt
(proj1(proj1(proj2 Gen))) ReservedWords (pass_end x ep en log Same Pass) Seed Saved).
Qed.
End Pop.
End Qz2812.

Module Qz2813.
Import Qz8e9 Qz927.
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
Import Qz21de Qz266b Qz27f5 Qz2338 Qz25e6 Qz2811 Qz2812 Qz1736 Qz182c Qz2515 Qz184b Qz3 Qz44f Qz1b3 Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem finish_credit_ready input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->reached main sys frame_iteration (dec_clock pre) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G pre ->Live pre ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start pre ->
readable_launcher bs tx msg fence first pre ->
finish_credit_at head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp (Sep & Bank & Joint) Ready
mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as Mp.
destruct(finish_credit_entry bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre (dec_clock pre) eq_refl Gp) Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready)) r p E)) Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address (w2n packet+96) mid ep (path_mapped _ _ _ _ Mp Site)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(call_records_trans pre mid en tx msg (call_records_frame pre mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
refine(selected_finish_credit input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys (reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow).
intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child (proj1 Chain))|].
apply NNPP;intro Bad;apply(creation_matches pre (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qz2813.

Module Qz2814.
Import Qze2e.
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

Import Qz2093 Qz27f5 Qz20b0 Qz27e7 Qz2813 Qz27dd Qz1736 Qz21ad Qz20f8 Qz2092 Qz182c Qz2515 Qz1f4d Qz8b7 Qz3 Qz450 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qzdf7 Qz2e5 Qz5d5 Qz10 Qz15af Qz81 Qze3 Qz5 Qz15ac Qz1e Qzc Qz1631 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Definition writer_meter_cases cut:Prop:=
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut+1 ->
banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
~early_dispatch_exit(dec_clock x)b ->~short_stack_at(dec_clock x)b ->List.In(w2n b)last_writer_bytes ->
aligned_at y base /\uncovered_debit x y credit).

Definition writer_funded_steps (Extra:state 64 HostMemory.HostMemory->Prop) lower:Prop:=
forall cut,lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) cut ->past_meter head cut ->
cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->writer_meter_cases prev) /\
funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) /\
funded_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first head cut).

Theorem writer_funding_sound (Extra:S->Prop) lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->storage_key_order bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall x,Extra x ->G x /\readable_launcher bs tx msg fence first x /\
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)) ->
writer_funded_steps Extra lower ->cleanup_funded_steps start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address Extra lower.
Proof.
intros D Equal main M Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble Order Fit Low Addr Pl Bo Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads & Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Writers & Rest);split;[|exact Rest].
intros prev Eq Bound;split;[|exact(Writers prev Eq Bound)].
intros x y j Pr On Run Again TimeY Meter Clean.
destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
pose proof(Earlier x Pr On Above)as Boundary.
destruct(Extract x (proj1(Heads x Pr On Above)))as(Gx & Read & (_ & Active) & _).
assert(L:Live x).
{ destruct Boundary as(_ & (ev & rec & tail & root & stack & ((E & _) & _) & _) & _).
destruct(Active ev E)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
pose proof(reached_trans _ _ _ _ _ _ Path (buffer_prefix_reached head x Pr))as Visit.
assert(Iter:reached main sys frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
rewrite Equal in M,Sys,Unp,P,Nibble,Boundary.
exact(finish_credit_ready input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D M (Qz450.declaration_base guestAst _ s0 D) Sys Iter Unp P Time PL Before After Output Array Floor Sponge Nibble (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path) Order Fit Low Addr Pl Bo Gx L Boundary Read).
Qed.
End Cleanup.
End Qz2814.

Module Qz2815.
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

Import Qz1cfc Qz2093 Qz27f5 Qz20b0 Qz27e7 Qz27f6 Qz27f7 Qz27dd Qz181e Qz1736 Qz21ae Qz21ad Qz20f8 Qz2092 Qz182c Qz2515 Qz1f39 Qz21a8 Qz2814 Qz1f4d Qz8b7 Qz3 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz189a Qzd52 Qz133e Qzf46 Qzf Qz18 Qz1da Qzdf7 Qz2e5 Qz2ac Qz5d5 Qz10 Qz15af Qz81 Qze3 Qz5 Qz15ac Qz1e Qzc Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Definition launch_meter_cases cut:Prop:=
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut+1 ->
banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
~early_dispatch_exit(dec_clock x)b ->~short_stack_at(dec_clock x)b ->List.In(w2n b)[240;241;242;244;245;250] ->
aligned_at y base /\uncovered_debit x y credit).

Definition launch_funded_steps (Extra:state 64 HostMemory.HostMemory->Prop) lower:Prop:=
forall cut,lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) cut ->past_meter head cut ->
cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->launch_meter_cases prev) /\
funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) /\
funded_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first head cut).

Theorem launch_funding_sound (Extra:S->Prop) lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->storage_key_order bs tx ->
(forall x,Extra x ->G x /\readable_launcher bs tx msg fence first x /\
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) /\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb) ->
launch_funded_steps Extra lower ->
writer_funded_steps start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge Order Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads & Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Writers & Rest);split;[|exact Rest].
intros prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS Bytes.
destruct(N.eq_dec(w2n b)255)as[Kind|Other].
2:{ refine(Writers prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS _).
unfold last_writer_bytes in Bytes;cbn[List.In]in Bytes|-*;intuition congruence. }
destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
destruct(Earlier x Pr On Above)as((((_ & X) & CR) & _) & _ & Joint).
destruct(Extract x (proj1(Heads x Pr On Above)))as(Gx & Read & Old & kb & Layout).
pose proof(reached_trans _ _ _ _ _ _ Path (buffer_prefix_reached head x Pr))as Visit.
assert(Iter:reached main sys frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
refine(destruct_meter_event start x y base credit j pc b M (reached_trans _ _ _ _ _ _ Sys Visit) On Run Bank Arena Meter Limit Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(X ev rec tail Cs)as((l & Xs) & _).
destruct(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) x eq_refl Joint)as(Ix & (child & r & aa & ak & Fr & Small & Gap & St & L) & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(E' & R' & _).
change(active_child x child)in E';change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r))in R'.
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Bal:bal_inv en root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak en).
{ apply(bal_inv_frame en x en root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak Frame).
refine(conj Nest(conj(conj Xs(conj(CR ev rec tail Cs)_))(conj(conj(proj1(proj1 Xs))L)Ix))).
intros p _;now rewrite(f_equal (@memory 64 _)Frame:memory en=memory x). }
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x en Frame Old)as Good.
destruct(readable_same bs tx msg fence first x en Frame Read)as(Loc & Marks & _).
pose proof(proj1(proj1(proj1(proj1(proj1(proj2 Bal))))))as Act.
unfold w2w in Fe;rewrite Kind in Fe.
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
rewrite Equal in Sys,U,P.
exact(destruct_dispatch_meter input ctxt s0 k main sys en u start address (w2n packet+96) kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Sys U P Ms (reached_trans _ _ _ _ _ _ Iter Inside) Fe Bal (Loc ev Act) Order ltac:(lia) Time
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
(orders_memory msg tx x en (f_equal (@memory 64 _)Frame) (proj1(proj2 Gx))) Marks (proj1(proj1 Good) ev Act) Call).
Qed.
End Cleanup.
End Qz2815.

Module Qz2816.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2243 Qz3 Qz1197 Qz1899 Qz188a Qz44f Qz23 Qz1300 Qz18 Qzdf7 Qz12fe Qz2ac Qz5d5 Qz31e Qz81 Qz1cc Qze3 Qz5 Qz1cbf Qz1e Qz173.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma lookup_high input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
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

intros a Bound.
exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys en z target v a top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Path U P Time Sponge Idx Order Addr Mode Sp (N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound) Run).
Qed.
End Qz2816.

Module Qz2817.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzfc Qze0 Qz179 Qz81 Qz54 Qz5.
Open Scope N_scope.

(* The same reflected path checker handles protected memory, active frame
   and spendable gas. Local bindings and clock ticks disappear on both sides. *)
Section Relation.
Context {F:Type} (rel:state 64 F->state 64 F->Prop).
Definition path_rel (s t:state 64 F):=rel(state_frame s)(state_frame t).
Hypothesis path_refl:forall s,path_rel s s.
Hypothesis path_trans:forall s u t,path_rel s u->path_rel u t->path_rel s t.
Definition rel_call_at root (start:state 64 F) f:=forall s args p ls rt t v,
entry_call s f args p ls rt -> reached root start p (set_locals ls (dec_clock s)) ->
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) ->path_rel s t.
Local Opaque evaluate guest_table.
Lemma straight_rel_sound root (start:state 64 F) allow
(env:forall f,allow f=true ->rel_call_at root start f)
p:straight_gas allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->path_rel s t.
Proof.
induction p;cbn [straight_gas];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as <-;apply path_refl.
- intros H s t R E;apply Bool.andb_true_iff in H as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s)) as [[r|] u] eqn:Run;[discriminate|].
eapply path_trans;[eapply IHp1;[exact A|eapply reached_child;[exact R|apply seq_left_run]|exact Run]|
eapply IHp2;[exact B|eapply reached_child;[exact R|apply seq_right_run,Run]|exact E]].
- intros H s t R E;apply Bool.andb_true_iff in H as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval s e) as [[[w]| | ]|] eqn:Guard;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R (branch_run _ _ _ _ _ Guard)) as At.
destruct(negb _) eqn:Take;[exact(IHp1 A _ _ At E)|exact(IHp2 B _ _ At E)].
- destruct o as [[[dst|] [h|]]|];try discriminate.
intros H s t R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate];destruct(lookup_code _ _ _) as [[body [ls rt]]|] eqn:Look;[|discriminate].
destruct(clock s=?0) eqn:Clock;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[r|] u] eqn:Run;[destruct r|];try discriminate.
destruct(negb _) eqn:Shape;[discriminate|];injection E as <-.
assert(Enter:entry_call s m l body ls rt) by (exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,Clock]]).
eapply(env m H s l body ls rt u _ Enter);[eapply reached_child;[exact R|eapply called_run;exact Enter]|exact Run].
Qed.

Lemma prefix_rel_sound root (start:state 64 F) allow
(env:forall f,allow f=true ->rel_call_at root start f) mark target u p s:
caller_path mark target u p s -> prefix_gas mark allow p=true ->reached root start (before_mark mark p) s ->path_rel s u.
Proof.
induction 1;intros Checked R;[apply path_refl| | |].
- cbn [before_mark] in R;cbn [prefix_gas] in Checked;rewrite H in Checked,R;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]].
- cbn [before_mark] in R;cbn [prefix_gas] in Checked;rewrite H in Checked,R;apply Bool.andb_true_iff in Checked as [A B].
eapply path_trans;[eapply straight_rel_sound;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0]|
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]]].
- cbn [before_mark] in R;cbn [prefix_gas] in Checked;rewrite H in Checked,R;apply Bool.andb_true_iff in Checked as [A B].
pose proof(env _ A _ _ _ _ _ _ _ H0 (reached_child _ _ _ _ _ _ R (bound_run _ _ _ _ _ _ _ _ _ H0)) H1) as Step.
assert(Rest:path_rel (set_var k v (set_locals(locals s) mid)) u) by
(eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]]).
exact(path_trans s mid u Step Rest).
Qed.

End Relation.
End Qz2817.

Module Qz2818.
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
Import Qz18d Qz712 Qz1 Qz1ca Qz1cb Qzde Qz8c Qz16d Qz10 Qz81 Qz54 Qz5 Qz4d Qzc Qz86c Qz1d2 Qz8f.
Open Scope N_scope.
Theorem rejected_call_gas_site {F}(s t:state 64 F) ev empty flag gas:
has_word s(strlit "gas")gas ->
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\exists u last,has_word u(strlit "gas")gas /\reached begin_generic s reject_branch u /\
evaluate(reject_branch,u)=(Some(panSem.Return flag),last) /\state_frame t=state_frame last /\globals u=globals s /\
(forall a,(forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Gas Code Ev Empty Run Nonone.
pose proof(reached_root begin_generic s) as Root;rewrite begin_generic_shape in Run;change(reached begin_generic s (Dec(strlit "empty") One (Var Global(strlit "evm_empty")) (Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target))) s) in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e) in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s) in *.
assert(At:=reached_child _ _ _ _ _ _ Root (dec_run (strlit "empty") One (Var Global(strlit "evm_empty")) _ s (ValWord empty) Empty eq_refl)).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit clear_at_call eq_refl) Next) as(y & Clear & Body).
assert(Local:has_word x(strlit "empty")empty) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_at_call_frame x y ev empty Code Local Ev Empty Clear) as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body) as(v & last & V & Tail & End2).
destruct(Qz16d.read_one_scalar _ _ _ V) as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y) in *.
pose proof(reached_child _ _ _ _ _ _ AtY (dec_run (strlit "msg") One (gas_load(strlit "ev")112) _ y (ValWord msg) V eq_refl)) as D.
change(evaluate(Seq depth_test (snd depth_parts),u)=(Some(panSem.Return flag),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(depth_test,u))as[[r|]mid]eqn:Guard.
2:{ exfalso;exact(Nonone(launch_returns_one _ _ _ Tail)). }
injection Tail as -> ->;split;[exact(depth_test_returns_zero _ _ _ Guard)|].
unfold depth_test in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u (fst(fst depth_parts)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate].
assert(Loc:locals y=locals x).
{ destruct(source_work_total statement_steps clear_at_call x)as(k & W).
destruct(discard_returned_grade x y _ _ k Clear W)as(vs & p & ls & sh & rv & post & j & Args & Lookup & Call & _ & -> & _).
reflexivity. }
exists u,last;split.
{ unfold has_word,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "gas"=strlit "msg"));[discriminate|];destruct(decide(strlit "gas"=strlit "empty"));[discriminate|exact Gas]. }
split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run (fst(fst depth_parts)) reject_branch panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End Qz2818.

Module Qz2819.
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
Import Qz18d Qze6b Qz1c6 Qz27f9 Qz2818 Qzd4 Qz1 Qz1ca Qz1cb Qz189e Qz188a Qzde Qz51 Qz8c Qz8b1 Qz1b44 Qz1b47 Qz7 Qz1bee Qz18 Qz48c Qz2ac Qz10 Qz1aec Qze93 Qz81 Qz54 Qz5 Qzc Qz3b9 Qz3c3 Qz86c Qz68.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma reject_push_credit {F}(s t:state 64 F) ev rec rv:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(reject_push_tail,s)=(Some(panSem.Return rv),t) ->spendable t ev=spendable s ev.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Run.
set(args:=[panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(Seq(discard "stack_push" args)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return rv),t))in Run.
destruct(returning_sequence(discard "stack_push" args) _ _ _ _ eq_refl Run)as(u & Push & Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _ <-.
destruct(source_work_total statement_steps (discard "stack_push" args) s)as(k & W).
destruct(discard_returned_grade s _ _ _ k Push W)as(vs & p & ls & sh & value & z & j & Args & Lookup & Body & _ & -> & _).
assert(Clock:clock s<>0).
{ intro Zero;unfold discard in Push;rewrite evaluate_eqn in Push;cbn[evaluate_body]in Push;rewrite Args,Lookup,Zero in Push;discriminate. }
assert(Enter:Qz81.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;auto).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
exact(push_spendable (set_locals ls(dec_clock s)) z ev _ M Fr Ev Stack Width Body Logic.I).
Qed.

Lemma reject_branch_credit {F}(s t:state 64 F) ev rec rv gas:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
has_word s(strlit "gas")gas ->evaluate(reject_branch,s)=(Some(panSem.Return rv),t) ->
spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Stack Gas Run.
assert(Is:bank_words s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(returning_sequence(refund_slot 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence(refund_slot 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & End).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl End)as(w & Cond & Push).
pose proof(light_refund_store_keep s u s ev rec(gas_addr(strlit "ev")64)(Op Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(light_refund_store_keep u v s ev rec(gas_addr(strlit "ev")72)(Op Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(light_optional_refund_keep v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(reject_push_credit w t ev rec rv (mapped_preserved _ _ _ _ Cond Mv) Fr (proj1(proj1 Iw)) Push).
refine(N.le_trans _ _ _ (conditional_refund_meter v w ev Mv Fr (proj1(proj1(proj1 Iv))) Cond) _).
destruct(refund_effect _ _ _ _ A)as(e & reg & g & Act & Amt & Reg & Total & Keep).
destruct(refund_effect _ _ _ _ B)as(e' & _ & _ & Act' & _ & _ & _ & Other).
pose proof(proj1(proj1 Stack))as Ev;unfold active_child in Ev;rewrite Ev in Act;injection Act as <-.
rewrite (proj2(store_keeps_bindings _ _ _ _ A)),Ev in Act';injection Act' as <-.
unfold has_word in Gas,Amt;rewrite Gas in Amt;injection Amt as <-.
unfold spendable,cell_nat,gas_cell in *.
rewrite Other,Other,(Keep (ev+n2w 192)%w) by(intro E;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia).
rewrite Total,Reg;pose proof(word_add_no_gain reg gas);lia.
Qed.

Theorem rejected_generic_credit {F}(s t:state 64 F) ev rec flag gas:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
has_word s(strlit "gas")gas ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Sx Gas Run Reject.
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).
destruct(rejected_call_gas_site s t ev empty flag gas Gas (proj1 M)Ev Empty Run Reject)as(_ & u & last & Amount & At & Branch & End & Gl & Mem).
assert(Iu:bank_words s u ev rec).
{ apply(light_refund_keep s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in In|-*;tauto. }
assert(Keep:forall i,i=64 \/i=192 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;apply Mem;intros j J E;cbn[List.In]in J;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
change(spendable(state_frame t)ev<=spendable s ev+w2n gas);rewrite End.
refine(N.le_trans _ _ _ (reject_branch_credit u last ev rec flag gas (path_mapped _ _ _ _ M At) Fr Gap (proj1 Iu) Amount Branch) _).
unfold spendable,cell_nat;rewrite !Keep by auto;lia.
Qed.
End Qz2819.

Module Qz281a.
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
Import Qze6b Qz1c6 Qz27e1 Qz1bf3 Qz2819 Qz1af7 Qze68 Qz48b Qzd4 Qz3 Qz1 Qz1ca Qz1cb Qz1893 Qz189e Qz188a Qzfb0 Qzd7b Qzde Qz51 Qz8c Qz8b1 Qz1b4b Qz1b44 Qz1b47 Qz477 Qz1bee Qz18 Qz1aee Qze6a Qz48c Qz2ac Qz3d2 Qz31e Qz81 Qz479 Qz54 Qz55 Qz3c6 Qz1b43 Qz5 Qz3c3 Qz86c Qz68.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma optional_refund_length {F}(s t:state 64 F) ev:
mapped s ->frame_record ev ->active_child s ev ->
evaluate(refund_if_charged,s)=(None,t) ->gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros M Fr Ev Run.
rewrite evaluate_eqn in Run;cbn[refund_if_charged evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(function_body guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(scalar_frame_access s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(refund_frame_credit entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(load_cell_word entry ev 64)(load_cell_word entry ev 72)(load_cell_word entry ev 192)Call)as(_ & _ & _ & Other).
unfold gas_cell;apply Other;intro E;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.

Lemma reject_branch_length {F}(s t:state 64 F) ev rec rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(reject_branch,s)=(Some(panSem.Return rv),t) ->gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros M Fr Gap Stack Run.
assert(Is:bank_words s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(returning_sequence(refund_slot 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence(refund_slot 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & End).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl End)as(w & Cond & Push).
pose proof(light_refund_store_keep s u s ev rec(gas_addr(strlit "ev")64)(Op Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(light_refund_store_keep u v s ev rec(gas_addr(strlit "ev")72)(Op Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(light_optional_refund_keep v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(phrase_length reject_push_tail w t ev rec 2 _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv) Fr Gap (proj1 Iw) Push Logic.I).
rewrite(optional_refund_length v w ev Mv Fr (proj1(proj1(proj1 Iv))) Cond).
destruct(refund_effect _ _ _ _ A)as(e & reg & g & Act & Amt & Reg & Total & Keep).
destruct(refund_effect _ _ _ _ B)as(e' & _ & _ & Act' & _ & _ & _ & Other).
pose proof(proj1(proj1 Stack))as Ev;unfold active_child in Ev;rewrite Ev in Act;injection Act as <-.
rewrite (proj2(store_keeps_bindings _ _ _ _ A)),Ev in Act';injection Act' as <-.
unfold gas_cell;rewrite Other,Keep by(intro E;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity.
Qed.

Theorem rejected_generic_result {F}(a s t:state 64 F) ev rec flag gas:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
has_word s(strlit "gas")gas ->observed_equal a s ev rec ->len_aligned s ev ->
spendable s ev+w2n gas<=spendable a ev ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
launch_result a t ev rec.
Proof.
intros M Fr Gap Sx Gas Obs Len Budget Run Reject.
destruct(rejected_generic_light s t ev rec flag M Fr Gap Sx Run Reject)as(_ & ((Et & Rt & _) & _) & Keep).
split;[intros p I;rewrite(Keep p I);exact(Obs p I)|].
split.
- apply(len_aligned_keep s t ev Len).
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).
destruct(rejected_call_before_message s t ev empty flag(proj1 M)Ev Empty Run Reject)as(_ & u & last & At & Branch & End & Gl & Mem).
assert(Iu:bank_words s u ev rec).
{ apply(light_refund_keep s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in In|-*;tauto. }
rewrite(f_equal (@memory 64 _)End:memory t=memory last).
transitivity(gas_cell u ev 32).
+ exact(reject_branch_length u last ev rec flag (path_mapped _ _ _ _ M At) Fr Gap (proj1 Iu) Branch).
+ apply Mem;intros i I E;cbn[List.In]in I;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia.
- left;exact(conj Et(conj Rt(N.le_trans _ _ _ (rejected_generic_credit s t ev rec flag gas M Fr Gap Sx Gas Run Reject) Budget))).
Qed.

Lemma started_bank_keep {F}(s t o:state 64 F) ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words o s ev rec ->evaluate(Qz1b4b.after_started,s)=(r,t) ->launch_flow r ->bank_words o t ev rec.
Proof.
intros M Fr Gap Qs Run Flow.
set(Q:=fun x=>bank_words o x ev rec).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _ B;exact(bank_words_data o x y ev rec E B)).
assert(Calls:forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation Qz1b4b.after_started s Q site f args)
by(intros site f args Se Here;exact(banked_stack_invocation Qz1b4b.after_started s o ev rec site f args M Fr Gap Se Here)).
exact(checked_effects_sound Qz1b4b.after_started s Q Transfer _(checked_function_invocation Qz1b4b.after_started s Q Transfer stack_effect Calls M 1)M Qz1b4b.after_started started_tail_checked s r t(reached_root _ _)Qs Run Flow).
Qed.

Theorem rejected_launch_result {F}(a s t post fin y:state 64 F) ev rec flag gas value:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
has_word s(strlit "gas")gas ->observed_equal a s ev rec ->len_aligned s ev ->
spendable s ev+w2n gas<=spendable a ev ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
state_frame post=state_frame t ->mapped post ->
evaluate(Qz1b4b.after_started,post)=(Some(panSem.Return value),fin) ->
state_frame y=state_frame fin ->launch_result a y ev rec.
Proof.
intros M Fr Gap Sx Gas Obs Len Budget Run Reject Fp Mp Tail Fy.
destruct(rejected_generic_result a s t ev rec flag gas M Fr Gap Sx Gas Obs Len Budget Run Reject)as(Watch & Al & _).
pose proof(proj1(proj2(rejected_generic_light s t ev rec flag M Fr Gap Sx Run Reject)))as St.
assert(B:bank_words a post ev rec)by(change(bank_words a (state_frame post) ev rec);rewrite Fp;exact(conj St Watch)).
destruct(started_bank_keep post fin a ev rec _ Mp Fr Gap B Tail Logic.I)as(((E & R & _) & _) & W).
change(launch_result a (state_frame y) ev rec);rewrite Fy.
split;[exact W|split].
- refine(len_aligned_keep post fin ev _ (phrase_length _ _ _ _ _ _ _ started_tail_checked Mp Fr Gap (proj1 B) Tail Logic.I)).
change(len_aligned(state_frame post)ev);rewrite Fp;exact Al.
- left;refine(conj E(conj R _)).
assert(Static:checked_effects(effect_function neutral_stack_call 1)Qz1b4b.after_started=true)by reflexivity.
pose proof(proj2(neutral_stack_phrase _ _ _ ev rec _ _ Static Mp Fr (proj1(proj1 B)) Tail Logic.I))as Same.
change(spendable fin ev<=spendable a ev);rewrite Same.
change(spendable(state_frame post)ev<=spendable a ev);rewrite Fp.
exact(N.le_trans _ _ _ (rejected_generic_credit s t ev rec flag gas M Fr Gap Sx Gas Run Reject)Budget).
Qed.
End Qz281a.

Module Qz281b.
Import Base Classical.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz27e1 Qz281a Qz2e9 Qz101e Qz1cd Qzd7f Qz3 Qz1 Qz1893 Qz188a Qzfb0 Qzde Qzf6a Qz480 Qz1b4b Qze0 Qz18 Qz872 Qz67 Qz2ac Qz10 Qzf57 Qz81 Qz54 Qz55 Qz1cc Qzf7 Qz5 Qz3c3 Qz86c.
Open Scope N_scope.
Import ListNotations.
Import finite_map.
Local Opaque evaluate source_work guest_table function_body.
Import asm.

Definition forwarded_field:exp 64:=RField 1 (Var Local(strlit "mcg")).

Lemma generic_forwarded_actual {F}(s:state 64 F) args vs p ls rt:
List.nth_error args 0=Some forwarded_field ->
extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code guest_table(strlit "generic_call")vs=Some(p,(ls,rt)) ->
exists gas,eval s forwarded_field=Some(ValWord gas) /\FLOOKUP ls(strlit "gas")=Some(ValWord gas).
Proof.
intros First Eval L.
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
destruct v0 as[[gas]| |];try discriminate ty0.
destruct(Qz101e.mmap_nth _ _ _ _ _ Eval First)as(rv & [= <-] & Arg).
exists gas;split;[exact Arg|reflexivity].
Qed.

Theorem quiet_return_meter {F} op(a h t:state 64 F) ev rec ret:
let p:=function_body(opcode_decl op) in
(op=244 \/op=250) ->mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(p,h)=(Some(panSem.Return ret),t) ->
(forall site pre gas,
caller_path started_mark (started_site p) site p h ->
evaluate(started_prefix p,h)=(None,pre) ->memory_globals pre=memory_globals site ->
eval site forwarded_field=Some(ValWord gas) ->
executing_stack_state site ev rec /\observed_equal a site ev rec /\len_aligned site ev /\
spendable site ev+w2n gas+2<=spendable a ev) ->
(forall en mid gas,reached p h begin_generic en ->quiet_generic_arguments en ->
has_word en(strlit "gas")gas ->executing_stack_state en ev rec ->observed_equal a en ev rec ->
len_aligned en ev ->spendable en ev+w2n gas+2<=spendable a ev ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
launch_result a mid ev rec) ->
launch_result a t ev rec.
Proof.
intros p Kind M Fr Gap Run Prefix Launched.
assert(Actual:fst(started_parts p)=fst(started_parts(operand_suffix op)))by(unfold p;destruct Kind as[->| ->];reflexivity).
assert(Cut:prefix_target started_mark [] p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts p))Qz1b4b.after_started))by(unfold p;destruct Kind as[->| ->];reflexivity).
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root p h)Run)as(site & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs & b & ls & rt & flag & mid & fin & Args & Look & R & Body & Reach & Tail).
assert(Q:quiet_generic_arguments(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code guest_table(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(reached_code _ _ _ _ Site)).
rewrite Actual in Args;pose proof(handler_generic_arguments op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a0 & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a0,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(reached_code _ _ _ _ Site),(proj1 M)in Fn;apply generic_body_lookup in Fn;subst b.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(End:state_frame t=state_frame fin).
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind)as(vs' & b' & ls' & rt' & val & z & u & A & L & B & T & E).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-;rewrite Body in B;injection B as <- <-;rewrite Tail in T;injection T as <-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in *.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
assert(First:List.nth_error(fst(started_parts p))0=Some forwarded_field)by(unfold p;destruct Kind as[->| ->];reflexivity).
rewrite(reached_code _ _ _ _ Site),(proj1 M)in Look.
destruct(generic_forwarded_actual site _ _ _ _ _ First Args Look)as(gas & Arg & Gas).
assert(Path0:caller_path started_mark (started_site p) site p h).
{ unfold started_site,started_parts;rewrite Cut;exact Path. }
destruct(Prefix site pre gas Path0 Exec Data Arg)as(Live & Obs & Len & Pay).
set(en:=set_locals ls(dec_clock site))in *.
assert(Stack:executing_stack_state en ev rec)by exact(executing_stack_data site en ev rec eq_refl Live).
destruct(classical_dec(flag=ValWord(n2w 1)))as[->|Reject].
- assert(Same:fin=empty_locals post)by(apply(started_skip _ _ ret);[unfold post,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]).
change(launch_result a (state_frame t) ev rec);rewrite End,Same.
exact(Launched en mid gas R Q Gas Stack Obs Len Pay Body).
- exact(rejected_launch_result a en mid post fin t ev rec flag gas ret (path_mapped _ _ _ _ M R) Fr Gap Stack Gas Obs Len
(N.le_trans _ _ _ (N.le_add_r _ 2) Pay) Body Reject eq_refl Mp Tail End).
Qed.
End Qz281b.

Module Qz281c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4f9.
Import Qz67 Qz159 Qz15eb Qz105d Qz105a Qz1059 Qz4a6 Qz31e Qz15ea Qz2a9 Qz32a Qz876 Qzc5b Qzc5d Qzfe5 Qzfea Qzf7 Qzfe6 Qz4ff Qz150 Qze3.
Import extra.
Example ordinal_transaction_origin:
forallb(cut_entry process_body_mark transaction_route_mark(fun _=>true))(functions guestAst)=true /\
before_cut process_body_mark transaction_route_mark(fun _=>true) Qz1e.entry_call=true /\
before_cut process_body_mark transaction_route_mark(fun _=>true) invoke_message=false /\
guest_sites process_body_mark Qz1e.entry_call=[tx_body].
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem receipt_store_allocation_path {F} high (start callsite ret u:state 64 F) out:
mapped start ->code ret=guest_table ->reached Qz1e.entry_call start invoke_message callsite ->
reached receipt_prefix(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))
(Store(receipt_field_address high)(receipt_field_source high))u ->
exists pub a arr n j,
reached Qz1e.entry_call start receipt_tail a /\child_run receipt_alloc pub receipt_tail a /\reached receipt_tail a invoke_message callsite /\
has_word a(strlit "rcs")arr /\heap_ptr_at a(heap_next arr(array_bytes n)) /\
(w2n arr<=w2n heap_limit ->w2n arr+w2n(array_bytes n)<=w2n(heap_next arr(array_bytes n))<=w2n heap_limit) /\
reached Qz1e.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")n /\heap_ptr_at pub arr /\
(w2n arr<=w2n heap_limit ->w2n arr+w2n(array_bytes n)<=w2n heap_limit) /\
has_word u(strlit "index")(n2w j) /\j<=transaction_capacity /\j<w2n n.
Proof.
intros M Cr Call At;destruct ordinal_transaction_origin as(Closed & Root & Bad & Only).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Call)as(p & en & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Mark)as In;rewrite Only in In;destruct In as[<-|[]].
destruct receipt_index_checks as(Ex & Check & Slot & _).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _ (proj1(path_mapped _ _ _ _ M Seen)) Path eq_refl)as Way.
pose proof(incoming_slot_sound _ _ _ _ _ _ Way Slot)as Name.
pose proof(reached_receipt_index high (set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret)) u Cr At)as Name2.
cbn [set_var set_locals locals] in Name2;rewrite FLOOKUP_UPDATE in Name2.
destruct(reached_transaction_history_path start en M Seen)as(init & head & j & ls & rv & last & Visit & Through & Past & On & Id & Cap & _).
destruct(count_publication_origin start init M Visit)as(pub & P & Steps & Same).
pose proof Steps as View;cbn [publication_to_loop spine_route receipt_alloc] in View.
destruct View as(q & a & [= <-] & Edge & Tail).
change(child_run(DecCall(strlit "rcs")One(strlit "alloc")[count_bytes]receipt_tail)pub receipt_tail a)in Edge.
assert(Cp:=proj1(path_mapped _ _ _ _ M P)).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ pub a (proj1 array_loop_path) Cp Edge)
as(body & ls0 & rt & val & z & (vs & A & L & _) & Run & Caller).
destruct(count_bytes_read _ _ A)as(n & Ntx & ->).
unfold lookup_code in L;rewrite Cp,alloc_lookup_fields in L;destruct(_ && _)%bool in L;
[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>destruct(heap_alloc_return st z (array_bytes n) val Cp eq_refl Run)as(arr & Ptr & Bound & Top & Val & _ & G)end.
assert(Route:reached receipt_tail a invoke_message callsite).
{ eapply reached_trans;[exact(route_reaches _ _ _ _ _ Tail)|eapply reached_trans;[exact Through|exact Path]]. }
exists pub,a,arr,n,(N.of_nat j);split;[eapply reached_child;eassumption|split;[exact Edge|split;[exact Route|]]].
split;[rewrite Caller,Val;apply bind_same|split;[rewrite Caller;unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity|split;[auto|]]].
split;[exact P|split;[exact Ntx|split;[exact Ptr|split;[intros H;specialize(Bound H);lia|split;[unfold has_word;rewrite Name2,Name;exact Id|split;[exact Cap|]]]]]].
apply(active_prefix_ordinal start init head j n M Visit Past);[unfold has_word;rewrite Same;exact Ntx|exact On].
Qed.
Theorem receipt_store_allocation {F} high (start callsite ret u:state 64 F) out:
mapped start ->code ret=guest_table ->reached Qz1e.entry_call start invoke_message callsite ->
reached receipt_prefix(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))
(Store(receipt_field_address high)(receipt_field_source high))u ->
exists pub arr n j,reached Qz1e.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")n /\heap_ptr_at pub arr /\
(w2n arr<=w2n heap_limit ->w2n arr+w2n(array_bytes n)<=w2n heap_limit) /\
has_word u(strlit "index")(n2w j) /\j<=transaction_capacity /\j<w2n n.
Proof.
intros M Cr Call At;destruct(receipt_store_allocation_path high start callsite ret u out M Cr Call At)
as(pub & a & arr & n & j & _ & _ & _ & _ & _ & _ & Fields).
exists pub,arr,n,j;exact Fields.
Qed.
Theorem receipt_store_ordinal {F} high (start callsite ret u:state 64 F) out:
mapped start ->code ret=guest_table ->reached Qz1e.entry_call start invoke_message callsite ->
reached receipt_prefix(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))
(Store(receipt_field_address high)(receipt_field_source high))u ->
exists pub n j,reached Qz1e.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")n /\
has_word u(strlit "index")(n2w j) /\j<=transaction_capacity /\j<w2n n.
Proof.
intros M Cr Call At;destruct(receipt_store_allocation high start callsite ret u out M Cr Call At)
as(pub & arr & n & j & P & Ntx & _ & _ & Id & Cap & Count).
exists pub,n,j;auto 8.
Qed.
End Qz281c.

Module Qz281d.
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
Import Qz3 Qz5 Qz81 Qzc70 Qz1c2 Qz10 Qzc Qz55 Qzfda Qz318 Qz2ac Qz18 Qz63 Qz5f7 Qz5d5 Qz3ad Qz1c3 Qz4a Qz876 Qz173 Qze3 Qz1e.
Import alignment.
Import Qz1770 Qzc5c Qzc56 Qz8b8 Qz71f Qzf Qz31b Qz17c.
Import Qzc57 Qzc59 Qz3b8 Qz32b Qz383.
Import Qzfc Qz32a Qz281c Qz15eb Qz15ea Qz2e9 Qzf7 Qz175 Qze0 Qz4a6 Qz31e.
Import words alignment.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qzcc3 Qz1c2 Qzd1d Qzd1b Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qz175 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qz13a3 Qz8c7 Qzf7 Qze0 Qz4a6 Qz173.

Open Scope N_scope.

(* A caller path stays a caller path under a new mark that is never true where the old one is false. *)
Lemma caller_path_retag {F}(m1 m2:prog 64->bool)(target:prog 64)(u:state 64 F)(p:prog 64)(s:state 64 F):
caller_path m1 target u p s ->m2 target=true ->
(forall q,List.In q(Qz1218.subs p) ->m2 q=true ->m1 q=true) ->caller_path m2 target u p s.
Proof.
induction 1 as[Mk|k sh e b s v Mf Ev Sh R IH|a b s mid Mf Ev R IH|k sh f args q s pc ls rt v mid Mf En Ev S1 S2 R IH];intros M2 C.
- apply at_mark;exact M2.
- assert(N:m2(Dec k sh e b)=false).
{ destruct(m2(Dec k sh e b))eqn:E;[rewrite(C _(Qz1218.subs_refl _)E)in Mf;discriminate|reflexivity]. }
eapply after_dec;[exact N|exact Ev|exact Sh|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qz1218.subs];right;exact I].
- assert(N:m2(Seq a b)=false).
{ destruct(m2(Seq a b))eqn:E;[rewrite(C _(Qz1218.subs_refl _)E)in Mf;discriminate|reflexivity]. }
eapply after_seq;[exact N|exact Ev|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qz1218.subs];right;apply in_app_iff;right;exact I].
- assert(N:m2(DecCall k sh f args q)=false).
{ destruct(m2(DecCall k sh f args q))eqn:E;[rewrite(C _(Qz1218.subs_refl _)E)in Mf;discriminate|reflexivity]. }
eapply after_bind;[exact N|exact En|exact Ev|exact S1|exact S2|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qz1218.subs];right;exact I].
Qed.

Lemma caller_path_seq_inv {F}(m:prog 64->bool)(target:prog 64)(u:state 64 F)(a b:prog 64)(s:state 64 F):
caller_path m target u(Seq a b)s ->m(Seq a b)=false ->exists mid,evaluate(a,s)=(None,mid) /\caller_path m target u b mid.
Proof.
intros C Mf;remember(Seq a b)as p0 eqn:Ep.
destruct C as[Mk|k sh e b0 s0 v Mf0 Ev Sh R|a0 b0 s0 mid Mf0 Ev R|k sh f args q s0 pc ls rt v mid Mf0 En Ev S1 S2 R];try discriminate Ep.
- congruence.
- injection Ep as -> ->;exists mid;exact(conj Ev R).
Qed.

Lemma tx_body_split:tx_body=Seq Qz8c7.fresh_tx_call(transaction_after_fresh false).
Proof. vm_compute;reflexivity. Qed.
Lemma route_mark_tx_body:transaction_route_mark(Seq Qz8c7.fresh_tx_call(transaction_after_fresh false))=false.
Proof. vm_compute;reflexivity. Qed.
Lemma binding_invoke:process_message_binding invoke_message=true.
Proof. vm_compute;reflexivity. Qed.
Lemma retag_check:List.forallb(fun q=>negb(process_message_binding q)||transaction_route_mark q)(Qz1218.subs(transaction_after_fresh false))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma retag_prop q:List.In q(Qz1218.subs(transaction_after_fresh false)) ->process_message_binding q=true ->transaction_route_mark q=true.
Proof.
intros I B;pose proof(proj1(forallb_forall _ _)retag_check q I)as X;cbv beta in X;rewrite B in X;exact X.
Qed.

(* Any reached invoke_message site lies in a transaction: a reached tx_body entry, its fresh call, and a process_message_binding caller path. *)
Theorem invoke_site_origin {F}(start site:state 64 F):
mapped start ->reached Qz1e.entry_call start invoke_message site ->
exists en mid,reached Qz1e.entry_call start tx_body en /\
evaluate(Qz8c7.fresh_tx_call,en)=(None,mid) /\
caller_path process_message_binding invoke_message site(transaction_after_fresh false)mid.
Proof.
intros M Site.
destruct ordinal_transaction_origin as(Closed & Root & Bad & Only).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Site)as(p & en & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
destruct receipt_index_checks as(Ex & Check & _).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _ (proj1(path_mapped _ _ _ _ M Seen)) Path eq_refl)as Way.
rewrite tx_body_split in Way.
destruct(caller_path_seq_inv _ _ _ _ _ _ Way route_mark_tx_body)as(mid & Ev & R).
exists en,mid;split;[exact Seen|split;[exact Ev|]].
exact(caller_path_retag transaction_route_mark process_message_binding _ _ _ _ R binding_invoke retag_prop).
Qed.
End Qz281d.

Module Qz281e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18d Qz2420 Qz281b Qzfb Qz1aed Qzf8 Qzd4 Qz3 Qz1 Qzed Qzde Qz51 Qz50 Qz8c Qz8b1 Qz480 Qz281d Qze0 Qz18 Qze9 Qz16d Qze7 Qz10 Qz81 Qz55 Qz1cc Qz177 Qz5 Qzc Qz3b9 Qz3c3 Qzf9 Qz68.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma reserve_binding_path {F} mark target (u s:state 64 F) key sh f args b:
mark(DecCall key sh f args b)=false ->caller_path mark target u (DecCall key sh f args b) s ->
exists pc ls rt v mid,entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
caller_path mark target u b (set_var key v (set_locals(locals s)mid)) /\
reached (DecCall key sh f args b) s b (set_var key v (set_locals(locals s)mid)).
Proof.
intros Off P;inversion P;subst;try congruence.
do 5 eexists;split;[eassumption|split;[eassumption|split;[eassumption|]]].
eapply reached_child;[apply reached_root|eapply continuation_run;first [eassumption|reflexivity]].
Qed.

(* Use the actual path to generic_call, so the reserved amount belongs to
   the same invocation as the value forwarded to the callee. *)
Theorem reserve_path_credit {F}(s site:state 64 F) target tail ev request:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "gw")request ->
caller_path started_mark target site (reserve_site tail) s ->
exists next child,caller_path started_mark target site tail next /\
FLOOKUP(locals next)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child]) /\
reached (reserve_site tail) s tail next /\active_child next ev /\spendable next ev+w2n child=spendable s ev.
Proof.
intros M Fr Act Gw Path.
pose proof(proj1 M)as C.
unfold reserve_site in Path.
destruct(reserve_binding_path started_mark target site s (strlit "mcg") (Comb [One;One]) (strlit "calculate_message_call_gas") reserve_args (Seq charge_reserved tail) eq_refl Path)as(pc & ls & rt & v & mid & (vs & A & L & _) & Calc & More & Visit).
cbn [reserve_args OPT_MMAP] in A;change (eval s zero_value_expr) with (Some zero_value) in A;
change (eval s (loc "gw")) with (FLOOKUP(locals s)(strlit "gw")) in A;rewrite Gw in A.
destruct(eval s (gas_load(strlit "ev") 64)) as [val|] eqn:G;[|discriminate A].
destruct(read_one_scalar _ _ _ G) as ([left] & ->);injection A as <-.
fold (ValWord left) in L;rewrite C in L;pose proof (reserve_lookup request left) as RL; rewrite RL in L;injection L as <- <- <-.
destruct(reserve_amount (dec_clock s) mid request left v C Calc) as (child & -> & Clamp & Frame).
unfold memory_globals in Frame;injection Frame as Mem Gl.
pose proof(evaluate_code_invariant _ _ _ _ Calc) as Cm;change (code mid=code s) in Cm.
set (cont:=set_var (strlit "mcg") (panSem.RStruct[ValWord child;ValWord child]) (set_locals (locals s) mid)) in *.
destruct(caller_path_seq_inv _ _ _ _ _ _ More eq_refl)as(next & Charge & Rest).
destruct(source_work_total statement_steps charge_reserved cont)as(j & W).
destruct(discard_returned_grade cont next _ _ j Charge W)as(args & sub & ls & sh & rv & paid & grade & Args & Look & Pay & _ & -> & _).
assert(Mcg:FLOOKUP(locals cont)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child])) by
(unfold cont;cbn [set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [OPT_MMAP eval loc] in Args;rewrite Mcg in Args;injection Args as <-.
change (code cont) with (code mid) in Look;rewrite Cm,C,literal_charge_lookup in Look;injection Look as <- <- <-.
exists(set_locals(locals cont)paid),child;split;[exact Rest|split;[exact Mcg|]].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Calc M).
assert(E:active_child mid ev)by(unfold active_child;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in * end.
split.
- destruct(regular_slot_defined _ _ _ Pay)as(e & before & Ptr & _ & Read).
change(active_child mid e)in Ptr;unfold active_child in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
destruct(charge_spent_counter entry paid ev before child rv E eq_refl Read Pay)as(_ & _ & _ & Gp).
change(active_child paid ev);unfold active_child;rewrite Gp;exact E.
- change(spendable paid ev+w2n child=spendable s ev).
rewrite(charge_spendable entry paid ev child rv Mid Fr E eq_refl Pay).
change(spendable mid ev=spendable s ev);unfold spendable,Qz3b9.cell_nat,gas_cell.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qz281e.

Module Qz281f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18d Qz82 Qz281e Qzfb Qzee Qz1aed Qzf8 Qzd4 Qz1b3c Qz3 Qz1 Qzed Qzde Qz8b1 Qzd0 Qz281d Qze0 Qz18 Qz2ac Qz10 Qz81 Qz55 Qze3 Qz5 Qzc Qz3b9 Qz3c3 Qz176 Qzf9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma access_need_credit {F} target (s site:state 64 F) ev access tail:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "access_cost")access ->
caller_path request_mark target site (access_need tail) s ->
exists next,caller_path request_mark target site tail next /\
reached (access_need tail) s tail next /\active_child next ev /\spendable next ev+w2n access<=spendable s ev.
Proof.
intros M Fr Act A Path.
pose proof(proj1 M)as C.
unfold access_need in Path.
destruct(reserve_binding_path request_mark target site s (strlit "need") One (strlit "add_sat")
[fee_local "access_cost";RField 0 (fee_local "x")] (Seq (panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "need"]) tail)
eq_refl Path)as(pc & ls & rt & val & mid & (vs & Args & D & _) & Call & More & Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(arithmetic_functions_sound 1 _ Check _ _ _ _ D (set_locals ls (dec_clock s)) _ _ C Call)as Frame.
unfold memory_globals in Frame;injection Frame as Mem Gl.
cbn [OPT_MMAP] in Args;change (eval s (fee_local "access_cost")) with (FLOOKUP(locals s)(strlit "access_cost")) in Args;rewrite A in Args.
destruct(eval s (RField 0 (fee_local "x"))) as [memory_cost|];[|discriminate Args];injection Args as <-.
assert (Found:FLOOKUP guest_table (strlit "add_sat")=Some ([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by (vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct (_ && _)%bool;[injection D as <- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct (sat_lower entry mid access val ltac:(unfold has_word;change (FLOOKUP ((FEMPTY |+ (strlit "a",ValWord access)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord access));rewrite !FLOOKUP_UPDATE;reflexivity) Call) as (fee & -> & Bound) end.
set (entry:=set_var (strlit "need") (ValWord fee) (set_locals (locals s) mid)) in *.

destruct(caller_path_seq_inv _ _ _ _ _ _ More eq_refl)as(next & Charge & Rest).
destruct(source_work_total statement_steps (panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "need"]) entry)as(j & W).
destruct(discard_returned_grade entry next _ _ j Charge W)as(args & sub & ls & sh & rv & paid & grade & V & Look & Pay & _ & -> & _).
assert (Need:has_word entry (strlit "need") fee) by (unfold has_word,entry;cbn [set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

cbn [fee_local eval extra.OPT_MMAP] in V;rewrite Need in V;injection V as <-.
pose proof(evaluate_code_invariant _ _ _ _ Call) as Cm;change (code mid=code s) in Cm.
change (code entry) with (code mid) in Look;rewrite Cm,C,literal_charge_lookup in Look;injection Look as <- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
assert(E:active_child mid ev)by(unfold active_child;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in * end.
split.
- destruct(regular_slot_defined _ _ _ Pay)as(e & before & Ptr & _ & Read).
change(active_child mid e)in Ptr;unfold active_child in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
destruct(charge_spent_counter debit paid ev before fee rv E eq_refl Read Pay)as(_ & _ & _ & Gp).
change(active_child paid ev);unfold active_child;rewrite Gp;exact E.
- change(spendable paid ev+w2n access<=spendable s ev).
apply N.le_trans with (spendable paid ev+w2n fee);[lia|].
rewrite(charge_spendable debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,Qz3b9.cell_nat,gas_cell.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.

Lemma access_region_credit {F} target (s site:state 64 F) ev tail:
mapped s ->frame_record ev ->active_child s ev ->
caller_path request_mark target site (access_region tail) s ->
exists next,caller_path request_mark target site tail next /\
reached (access_region tail) s tail next /\active_child next ev /\spendable next ev+100<=spendable s ev.
Proof.
intros M Fr Act Path.
unfold access_region in Path.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(init & [= <-] & SeqPath).
set(first:=set_var (strlit "access_cost")(ValWord(n2w 100)) s) in *.
assert (First:reached (access_region tail) s (Seq switch_access (access_need tail)) first).
{ eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
destruct(caller_path_seq_inv _ _ _ _ _ _ SeqPath eq_refl)as(after & Step & Next).
pose proof (reached_child _ _ _ _ _ _ First (seq_right_run _ _ _ _ Step)) as Rafter.
assert(A:memory_globals after=memory_globals s /\exists fee,has_word after(strlit "access_cost")fee /\100<=w2n fee).
{
rewrite (evaluate_eqn switch_access) in Step;unfold switch_access at 1 in Step;cbn [evaluate_body] in Step.
destruct(eval first _) as [[[w]|vs|nm vs]|];try discriminate Step.
destruct(negb _) in Step.
- rewrite (evaluate_eqn (panLang.Assign _ _ _)) in Step;cbn [evaluate_body eval] in Step;
destruct (is_valid_value _ _ _ _) in Step;[|discriminate Step].
injection Step as <-.

split;[reflexivity|exists(n2w 3000);split;[|vm_compute;discriminate]].
unfold has_word;cbn [set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Step;injection Step as <-.
split;[reflexivity|exists(n2w 100);split;[|vm_compute;discriminate]].
unfold has_word,first;cbn [set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
}
destruct A as(Same & fee & Bind & Floor).
assert(E:active_child after ev)by(unfold active_child;rewrite(f_equal snd Same:globals after=globals s);exact Act).
destruct(access_need_credit _ _ _ _ _ _ (path_mapped _ _ _ _ M Rafter) Fr E Bind Next)as(u & Walk & R & Eu & Paid).
exists u;split;[exact Walk|split;[exact(reached_trans _ _ _ _ _ _ Rafter R)|split;[exact Eu|]]].
unfold spendable,Qz3b9.cell_nat,gas_cell in Paid|-*;rewrite(f_equal fst Same:memory after=memory s)in Paid;lia.
Qed.
End Qz281f.

Module Qz2820.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qze0.
Open Scope N_scope.

(* Split the path that led to the actual handler site. The reflected check
   stops at either marker, so it cannot silently skip an earlier stop. *)
Lemma split_before_stop {F} (stop cut:prog 64->bool) target (site:state 64 F) body h first:
caller_path stop target site body h ->
prefix_target (fun p=>stop p || cut p) [] body=Some first ->stop first=false ->
exists x,caller_path cut first x body h /\caller_path stop target site first x.
Proof.
intros P;induction P;intros Check Before.
- destruct target;cbn[prefix_target]in Check;rewrite H in Check;injection Check as <-;congruence.
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(Dec k sh e b))eqn:C.
+ injection Check as <-;exists s;split;[apply at_mark;exact C|eapply after_dec;eassumption].
+ destruct(IHP Check Before)as(x & A & B);exists x;split;[eapply after_dec;eassumption|exact B].
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(Seq a b))eqn:C.
+ injection Check as <-;exists s;split;[apply at_mark;exact C|eapply after_seq;eassumption].
+ destruct(_ && _)%bool in Check;[|discriminate].
destruct(IHP Check Before)as(x & A & B);exists x;split;[eapply after_seq;eassumption|exact B].
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(DecCall k sh f args q))eqn:C.
+ injection Check as <-;exists s;split;[apply at_mark;exact C|eapply after_bind;eassumption].
+ destruct(IHP Check Before)as(x & A & B);exists x;split;[eapply after_bind;eassumption|exact B].
Qed.
End Qz2820.

Module Qz2821.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz281f Qz2820 Qz2817 Qz1aed Qz3 Qz1 Qzde Qzfc Qz8b1 Qz480 Qze0 Qz18 Qz179 Qz2ac Qz18e Qz81 Qzf7 Qze3 Qz5 Qz3c3 Qz176 Qzf9 Qz1941.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Access.
Context {F:Type} (ev:word 64).
Definition credit_rel (s t:state 64 F):=active_child s ev ->active_child t ev /\spendable t ev<=spendable s ev.
Lemma credit_refl s:path_rel credit_rel s s.
Proof. intros E;split;[exact E|reflexivity]. Qed.
Lemma credit_trans s u t:path_rel credit_rel s u->path_rel credit_rel u t->path_rel credit_rel s t.
Proof. intros A B E;destruct(A E)as(Eu & I);destruct(B Eu)as(Et & J);split;[exact Et|eapply N.le_trans;eassumption]. Qed.
Lemma charge_credit_call root(start:state 64 F):mapped start->frame_record ev->
rel_call_at credit_rel root start(strlit "charge_gas").
Proof.
intros M Fr s args p ls rt t val (vs & Args & Look & Clock) R Run.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(proj1 M)as Code.
assert(C:code s=guest_table) by (change(code (set_locals ls (dec_clock s))=guest_table);rewrite(reached_code _ _ _ _ R);exact Code).
assert(D:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) by (vm_compute;reflexivity).
rewrite C in Look;unfold lookup_code in Look;rewrite D in Look.
lazymatch type of Look with context [if ?b then _ else _]=>destruct b eqn:Shape in Look end;[|discriminate Look].
apply Bool.andb_true_iff in Shape as [_ Shape];apply bool_decide_spec in Shape.
inversion Shape as [|nm arg ns rest Ty Rest];subst;inversion Rest;subst.
destruct arg as [[amount]| |];try discriminate Ty;injection Look as <- <- <-.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(A:has_word entry (strlit "amount") amount) by (change(FLOOKUP (FEMPTY |+ (strlit "amount",ValWord amount)) (strlit "amount")=Some(ValWord amount));rewrite FLOOKUP_UPDATE;reflexivity).

change(credit_rel s t);intros E.
destruct(charge_gas_frame entry t ev val E Run)as(G & _).
split;[unfold active_child;rewrite G;exact E|].
pose proof(charge_spendable entry t ev amount val Me Fr E A Run)as Debit.
change(spendable t ev+w2n amount=spendable s ev)in Debit;lia.
Qed.
Definition before_access_calls (f:mlstring):bool:=existsb (fun x=>bool_decide (x=f))
(List.map strlit ["stack_pop";"to_address_masked";"extend_memory_cost2";"is_warm_address"]).


End Access.
End Qz2821.

Module Qz2822.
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

Import Qz1a8 Qz2817 Qz1bf6 Qz2821 Qzd4 Qz3 Qzfcc Qz14b Qz1387 Qz4a Qzde Qz8b1 Qz11ff Qz18 Qz2ac Qz18e Qz54 Qz5 Qz3b9 Qz3c3 Qz190.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma operand_credit {F} root (start:state 64 F) ev f:
mapped start ->frame_record ev ->before_access_calls f=true ->
rel_call_at (credit_rel ev) root start f.
Proof.
intros M Fr Name x args body ls rt z v En At Body.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1 Mx)as C;change(code x=guest_table)in C.
change(credit_rel ev en z);intro Ev.
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[]]]]].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Qz1387.pop_lookup)as ->.
destruct(active_frame_read en ev 16 Mx Fr Ev ltac:(lia) eq_refl)as(sp & Sp).
destruct(stack_pop_frame en z ev sp v Ev Sp Body)as(G & _ & Words).
split;[unfold active_child;now rewrite G|].
unfold spendable,cell_nat,gas_cell;rewrite !Words by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity.
- assert(D:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.

assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
split;[unfold active_child;rewrite(proj1(to_address_masked_writes en z ev v C Ev ltac:(lia)Body));exact Ev|].
assert(Keep:forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell en ev i).
{ intros i I;unfold gas_cell;apply(proj2(to_address_masked_writes en z ev v(proj1 Mx)Ev ltac:(lia)Body));rewrite frame_slot_offset by lia;lia. }
rewrite(spendable_fields en z ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.

- assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(gas_cell en ev 32)as[len]eqn:R.
destruct(cost2_keep en z ev len v C Ev R Body)as(W & G).
split;[unfold active_child;now rewrite G|unfold spendable,cell_nat,gas_cell;now rewrite W].

- assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert (Has:@preserves_frame F (function_body guestFn_htab_has)).
{ eapply (@read_only_observation F _ (fun s=>s) (fun f=>bool_decide(f=strlit "htab_find_leaf") || bool_decide(f=strlit "memeq"))%bool);[|vm_compute;reflexivity].
intros f Good;apply Bool.orb_true_iff in Good as [G|G];apply bool_decide_spec in G;subst f.
- eapply (observed_guest_body _ [(strlit "t",One);(strlit "key",One)] guestFn_htab_find_leaf One);[vm_compute;reflexivity|exact leaf_preserves_frame].
- eapply (observed_guest_body _ [(strlit "a",One);(strlit "b",One);(strlit "n",One)] guestFn_memeq One);[vm_compute;reflexivity|exact comparison_preserves_frame]. }
assert (Warm:@preserves_frame F (function_body guestFn_is_warm_address)).
{ eapply (@read_only_observation F _ (fun s=>s) (fun f=>bool_decide(f=strlit "htab_has")));[|vm_compute;reflexivity].
intros f G;apply bool_decide_spec in G;subst f;eapply (observed_guest_body _ [(strlit "t",One);(strlit "key",One)] guestFn_htab_has One);[vm_compute;reflexivity|exact Has]. }

pose proof(Warm en z _ C Body)as Eq.
change(state_frame z=state_frame en)in Eq.
change(active_child (state_frame z) ev /\spendable (state_frame z) ev<=spendable en ev).
rewrite Eq;split;[exact Ev|reflexivity].
Qed.
End Qz2822.

Module Qz2823.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qz4f5 Qz1a8 Qz21be Qz21bf Qz1cfe Qz21c1 Qz2226 Qz1ac0 Qzd4 Qz3 Qzfcc Qz3c9 Qzd7b Qz4a Qzde Qz2c8 Qzfc Qz127b Qz1aff Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz81 Qz55 Qz6f5 Qz491 Qz1cc Qz5 Qz173 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Definition pricing_mark(p:prog 64):=match p with
| Seq _ (DecCall k _ _ _ _)=>bool_decide(k=strlit "dl")
| _=>false end.
Definition access_start f0:=before_mark pricing_mark(started_prefix(function_body f0)).
Definition access_bnd f:=setup_reader f ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2") ||
bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked").
Lemma access_start_check f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
checked_extra_effects (fun _=>false)(effect_function access_bnd 5)(access_start f0)=true.
Proof. intros [->| ->];vm_compute;reflexivity. Qed.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).

Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).

Lemma access_seed_step (e y:state 64 F) f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
Live e ->evaluate(access_start f0,e)=(None,y) ->Live y.
Proof.
intros Kind M Ie Run.
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B (((Reg & Cell) & Px) & Bf & Ga).
assert(H:operand_heap x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(regions_operand o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold above_active_frame;intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }

refine(checked_extra_effects_sound _ e Live T _(checked_function_invocation _ _ Live T access_bnd _ M 5)M (fun _=>false) _ _ (access_start_check f0 Kind) e None y(reached_root _ _)Ie Run Logic.I).
2:{ intros q Sp;discriminate. }
intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
unfold access_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;split.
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
apply(T x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split.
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

Qed.
End Prefix.
End Qz2823.

Module Qz2824.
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
Import Qz4f5 Qz1a8 Qz2823 Qz1bf4 Qz1af7 Qz1ac0 Qz3 Qzfcc Qzfb0 Qzd7b Qz4a Qzde Qz50 Qz2c8 Qz477 Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz81 Qz55 Qz6f5 Qz491 Qz5 Qz173.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Definition access_view {F}(o:state 64 F) ev rec(x:state 64 F):=rjbL o ev rec x /\len_aligned x ev.

Lemma access_view_keep {F} stmt (e y o:state 64 F) ev rec r:
checked_extra_effects launch_store(effect_function access_bnd 5)stmt=true ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
access_view o ev rec e ->evaluate(stmt,e)=(r,y) ->launch_flow r ->access_view o ev rec y.
Proof.
intros Check M Fe Gap Ie Run Flow.
set(Q:=access_view o ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E _ _ (I & L);split;[exact(rjbL_data o x z ev rec E I)|].
apply(len_aligned_keep x z ev L);now rewrite(f_equal fst E:memory z=memory x). }
refine(checked_extra_effects_sound _ e Q T _(checked_function_invocation _ _ Q T access_bnd _ M 5)M launch_store _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix & Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold access_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At (conj Ix Len) Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(aligned_writer _ e ev rec M Fe Gap site (strlit "charge_gas") args eq_refl Here x p ls rt r0 z At(conj Sx Len) Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact(conj Ix Len)].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(aligned_writer _ e ev rec M Fe Gap site (strlit "stack_pop") args eq_refl Here x p ls rt r0 z At(conj Sx Len) Enter Body Fl)).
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
split.
2:{ apply(len_aligned_keep x z ev Len);apply Mem;left;rewrite frame_slot_offset by lia;lia. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].

- intros q Sp x r0 z At (Ix & Len) Body Fl;destruct q;try discriminate Sp.
split;[exact(light_launch_store_keep x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl)|].
apply(len_aligned_keep x z ev Len).
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e0)as[[[dst]| |]|]eqn:A,(eval x e1)as[v|]eqn:V;
try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sp Ev A V)as(i & wv & In & -> & ->).

apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body))).
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;cbn in In;destruct In as[<-|[<-|[]]];discriminate.
Qed.

Lemma access_view_data {F}(o x y:state 64 F) ev rec:
memory_globals y=memory_globals x ->access_view o ev rec x ->access_view o ev rec y.
Proof.
intros E (I & L);split;[exact(rjbL_data o x y ev rec E I)|].
apply(len_aligned_keep x y ev L);now rewrite(f_equal fst E:memory y=memory x).
Qed.

Lemma access_start_view {F}(h y o:state 64 F) ev rec f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->access_view o ev rec h ->
evaluate(access_start f0,h)=(None,y) ->access_view o ev rec y.
Proof.
intros Kind M Fr Gap H E.
assert(Check:checked_extra_effects launch_store(effect_function access_bnd 5)(access_start f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(access_view_keep _ h y o ev rec None Check M Fr Gap H E Logic.I).
Qed.
End Qz2824.

Module Qz2825.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz31e Qzfc Qze0 Qz179 Qz81 Qz54 Qz5.
Open Scope N_scope.


Section PricePath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,state_frame y=state_frame x ->P x ->P y.
Definition price_call_at root (start:state 64 F) f:=forall site s args p ls rt t v,
calls_here site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) ->P t.
Local Opaque evaluate guest_table.
Lemma straight_price_sound root (start:state 64 F) allow
(env:forall f,allow f=true ->price_call_at root start f)
p:straight_gas allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;cbn [straight_gas];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as <-;trivial.
- intros H s t R E;apply Bool.andb_true_iff in H as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s)) as [[r|] u] eqn:Run;[discriminate|].
intro Ps;
eapply IHp2;[exact B|eapply reached_child;[exact R|apply seq_right_run,Run]|exact E|].
eapply IHp1;[exact A|eapply reached_child;[exact R|apply seq_left_run]|exact Run|exact Ps].
- intros H s t R E;apply Bool.andb_true_iff in H as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval s e) as [[[w]| | ]|] eqn:Guard;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R (branch_run _ _ _ _ _ Guard)) as At.
destruct(negb _) eqn:Take;[exact(IHp1 A _ _ At E)|exact(IHp2 B _ _ At E)].
- destruct o as [[[dst|] [h|]]|];try discriminate.
intros H s t R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate];destruct(lookup_code _ _ _) as [[body [ls rt]]|] eqn:Look;[|discriminate].
destruct(clock s=?0) eqn:Clock;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[r|] u] eqn:Run;[destruct r|];try discriminate.
destruct(negb _) eqn:Shape;[discriminate|];injection E as <-.
assert(Enter:entry_call s m l body ls rt) by (exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,Clock]]).
intro Ps;refine(Data u (set_locals (locals s) u) eq_refl (env m H _ s l body ls rt u _ _ R Ps Enter Run));split;reflexivity.
Qed.

Lemma prefix_price_sound root (start:state 64 F) allow
(env:forall f,allow f=true ->price_call_at root start f) mark target u p s:
caller_path mark target u p s -> prefix_gas mark allow p=true ->reached root start p s ->P s ->P u.
Proof.
induction 1;intros Checked R Ps;[exact Ps| | |].
- cbn [prefix_gas] in Checked;rewrite H in Checked;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]|eapply (Data s);[reflexivity|exact Ps]].
- cbn [prefix_gas] in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as [A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]|].
eapply straight_price_sound;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0|exact Ps].
- cbn [prefix_gas] in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as [A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]|].
eapply (Data mid);[reflexivity|];refine((env _ A _ _ _ _ _ _ _ _ _ R Ps H0 H1));split;reflexivity.
Qed.
End PricePath.
End Qz2825.

Module Qz2826.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz222d Qz235a Qz21c2 Qz2243 Qz2362 Qz21bb Qz223a Qz235c Qz223e Qz2363 Qz222b Qz2238 Qz2237 Qz8b7 Qz3 Qzf94 Qzf90 Qz1899 Qz188a Qzde Qzd52 Qz473 Qzf45 Qz18 Qz12fe Qz2ac Qz31e Qz81 Qz54 Qz1cc Qz5 Qzf73 Qz173 Qz2072 Qz2070 Qz63 Qz68.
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

Definition pricing_write (h:S) f0 ev rec :=
forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->
calls_here site f args ->reached(started_prefix(function_body f0))h site x ->
Live ev rec (ev+n2w 112)%w x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec (ev+n2w 112)%w z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.

Lemma quiet_price_writers h f0 ev rec:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->

w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->

root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->(forall q,w2n rec<=w2n q ->memory z q=memory x q)) ->

pricing_write h f0 ev rec.
Proof.
intros Kind H Before After Arena M Fr Gap Stack Init Safe Price Lookup.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

intros site f args x p ls rt val z Fns Here Visit I0 Enter Body.
assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(started_prefix(function_body f0))h q y ->
Live ev rec a y ->Qz81.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\(forall q,w2n rec<=w2n q ->memory z' q=memory y q)).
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
destruct Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
split;[|intros q Q;apply High;pose proof(executing_stack_floor x ev rec (proj1(proj2 Wa)));lia].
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
refine(price_suffix en z val (fun y=>Live ev rec a y /\(forall q,w2n rec<=w2n q ->memory y q=memory x q)) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E D B (Lu & Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
intros i I;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_ & _ & _ & _ & Hi).
intros q Q;rewrite Hi;[exact(Ru q Q)|pose proof(executing_stack_floor s ev rec Stack);lia].
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp).
exact(conj Ly Kp).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp).
exact(conj Lz Kp).

Qed.
End Loss.
End Qz2826.

Module Qz2827.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2824 Qz21bf Qz235a Qz1bf4 Qz21c2 Qz2243 Qz2362 Qz21bb Qz2825 Qz2826 Qz21c0 Qz2821 Qz222b Qz2238 Qz21c1 Qz2226 Qzfd3 Qz8b7 Qz1af7 Qzd4 Qz3 Qz188a Qzfb0 Qz4a Qzde Qzd52 Qz473 Qzf21 Qze0 Qz1b27 Qz18 Qz179 Qz81 Qz54 Qz55 Qz1cc Qz5 Qz3b9 Qz3c3 Qzf9 Qz68.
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

Lemma price_budget h f0 ev rec target x u p:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pricing_write s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->
reached(started_prefix(function_body f0))h p x ->
caller_path request_mark target u p x ->prefix_gas request_mark middle_calls p=true ->
Live ev rec (ev+n2w 112)%w x ->
Live ev rec (ev+n2w 112)%w u /\spendable u ev<=spendable x ev /\
(forall o,access_view o ev rec x ->access_view o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path (R & C);split.
- intros L Input;exact(refund_rows x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(refund_cache x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,setup_plain x0 z ev ->(Links ev x0 /\Tables x0 /\target_cells s x0 ev msg) ->(Links ev z /\Tables z /\target_cells s z ev msg)).
{ intros x0 z (Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(target_trans s x0 z ev msg Saved(target_plain x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G) Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

set(I:=fun y=>Live ev rec a y /\spendable y ev<=spendable x ev /\
(forall o,access_view o ev rec x ->access_view o ev rec y)).
refine(prefix_price_sound I _ _ _ _ _ _ _ _ _ _ Walk Check Visit (conj Seed (conj (N.le_refl _) (fun _ A=>A)))).
- intros y z E (Ly & Y & V);split.
+ exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After
(f_equal (@memory_globals _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)Ly).
+ split;[|intros o View;exact(access_view_data o y z ev rec (f_equal (@memory_globals _) E)(V o View))].
change(spendable(state_frame z)ev<=spendable x ev);rewrite E;exact Y.
- intros f Name site y args b ls rt z val Here At (Iy & Y & V) Enter Body.
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+ pose proof Iy as(((_ & Sx & _) & Px) & Bf & Ga).
assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
split.
* split.
-- exact(setup_stack s bs tx msg fence first ev rec a Fr Gap Cls
(fun w=>Links ev w /\Tables w /\target_cells s w ev msg) Move _ h site _ args M (or_introl eq_refl) Here y b ls rt _ z At (proj1 Iy) Enter Body Good).
-- exact(proj2(buffer_arenas_stack_invocation _ h ev rec M Fr site _ args (or_intror(or_introl eq_refl)) Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
* split.
2:{ intros o View;destruct(V o View)as((Bank & _) & Len).
split.
- split;[exact(banked_stack_invocation _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(buffer_arenas_stack_invocation _ h ev rec M Fr site _ args (or_intror(or_introl eq_refl)) Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(aligned_writer _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At (conj Sx Len) Enter Body Good)). }
pose proof (charge_credit_call ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At (site_child _ _ _ _ _ _ _ Here Enter)) Body)as Down.
exact(N.le_trans _ _ _ (proj2(Down (proj1(proj1 Sx))))Y).
+ destruct(Writers site g args y b ls rt val z ltac:(intuition congruence) Here At Iy Enter Body)as(Lz & Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z (ev+n2w i)%w=memory y (ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite frame_slot_offset;[lia|].
destruct Fr as(_ & Room & _);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,cell_nat,gas_cell;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_ & Obs) & _) & Len).
split;[|exact(len_aligned_keep y z ev Len (High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i & Small & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
End Loss.
End Qz2827.

Module Qz2828.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2823 Qz21bf Qz235a Qz21c2 Qz2243 Qz2362 Qz21bb Qz21c0 Qz222b Qz2238 Qz21c1 Qz1f39 Qz8b7 Qzd4 Qz3 Qz188a Qzde Qzfc Qz127b Qzd52 Qz1bee Qzf21 Qzf45 Qze0 Qz18 Qz54 Qz55 Qz1cc Qz5 Qz176 Qz63 Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Theorem access_cut_frame {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\state_frame t=state_frame u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as (t & Tail & Mem).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite H0.
destruct(bool_decide _) eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
- cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as (t & Tail & Mem);destruct H0 as (vs & Args & Look & Cl).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite Args,Look.
destruct(clock s=?0) eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t)) in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as [Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
Qed.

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

Lemma price_seed start0 kb0 h f0 ev rec u:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
storage_layout start0 s bs pl rows n bo arr tx log buf address msg fence first lo kb0 ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->caller_path pricing_mark (after_access(started_prefix(function_body f0))) u (started_prefix(function_body f0)) h ->
Live ev rec (ev+n2w 112)%w u.
Proof.
intros Kind H Before After Buffer Arena M Fr Gap Stack
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Alive) Init Seed Walk.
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

destruct(access_cut_frame _ _ _ _ _ Walk)as(y & Run & E).
refine(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y u Fr Gap Cls Before After
(f_equal (@memory_globals _)(eq_sym E))(f_equal (@memaddrs _ _)(eq_sym E))(f_equal (@be _ _)(eq_sym E))_).
refine(access_seed_step s bs tx msg fence first ev rec a Fr Gap Cls
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h y f0 Kind Mh _ Run).
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun k _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qz2828.

Module Qz2829.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz281f Qz2823 Qzde Qzfc Qz8b1 Qze0 Qz18 Qz1cc Qz3c3 Qz176 Qzf9.
Open Scope N_scope.

Lemma price_request_path {F} target (x:state 64 F) body h:
caller_path request_mark target x body h ->
prefix_target (fun p=>started_mark p ||request_mark p) [] body=Some target ->
started_mark target=false ->
caller_path request_mark (started_prefix target) x (started_prefix body) h.
Proof.
intros Path;unfold started_prefix;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target started_mark request_mark orb]in Test.
cbn[before_mark started_mark];eapply after_dec;[reflexivity|eassumption|eassumption|auto].
- cbn[prefix_target started_mark request_mark orb]in Test.
destruct(_ && _)%bool in Test;[|discriminate].
cbn[before_mark started_mark];eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(started_mark(DecCall k sh f args q))eqn:C;[injection Test as <-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.

Lemma price_debit {F} (s w:state 64 F) ev tail:
mapped s ->frame_record ev ->active_child s ev ->pricing_mark tail=true ->
caller_path pricing_mark tail w (access_region tail) s ->
spendable w ev+100<=spendable s ev.
Proof.
intros M Fr E Hit Path.
(* Replace the continuation at the debit with an immediate marker.
    The preceding bindings and the completed charge are unchanged. *)
assert(P:caller_path request_mark (request_site Skip) w (access_region (request_site Skip)) s).
{ unfold access_region,access_need in *.
inversion Path;subst;[discriminate|].
eapply after_dec;[reflexivity|eassumption|eassumption|].
match goal with H:caller_path _ _ _ (Seq _ _) _ |- _ =>inversion H;subst end;[discriminate|].
eapply after_seq;[reflexivity|eassumption|].
match goal with H:caller_path _ _ _ (DecCall _ _ _ _ _) _ |- _ =>inversion H;subst end;[discriminate|].
eapply after_bind;[reflexivity|eassumption|eassumption|eassumption|reflexivity|].
match goal with H:caller_path _ _ _ (Seq (Call _ _ _) _) _ |- _ =>inversion H;subst end.
{ destruct tail;first[discriminate Hit|discriminate H]. }
eapply after_seq;[reflexivity|eassumption|].
match goal with H:caller_path _ ?t _ ?t _ |- _ =>inversion H;subst;try congruence end.
apply at_mark;reflexivity. }
destruct(access_region_credit _ _ _ _ _ M Fr E P)as(u & Q & _ & _ & Paid).
inversion Q;subst;try discriminate;exact Paid.
Qed.
End Qz2829.

Module Qz282a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2822 Qz2823 Qz2824 Qz2820 Qz2817 Qz2243 Qz21bb Qz2827 Qz2828 Qz2826 Qz2821 Qz2829 Qz222b Qz2238 Qz1f39 Qz8b7 Qz142c Qz3 Qz188a Qzfb0 Qzde Qzfc Qz8b1 Qz480 Qz127b Qzd52 Qzf45 Qze0 Qz18 Qz179 Qz2ac Qz81 Qz54 Qz55 Qz1cc Qz5 Qz3c3 Qz176 Qzf9 Qz1941 Qz63.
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

Lemma priced_request start kb h op ev rec x:
let f0:=opcode_decl op in let body:=function_body f0 in let pre:=started_prefix body in
(op=244 \/op=250) ->state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->pricing_write s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->
caller_path request_mark (request_site(reserve_tail body)) x body h ->
Live ev rec (ev+n2w 112)%w x /\spendable x ev+100<=spendable s ev /\
(len_aligned s ev ->access_view s ev rec x).
Proof.
intros f0 body pre Op H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Writers Path.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(E:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Cut:prefix_target (fun p=>started_mark p ||request_mark p) [] body=Some(request_site(reserve_tail body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(price_request_path _ _ _ _ Path Cut eq_refl)as P.
assert(A:prefix_target (fun p=>request_mark p ||access_mark p) [] pre=Some(access_region(after_access pre)))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ P A eq_refl)as(u & Early & Rest).
assert(Pre:prefix_gas access_mark before_access_calls pre=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
pose proof(prefix_rel_sound (credit_rel ev) (credit_refl ev) (credit_trans ev) _ _ _
(fun f=>operand_credit (before_mark access_mark pre) h ev f Mh Fr) _ _ _ _ _ Early Pre (reached_root _ _))as Kept.
destruct(Kept E)as(Eu & I).
change(spendable u ev<=spendable(state_frame h)ev)in I;rewrite H in I;change(spendable u ev<=spendable s ev)in I.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
assert(Mark:pricing_mark (after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(A2:prefix_target (fun p=>pricing_mark p ||access_mark p) [] pre=Some(access_region(after_access pre)))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(B:prefix_target (fun p=>request_mark p ||pricing_mark p) [] pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:request_mark (after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ P B Off)as(v & Init & Walk).
destruct(split_before_stop _ _ _ _ _ _ _ Init A2 eq_refl)as(w & Entry & Debit).
assert(u=w)by exact(caller_path_deterministic _ _ _ _ _ _ Early Entry);subst w.
pose proof(price_debit u v ev _ (path_mapped _ _ _ _ Mh Visit) Fr Eu Mark Debit)as Fee.
pose proof(price_seed s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v
Kind H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Init)as V.
assert(Check:prefix_gas request_mark middle_calls (after_access pre)=true)
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(price_budget s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec _ v x _
Mh Fr Gap Stack Before After Writers (cut_path_reaches _ _ _ _ _ Init) Walk Check V)as(L & J & Keep).
split;[exact L|split;[lia|]].
intros Len;apply Keep.
destruct(access_cut_frame _ _ _ _ _ Init)as(y & Eval & Same).
apply(access_view_data s y v ev rec (f_equal (@memory_globals _)(eq_sym Same))).
refine(access_start_view h y s ev rec f0 Kind Mh Fr Gap _ Eval).
apply(access_view_data s s h ev rec (f_equal (@memory_globals _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len).
Qed.
End Loss.
End Qz282a.

Module Qz282b.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz281b Qz281e Qz2e9 Qzd4 Qz3 Qz17c Qz1 Qz86f Qz870 Qz318 Qz3e4 Qzde Qz2c8 Qzfc Qz17b Qz8b1 Qz480 Qzfa1 Qz281d Qz7 Qze0 Qz18 Qz872 Qz239f Qze1 Qz81 Qz1cc Qz177 Qz5 Qz3b9 Qz3c3 Qzf9 Qz17a Qz68.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque guest_table evaluate.
Definition to_generic op:=before_mark started_mark(after_paid_expansion op).
Lemma to_generic_frame {F} op(s t:state 64 F)ev:
(op=244 \/op=250) ->code s=guest_table ->active_child s ev ->evaluate(to_generic op,s)=(None,t) ->
active_child t ev /\forall addr,addr<>(ev+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros Op C Ev Run.
assert(Writes:direct_writer_check(slot_write [72])(fun _ _=>false)setup_reader(to_generic op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Valid:checked_writes(to_generic op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(G:keeps_key(strlit "ev")leaves_active(to_generic op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
split;[exact(eq_trans(run_keeps_key _ _ (proj1 active_writer_table)(to_generic op,s) C G _ _ Run)Ev)|].
intros addr Away;assert(Foot:table_writes_separate(to_generic op)s addr).
{ apply(direct_writer_footprint(slot_write [72])(fun _ _=>false)setup_reader _ _ _ Writes).
- intros p u f args b ls rt At Site Pure En.
pose proof(excluded_body any_store setup_reader setup_reads_only u f args b ls rt (path_code _ _ C _ _ At) En Pure)as Clean.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(excluded_reach any_store setup_reader setup_reads_only _ (set_locals ls(dec_clock u)) _ st (path_code _ _ C _ _ At) Clean Reach)as Bad;discriminate Bad.
- intros a e u dst v At Ok D V.
destruct(checked_slot_word _ _ _ _ _ _ _ Ok (eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ C G At))Ev) D V)as(i & w & [<-|[]] & -> & ->).
split;[exact Away|exact Logic.I].
- intros a e u dst At Bad;discriminate Bad. }
exact(run_memory_cell (to_generic op)s addr C Foot (_,_) (reached_root _ _) Valid _ _ Run).
Qed.

Lemma quiet_after_expansion {F} op target(site s:state 64 F)ev:
(op=244 \/op=250) ->mapped s ->active_child s ev ->
caller_path started_mark target site (after_paid_expansion op) s ->
spendable site ev=spendable s ev.
Proof.
intros Kind M Ev Path.
destruct(before_mark_state _ _ _ _ _ Path)as(z & Run & Same).
destruct(to_generic_frame op s z ev Kind (proj1 M) Ev Run)as(_ & Keep).
unfold spendable,cell_nat,gas_cell;rewrite <-(f_equal fst Same:memory z=memory site).
rewrite !Keep by(intro E;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity.
Qed.
End Qz282b.

Module Qz282c.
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
Import Qz18d Qz2824 Qz1bf7 Qz1bf4 Qz282b Qz2e9 Qzf98 Qzde Qz7 Qz1bee Qze0 Qz18 Qz2c Qz2ac Qz239f Qz10 Qz81 Qz1cc Qz5 SiteEm Qz1e Qzc Qz3c3.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma expansion_view {F}(start s t o:state 64 F) ev rec args:
mapped start ->reached Qz1e.entry_call start (discard "extend_memory" args) s ->
frame_record ev ->w2n rec+104<=w2n ev ->access_view o ev rec s ->evaluate(discard "extend_memory" args,s)=(None,t) ->
mapped t /\access_view o ev rec t /\spendable t ev<=spendable s ev.
Proof.
intros M At Fr Gap View Call.
pose proof View as(((St & _) & Buf & Arena) & Len).
assert(Stack:aligned_stack s ev rec)by exact(conj St Len).
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[exact(mapped_preserved _ _ _ _ Call Ms)|].
destruct(source_work_total statement_steps (discard "extend_memory" args) s)as(j & W).
destruct(discard_returned_grade s t _ _ j Call W)as(vs & p & ls & rt & rv & z & grade & Args & Look & Body & _ & -> & _).
assert(Tick:clock s<>0)by(intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate).
assert(Enter:Qz81.entry_call s(strlit "extend_memory")args p ls rt)by(exists vs;auto).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite (proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as Hit.
destruct(em_site_aligned Qz1e.entry_call start _ (proj1 M) eq_refl Hit)as(amount & Arg & Small & _).
destruct(metered_expansion start s ev rec M Fr Gap _ z amount rv Hit Ms
(conj Stack(N.le_refl _)) (proj1 Stack) Buf Arena Arg Small Body)as((_ & Aligned) & Pay).
split;[split;[|exact Aligned]|exact Pay].
exact(light_extend start s z o (discard "extend_memory" args) ev rec args _ _ _ _ (proj1 M) At (conj eq_refl eq_refl) Ms Fr Gap (proj1 View) Enter Body Logic.I).
Qed.

Lemma expansion_tail_view {F} op(o s t:state 64 F) target ev rec:
(op=244 \/op=250) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->access_view o ev rec s ->
caller_path started_mark target t (after_paid_expansion op) s ->
access_view o ev rec t /\spendable t ev=spendable s ev.
Proof.
intros Kind M Fr Gap View Walk.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as E.
split;[|exact(quiet_after_expansion op _ t s ev Kind M E Walk)].
destruct(before_mark_state _ _ _ _ _ Walk)as(y & Eval & Same).
apply(access_view_data o y t ev rec(eq_sym Same)).
refine(access_view_keep _ s y o ev rec None _ M Fr Gap View Eval Logic.I).
destruct Kind as[->| ->];vm_compute;reflexivity.
Qed.
End Qz282c.

Module Qz282d.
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
Import Qz18d Qz1bf7 Qz1bf4 Qz281b Qz282b Qz3 Qz1 Qzf98 Qzde Qz8b1 Qz480 Qz127b Qzfa1 Qz7 Qze0 Qz18 Qz2c Qz2ac Qz239f Qz10 Qz81 Qz1cc Qz177 Qze3 Qz5 SiteEm Qz1e Qzc Qz3c3 Qzf9 Qz63.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma expansion_credit_at_call {F}(start s t:state 64 F) ev rec args:
mapped start ->reached Qz1e.entry_call start (discard "extend_memory" args) s ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
placed_frame_buffer s ev ->guest_arenas s ->evaluate(discard "extend_memory" args,s)=(None,t) ->
mapped t /\active_child t ev /\spendable t ev<=spendable s ev.
Proof.
intros M At Fr Gap Stack Buf Arena Call.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[exact(mapped_preserved _ _ _ _ Call Ms)|].
destruct(source_work_total statement_steps (discard "extend_memory" args) s)as(j & W).
destruct(discard_returned_grade s t _ _ j Call W)as(vs & p & ls & rt & rv & z & grade & Args & Look & Body & _ & -> & _).
assert(Tick:clock s<>0)by(intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate).
assert(Enter:Qz81.entry_call s(strlit "extend_memory")args p ls rt)by(exists vs;auto).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite (proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as Hit.
destruct(em_site_aligned Qz1e.entry_call start _ (proj1 M) eq_refl Hit)as(amount & Arg & Small & _).
destruct(metered_expansion start s ev rec M Fr Gap _ z amount rv Hit Ms
(conj Stack(N.le_refl _)) (proj1 Stack) Buf Arena Arg Small Body)as((((E & _) & _) & _) & Pay).
exact(conj E Pay).
Qed.
End Qz282d.

Module Qz282e.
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
Import Qz82 Qz2820 Qz27e1 Qz1bf4 Qz281b Qz282d Qzd4 Qz3 Qz1 Qz1893 Qz188a Qzfb0 Qzde Qz8b1 Qz480 Qz127b Qze0 Qz18 Qz2c Qz2ac Qzf57 Qzef Qz81 Qz55 Qz1cc Qz177 Qze3 Qz5 Qz1e Qz3b9 Qz3c3 Qzf9 Qz86c Qz1941 Qz63.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma quiet_request_path {F} target(site s:state 64 F) tail:
code s=guest_table ->caller_path started_mark target site (request_site tail) s ->
exists x request,caller_path started_mark target site (reserve_site tail) x /\
reached (request_site tail) s (reserve_site tail) x /\
has_word x(strlit "gw")request /\memory_globals x=memory_globals s.
Proof.
intros C Path.
unfold request_site in Path.
inversion Path as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(shaped_one _ Sv)as(request & ->).
pose proof Enter as(vs & Args & Look & Tick);rewrite C in Look.
assert(Check:arithmetic_function 1(strlit "sat_word")=true)by(vm_compute;reflexivity).
pose proof(arithmetic_functions_sound 1 _ Check _ _ _ _ Look (set_locals ls (dec_clock s)) _ _ C Call)as Same.
eexists;exists request;split;[exact P|split].
- eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
- split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Same].
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qz282e.

Module Qz282f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2824 Qz2420 Qz281b Qz281e Qz2e9 Qzd4 Qz3 Qz1 Qzde Qz50 Qz8c Qz8b1 Qz480 Qz281d Qze0 Qz18 Qz81 Qz1cc Qz177 Qz5 Qz3b9 Qz3c3 Qzf9 Qz68.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* End the same reservation at either side of its counter store. *)
Definition reserve_end:prog 64:=DecCall (strlit "started") One (strlit "generic_call") [] Skip.
Lemma reserve_split {F}(s site:state 64 F) target tail:
caller_path started_mark target site (reserve_site(Seq cancel_reservation tail)) s ->
exists paid rest,caller_path started_mark target site (Seq cancel_reservation tail) paid /\
evaluate(cancel_reservation,paid)=(None,rest) /\caller_path started_mark target site tail rest /\
caller_path started_mark reserve_end paid (reserve_site reserve_end) s /\
caller_path started_mark reserve_end rest (reserve_site(Seq cancel_reservation reserve_end)) s /\
reached (reserve_site(Seq cancel_reservation tail)) s tail rest.
Proof.
intros Path;unfold reserve_site in Path.
inversion Path as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(caller_path_seq_inv _ _ _ _ _ _ P eq_refl)as(paid & Charge & More).
destruct(caller_path_seq_inv _ _ _ _ _ _ More eq_refl)as(rest & Store & Exit).
exists paid,rest;split;[exact More|split;[exact Store|split;[exact Exit|]]].
split.
- eapply after_bind;[reflexivity|exact Enter|exact Call|exact Sv|reflexivity|].
eapply after_seq;[reflexivity|exact Charge|apply at_mark;reflexivity].
- split.
+ eapply after_bind;[reflexivity|exact Enter|exact Call|exact Sv|reflexivity|].
eapply after_seq;[reflexivity|exact Charge|].
eapply after_seq;[reflexivity|exact Store|apply at_mark;reflexivity].
+ unfold reserve_site.
eapply reached_child;[|exact(seq_right_run _ _ _ _ Store)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Charge)].
eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem reservation_view (s site o:S) op ev rec request gas:
let body:=function_body(opcode_decl op) in
(op=244 \/op=250) ->mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "gw")request ->
w2n rec+104<=w2n ev ->access_view o ev rec s ->
caller_path started_mark (started_site body) site (reserve_site(reserve_tail body)) s ->
eval site forwarded_field=Some(ValWord gas) ->
exists rest,caller_path started_mark (started_site body) site (after_reserve body) rest /\
reached (reserve_site(reserve_tail body)) s (after_reserve body) rest /\
access_view o ev rec rest /\spendable rest ev+w2n gas=spendable s ev.
Proof.
intros body Kind M Fr Act Req Gap View Path Field.
assert(Shape:reserve_tail body=Seq cancel_reservation(after_reserve body))by(unfold body;destruct Kind as[->| ->];reflexivity).
rewrite Shape in Path.
destruct(reserve_split _ _ _ _ Path)as(paid & rest & Walk & Store & Exit & ToPaid & ToRest & Visit).
destruct(reserve_path_credit _ _ _ _ _ _ M Fr Act Req ToPaid)as(u & child & Stop & Mcg & _ & E & Debit).
assert(u=paid)by(inversion Stop;subst;try discriminate;reflexivity);subst u.
rewrite <-Shape in Walk.
assert(Stable:preserves_to started_mark(strlit "mcg")(reserve_tail body)=true).
{ unfold body;destruct Kind as[->| ->];vm_compute;reflexivity. }
pose proof(path_local _ _ _ _ _ _ Walk Stable)as Seen.
rewrite Mcg in Seen;unfold forwarded_field in Field;cbn[eval]in Field;rewrite Seen in Field;injection Field as <-.

exists rest;split;[exact Exit|split;[rewrite Shape;exact Visit|]].
split.
- destruct(before_mark_state _ _ _ _ _ ToRest)as(y & Eval & Same).
apply(access_view_data o y rest ev rec (eq_sym Same)).
refine(access_view_keep _ s y o ev rec None _ M Fr Gap View Eval Logic.I).
vm_compute;reflexivity.
- destruct(stored_value _ _ _ _ Store)as(v & V).
destruct(subtraction_value _ _ _ _ V)as(a & b & _ & _ & ->).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval paid _ ev 184 E) V Store)as(_ & _ & Keep).
rewrite <-Debit;unfold spendable,cell_nat,gas_cell.
rewrite !Keep by(intro H;apply offset_equal in H;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity.
Qed.
End Qz282f.

Module Qz2830.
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
Import Qz2824 Qz2820 Qz282c Qz27e1 Qz282e Qz281b Qz282f Qzd4 Qz3 Qz1 Qz1893 Qz188a Qzfb0 Qzde Qz480 Qzfa1 Qz281d Qz7 Qze0 Qz18 Qz2c Qz2ac Qz239f Qzf57 Qz81 Qz1cc Qz177 Qze3 Qz5 Qz1e Qz3b9 Qz3c3 Qzf9 Qz86c Qz1941.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_ready_return (start a h t:S) op ev rec ret:
let body:=function_body(opcode_decl op) in
(op=244 \/op=250) ->mapped start ->reached Qz1e.entry_call start body h ->
frame_record ev ->w2n rec+104<=w2n ev ->evaluate(body,h)=(Some(panSem.Return ret),t) ->
(forall x,caller_path request_mark (request_site(reserve_tail body)) x body h ->
access_view a ev rec x /\spendable x ev+2<=spendable a ev) ->
(forall en mid gas,reached body h begin_generic en ->quiet_generic_arguments en ->
has_word en(strlit "gas")gas ->executing_stack_state en ev rec ->observed_equal a en ev rec ->
len_aligned en ev ->spendable en ev+w2n gas+2<=spendable a ev ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
launch_result a mid ev rec) ->
launch_result a t ev rec.

Proof.
intros body Kind M At Fr Gap Run Before Launched.
refine(quiet_return_meter op a h t ev rec ret Kind (path_mapped _ _ _ _ M At) Fr Gap Run _ Launched).
intros site pre gas Path Exec Data Field.
assert(Cut:prefix_target (fun p=>started_mark p || request_mark p) [] body=Some(request_site(reserve_tail body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ Path Cut eq_refl)as(x & Early & After).
destruct(Before x Early)as(Vx & Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Visit))as Mx.
destruct(quiet_request_path _ _ _ _ (proj1 Mx) After)as(u & request & Walk & Step & Req & Same).
pose proof(reached_trans _ _ _ _ _ _ Visit Step)as Local.
pose proof(reached_trans _ _ _ _ _ _ At Local)as All.

pose proof(access_view_data a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(reservation_view u site a op ev rec request gas Kind (path_mapped _ _ _ _ M All) Fr Eu Req Gap Vu Walk Field)
as(rest & More & R & Vr & Debit).
assert(Shape:after_reserve body=Seq(discard "extend_memory"[quote_arg])(after_paid_expansion op))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ All R)as Hit.
fold body in Hit, More;rewrite Shape in Hit,More.
destruct(caller_path_seq_inv _ _ _ _ _ _ More eq_refl)as(z & Call & Tail).
destruct(expansion_view start rest z a ev rec _ M (reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))
Fr Gap Vr Call)as(Mz & Vz & Drop).
destruct(expansion_tail_view op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack & Obs) & _) & Len) & Final).
refine(conj Stack(conj Obs(conj Len _))).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Same:memory u=memory x)).
lia.
Qed.
End Qz2830.

Module Qz2831.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz55 Qz1 Qz18 Qzd4 Qzd3 Qz149 Qz3d2 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz54 Qze3 Qz86c.
Import Qze89 Qze01.
Local Opaque evaluate guest_table.
Import Qz1b4e Qz18d.
Theorem throwing_gas_site {F}(s t:state 64 F) ev empty err gas:
has_word s(strlit "gas")gas ->
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(Exception evm_tag err),t) ->
exists u last branch,has_word u(strlit "gas")gas /\ (branch=reject_branch \/branch=snd depth_parts) /\
reached begin_generic s branch u /\
evaluate(branch,u)=(Some(Exception evm_tag err),last) /\state_frame t=state_frame last /\globals u=globals s /\
(forall a,(forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Gas Code Ev Empty Run.
pose proof(reached_root begin_generic s) as Root;rewrite begin_generic_shape in Run;change(reached begin_generic s (Dec(strlit "empty") One (Var Global(strlit "evm_empty")) (Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target))) s) in Root.
destruct(finished_decl true _ _ _ _ _ _ err Run) as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e) in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s) in *.
assert(At:=reached_child _ _ _ _ _ _ Root (dec_run (strlit "empty") One (Var Global(strlit "evm_empty")) _ s (ValWord empty) Empty eq_refl)).
destruct(quiet_before_throw clear_at_call _ x z err Code ltac:(vm_compute;reflexivity) Next) as(y & Clear & Body).
assert(Local:has_word x(strlit "empty")empty) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_at_call_frame x y ev empty Code Local Ev Empty Clear) as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Clear)).
destruct(finished_decl true _ _ _ _ _ _ err Body) as(v & last & V & Tail & End2).
destruct(Qz16d.read_one_scalar _ _ _ V) as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y) in *.
assert(Loc:locals y=locals x).
{ destruct(source_work_total statement_steps clear_at_call x)as(k & W).
destruct(discard_returned_grade x y _ _ k Clear W)as(vs & p & ls & sh & rv & post & j & Args & Lookup & Call & _ & -> & _).
reflexivity. }
assert(Amt:has_word u(strlit "gas")gas).
{ unfold has_word,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "gas"=strlit "msg"));[discriminate|];destruct(decide(strlit "gas"=strlit "empty"));[discriminate|exact Gas]. }
pose proof(reached_child _ _ _ _ _ _ AtY (dec_run (strlit "msg") One (gas_load(strlit "ev")112) _ y (ValWord msg) V eq_refl)) as D.
change(evaluate(Seq depth_test (snd depth_parts),u)=(Some(Exception evm_tag err),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(depth_test,u))as[[r|]mid]eqn:Guard.
2:{ destruct(success_depth_test _ _ Guard)as(-> & _).
exists u,last,(snd depth_parts);split;[exact Amt|split;[now right|split]].
- exact(reached_child _ _ _ _ _ _ D (seq_right_run _ _ _ _ Guard)).
- split;[exact Tail|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]]. }
injection Tail as -> ->.
unfold depth_test in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u (fst(fst depth_parts)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate Guard].
exists u,last,reject_branch;split;[exact Amt|split;[now left|split]].
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run (fst(fst depth_parts)) reject_branch panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End Qz2831.

Module Qz2832.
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
Import Qz18d Qze6b Qz1c6 Qz27f9 Qz2818 Qzd4 Qz1 Qz1ca Qz1cb Qz189e Qz188a Qzde Qz51 Qz8c Qz8b1 Qz1b44 Qz1b47 Qz7 Qz1bee Qz18 Qz48c Qz2ac Qz10 Qz1aec Qze93 Qz81 Qz54 Qz5 Qzc Qz3b9 Qz3c3 Qz86c Qz68.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.


Import Qz2831 Qz222e Qz1b4e Qz6ff Qz15a3 Qze89 Qz63 Qz2c0 Qz4a.
Lemma reject_push_throw_credit {F}(s t:state 64 F) ev rec rv:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(reject_push_tail,s)=(Some(Exception evm_tag rv),t) ->spendable t ev=spendable s ev.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Run.
set(args:=[panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(Seq(discard "stack_push" args)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(Exception evm_tag rv),t))in Run.

rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(discard "stack_push" args,s))as[[r|]u]eqn:Call.
- injection Run as -> ->.
destruct(discarded_push_throws s t args ev rv M Fr Ev (placed_height_bounds _ _ Stack) Call)as(_ & _ & Data).
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;discriminate.
Qed.
Lemma reject_throw_credit {F}(s t:state 64 F) ev rec rv gas:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
has_word s(strlit "gas")gas ->evaluate(reject_branch,s)=(Some(Exception evm_tag rv),t) ->
spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Stack Gas Run.
assert(Is:bank_words s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(quiet_before_throw(refund_slot 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw(refund_slot 72 "reservoir")_ u t rv(proj1(mapped_preserved _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(quiet_before_throw refund_if_charged _ v t rv(proj1(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M)))ltac:(vm_compute;reflexivity) End)as(w & Cond & Push).
pose proof(light_refund_store_keep s u s ev rec(gas_addr(strlit "ev")64)(Op Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(light_refund_store_keep u v s ev rec(gas_addr(strlit "ev")72)(Op Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(light_optional_refund_keep v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(reject_push_throw_credit w t ev rec rv (mapped_preserved _ _ _ _ Cond Mv) Fr (proj1(proj1 Iw)) Push).
refine(N.le_trans _ _ _ (conditional_refund_meter v w ev Mv Fr (proj1(proj1(proj1 Iv))) Cond) _).
destruct(refund_effect _ _ _ _ A)as(e & reg & g & Act & Amt & Reg & Total & Keep).
destruct(refund_effect _ _ _ _ B)as(e' & _ & _ & Act' & _ & _ & _ & Other).
pose proof(proj1(proj1 Stack))as Ev;unfold active_child in Ev;rewrite Ev in Act;injection Act as <-.
rewrite (proj2(store_keeps_bindings _ _ _ _ A)),Ev in Act';injection Act' as <-.
unfold has_word in Gas,Amt;rewrite Gas in Amt;injection Amt as <-.
unfold spendable,cell_nat,gas_cell in *.
rewrite Other,Other,(Keep (ev+n2w 192)%w) by(intro E;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia).
rewrite Total,Reg;pose proof(word_add_no_gain reg gas);lia.
Qed.

Theorem thrown_generic_credit {F}(s t:state 64 F) ev rec flag gas:
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
has_word s(strlit "gas")gas ->
evaluate(begin_generic,s)=(Some(Exception evm_tag flag),t) ->
spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Ga Fr Gap Sx Gas Run.
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).

destruct(throwing_gas_site s t ev empty flag gas Gas (proj1 M) Ev Empty Run)as(u & last & branch & Amount & Kind & At & Branch & End & Gl & Mem).
assert(Iu:bank_words s u ev rec).
{ apply(light_refund_keep s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in In|-*;tauto. }
assert(Keep:forall i,i=64 \/i=192 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;apply Mem;intros j J E;cbn[List.In]in J;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
change(spendable(state_frame t)ev<=spendable s ev+w2n gas);rewrite End.

destruct Kind as[->| ->].
- refine(N.le_trans _ _ _ (reject_throw_credit u last ev rec flag gas (path_mapped _ _ _ _ M At) Fr Gap (proj1 Iu) Amount Branch) _).
unfold spendable,cell_nat;rewrite !Keep by auto;lia.
- assert(Gu:guest_arenas u)by(unfold guest_arenas,arena_pointers in *;rewrite Gl;exact Ga).
assert(Ar:child_arena u rec).
{ destruct Gu as(hp & fp & top & (_ & Fp & T) & _ & _ & _ & Ord & _).
destruct(proj1 Iu)as(_ & (b & cap & top1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto. }
destruct(throw_launch_writes u last rec flag (path_mapped _ _ _ _ M At) Gu Ar Branch)as(_ & Words).
assert(Same:forall i,i=64 \/i=192 ->gas_cell last ev i=gas_cell u ev i).
{ intros i I;apply Words;right;rewrite frame_slot_offset by(destruct Fr as(_ & Rf & _);change(w2n ev+280<=2965299200)in Rf;change(dimword 64)with 18446744073709551616;lia);lia. }
change(spendable last ev<=spendable s ev+w2n gas).
unfold spendable,cell_nat;rewrite !Same,!Keep by auto;lia.
Qed.
End Qz2832.

Module Qz2833.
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
Import Qze6b Qz1c6 Qz27e1 Qz1bf3 Qz2819 Qz1af7 Qze68 Qz48b Qzd4 Qz3 Qz1 Qz1ca Qz1cb Qz1893 Qz189e Qz188a Qzfb0 Qzd7b Qzde Qz51 Qz8c Qz8b1 Qz1b4b Qz1b44 Qz1b47 Qz477 Qz1bee Qz18 Qz1aee Qze6a Qz48c Qz2ac Qz3d2 Qz31e Qz81 Qz479 Qz54 Qz55 Qz3c6 Qz1b43 Qz5 Qz3c3 Qz86c Qz68.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz2832 Qz222e Qz281a Qz27e2 Qz1b4e Qze89 Qz63 Qz2c0 Qz4a.
Lemma reject_throw_length {F}(s t:state 64 F) ev rec rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(reject_branch,s)=(Some(Exception evm_tag rv),t) ->gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros M Fr Gap Stack Run.
assert(Is:bank_words s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(quiet_before_throw(refund_slot 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw(refund_slot 72 "reservoir")_ u t rv(proj1(mapped_preserved _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(quiet_before_throw refund_if_charged _ v t rv(proj1(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M)))ltac:(vm_compute;reflexivity) End)as(w & Cond & Push).
pose proof(light_refund_store_keep s u s ev rec(gas_addr(strlit "ev")64)(Op Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(light_refund_store_keep u v s ev rec(gas_addr(strlit "ev")72)(Op Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(light_optional_refund_keep v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(phrase_length reject_push_tail w t ev rec 2 _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv) Fr Gap (proj1 Iw) Push eq_refl).
rewrite(optional_refund_length v w ev Mv Fr (proj1(proj1(proj1 Iv))) Cond).
destruct(refund_effect _ _ _ _ A)as(e & reg & g & Act & Amt & Reg & Total & Keep).
destruct(refund_effect _ _ _ _ B)as(e' & _ & _ & Act' & _ & _ & _ & Other).
pose proof(proj1(proj1 Stack))as Ev;unfold active_child in Ev;rewrite Ev in Act;injection Act as <-.
rewrite (proj2(store_keeps_bindings _ _ _ _ A)),Ev in Act';injection Act' as <-.
unfold gas_cell;rewrite Other,Keep by(intro E;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity.
Qed.

Theorem thrown_generic_result {F}(a s t:state 64 F) ev rec flag gas:
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
has_word s(strlit "gas")gas ->observed_equal a s ev rec ->len_aligned s ev ->
spendable s ev+w2n gas<=spendable a ev ->
evaluate(begin_generic,s)=(Some(Exception evm_tag flag),t) ->
launch_fault a t ev rec.
Proof.
intros M Ga Fr Gap Sx Gas Obs Len Budget Run.

assert(Ar:child_arena s rec).
{ destruct Ga as(hp & fp & top & (_ & Fp & T) & _ & _ & _ & Ord & _).
destruct Sx as(_ & (b & cap & top1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto. }
destruct(generic_throw_light s t ev rec flag M Fr Gap Ga Ar Sx Run)as(((Et & Rt & Em & _) & _) & Keep).
split;[exact Et|split;[exact Rt|split;[exact Em|]]].
split;[intros p I;rewrite(Keep p I);exact(Obs p I)|].
split;[|exact(N.le_trans _ _ _ (thrown_generic_credit s t ev rec flag gas M Ga Fr Gap Sx Gas Run) Budget)].
apply(len_aligned_keep s t ev Len).
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).
destruct(throwing_call_before_message s t ev empty flag(proj1 M)Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
assert(Iu:bank_words s u ev rec).
{ apply(light_refund_keep s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in In|-*;tauto. }
rewrite(f_equal (@memory 64 _)End:memory t=memory last).
transitivity(gas_cell u ev 32).
- destruct Cases as[->| ->].
+ exact(reject_throw_length u last ev rec flag (path_mapped _ _ _ _ M At) Fr Gap (proj1 Iu) Branch).
+ assert(Gu:guest_arenas u)by(unfold guest_arenas,arena_pointers in *;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena;rewrite Gl;exact Ar).
apply(proj2(throw_launch_writes u last rec flag (path_mapped _ _ _ _ M At) Gu Au Branch)).
right;rewrite frame_slot_offset by(destruct Fr as(_ & Rf & _);change(w2n ev+280<=2965299200)in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
- apply Mem;intros i I E;cbn[List.In]in I;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.
End Qz2833.

Module Qz2834.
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
Import Qz2824 Qz2820 Qz282c Qz27e1 Qz282e Qz281b Qz282f Qzd4 Qz3 Qz1 Qz1893 Qz188a Qzfb0 Qzde Qz480 Qzfa1 Qz281d Qz7 Qze0 Qz18 Qz2c Qz2ac Qz239f Qzf57 Qz81 Qz1cc Qz177 Qze3 Qz5 Qz1e Qz3b9 Qz3c3 Qzf9 Qz86c Qz1941.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz27e2 Qz2833 Qz2e9 Qzd7f Qz1cd Qz1b4b Qz1b4c Qze89 Qz54 Qz55 Qzf7 Qz67 Qz872 Qz63.
Import extra.
Local Opaque function_body.
Theorem quiet_ready_throw (start a h t:S) op ev rec ret:
let body:=function_body(opcode_decl op) in
(op=244 \/op=250) ->mapped start ->reached Qz1e.entry_call start body h ->
frame_record ev ->w2n rec+104<=w2n ev ->evaluate(body,h)=(Some(Exception(strlit "EvmErr")ret),t) ->
(forall x,caller_path request_mark (request_site(reserve_tail body)) x body h ->
access_view a ev rec x /\spendable x ev+2<=spendable a ev) ->

(forall en,reached body h begin_generic en ->guest_arenas en) ->
(evaluate(started_prefix body,h)=(Some(Exception(strlit "EvmErr")ret),t) ->launch_fault a t ev rec) ->
launch_fault a t ev rec.
Proof.
intros body Kind M0 At0 Fr Gap Run Before Arena EarlyFault.
pose proof(path_mapped _ _ _ _ M0 At0)as M.
assert(Cut:prefix_target started_mark [] body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts body))Qz1b4b.after_started))by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ (reached_root _ h) Run)
as[Early|(site & last & Path & Site & Bind)];[exact(EarlyFault Early)|].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(res & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
pose proof Look as Fn;rewrite(reached_code _ _ _ _ Site),(proj1 M)in Fn;apply generic_body_lookup in Fn;subst b.
assert(Entry:Qz81.entry_call site(strlit "generic_call")(fst(started_parts body))(function_body guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site (bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(function_body guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_ && _)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as -> _.
exfalso;refine(evm_free_sound (after_started,_) _ (eq_refl:evm_free evm_quiet_fn after_started=true) _ _ Tail ret eq_refl).
exact(proj1(mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M At))).

- injection Bind as -> -> <-.
assert(First:List.nth_error(fst(started_parts body))0=Some forwarded_field)by(unfold body;destruct Kind as[->| ->];reflexivity).
rewrite(reached_code _ _ _ _ Site),(proj1 M)in Look.
destruct(generic_forwarded_actual site _ _ _ _ _ First Args Look)as(gas & Arg & Gas).
change(launch_fault a (state_frame t) ev rec);rewrite Exit.

assert(Paid:executing_stack_state site ev rec /\observed_equal a site ev rec /\len_aligned site ev /\
spendable site ev+w2n gas+2<=spendable a ev).
{ assert(P0:caller_path started_mark (started_site body) site body h)by(unfold started_site,started_parts;rewrite Cut;exact Path). clear Cut At;rename M into Mh;rename M0 into M;rename At0 into At.
assert(Cut:prefix_target (fun p=>started_mark p || request_mark p) [] body=Some(request_site(reserve_tail body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ P0 Cut eq_refl)as(x & Early & After).
destruct(Before x Early)as(Vx & Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Visit))as Mx.
destruct(quiet_request_path _ _ _ _ (proj1 Mx) After)as(u & request & Walk & Step & Req & Same).
pose proof(reached_trans _ _ _ _ _ _ Visit Step)as Local.
pose proof(reached_trans _ _ _ _ _ _ At Local)as All.

pose proof(access_view_data a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(reservation_view u site a op ev rec request gas Kind (path_mapped _ _ _ _ M All) Fr Eu Req Gap Vu Walk Arg)
as(rest & More & R & Vr & Debit).
assert(Shape:after_reserve body=Seq(discard "extend_memory"[quote_arg])(after_paid_expansion op))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ All R)as Hit.
fold body in Hit, More;rewrite Shape in Hit,More.
destruct(caller_path_seq_inv _ _ _ _ _ _ More eq_refl)as(z & Call & Tail).
destruct(expansion_view start rest z a ev rec _ M (reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))
Fr Gap Vr Call)as(Mz & Vz & Drop).
destruct(expansion_tail_view op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack & Obs) & _) & Len) & Final).
refine(conj Stack(conj Obs(conj Len _))).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Same:memory u=memory x)).
lia.

}
destruct Paid as(Stack & Obs & Len & Pay).
exact(thrown_generic_result a _ mid ev rec ret gas (path_mapped _ _ _ _ M At) (Arena _ At) Fr Gap
(executing_stack_data site (set_locals ls(dec_clock site)) ev rec eq_refl Stack) Gas Obs Len
(N.le_trans _ _ _ (N.le_add_r _ 2) Pay) Body).
Qed.
End Qz2834.

Module Qz2835.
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
Import Qz4f5 Qz1a8 Qz2823 Qz1bf4 Qz1af7 Qz1ac0 Qz3 Qzfcc Qzfb0 Qzd7b Qz4a Qzde Qz50 Qz2c8 Qz477 Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz81 Qz55 Qz6f5 Qz491 Qz5 Qz173.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Import Qz2824 Qz2821 Qz2822 Qz27e2 Qz1387 Qz11ff Qz4c6 Qz47a Qz8b1 Qz3c3 Qz3b9 Qzd4 Qz1024.
Lemma checked_access_credit {F}(h t:state 64 F) stmt ev r:
checked_extra_effects (fun _=>false)(effect_function access_bnd 5)stmt=true ->
mapped h ->frame_record ev ->active_child h ev ->
evaluate(stmt,h)=(r,t) ->launch_flow r ->spendable t ev<=spendable h ev.
Proof.
intros Kind M Fr Ev Run Flow.
set(Q:=fun x:state 64 F=>active_child x ev /\spendable x ev<=spendable h ev).
assert(Same:forall x y,memory_globals y=memory_globals x ->Q x ->Q y).
{ intros x y E;unfold Q,active_child,spendable,cell_nat,gas_cell;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x);auto. }
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(Same x z E)).
refine(proj2(checked_extra_effects_sound _ h Q T _(checked_function_invocation _ _ Q T access_bnd _ M 5)M (fun _=>false) _ _
Kind h r t(reached_root _ _)(conj Ev(N.le_refl _))Run Flow)).
- intros site f args B Here x p ls rt rr z At (E & I) Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(reached_child _ _ _ _ _ _ At(call_child site x f args p ls rt Here Enter))as Hit.
unfold access_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h Q f Ar T M site args Here x p ls rt rr z At (conj E I) Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
* destruct(charge_credit_call ev _ h M Fr x args p ls rt z v Enter Hit Body E)as(V & J).
exact(conj V(N.le_trans _ _ _ J I)).
* assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Enter Fn)as ->.
exact(Same x z (charge_exception_unchanged (set_locals ls(dec_clock x)) z tag ex (proj1 Mx) Body)(conj E I)).
+ apply bool_decide_spec in Cost;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
* destruct(operand_credit _ h ev (strlit "extend_memory_cost2") M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V & J).
exact(conj V(N.le_trans _ _ _ J I)).
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
* destruct(operand_credit _ h ev (strlit "stack_pop") M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V & J).
exact(conj V(N.le_trans _ _ _ J I)).
* pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Enter Qz1387.pop_lookup)as ->.
exact(Same x z (pop_exception_memory (set_locals ls(dec_clock x)) z tag ex (proj1 Mx) Body)(conj E I)).
+ apply bool_decide_spec in Mask;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
* destruct(operand_credit _ h ev (strlit "to_address_masked") M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V & J).
exact(conj V(N.le_trans _ _ _ J I)).
* destruct Enter as(vs & _ & Lg & _);rewrite(proj1 Mx)in Lg.
change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
- intros;discriminate.
Qed.

Lemma access_start_credit {F}(h t:state 64 F) f0 ev r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped h ->frame_record ev ->active_child h ev ->
evaluate(access_start f0,h)=(r,t) ->launch_flow r ->spendable t ev<=spendable h ev.
Proof.
intros Kind;exact(checked_access_credit h t _ ev r (access_start_check f0 Kind)).
Qed.
End Qz2835.

Module Qz2836.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz31e Qzfc Qze0 Qz179 Qz81 Qz54 Qz5.
Open Scope N_scope.



Import Qze1 Qz2825 Qze89.

Import Qz3 Qz2c8 Qz1cc Qz176 Qz872 Qz1b51.
Definition debit_names f:=middle_calls f ||setup_reader f.
Lemma reflected_fault_prefix f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
prefix_gas(evm_free evm_quiet_fn)debit_names (after_access(started_prefix(function_body f0)))=true.
Proof. intros [->| ->];vm_compute;reflexivity. Qed.

Lemma debit_quiet f:debit_names f=true ->f<>strlit "charge_gas" ->evm_quiet_fn f=true.
Proof.
intros N Diff;unfold debit_names in N;apply Bool.orb_true_iff in N as[N|N].
- apply List.existsb_exists in N as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[]]]]];try contradiction;vm_compute;reflexivity.
- unfold setup_reader in N;apply member_name_in in N.
assert(C:List.forallb evm_quiet_fn setup_readers=true)by(vm_compute;reflexivity).
exact(proj1(List.forallb_forall _ _) C f N).
Qed.
End Qz2836.

Module Qz2837.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz31e Qzfc Qze0 Qz179 Qz81 Qz54 Qz5.
Open Scope N_scope.



Import Qze1 Qz2825 Qze89.
Section FaultPath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,state_frame y=state_frame x ->P x ->P y.
Context (root:prog 64)(start:state 64 F)(allow:mlstring->bool).
Hypothesis Normal:forall f,allow f=true ->price_call_at P root start f.
Hypothesis Fault:forall f,allow f=true ->forall site s args p ls rt t v,
calls_here site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->
evaluate(p,set_locals ls (dec_clock s))=(Some(Exception evm_tag v),t) ->P t.
Local Opaque evaluate guest_table.
Lemma straight_fault p:straight_gas allow p=true ->forall s t err,reached root start p s ->
evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;cbn [straight_gas];try discriminate 1.
- intros _ s t err R E;rewrite evaluate_eqn in E;discriminate E.
- intros H s t err R E Ps;apply Bool.andb_true_iff in H as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s)) as [[r|] u] eqn:Run.
+ injection E as -> ->;exact(IHp1 A _ _ _ (reached_child _ _ _ _ _ _ R(seq_left_run _ _ _)) Run Ps).
+ exact(IHp2 B _ _ _ (reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run)) E
(straight_price_sound P Data root start allow Normal p1 A s u(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps)).
- intros H s t err R E;apply Bool.andb_true_iff in H as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval s e) as [[[w]| | ]|] eqn:Guard;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ R (branch_run _ _ _ _ _ Guard)) as At.
destruct(negb _) eqn:Take;[exact(IHp1 A _ _ _ At E)|exact(IHp2 B _ _ _ At E)].
- destruct o as [[[dst|] [h|]]|];try discriminate 1.
intros H s t err R E Ps;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate E];destruct(lookup_code _ _ _) as [[body [ls rt]]|] eqn:Look;[|discriminate E].
destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[r|] u] eqn:Run;[destruct r|];try discriminate E.
+ destruct(negb _)in E;discriminate E.
+ injection E as -> -> <-.
assert(Enter:entry_call s m l body ls rt) by (exists vs;auto).
refine(Data u _ _ _);[reflexivity|];refine(Fault m H _ s l body ls rt u err _ R Ps Enter Run);split;reflexivity.
Qed.

Hypothesis Code:code start=guest_table.
Lemma prefix_fault (mark:prog 64->bool) (Stop:forall p,mark p=true ->evm_free evm_quiet_fn p=true)
p:prefix_gas mark allow p=true ->forall s t err,reached root start p s ->
evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;intros Q st t err Reach E Ps;cbn [prefix_gas] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[match type of Reach with reached _ _ ?q _=>exfalso;exact(evm_free_sound (q,st) (path_code _ _ Code _ _ Reach) (Stop q Mark) _ _ E err eq_refl) end];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
refine(Data z _ _ _);[reflexivity|];exact(IHp Q _ _ _ (reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ _ _ V Shape)) Tail (Data st (set_var _ _ st) eq_refl Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:Left.
+ injection E as -> ->;exact(straight_fault _ A _ _ _ (reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _)) Left Ps).
+ exact(IHp2 B _ _ _ (reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ Left)) E
(straight_price_sound P Data root start allow Normal p1 A st z(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ injection E as -> -> <-;refine(Data z _ _ _);[reflexivity|];refine(Fault m0 A _ st l b ls rt z err _ Reach Ps Called Call);split;reflexivity. }
destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
refine(Data endst _ _ _);[reflexivity|];apply(IHp B _ _ _ R Tail).
refine(Data z _ _ _);[reflexivity|];refine(Normal m0 A _ st l b ls rt z _ _ Reach Ps Called Call);split;reflexivity.
Qed.
End FaultPath.
End Qz2837.

Module Qz2838.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2824 Qz21bf Qz235a Qz1bf4 Qz21c2 Qz2243 Qz2362 Qz21bb Qz2825 Qz2826 Qz21c0 Qz2821 Qz222b Qz2238 Qz21c1 Qz2226 Qzfd3 Qz8b7 Qz1af7 Qzd4 Qz3 Qz188a Qzfb0 Qz4a Qzde Qzd52 Qz473 Qzf21 Qze0 Qz1b27 Qz18 Qz179 Qz81 Qz54 Qz55 Qz1cc Qz5 Qz3b9 Qz3c3 Qzf9 Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qz4f5 Qze1 Qz2ac Qz2836 Qz2837 Qz872 Qz1b51 Qz2c8 Qze89 Qz47a Qz173 Qz1011.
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

Lemma price_fault_budget h f0 ev rec err x u p:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pricing_write s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->
reached(started_prefix(function_body f0))h p x ->
evaluate(p,x)=(Some(Exception evm_tag err),u) ->prefix_gas (evm_free evm_quiet_fn) debit_names p=true ->
Live ev rec (ev+n2w 112)%w x ->
Live ev rec (ev+n2w 112)%w u /\spendable u ev<=spendable x ev /\
(forall o,access_view o ev rec x ->access_view o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path (R & C);split.
- intros L Input;exact(refund_rows x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(refund_cache x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,setup_plain x0 z ev ->(Links ev x0 /\Tables x0 /\target_cells s x0 ev msg) ->(Links ev z /\Tables z /\target_cells s z ev msg)).
{ intros x0 z (Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(target_trans s x0 z ev msg Saved(target_plain x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G) Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

set(I:=fun y=>Live ev rec a y /\spendable y ev<=spendable x ev /\
(forall o,access_view o ev rec x ->access_view o ev rec y)).

assert(Transfer:forall y z,memory_globals z=memory_globals y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z).
{ intros y z E Dom Byte (Ly & Y & V);split.
- exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After E Dom Byte Ly).
- split;[|intros o View;exact(access_view_data o y z ev rec E(V o View))].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst E:memory z=memory y);exact Y. }
refine(prefix_fault I _ _ _ debit_names _ _ (proj1 M) (evm_free evm_quiet_fn) (fun _ A=>A) p Check x u err Visit Walk
(conj Seed (conj (N.le_refl _) (fun _ A=>A)))).
- intros y z E;exact(Transfer y z (f_equal (@memory_globals _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)).
- intros f Name site y args b ls rt z val Here At (Iy & Y & V) Enter Body.
unfold debit_names in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
2:{ assert(Ar:Qz4f5.arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At(conj Iy(conj Y V))Enter Body Logic.I). }
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+ pose proof Iy as(((_ & Sx & _) & Px) & Bf & Ga).
assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
split.
* split.
-- exact(setup_stack s bs tx msg fence first ev rec a Fr Gap Cls
(fun w=>Links ev w /\Tables w /\target_cells s w ev msg) Move _ h site _ args M (or_introl eq_refl) Here y b ls rt _ z At (proj1 Iy) Enter Body Good).
-- exact(proj2(buffer_arenas_stack_invocation _ h ev rec M Fr site _ args (or_intror(or_introl eq_refl)) Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
* split.
2:{ intros o View;destruct(V o View)as((Bank & _) & Len).
split.
- split;[exact(banked_stack_invocation _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(buffer_arenas_stack_invocation _ h ev rec M Fr site _ args (or_intror(or_introl eq_refl)) Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(aligned_writer _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At (conj Sx Len) Enter Body Good)). }
pose proof (charge_credit_call ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At (site_child _ _ _ _ _ _ _ Here Enter)) Body)as Down.
exact(N.le_trans _ _ _ (proj2(Down (proj1(proj1 Sx))))Y).
+ destruct(Writers site g args y b ls rt val z ltac:(intuition congruence) Here At Iy Enter Body)as(Lz & Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z (ev+n2w i)%w=memory y (ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite frame_slot_offset;[lia|].
destruct Fr as(_ & Room & _);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,cell_nat,gas_cell;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_ & Obs) & _) & Len).
split;[|exact(len_aligned_keep y z ev Len (High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i & Small & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.

- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(path_code _ _ (proj1 M) _ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+ assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Transfer y z (charge_exception_unchanged (set_locals ls(dec_clock y)) z _ _ Cy Body) D B Iy).
+ exfalso;exact(evm_free_sound(b,set_locals ls(dec_clock y))Cy(quiet_callee y f args b ls rt Cy Enter(debit_quiet f Name Other))_ _ Body val eq_refl).
Qed.
End Loss.
End Qz2838.

Module Qz2839.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2822 Qz2823 Qz2824 Qz2820 Qz2817 Qz2243 Qz21bb Qz2827 Qz2828 Qz2826 Qz2821 Qz2829 Qz222b Qz2238 Qz1f39 Qz8b7 Qz142c Qz3 Qz188a Qzfb0 Qzde Qzfc Qz8b1 Qz480 Qz127b Qzd52 Qzf45 Qze0 Qz18 Qz179 Qz2ac Qz81 Qz54 Qz55 Qz1cc Qz5 Qz3c3 Qz176 Qzf9 Qz1941 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qz2835 Qz2838 Qz2836 Qz27e2 Qz1b4c Qzd7f Qze89 Qz1ac0 Qze6a Qz473 Qz1bee Qz1b51 Qz2c8 Qze68 Qz872.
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

Lemma priced_early start kb h op ev rec t err:
let f0:=opcode_decl op in let body:=function_body f0 in let pre:=started_prefix body in
(op=244 \/op=250) ->state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->pricing_write s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->

len_aligned s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->launch_fault s t ev rec.
Proof.
intros f0 body pre Op H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Writers Len Run.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(E:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).

assert(Start:access_view s ev rec h).
{ apply(access_view_data s s h ev rec (f_equal (@memory_globals _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,access_view s ev rec z ->spendable z ev<=spendable h ev ->launch_fault s z ev rec).
{ intros z (((((Ez & Cz & Em & _) & _) & Obs) & _) & Al) Pay.
change(spendable z ev<=spendable(state_frame h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target pricing_mark [] pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ (reached_root _ h) Run)as[Early|(v & last & Init & Site & Body)].
- apply(Final t).
+ assert(Check:checked_extra_effects launch_store(effect_function access_bnd 5)(access_start f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(access_view_keep _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+ exact(access_start_credit h t f0 ev _ Kind Mh Fr E Early eq_refl).
- destruct(caller_path_exit_frame _ _ _ _ _ Init _ _ Body)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
pose proof(price_seed s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v
Kind H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Init)as V.
destruct(price_fault_budget s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec err v last _
Mh Fr Gap Stack Before After Writers Site Body (reflected_fault_prefix f0 Kind) V)as(_ & J & Keep).
destruct(access_cut_frame _ _ _ _ _ Init)as(y & Eval & Same).
change(launch_fault s (state_frame t) ev rec);rewrite Exit;apply(Final last).
+ apply Keep;apply(access_view_data s y v ev rec (f_equal (@memory_globals _)(eq_sym Same))).
exact(access_start_view h y s ev rec f0 Kind Mh Fr Gap Start Eval).
+ transitivity(spendable v ev);[exact J|].
change(spendable(state_frame v)ev<=spendable h ev);rewrite <-Same.
exact(access_start_credit h y f0 ev _ Kind Mh Fr E Eval Logic.I).
Qed.
End Loss.
End Qz2839.

Module Qz283a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz27e1 Qz2243 Qz21bb Qz2816 Qz282a Qz2826 Qz2363 Qz2830 Qz1f39 Qz8b7 Qz3 Qz1 Qz1893 Qz188a Qz44f Qzfb0 Qzde Qz480 Qz127b Qz23 Qzd52 Qzf45 Qz18 Qzdf7 Qz5d5 Qzf57 Qz81 Qz54 Qze3 Qz5 Qz1e Qz3c3 Qz8f2 Qz86c Qz63.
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

Theorem priced_launch input ctxt s0 k sys lower h op t ret ev rec kb:
let f0:=opcode_decl op in let body:=function_body f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(op=244 \/op=250) ->
state_frame h=state_frame s ->
evaluate(body,h)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
len_aligned s ev ->
(forall en mid gas,reached body h begin_generic en ->quiet_generic_arguments en ->
has_word en(strlit "gas")gas ->executing_stack_state en ev rec ->observed_equal s en ev rec ->
len_aligned en ev ->spendable en ev+w2n gas+2<=spendable s ev ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
launch_result s mid ev rec) ->
launch_result s t ev rec.
Proof.

intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len Launched.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(quiet_priced_sites s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init (proj1 Seed))as Pricing.

refine(quiet_ready_return start s h t op ev rec ret Op M (reached_trans _ _ _ _ _ _ Sys Hit) Fr Gap Run _ Launched).
intros x Path.
assert(W:pricing_write s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec).
{ refine(quiet_price_writers s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec
Kind H Before After Arena Mx Fr Gap St Init Safe Pricing _).
intros site args y p ls rt v z.
exact(lookup_high input ctxt s0 k sys lower h f0 site args y p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Hit U P Time Sponge Order Gap). }
destruct(priced_request s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec x Op H Before After Buf Arena Mx Fr Gap St Layout Init Seed W Path)
as(_ & Fee & View).
split;[exact(View Len)|lia].
Qed.
End Loss.
End Qz283a.

Module Qz283b.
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
Import Qzf6 Qz1cf Qzd4 Qz3 Qz1 Qz51 Qz8c MessageFields Qzdb Qz67 Qz16d Qz5 Qz4d.
Import Qzd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.

Lemma message_endowment {F} (s t:state 64 F) m parent gas bank ret :
has_word s (strlit "m") m -> has_word s (strlit "pm") parent -> message_arguments s gas bank ->

evaluate(message_program,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\ gas_cell t m 40=panSem.Word gas /\ gas_cell t m 48=panSem.Word bank.
Proof.
intros M P (Sc & G & B & (a & b & c & d & Quad) & tr & st & dis & Tr & St & Dis).
rewrite checked_message_program;intro E.
destruct (written_fields_return first_fields _ _ _ _ _ M Sc first_types E) as (v & Lv & Fv & T).
assert (Mv:has_word v (strlit "m") m) by (unfold has_word;rewrite Lv;exact M).
assert (Gv:has_word v (strlit "gas") gas) by (unfold has_word;rewrite Lv;exact G).
destruct (return_after_store _ _ _ _ _ _ T) as (w & Put & T1).
destruct (local_store_frame _ _ _ _ _ 40 Mv Gv Put) as (Lw & Gas & Fw).
assert (Mw:has_word w (strlit "m") m) by (unfold has_word;rewrite Lw;exact Mv).
assert (Bw:has_word w (strlit "reservoir") bank) by (unfold has_word;rewrite Lw,Lv;exact B).
destruct (return_after_store _ _ _ _ _ _ T1) as (x & Put1 & T2).
destruct (local_store_frame _ _ _ _ _ 48 Mw Bw Put1) as (Lx & Bank & Fx).
assert (Mx:has_word x (strlit "m") m) by (unfold has_word;rewrite Lx;exact Mw).
assert (Qx:FLOOKUP (locals x)(strlit "value")=Some(quad a b c d)) by (rewrite Lx,Lw,Lv;exact Quad).
destruct (return_after_store _ _ _ _ _ _ T2) as (y & Put2 & T3).
pose proof (message_quad_frame x y m a b c d Mx Qx Put2) as Fy.
destruct (store_keeps_bindings _ _ _ _ Put2) as (Ly & _).
assert (My:has_word y (strlit "m") m) by (unfold has_word;rewrite Ly;exact Mx).
assert (LS:locals y=locals s) by congruence.
assert (Sy:scalar_inputs y) by (unfold scalar_inputs,has_word;rewrite LS;exact Sc).
destruct (written_fields_return payload_fields _ _ _ _ _ My Sy payload_types T3) as (z & Lz & Fz & T4).
assert (L:locals z=locals s) by congruence.
destruct (depth_program_return z t m parent tr st dis ret) as (actual & Read & -> & Depth & Ft);
try solve [unfold has_word;rewrite L;assumption];try exact T4.

split;[reflexivity|split].
- unfold gas_cell;rewrite Ft,Fz,Fy,Fx;[exact Gas|frame_offsets| | |].
all:intros off In;cbn in In;repeat destruct In as [<-|In];try contradiction;frame_offsets.
- unfold gas_cell;rewrite Ft,Fz,Fy;[exact Bank| | |].
all:intros off In;cbn in In;repeat destruct In as [<-|In];try contradiction;frame_offsets.
Qed.

Lemma constructed_child_endowment {F}(s t:state 64 F) fp sp gas bank ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->message_arguments s gas bank ->

evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\ gas_cell t m 40=panSem.Word gas /\ gas_cell t m 48=panSem.Word bank.
Proof.
intros C Sp Fp Ordered Args E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
destruct(Qz16d.read_one_scalar _ _ _ Read)as([parent] & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert (Fn:FLOOKUP guest_table (strlit "msg_new_scratch")=Some([],(function_body guestFn_msg_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [code set_var set_locals] in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set (alloc:=st) in New end.
destruct (new_message_block alloc u fp sp val C Sp Fp Ordered New) as (m & -> & Low & Room & Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set (entry:=st) in Fields end.
assert (Ptrs:has_word entry (strlit "m") m /\ has_word entry (strlit "pm") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as (M & P).

exists m;exact(message_endowment entry z m parent gas bank ret M P (constructor_arguments s u parent m gas bank Args) Fields).
Qed.
End Qz283b.

Module Qz283c.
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
Import Qz283b Qze4d Qze4b Qze49 Qzd4 Qz3 Qz2c0 Qzf5c Qz1 Qz4a Qzf58 Qze4c Qzf59 Qze0 Qz3b5 MessageFields Qz67 Qz1d1 Qz3d2 Qzf57 Qze5f Qz81 Qz54 Qzf7 Qz5 Qz86c Qz1c7 Qz175 Qze4a.
Import Qz21b6 Qz21b5.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.

Lemma forwarded_argument {F}(s:state 64 F) vs ls rt gas:
has_word s(strlit "gas")gas ->
extra.OPT_MMAP(eval s)binding_actuals=Some vs ->
lookup_code guest_table(strlit "child_message")vs=Some(function_body guestFn_child_message,(ls,rt)) ->
has_word(set_locals ls(dec_clock s))(strlit "gas")gas.
Proof.
intros Arg Args Look.
cbn [binding_actuals List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.

Theorem gas_binding {F}(s t:state 64 F) ev empty:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached begin_generic s Qze4c.child_msg_site v /\
evaluate(Qze4c.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
state_frame t=state_frame last /\same_slots (strlit "gas"::transfer_keys) s v /\globals v=globals s /\
(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply generic_binding_slots;[reflexivity|].
intros key [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate ||reflexivity.
Qed.

Theorem returning_gas_launch {F}(s t:state 64 F) ev rec tail empty forwarded:
has_word s(strlit "gas")forwarded ->
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->separated_records ev rec tail ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached begin_generic s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
has_word site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 40=panSem.Word forwarded /\(exists bank,gas_cell site m 48=panSem.Word bank) /\
state_frame t=state_frame last /\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a /\ forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(quiet_generic_arguments s ->quiet_transfer site m) /\transfer_arguments s site m.
Proof.
intros Arg C Ev Empty Arena Geo Run.
destruct(gas_binding s t ev empty C Ev Empty Run)as(v & last & Here & Bind & Outer & Slots & G & Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qze4c.child_msg_site,begin_generic in Bind,Here;rewrite actual_child_binding in Bind,Here.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as(vs & p & ls & rt & rv & endc & final & Args & Look & Body & Rest & BindingExit).
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body) as Shape.
destruct(rv) as[[m]| |];try discriminate Shape.
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body) as Launch.
assert(Cv:code v=guest_table) by(rewrite(reached_code _ _ _ _ Here);exact C).

destruct(Av)as(fp & sp & Fp & Sp & Order & Below).
destruct Geo as((Floor & Fit & Al) & Gap & _);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(child_entry_arguments(dec_clock v) vs p ls rt Fn)as(-> & gas & bank & Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(child_message_inherits_access (set_locals ls(dec_clock v)) endc ev fp sp gas bank (ValWord m)
Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia) Typed Body)as(m' & [= <-] & Valid & Low & High & A & B).
destruct(child_message_globals (set_locals ls(dec_clock v)) endc fp sp (ValWord m) Cv Sp Fp Order Body)as(m' & [= <-] & _ & _ & Globals).

assert(Gas:has_word v(strlit "gas")forwarded)by(unfold has_word;rewrite Slots by(now left);exact Arg).
pose proof(forwarded_argument v vs ls rt forwarded Gas Args Fn)as Input.
pose proof(proj1(proj2 Typed))as Value.
unfold has_word in Input,Value;rewrite Input in Value;injection Value as <-.
destruct(constructed_child_endowment (set_locals ls(dec_clock v)) endc fp sp forwarded bank (ValWord m)
Cv Sp Fp Order Typed Body)as(m' & [= <-] & Debit & Bank).
destruct(constructed_child_message_footprint (set_locals ls(dec_clock v)) endc fp sp forwarded bank (ValWord m)
Cv Sp Fp Order Typed Body)as(region & Above & End & Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(reached_domain _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite <-G;exact Sp|split;[rewrite <-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite <-G;exact Globals|]]].

split;[exact Debit|split;[exists bank;exact Bank|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(generic_child_addresses v endc vs ls rt fp sp forwarded bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);
unfold has_word;rewrite Slots by (unfold transfer_keys;cbn;auto);assumption. }
intro Q;change(quiet_transfer endc m);eapply constructed_generic_quiet;[exact Cv|exact(quiet_arguments_at_binding s v Q (fun k I=>Slots k (or_intror (or_intror (or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a [LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite frame_slot_offset in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End Qz283c.

Module Qz283d.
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
Import Qz283c Qzd4 Qz2c5 Qz3 Qz2c0 Qz1 Qz1893 Qz188a Qzfb0 Qz4a Qzde Qz8b1 Qz3d2 Qzf57 Qze5f Qz81 Qz54 Qzf5f Qzf7 Qz5 Qz3b9 Qz3c3 Qz86c Qz63 Qz68.
Import Qz21b6.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.

Local Opaque evaluate guest_table.
Theorem generic_start_endowment {F}(a s t:state 64 F) ev rec gas:
code s=guest_table ->frame_record ev ->w2n rec+104<=w2n ev ->guest_arenas s ->
executing_stack_state s ev rec ->observed_equal a s ev rec ->len_aligned s ev ->
has_word s(strlit "gas")gas ->spendable s ev+w2n gas+2<=spendable a ev ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists en fin ret m fp bank,
reached begin_generic s (function_body guestFn_start_child) en /\
evaluate(function_body guestFn_start_child,en)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\
has_word en(strlit "cm")m /\has_word en(strlit "kind")(n2w 1) /\scalar_locals en resume_args /\
active_child en ev /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n rec /\
gas_cell en m 40=panSem.Word gas /\gas_cell en m 48=panSem.Word bank /\
(quiet_generic_arguments s ->quiet_transfer en m) /\
transfer_arguments s en m /\globals en=globals s |+ (strlit "scratch_ptr",ValWord m) /\
(forall a,w2n a<scratchStart ->memory en a=memory s a) /\

observed_equal a en ev rec /\len_aligned en ev /\spendable en ev+w2n gas+2<=spendable a ev.
Proof.
intros C Fr Gap (hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Ord & _)
((Ev & Cur & (empty & Em) & _) & (base & cap & top & _ & _ & Top & Bound & _) & _) Obs Len Arg Credit Run.
rewrite Sp in Top;injection Top as <-.
assert(Ar:child_arena s rec)by(exists fp,sp;auto).
assert(Geo:separated_records ev rec [])by(refine(conj Fr(conj Gap _));intros f I;contradiction).
destruct(returning_gas_launch s t ev rec [] empty gas Arg C Ev Em Ar Geo Run)
as(site & last & m & fp' & sp' & At & Launch & Cm & _ & Sp' & Fp' & Fit & Room & G & Gas & (bank & Bank) & End & Keep & Quiet & Transfer).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Sp';injection Sp' as <-.
destruct(reached_launch_and_exit _ _ _ _ _ _ (eq_trans(reached_code _ _ _ _ At)C) Cm At Launch)
as(en & fin & ret & Hit & Start & Exit & Same & Msg & Kind & Keys & _).
exists en,fin,ret,m,fp,bank.
pose proof(f_equal (@memory 64 F) Same:memory en=memory site)as W.
pose proof(f_equal (@globals 64 F) Same:globals en=globals site)as Gl.
assert(High:forall i,i=32 \/i=64 \/i=192 ->memory en (ev+n2w i)%w=memory s (ev+n2w i)%w).
{ intros i I;rewrite W;apply Keep;right;split.
- rewrite frame_slot_offset by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia);lia.
- intros off In Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in In;intuition lia. }
refine(conj Hit(conj Start(conj (eq_trans End Exit)(conj Msg(conj Kind(conj Keys _)))))).
unfold active_child;rewrite Gl,G,!FLOOKUP_UPDATE.
refine(conj Ev(conj Cur(conj eq_refl(conj Fp(conj Low(conj Fit(conj (N.le_trans _ _ _ Room Bound) _))))))).
split;[unfold gas_cell;rewrite W;exact Gas|split;[unfold gas_cell;rewrite W;exact Bank|]].
split.
- intros Q;change(quiet_transfer (state_frame en) m);rewrite Same;exact(Quiet Q).
- split.
{ intros sender recipient A B;unfold gas_cell;rewrite W;exact(Transfer sender recipient A B). }
split;[reflexivity|].
split;[intros q Below;rewrite W;apply Keep;left;lia|].
split.
+ intros q Link;rewrite W,Keep;[exact(Obs q Link)|].
right;destruct Link as([(i & Small & ->)|Hi] & _).
* split;[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia|].
intros off In Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;
change(dimword 64)with 18446744073709551616 in *;cbn in In;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
* split;[lia|];intros off In Eq;subst q;cbn in In;rewrite frame_slot_offset in Hi by(pose proof(w2n_lt (ev+n2w off)%w);intuition lia);intuition lia.
+ split;[apply(len_aligned_keep s en ev Len);apply High;auto|].
unfold spendable,cell_nat,gas_cell;rewrite !High by auto;exact Credit.
Qed.
End Qz283d.

Module Qz283e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz76 Qz459 Qz3 Qz17c Qz450 Qz318 Qz12c7 Qz3e4 Qz334 Qz8b1 Qz23 Qz18 Qz5d5 Qz5f7 Qz454 Qz81 Qz55 Qz1cc Qz12c5 Qz5 Qz1e Qz86c Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.


Definition child_marker(p:prog 64):=match p with
|Dec k _ _ (Seq (If _ _ _) _) => bool_decide(k=strlit "csnap")
|_=>false end.
Example child_observer:child_marker (function_body guestFn_start_child)=true.
Proof. reflexivity. Qed.
Example child_closed:forallb(excluded_entry child_marker arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example child_init:forallb(excluded_entry child_marker init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma child_arenas input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_start_child) en ->lower<=clock en ->guest_arenas en.
Proof.
intros D start U P R Time.
refine(paired_source_arena child_marker start en (function_body guestFn_start_child) lower child_closed child_init
_ _ _ _ _ _ (declaration_base guestAst _ s0 D) U P child_observer R Time).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros;reflexivity.
- intros;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
Qed.
End Qz283e.

Module Qz283f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz17b Qz17a Qz16f Qze1 Qz473 Qz81 Qz31e Qz1010 Qz5 Qz3.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1232.
Definition word_amount {F}(s:state 64 F)(a:word 64):N:=
match memory s a with panSem.Word w=>w2n w end.
Lemma word_amount_equal {F}(s t:state 64 F)a:
memory t a=memory s a ->word_amount t a<=word_amount s a.
Proof. intros E;unfold word_amount;rewrite E;reflexivity. Qed.

Local Lemma word_store_cell {F}(s t:state 64 F) e v r a:
local_store_frame a (Store e v) s ->evaluate(Store e v,s)=(r,t) ->
memory t a=memory s a.
Proof.
intros Frame Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[dst]| | ]|]eqn:Dst;try solve[injection Run as <- <-;reflexivity].
destruct(eval s v)as[value|]eqn:Val;[|injection Run as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Store;injection Run as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Frame dst value Dst Val) Store).
Qed.

Local Lemma byte_store_cell {F}(s t:state 64 F) e v r a:
local_store_frame a (StoreByte e v) s ->evaluate(StoreByte e v,s)=(r,t) ->
memory t a=memory s a.
Proof.
intros Frame Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[dst]| | ]|]eqn:Dst;try solve[injection Run as <- <-;reflexivity].
destruct(eval s v)as[[[w]| | ]|];try solve[injection Run as <- <-;reflexivity].
pose proof(Frame dst Dst)as Apart.
unfold mem_store_byte in Run;destruct(memory s _)as[old];destruct(classical_dec _)in Run;
injection Run as <- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.

Definition debit_post {F} a p(s:state 64 F):Prop:=
forall r t,evaluate(p,s)=(r,t) ->resumable r ->word_amount t a<=word_amount s a.
Definition invocation_debit_post {F} a(s:state 64 F) body ls:Prop:=
forall r t,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->
finish_or_error r ->word_amount t a<=word_amount s a.

Theorem resumable_debit_step {F} a p(s:state 64 F):
checked_writes p=true ->handler_resumes p=true ->local_store_frame a p s ->
(forall q u,lchild p s q u ->debit_post a q u) ->
(forall f args body ls rt,calls_here p f args ->Qz81.entry_call s f args body ls rt ->
invocation_debit_post a s body ls) ->
debit_post a p s.
Proof.
intros Checked Handler Stores Lexical Invoke r t E Flow.
destruct p;try solve[apply word_amount_equal;first[exact(f_equal(fun m=>m a)(shared_store_memory _ _ _ _ _ _ E))|
exact(f_equal(fun m=>m a)(shared_read_memory _ _ _ _ _ _ _ E))|
exact(word_store_cell s t _ _ _ a Stores E)|exact(byte_store_cell s t _ _ _ a Stores E)|
discriminate Checked]|discriminate Checked].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>
destruct len;try discriminate Checked;apply bool_decide_spec in Checked;subst;
apply word_amount_equal;exact(f_equal(fun m=>m a)(zero_output_memory _ _ _ _ _ _ _ E)) end.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat first[solve[injection E as <- <-;reflexivity]|
match type of E with context[match ?x with _=>_ end]=>destruct x in E end];
injection E as <- <-;destruct v;reflexivity].
- destruct(eval s e)as[val|]eqn:V;[|injection E as <- <-;reflexivity].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:Run;injection E as <- <-.
exact(Lexical _ _ (l_dec _ _ _ _ _ _ V S) _ _ Run Flow).
- destruct(evaluate(p1,s))as[[o|]u]eqn:Left.
+ injection E as <- <-;exact(Lexical _ _ (l_seql _ _ _) _ _ Left Flow).
+ refine(N.le_trans _ _ _ (Lexical _ _ (l_seqr _ _ _ _ Left) _ _ E Flow) _).
exact(Lexical _ _ (l_seql _ _ _) _ _ Left Logic.I).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(Lexical _ _ (l_branch _ _ _ _ _ G))as Branch.
destruct(negb _);exact(Branch _ _ E Flow).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock s))as[o u]eqn:Run.
pose proof(Lexical _ _ (l_wbody _ _ _ _ G Nz C) _ _ Run)as Body.
destruct o as[[]|];try solve[injection E as <- <-;exact(Body Flow)|
injection E as <- <-;exact(Body Logic.I)].
all:refine(N.le_trans _ _ _ (Lexical _ _ (l_wnext _ _ _ _ _ _ G Nz C Run ltac:(auto)) _ _ E Flow) _);
exact(Body Logic.I).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
assert(Entry:Qz81.entry_call s m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[out|]u]eqn:Run;[|injection E as <- <-;contradiction].
pose proof(Invoke _ _ _ _ _ (conj eq_refl eq_refl) Entry _ _ Run)as Body.
destruct out as[| | | |ret|tag payload|event];
try solve[injection E as <- <-;contradiction].
+ destruct(negb _)in E;[injection E as <- <-;contradiction|].
destruct o as[[[[kind key]|] caught]|];try solve[injection E as <- <-;exact(Body Logic.I)].
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;
[destruct kind;exact(Body Logic.I)|contradiction].
+ destruct o as[[dst[[label[key handler]]|]]|];try solve[injection E as <- <-;exact(Body Flow)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|
injection E as <- <-;exact(Body Flow)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_&&_)%bool eqn:OK in E;[|injection E as <- <-;contradiction].
cbn[handler_resumes]in Handler;apply bool_decide_spec in Handler.
apply andb_true_iff in OK as[T V];apply bool_decide_spec in T.
exact(N.le_trans _ _ _ (Lexical _ _ (l_handler _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh T V) _ _ E Flow)
(Body Handler)).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
assert(Entry:Qz81.entry_call s m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[out|]u]eqn:Run;[|injection E as <- <-;contradiction].
pose proof(Invoke _ _ _ _ _ (conj eq_refl eq_refl) Entry _ _ Run)as Body.
destruct out as[| | | |ret|tag payload|event];
try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body Flow)].
destruct(_&&_)%bool eqn:OK in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in OK as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
exact(N.le_trans _ _ _ (Lexical _ _ (l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Run S T) _ _ Tail Flow)(Body Logic.I)).
Qed.
End Qz283f.

Module Qz2840.
Import Base Classical.
Import words.
Import string.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1232 Qz1024 Qz17b Qz17a Qz1210 Qz1218 Qz101e Qzfcf Qz5 Qz3 Qz318 Qz1010 Qz81 Qze1 Qz31e.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz283f.
Section ActivationFrame.
Context {F:Type}(summary:funname->bool)(root:prog 64)(start:state 64 F)(a:word 64).
Hypothesis code_fixed:code start=guest_table.
Hypothesis checked:checked_writes root=true.
Hypothesis handlers:forall p s,reached root start p s ->handler_resumes p=true.
Hypothesis stores:forall b en p s,act summary root start b en p s ->local_store_frame a p s.
Hypothesis calls:forall b en p s f args body ls rt,
act summary root start b en p s ->calls_here p f args ->summary f=true ->
Qz81.entry_call s f args body ls rt ->invocation_debit_post a s body ls.

Local Lemma activation_debit_post (x:prog 64*state 64 F):
forall b en,act summary root start b en(fst x)(snd x) ->debit_post a(fst x)(snd x).
Proof.
induction x as[[p s] IH] using(well_founded_induction eval_lt_wf).
cbn[fst snd];intros b en At.
pose proof(act_reached summary _ _ _ _ _ _ At)as Visit.
refine(resumable_debit_step a p s(reached_checked _ _ _ _ code_fixed checked Visit)
(handlers p s Visit)(stores b en p s At) _ _).
- intros q t Step.
exact(IH(q,t)(child_decreases _ _ _ _(lchild_child _ _ _ _ Step))
b en(act_step summary _ _ _ _ _ _ _ _ At Step)).
- intros f args body ls rt Here Entry.
destruct(summary f)eqn:Kind;[exact(calls b en p s f args body ls rt At Here Kind Entry)|].
set(entry:=set_locals ls(dec_clock s)).
assert(Callee:act summary root start body entry body entry).
{ exact(act1 summary root start b en p s f args body ls rt body entry
At Here Kind Entry(lr0 _ _)). }
pose proof(call_child p s f args body ls rt Here Entry)as Step.
pose proof(IH(body,entry)(child_decreases _ _ _ _ Step)body entry Callee)as Post.
intros r t Run Flow;apply(Post r t Run).
destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.

Theorem activation_debit:debit_post a root start.
Proof. exact(activation_debit_post(root,start)root start(act0 _ _ _ _ _ (lr0 _ _))). Qed.
End ActivationFrame.
End Qz2840.

Module Qz2841.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz4a Qz1022 Qzc14 Qz1233 Qz1210 Qz3e4 Qz17c Qzde Qze7a Qze78 Qz81 Qze1 Qz5 Qz3 Qz1024 Qz1238 Qz1010 Qz17a Qze79 Qze7d Qz1232 Qz17b Qz31e.

Open Scope N_scope.

(* Account for charge_gas separately at its call boundary. *)
Fixpoint ev_stores_avoid_handles_gas (se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_handles_gas se a && ev_stores_avoid_handles_gas se b
|While _ b=>ev_stores_avoid_handles_gas se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_gas((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_gas(srem key se)b
|Store dst value=>match ev_offset dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?64) ||
((72<=?w2n offset) && (w2n offset+8*count<=?192)) ||
((200<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma ev_stores_avoid_handles_step_gas {F} p(s:state 64 F) q u se:
ev_stores_avoid_handles_gas se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_handles_gas se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_gas]in Check.
- exists((x,sh)::se);split;[exact Check|exact(sok_cons _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(run_keeps_shapes(p,s)None u H (or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(run_keeps_shapes(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(sok_rem se s _ key Shape);intros x Apart.
rewrite set_var_key by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(sok_cons se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma ev_stores_avoid_handles_at_gas {F} root(start s:state 64 F) se p:
ev_stores_avoid_handles_gas se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_handles_gas se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path [se' [Ok Exact]] Edge];[exists se;auto|].
exact(ev_stores_avoid_handles_step_gas a u b t se' Ok Exact Edge).
Qed.

Theorem lexical_ev_store_avoids_handles_gas {F} root(start s:state 64 F) se dst value offset v:
ev_stores_avoid_handles_gas se root=true ->sok se start ->
lreach root start (Store dst value) s ->
ev_offset dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=64 \/
(72<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=192) \/
(200<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(ev_stores_avoid_handles_at_gas root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid_handles_gas]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(vsize_sound se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test; tauto.
Qed.
Local Example precompile_handle_table_gas:
forallb(fun item=>negb(precompile_reachable(fst item)) || bool_decide(fst item=strlit "charge_gas") ||
ev_stores_avoid_handles_gas(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [precompile_reachable].
Local Lemma entered_handle_check_gas {F}(s:state 64 F) f args body ls rt:
code s=guest_table ->precompile_reachable f=true ->f<>strlit "charge_gas" ->
Qz81.entry_call s f args body ls rt ->ev_stores_avoid_handles_gas(params f)body=true.
Proof.
intros Code Reach Other (vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_gas _
(Qze79.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked;destruct(bool_decide(f=strlit "charge_gas"))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
unfold params;rewrite D;exact Checked.
Qed.

Import Qz1239 Qzfc0.

Theorem precompile_gas_store {F}
summary (caller u:state 64 F) f args body ls rt e value offset dst v ev off b en:
code caller=guest_table ->portable_precompile f=true ->
Qz81.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
summary(strlit "charge_gas")=true ->
act summary body(set_locals ls(dec_clock caller))b en(Store e value)u ->
frame_record ev ->(off=64 \/off=192) ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words (ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Charge Act Record Outside Offset Address Value.
pose proof(act_reached _ _ _ _ _ _ _ Act)as Visit.
pose proof(portable_precompile_keeps_active caller f args body ls rt ev Code Name Entry Active _ _ Visit)as At.
rewrite(ev_offset_eval u e offset ev dst Offset At Address).
assert (Safe : w2n offset+8*LENGTH(flatten v)<=64 \/
(72<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=192) \/
(200<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280)).
{ inversion Act as[? ? Within|b0 e0 p s g actual pc als art q z Path Here Non Call Within];subst.
- assert(Diff:f<>strlit "charge_gas")by(intros ->;vm_compute in Name;discriminate).
exact(lexical_ev_store_avoids_handles_gas b(set_locals ls(dec_clock caller))u(params f)e value offset v
(entered_handle_check_gas caller f args b ls rt Code(portable_precompile_reachable f Name)Diff Entry)
(entry_sok caller f args b ls rt Code Entry)Within Offset Value).
- pose proof(act_reached _ _ _ _ _ _ _ Path)as Site.
assert(Cs:code s=guest_table)by exact(path_code body(set_locals ls(dec_clock caller))Code p s Site).
pose proof(portable_precompile_callees caller f args body ls rt Code Name Entry p s g actual Site Here)as Reach.
exact(lexical_ev_store_avoids_handles_gas b(set_locals als(dec_clock s))u(params g)e value offset v
(entered_handle_check_gas s g actual b als art Cs Reach ltac:(congruence) Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof (proj1 (proj2 Record)) as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply outside_misses; rewrite !frame_slot_offset by
(change (dimword 64) with 18446744073709551616; lia).
- change (dimword 64) with 18446744073709551616; lia.
- lia.
Qed.
End Qz2841.

Module Qz2842.
Import lemmas.
Import Qz1 Qz473 Qz3d2 Qz173 Qz149.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1231 Qz1233 Qz1210 Qz3e4 Qz17c Qzde Qze7a Qze78 Qz81 Qze1 Qz5 Qz3 Qz1024 Qz1238 Qz1010 Qz17a Qze79 Qze7d Qz1232 Qz17b Qz31e.

Open Scope N_scope.

Import Qz123a Qz1239 Qz4a.
Import Qz283f Qz2840 Qz2841.
Theorem portable_precompile_debit {F}
summary (caller:state 64 F) f args body ls rt ev off:
code caller=guest_table ->portable_precompile f=true ->
Qz81.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->(off=64 \/ off=192) ->summary(strlit "charge_gas")=true ->
let a:=(ev+n2w off)%w in scratchStart<=w2n a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry (Store dst value) s ->
ev_offset dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry (StoreByte dst value) s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->calls_here site g actual ->summary g=true ->
Qz81.entry_call s g actual pc ls0 sh0 ->invocation_debit_post a s pc ls0) ->
invocation_debit_post a caller body ls.
Proof.
intros Code Name Entry Active Record Outside Charge a Above en Raw Bytes Called r t Run Flow.
refine(activation_debit summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(portable_precompile_handlers caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(ev_offset e)as[offset|]eqn:Place.
* exact(precompile_gas_store summary caller s f args body ls rt e e0 offset dst v ev off b entry
Code Name Entry Active Charge At Record Outside Place Address Value).
* apply misses_below.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.


Import Qz123b Qz47a Qz8c Qzd4 Qz18 Qz1aed Qzd1.
Local Opaque evaluate guest_table.
Lemma charge_word_debit {F}(s:state 64 F) args p ls rt ev off:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Qz81.entry_call s(strlit "charge_gas")args p ls rt ->
(off=64 \/off=192) ->invocation_debit_post (ev+n2w off)%w s p ls.
Proof.
intros M Fr E Entry [->| ->] r t Run Flow.
2:{ apply word_amount_equal;refine(charge_gas_keeps_cell s t args p ls rt r ev (proj1 M) E Entry Run Flow _ _ _).
all:intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;apply(f_equal w2n)in Eq;vm_compute in Eq;discriminate. }
destruct r as[[| | | |ret|tag payload|event]|];cbn[finish_or_error]in Flow;try contradiction.
2:{ destruct Entry as(vs & Args & Lookup & Tick).
assert(Decl:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Decl Lookup)as ->.
apply word_amount_equal;exact(f_equal(fun x=>fst x (ev+n2w 64)%w)
(charge_exception_unchanged (set_locals ls(dec_clock s))t tag payload (proj1 M) Run)). }
destruct Entry as(vs & Args & Look & Tick);pose proof(proj1 M)as C.
assert(D:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) by (vm_compute;reflexivity).
rewrite C in Look;unfold lookup_code in Look;rewrite D in Look.
lazymatch type of Look with context [if ?b then _ else _]=>destruct b eqn:Shape in Look end;[|discriminate Look].
apply Bool.andb_true_iff in Shape as [_ Shape];apply bool_decide_spec in Shape.
inversion Shape as [|nm arg ns rest Ty Rest];subst;inversion Rest;subst.
destruct arg as [[amount]| |];try discriminate Ty;injection Look as <- <- <-.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(A:has_word entry (strlit "amount") amount) by (change(FLOOKUP (FEMPTY |+ (strlit "amount",ValWord amount)) (strlit "amount")=Some(ValWord amount));rewrite FLOOKUP_UPDATE;reflexivity).

destruct(gas_cell entry ev 64)as[before]eqn:R.
assert(Access:memaddrs entry(ev+n2w 64)%w)by(apply(scalar_frame_access _ _ _ M Fr);[lia|reflexivity]).
destruct(charge_gas_debit entry t ev before amount ret E A (frame_slot_read _ ev _ _ E Access R) Run)as(after & Out & Debit).
change(memory s(ev+n2w 64)%w=panSem.Word before)in R.
unfold word_amount;rewrite Out,R;lia.
Qed.
End Qz2842.

Module Qz2843.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1231 Qz1233 Qz1210 Qz3e4 Qz17c Qzde Qze7a Qze78 Qz81 Qze1 Qz5 Qz3 Qz1024 Qz1238 Qz1010 Qz17a Qze79 Qze7d Qz1232 Qz17b Qz31e.

Open Scope N_scope.

Import Qz123a Qz1239 Qz4a.
Import Qz283f Qz2842 Qz18 Qz2ac Qz473.
Definition gas_watch (ev a:word 64):Prop:=exists off,(off=64 \/off=192) /\ a=(ev+n2w off)%w.
Lemma debit_from_equal {F} a (s:state 64 F) body ls:
invocation_cell_post a s body ls ->invocation_debit_post a s body ls.
Proof. intros H r t E Flow;apply word_amount_equal;exact(H r t E Flow). Qed.
Import Qz1232 Qz123b Qz1211 Qz123c Qz123d Qz123e Qze89 Qz2ec Qzde Qz17b Qz17a Qzfcf SiteEm Qz81 Qz5 Qz3.

Import Qz123f.
Local Example buffer_read_quiet:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem standard_helper_debit {F}(s:state 64 F) f args body ls rt ev a rs:
code s=guest_table ->standard_precompile_helper f=true ->
Qz81.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
gas_watch ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
mapped s ->invocation_debit_post a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits Map.

destruct Outside as(off & Handle & ->).
set(a:=(ev+n2w off)%w)in *.
destruct(decide(f=strlit "charge_gas"))as[->|Other].
{ exact(charge_word_debit s args body ls rt ev off Map Record Active Entry Handle). }
apply debit_from_equal.
unfold standard_precompile_helper in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(heap_helper_keeps_cell s t f args body ls rt r Code Heap Entry Run a).
- apply(invocation_cell_from_stores s f args body ls rt a Code Entry).
exact(checked_scalar_writer_stores s f args body ls rt scratchStart rs
(memb_in _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply memb_in in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memzero_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memcpy_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(checked_buffer_read_effect s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ contradiction.
Qed.
End Qz2843.

Module Qz2844.
Import Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1212 Qz122d Qz1960 Qz1211 Qz1024 Qz1220 Qz1249 Qz1210 Qz120d Qz1239 Qz123f Qz1241 Qz1232 Qzde Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qz18.

Import Qz2843 Qz2842 Qz283f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1963 Qz1973.
Local Example batch1_call_check_lh:
forallb(fun r=>checked_activation_calls isW1
(Qz1212.bodyof r)(rootS r)standard_precompile_helper)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check_lh:
checked_activation_calls isW3
(Qz1212.bodyof b2R)b2S standard_precompile_helper=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable_lh r:In r closed ->portable_precompile r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [b2S rootS].

Theorem initialized_batch1_whole_frame_debit input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
gas_watch ev a ->
invocation_debit_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz1212.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
pose proof Outside as(off & Which & Eq);subst a;set(a:=(ev+n2w off)%w)in *.
refine(portable_precompile_debit isW1 caller r args _ ls rt ev off Code Name Entry Active
Record Which eq_refl Above _ _ _).
- exact(act_store isW1 wreq1 spT _ [] scratchStart (Qz1212.bodyof r)en [] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(closed_chk r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(closed_fall r Batch)).
- exact(closed_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz1212.bodyof r)en
(rootS r)standard_precompile_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check_lh r Batch)At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_debit s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits (path_mapped _ _ _ _ Map AtSite)).
Qed.

Theorem initialized_batch4_whole_frame_debit input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
calls_here site b2R args ->
Qz81.entry_call caller b2R args(Qz1212.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
gas_watch ev a ->
invocation_debit_post a caller(Qz1212.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:portable_precompile b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller b2R args
(Qz1212.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
pose proof Outside as(off & Which & Eq);subst a;set(a:=(ev+n2w off)%w)in *.
refine(portable_precompile_debit isW3 caller b2R args _ ls rt ev off Code Name Entry
Active Record Which eq_refl Above _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qz1212.bodyof b2R)en
[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en (proj1 Map)Room)(okH4 _ _)(sok4 _)b4_fall).
- exact(closed4_byte scratchStart en (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW3 (Qz1212.bodyof b2R)en
b2S standard_precompile_helper b be p s f actual (proj1 Map)
batch4_call_check_lh At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed4_wcall scratchStart en (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_debit s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits (path_mapped _ _ _ _ Map AtSite)).
Qed.
End Qz2844.

Module Qz2845.
Import Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz122d Qz1212 Qz1211 Qz1024 Qz1249 Qz1210 Qz120d ShaEffect RmdEffect Qzaf9 Qzafc Qz1244 Qze89 Qz123e Qz1239 Qz1233 Qz123f Qz1241 Qz1232 Qzde Qze7a Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qz18 Qz4f Qz159 Qzfcf SiteEm.

Import Qz2843 Qz2842 Qz283f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1962 Qz1973 Qz1974 Qz1975.
Local Definition omitted3_lh := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_lh:
forallb(fun f=>standard_precompile_helper f || memb f omitted3_lh)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits_lh:
forallb(fun r=>forallb(fun f=>checked_activation_arguments isW3
(Qz1212.bodyof r)(rootS3 r) f (fun _=>false))omitted3_lh)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [rootS3].
Local Opaque guest_table.

Local Lemma batch3_helper_cases_lh f:isW3 f=true ->
standard_precompile_helper f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3_lh.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply memb_in in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_lh f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply memb_in;exact Other.
- apply memb_in in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable_lh r:In r closed3 ->portable_precompile r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_batch3_whole_frame_debit input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed3 ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
gas_watch ev a ->
invocation_debit_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz1212.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
pose proof Outside as(off & Which & Eq);subst a;set(a:=(ev+n2w off)%w)in *.
refine(portable_precompile_debit isW3 caller r args _ ls rt ev off Code Name Entry Active
Record Which eq_refl Above _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(act_store isW3 wreq3 spT3 _ statT scratchStart (Qz1212.bodyof r)en [] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch (proj1 Map)Room)(okH3 _ _)(sok3 _)
(c3_fall r Batch)b be de dv s dst v At Raw Address Value).
- exact(closed3_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
destruct(batch3_helper_cases_lh f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(closed3_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_debit s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits (path_mapped _ _ _ _ Map AtSite)).
+ subst f;apply debit_from_equal;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "sha256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(proj2(closed3_sha256_effect r scratchStart en Batch (proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+ subst f;apply debit_from_equal;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "ripemd160") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(closed3_ripemd160_effect r scratchStart en Batch (proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+ exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_lh r Batch)as Check.
exact(Bool.diff_false_true(activation_arguments_sound isW3 (Qz1212.bodyof r)en
(rootS3 r) f (fun _=>false)b be p s actual (proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qz2845.

Module Qz2846.
Import Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz122c Qz1212 Qz1211 Qz1024 Qz1249 Qz1210 Qz120d Qz1239 Qz123f Qz1241 Qz1232 Qzde Qz1964 Qz1238 Qz1218 Qz318 Qze3 Qze89 Qz123e Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qz18 Qz378 Qze7a Qz17a Qzfcf SiteEm.

Import Qz2843 Qz2842 Qz283f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1965 Qz1973 Qz1974.
Local Definition division_callers_lh f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store_lh (p:prog 64):bool:=match p with StoreByte _ _=>true|Store e _=>match ev_offset e with Some _=>true|_=>false end|_=>false end.
Local Example division_without_bytes_lh:
forallb(excluded_entry byte_store_lh division_callers_lh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper_lh f:=standard_precompile_helper f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_lh:
forallb(fun r=>checked_activation_calls isW1 (Qz1212.bodyof r)(rootS r)
signature_helper_lh)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable_lh r:In r closed2 ->portable_precompile r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rootS].
Local Opaque guest_table.

Theorem initialized_batch2_whole_frame_debit input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed2 ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
gas_watch ev a ->
invocation_debit_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz1212.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
pose proof Outside as(off & Which & Eq);subst a;set(a:=(ev+n2w off)%w)in *.
refine(portable_precompile_debit isW1 caller r args _ ls rt ev off Code Name Entry Active
Record Which eq_refl Above _ _ _).
- exact(act_store isW1 wreq1 spT _ statT scratchStart (Qz1212.bodyof r)en [] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch (proj1 Map)Room)(okH2 _ _)(sok2 _)(c2_fall r Batch)).
- exact(closed2_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz1212.bodyof r)en (rootS r)
signature_helper_lh b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold signature_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed2_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_debit s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits (path_mapped _ _ _ _ Map AtSite)).
+ apply bool_decide_spec in Div;subst f.
apply debit_from_equal;apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
split.
* intros de dv u dst v AtWrite Address Value.
destruct(ev_offset de)as[offset|]eqn:Place.
-- assert(Safe:excludes_site byte_store_lh division_callers_lh bd=true).
{ exact(excluded_body _ _ division_without_bytes_lh _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(excluded_reach _ _ division_without_bytes_lh bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
cbn[byte_store_lh]in Impossible;rewrite Place in Impossible;discriminate.
-- apply misses_below.
pose proof(closed2_divmnu_stores r scratchStart en Batch (proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
* intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store_lh division_callers_lh bd=true).
{ exact(excluded_body _ _ division_without_bytes_lh _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(excluded_reach _ _ division_without_bytes_lh bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+ apply bool_decide_spec in Hash;subst f;apply debit_from_equal;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "keccak256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(Own:holds(word_points_to a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(word_points_to a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(initialized_signature_keccak_keeps_assertion input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(word_points_to a(memory s a))Fits Own).
Qed.
End Qz2846.

Module Qz2847.
Import Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1961 Qz1212 Qz122d Qz1211 Qz1024 Qz1221 Qz1969 Qz1210 Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qzde Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qze3 Qz18 Qzfcf SiteEm.

Import Qz2843 Qz2842 Qz283f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz196a Qz1973 Qz1974 Qz1975 Qz1976.
Local Definition pairing_helper_lh f:=standard_precompile_helper f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_lh:
forallb(fun r=>checked_activation_calls isWB
(Qz1212.bodyof r)nSB pairing_helper_lh)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable_lh r:In r closed5 ->portable_precompile r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [nSB].
Local Opaque guest_table.

Local Lemma entered_equivalent_operands_lh {F}(s:state 64 F) f args body ls rt rewrite_arg:
Qz81.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
Qz81.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs & Args & Lookup & Tick) Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in *.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as <-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Import Qz1977.
Theorem initialized_batch5_whole_frame_debit input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed5 ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
gas_watch ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(Qz1212.bodyof r)en p s ->
calls_here p(strlit "fq12_inv")actual ->inverse_summary_lh s actual body als art a) ->
invocation_debit_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable_lh r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_batch5_layout input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Room:forall p s,reached(Qz1212.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
pose proof Outside as(off & Which & Eq);subst a;set(a:=(ev+n2w off)%w)in *.
refine(portable_precompile_debit isWB caller r args _ ls rt ev off Code Name Entry Active
Record Which eq_refl Above _ _ _).
- exact(actA_store isWB wreqB nalts (fun g=>memb g nSB) statB scratchStart
(Qz1212.bodyof r)en [] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap
(b5_root r Batch)Room(okH5 _ _)(sok5 _)(b5_fall)).
- exact(closed5_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWB _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWB (Qz1212.bodyof r)en nSB
pairing_helper_lh b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold pairing_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary (strlit "bn254_init") ltac:(cbn[map In];auto)),
(Ordinary (strlit "fq12_inv") ltac:(cbn[map In];auto)),
(Ordinary (strlit "sha256") ltac:(cbn[map In];auto)),
(Ordinary (strlit "ripemd160") ltac:(cbn[map In];auto))in Need.
exact(standard_helper_debit s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands_lh s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits (path_mapped _ _ _ _ Map AtSite)).
+ apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
apply debit_from_equal;intros flow out Run _.
exact(f_equal(fun m=>m a)(initialized_bn_warm_call input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+ apply bool_decide_spec in Invert;subst f.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as <-.
apply debit_from_equal;refine(Inverse p s [dst;src] bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP guest_table(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(checked_scalar_call_argument s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr & _ & Address & _).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Qz2847.

Module Qz2848.
Import Qz1240.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1230 Qz122e Qz1212 Qz122d Qz1024 Qz1225 LinRel Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qzde Qz123b Qz123e Qze89 Qz4f2 Qz1249 Qz623 Qzbcd Qz81 Qz31e Qze1 Qz5 Qz3 Qz1e Qz18 Qzfcf SiteEm Qz1210 Qz1 Qz120d.

Import Qz2843 Qz2842 Qz283f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz124a Qz1973 Qz1974 Qz1975 Qz1976 Qz1977.
Local Definition modular_helpers_lh f:=heap_helper f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_lh:
checked_activation_calls isWR (Qz1212.bodyof mR)rS modular_helpers_lh=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable_lh:portable_precompile mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word_lh:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl_lh:
FLOOKUP guest_table(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_lh:
FLOOKUP guest_table(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_lh:
FLOOKUP guest_table(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_lh:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_lh:
FLOOKUP guest_table(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(function_body guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rS].
Local Opaque guest_table.

Local Lemma evaluated_nth_lh {A B}(f:A->option B) xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as <-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as <-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room_lh {F}(s:state 64 F) args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
prel_holds scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(pvt_cons vs j 1%Z [] len AtL),pvt_nil in PV.
cbn[option_map]in PV;injection PV as <-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length_lh {A B}(f:A->option B) xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as <-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as <-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length_lh {F}(s:state 64 F) f params (vs:list(panSem.v 64)) body ls rt rt0:
code s=guest_table ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program & Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shape);apply bool_decide_spec in Shape.
symmetry;exact(rel_len _ _ Shape).
Qed.

Local Lemma entered_arguments_length_lh {F}(s:state 64 F) f args body ls rt params rt0:
code s=guest_table ->Qz81.entry_call s f args body ls rt ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick) Decl.
rewrite(mapped_argument_length_lh _ _ _ Args).
exact(entered_values_length_lh s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_lh))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_lh eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] _ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_lh eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(relative_argument_room_lh s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
assert(Length:has_word (set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(memcpy_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word_lh;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_lh))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_lh eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] _ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_lh eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(relative_argument_room_lh s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
refine(memzero_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_lh;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_lh))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_lh eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_lh eq_refl eq_refl)
as(n & _ & EvalL & Size).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_lh eq_refl eq_refl)
as(total & _ & _ & Length).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_lh eq_refl eq_refl)
as(off & _ & _ & Offset).
pose proof(relative_argument_room_lh s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") _ _ ls rt r
Code buffer_quiet_lh Enter Run Flow)as(ret & ->).
pose proof scratch_word_lh as Narrow.
destruct(buffer_read_range (set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_ & Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Import Qz1978.
Theorem initialized_modexp_batch7_frame_debit input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
calls_here site mR args ->
Qz81.entry_call caller mR args(Qz1212.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
gas_watch ev a ->
@modular_division_memory_frame_lh HostMemory.HostMemory a ->
invocation_debit_post a caller(Qz1212.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable_lh Here Entry)as(Map & Statics & _ & _ & Alloc).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_lh;lia).
pose proof Outside as(off & Which & Eq);subst a;set(a:=(ev+n2w off)%w)in *.
refine(portable_precompile_debit isWR caller mR args _ ls rt ev off Code modular_portable_lh Entry Active
Record Which eq_refl Above _ _ _).
- exact(actR_store isWR ralts (fun g=>memb g rS) statT retsR prelR prrR rrelR scratchStart
(Qz1212.bodyof mR)en [] [] ([],[]) Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(b7_fall)
retsR_sound rrelR_sound).
- exact(closed7_byte scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWR _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ en Code _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWR (Qz1212.bodyof mR)en rS
modular_helpers_lh b be p s f actual Code modular_helpers_checked_lh At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(closed7_wcall scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold modular_helpers_lh in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ apply debit_from_equal;intros r out Run _;exact(heap_helper_keeps_cell s out f actual bd als art r Cs Heap Enter Run a).
+ apply memb_in in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(portable_precompile_keeps_active caller mR args _ ls rt ev Code modular_portable_lh Entry Active
_ _ AtSite)as Current.
exact(standard_helper_debit s (strlit "charge_gas") actual bd als art ev a [] Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)(path_mapped _ _ _ _ Map AtSite)).
* apply debit_from_equal;exact(modular_buffer_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply debit_from_equal;exact(modular_copy_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply debit_from_equal;exact(modular_zero_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply debit_from_equal;apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length_lh s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_lh))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(closed7_divmnu scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End Qz2848.

Module Qz2849.
Import Qz197a.
Import Qz1240.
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
Import Qz195f Qz616 Qz1212 Qz122c Qz122d Qz1960 Qz1961 Qz1962 Qz1963 Qz1965 Qz196a Qz1970 Qz124a Qz1232 Qz1210 Qz3e4 Qz17c Qzde Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qze3 Qz1024 Qz1218 Qz378 Qz473 Qzfcf SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1971 Qz1973 Qz1974 Qz1975 Qz1976 Qz1977 Qz1978.
Import Qz283f Qz2843 Qz2844 Qz2845 Qz2846 Qz2847 Qz2848.
Import Qz616 Qz1210 Qz378 Qz1232 Qz479 Qz615 Qz4f5 Qz56 Qz55 Qzfcf SiteEm Qz477 Qz473 Qz81 Qze1 Qz5 Qz3 Qz1218 Qz31e.

Local Opaque evaluate.

Local Example dispatch_routes_portable:
forallb(fun p=>forallb portable_precompile(callees p))
(invariant_sites pure_statement precompile_dispatch)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem dispatch_debit {F}(en t:state 64 F) r (a:word 64):
code en=guest_table ->
(forall site s f args body ls rt,
In site(invariant_sites pure_statement precompile_dispatch) ->
reached precompile_dispatch en site s ->calls_here site f args ->
portable_precompile f=true ->Qz81.entry_call s f args body ls rt ->
invocation_debit_post a s body ls) ->
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
word_amount t a<=word_amount en a.
Proof.
intros Code Calls Run Flow.
set(P:=fun s:state 64 F=>word_amount s a<=word_amount en a).
assert(Same:forall s t,memory_globals t=memory_globals s ->P s ->P t).
{ intros s u Eq;pose proof(f_equal fst Eq)as Mem.
change(memory u=memory s)in Mem;unfold P,word_amount;rewrite Mem;exact(fun OwnS=>OwnS). }
assert(Keep:preserves_phrase precompile_dispatch en P precompile_dispatch).
{ refine(checked_sites_sound precompile_dispatch en P Same pure_statement precompile_callee_quote
precompile_dispatch complete_precompile_funding_plan _ _).
- intros p _ Pure s o u At Prior Eval _.
exact(Same s u(arithmetic_read_only_sound _ (@no_reads_sound F) p Pure s u o
(path_code _ _ Code _ _ At)Eval)Prior).
- intros site f args Member _ Here s body ls rt o u At Prior Entry Eval Out.
assert(Portable:portable_precompile f=true).
{ pose proof(proj1(forallb_forall _ _)dispatch_routes_portable site Member)as Listed.
apply(proj1(forallb_forall _ _)Listed).
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[callees];left;reflexivity. }
refine(N.le_trans _ _ _ _ Prior).
exact(Calls site s f args body ls rt Member At Here Portable Entry o u Eval Out). }
exact(Keep en r t (reached_root _ _) (N.le_refl _) Run
ltac:(destruct r;[exact Flow|contradiction])).
Qed.
Local Definition dispatch_cases_lh:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_lh:
forallb(fun f=>memb f dispatch_cases_lh)portable_precompile_names=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases_lh f:portable_precompile f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold portable_precompile;rewrite existsb_exists;intros(g & In & Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(memb_in _ _ (proj1(forallb_forall _ _)portable_cases_checked_lh f In))as Cases.
unfold dispatch_cases_lh in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev_lh:leaves_active(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code_lh input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=guest_table.
Proof. intro D;change(code initial=guest_table);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque guest_table.

Theorem initialized_dispatch_debit input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz81.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
gas_watch ev a ->
let en:=set_locals ls(dec_clock caller)in

evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
word_amount t a<=word_amount caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Run Flow.
pose proof(declared_code_lh input ctxt initial k Decls)as C0.
pose proof(path_code _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached Qz1e.entry_call(set_clock k initial)precompile_dispatch en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Code Entry dispatch_keeps_ev_lh)
as Preserve.
pose proof(dispatch_debit en t r a Code)as Frame.
refine(Frame _ Run Flow).
intros p s f actual bd als art _ At Called Name Enter.
assert(Actual:reached Qz1e.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) precompile_dispatch en
p s Code Preserve At));exact Active. }
pose proof(path_code precompile_dispatch en Code p s At)as Cs.
pose proof(Qz1218.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases_lh f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(initialized_batch1_whole_frame_debit input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(initialized_batch2_whole_frame_debit input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(initialized_batch3_whole_frame_debit input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(initialized_batch4_whole_frame_debit input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(initialized_batch5_whole_frame_debit input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached Qz1e.entry_call (set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(initialized_inverse_invocation_frame input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(initialized_modexp_batch7_frame_debit input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside (modexp_division_frame _ Above)).
Qed.
End Qz2849.

Module Qz284a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2849 Qz23e0 Qz2521 Qz2520 Qz283f Qzd4 Qz3 Qz17c Qz1218 Qz172e Qz4a Qzde Qz172f Qz8b1 Qz23 Qz473 Qz18 Qz186f Qz2ac Qz5d5 Qz616 Qz195e Qz3dc Qz197f Qze1 Qz31e Qz81 Qz54 Qz1b5b Qze3 Qz5 Qz1e Qz3b9 Qz3c3 Qz8b3.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Import lemmas.

Local Opaque evaluate guest_table guestAst.
Theorem paid_prologue_debit input ctxt s0 k p z outcome child floor a lower :
evaluate_decls (set_structs ctxt (sourceInitialState input)) guestAst = Some s0 ->
let start := set_clock k s0 in
reached Qz1e.entry_call start prologue p ->
active_child p child -> frame_record child -> fresh_logs_above p child floor ->
scratchStart <= w2n floor -> w2n floor < w2n child -> scratchStart <= w2n a ->
(w2n a <= w2n floor \/ w2n child <= w2n a) ->
evaluate (prologue,p) = (outcome,z) -> finish_or_error outcome -> lower <= clock z ->
(forall site x args b ls rt r y, reached prologue p site x ->
calls_here site (strlit "move_ether") args ->
Qz81.entry_call x (strlit "move_ether") args b ls rt ->
evaluate (b,set_locals ls (dec_clock x)) = (r,y) -> finish_or_error r -> lower <= clock y ->
forall w, (w=a \/ w2n floor < w2n w) -> memory y w = memory x w) ->
(forall site x args b ls rt r y, reached prologue p site x ->
calls_here site (strlit "run_precompile") args ->
Qz81.entry_call x (strlit "run_precompile") args b ls rt ->
evaluate (b,set_locals ls (dec_clock x)) = (r,y) -> finish_or_error r -> lower <= clock y ->
word_amount y a <= word_amount x a) ->
word_amount z a <= word_amount p a.
Proof.
intros D start Root Active Record Fresh Low Before Scr High Run Flow Clock Move Precompile.
assert (Code : code start = guest_table) by exact (evaluate_decls_functions _ guestAst s0 D).
assert (AtEmitter : forall site x args, reached prologue p site x ->
calls_here site (strlit "emit_transfer_log") args -> fresh_logs_above x child floor).
{ intros site x args At Call.
apply (fresh_log_fields_memory_frame p x child floor Record Fresh).
intros w Later.
refine (returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At
(ex_intro _ args Call)).
- rewrite Run; exact Clock.
- intros. eapply Move; try eassumption; now right. }
apply (prologue_writer_inv p z (fun t=>word_amount t a<=word_amount p a) lower outcome (path_code _ _ Code _ _ Root) Run Flow Clock).
- intros u t E Prior;unfold word_amount;rewrite(f_equal fst E:memory t=memory u);exact Prior.
- reflexivity.
- intros site f args x b ls rt r y Writer Call At Entry Eval Good Time Prior.
refine(N.le_trans _ _ _ _ Prior).
destruct(mutates_names f Writer)as[->|[->| ->]].
+ apply word_amount_equal;exact (Move site x args b ls rt r y At Call Entry Eval Good Time a (or_introl eq_refl)).
+ exact (Precompile site x args b ls rt r y At Call Entry Eval Good Time).
+ apply word_amount_equal;exact (paid_emitter_band input ctxt s0 k p site x args b ls rt child floor a D Code Root
Active Record Low Scr High AtEmitter At Call Entry r y Eval Good).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma readable_prologue_debit input ctxt s0 k lower (s t:S) child cr msg out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
unpaired_releases_from Qz1e.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1e.entry_call (set_clock k s0) lower ->
lower<=clock t ->
reached Qz1e.entry_call (set_clock k s0)(function_body guestFn_frame_start)s ->
active_child s child ->frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell s child 112=panSem.Word msg ->readable_start_mode s child cr msg ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return out),t) ->
forall en z r,reached(function_body guestFn_frame_start)s prologue en ->
state_frame en=state_frame s ->evaluate(prologue,en)=(r,z) ->finish_or_error r ->
spendable z child<=spendable en child.
Proof.
intros D U Pairs Time R Ev Fr Lo Gap Ptr Q Run en z r Rp Frame Body Flow.
assert(M:mapped s).
{ refine(path_mapped _ _ _ _ _ R).
exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)). }
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(B:forall i,i=64 \/i=192 ->cell_nat z child i<=cell_nat en child i).
{ intros i Which.
set(a:=(child+n2w i)%w).
assert(Band:w2n child<=w2n a)by(unfold a;rewrite frame_slot_offset by lia;lia).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=reached_trans _ _ _ _ _ _ R Rp).
assert(Ce:code en=guest_table)by exact(path_code _ _ (proj1 M) _ _ Rp).
assert(Even:active_child en child)by(change(active_child(state_frame en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite frame_slot_offset by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_debit input ctxt s0 k en z r child (cr+n2w 103)%w a lower D
Site Even Fr _ ltac:(lia) ltac:(lia) Above (or_intror Band) Body Flow ltac:(lia) _ _).
- change(fresh_logs_above(state_frame en)child (cr+n2w 103)%w);rewrite Frame;exact(proj2(proj2 Q)).
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
exact(readable_paid_prologue_word input ctxt s0 k lower s en cr child msg D U Pairs R
ltac:(rewrite Run;exact Time) Ev Fr Ptr Lo Q Rp Frame w
ltac:(destruct Later as[->|H];lia) site x args b ls rt At Call Entry o y Eval Good).
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=guest_table)by exact(path_code _ _ Ce _ _ AtY).
assert(Target:b=precompile_dispatch)by(rewrite(Qz1218.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(initialized_dispatch_debit input ctxt s0 k site y args ls rt child a o v D
(Qze3.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above (ex_intro _ i(conj Which eq_refl)) Eval Good). }
exact(N.add_le_mono _ _ _ _ (B 64(or_introl eq_refl))(B 192(or_intror eq_refl))).
Qed.
End Qz284a.

Module Qz284b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz27df Qz23e0 Qz284a Qz2521 Qz2520 Qzd4 Qz3 Qz17c Qz1218 Qz2ee Qz3c9 Qz3c8 Qz3e4 Qz172e Qz4a Qz2c2 Qzde Qz8b1 Qz1fee Qz3de Qz473 Qz18 Qz186f Qz197a Qz2ac Qz5d5 Qz616 Qz1fe8 Qz3dc Qze1 Qz81 Qz54 Qze3 Qz5 Qz1e Qz3b9 Qz3c3 Qz8b3 Qz18a1 Qz18ac Qz3db Qze63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem paid_start_debit input ctxt s0 k lower s t ev rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_frame_start)s ->
empty_word s ->active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
gas_cell s ev 112=panSem.Word msg ->readable_start_mode s ev rec msg ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev /\
(forall a,w2n rec<=w2n a ->(w2n a<=w2n rec+103 \/w2n ev<=w2n a) ->precompile_observed_cell_bf ev a ->handler_outside ev rec a ->memory t a=memory s a).
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(frame_start_bound_result _ _ _ (proj1 Ms) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite Glo;exact Cur. }

assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\finish_or_error rr /\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "ev")=Some(ValWord ev) /\
spendable before ev<=spendable z ev /\
forall a,handler_outside ev rec a ->memory before a=memory z a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- exists(Some(panSem.Return v));destruct(Bind _ B)as(Ez & Cz).
split;[exact B|split;[exact Logic.I|]].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact Cz|split;[exact Ez|split;[reflexivity|intros;reflexivity]]].
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).

destruct(exception_frame_keys st u ev rec err rv [strlit "ev"] eq_refl Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
exists(Some(panSem.Exception(strlit "EvmErr")v)).
split;[exact B|split;[reflexivity|]].
rewrite(f_equal globals Res:globals before=globals u).
split;[exact Cu|split;[rewrite(Keys _(or_introl eq_refl));exact V|split]].
+ change(spendable(state_frame before)ev<=spendable(state_frame z)ev).
rewrite Res,<-Hst;exact(exception_keys_credit st u ev rec err rv Mst Fr Gap V R Em Loc Hand).
+ intros a Away;rewrite(f_equal memory Res:memory before=memory u),(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr & B & Flow & Rb & Eb & Debit & Kb).
destruct(startup_tail_writes _ _ _ _ Rb Tail)as(G & W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Keep:forall a,a<>(rec+n2w 32)%w ->memory t a=memory before a).
{ intros a Safe;rewrite(f_equal memory End:memory t=memory last);destruct W as[Eq|(_ & H)];[rewrite Eq;reflexivity|exact(H _ Safe)]. }
assert(P:gas_cell en ev 112=panSem.Word msg)by(unfold gas_cell;rewrite Mem;exact Ptr).
assert(Ee:active_child en ev)by(unfold active_child;now rewrite Glo).
unfold active_child;rewrite Gt;split;[exact Eb|split;[exact Rb|split]].
- pose proof(readable_prologue_debit input ctxt s0 k lower s t ev rec msg ret D U Pairs Time Rs Act Fr Rlow Gap Ptr Mode Run en z rr Site Entry B Flow)as Z.
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
transitivity(spendable before ev).
+ unfold spendable,cell_nat,gas_cell;rewrite !Keep;[reflexivity| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
+ transitivity(spendable z ev);[exact Debit|].
change(spendable z ev<=spendable(state_frame s)ev);rewrite <-Entry;exact Z.
- intros a Low Band Out Away;rewrite(Keep a(proj2 Away)),(Kb a Away),<-Mem.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Run B)as T.
assert(Floor:w2n(rec+n2w 103)%w=w2n rec+103)by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z rr ev (rec+n2w 103)%w a lower D
Ren Ee Fr _ ltac:(lia) ltac:(lia) Above ltac:(lia) B Flow ltac:(lia) _ _).
+ change(fresh_logs_above(state_frame en)ev (rec+n2w 103)%w);rewrite Entry;exact(proj2(proj2 Mode)).
+ intros site x args b ls rt o y At Call Enter Eval Good _ w Later.
exact(readable_paid_prologue_word input ctxt s0 k lower s en rec ev msg D U Pairs Rs
ltac:(rewrite Run;exact Time) Act Fr Ptr Rlow Mode Site Entry w
ltac:(destruct Later as[->|H];lia) site x args b ls rt At Call Enter o y Eval Good).
+ intros site y args b ls rt o v AtY Call Enter Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)AtY));exact Ee. }
assert(Cy:code y=guest_table)by exact(path_code _ _ C _ _ AtY).
assert(Target:b=precompile_dispatch)by(rewrite(Qz1218.entry_body y _ _ _ _ _ Cy Enter);reflexivity).
subst b.
exact(initialized_dispatch_keeps_observed_cell_bf input ctxt s0 k site y args ls rt ev a o v D
(Qze3.reached_trans _ _ _ _ _ _ Ren AtY)Call Enter Ay Fr Above Out(modexp_division_frame a Above)Eval Good).
Qed.
End Qz284b.

Module Qz284c.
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
Import Qz229a Qz21b6 Qz251e Qz2520 Qz22eb Qz220e Qzd4 Qz3 Qze50 Qz12a0 Qz81 Qz5 Qz86c Qz159 Qzddd Qz1c7 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma endowed_rows (s en:S) m:
guest_arenas s ->reached begin_generic s (function_body guestFn_start_child) en ->
transfer_arguments s en m ->globals en=globals s |+ (strlit "scratch_ptr",ValWord m) ->
(forall a,w2n a<scratchStart ->memory en a=memory s a) ->
readable_launch_rows s ->readable_nested_transfer_rows en m.
Proof.
intros (hp & fp & sp & (Hp & _) & _ & Limit & _ & _ & _ & Al & _) At Args G Old Rows.
apply NNPP;intro Miss.
refine(missing_readable_launch_rows s en en m hp _ _ (fun i I=>eq_refl) Args Miss Rows).
- constructor.
+ exact Hp.
+ unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;exact Hp.
+ exact Al.
+ exact(conj(N.le_refl _)Limit).
+ rewrite G,FLOOKUP_UPDATE;reflexivity.
+ rewrite G,FLOOKUP_UPDATE;reflexivity.
+ exact(reached_domain _ _ _ _ At).
+ exact(reached_byte_order _ _ _ _ At).
+ intros;apply Old;lia.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma nested_rows_frame (s en:S) m hp:
table_heap_frame s en hp hp ->
FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
gas_cell en m 16=gas_cell s m 16 ->gas_cell en m 32=gas_cell s m 32 ->
readable_nested_transfer_rows s m ->readable_nested_transfer_rows en m.
Proof.
intros Frame J L16 L32 (bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & sender & recipient &
(R & Ix & Fld & Links) & Log & From & To & A & B).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact(indexed_table_heap_frame s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|].
assert(Lift:forall key,readable_key bs tx anchor fence first s key ->readable_key bs tx anchor fence first en key).
{ intros key [K|K];[now left|right].
refine(created_key_keep s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(relocation_heap s en bs tx anchor fence first hp hp Frame X Y)). }
rewrite J,L16,L32;exact(conj Log(conj From(conj To(conj (Lift sender A) (Lift recipient B))))).
Qed.
End Qz284c.

Module Qz284d.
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
Import Qza1 Qzd4 Qz2c5 Qz3 Qz1 Qzf2 Qz51 Qz50 Qz8c Qz18 Qz81 Qze85 Qz55 Qze86 Qz2c6 Qz5 Qz68.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Theorem fill_resume_credit {F} root (start:state 64 F) fields (s t:state 64 F) rec ret :
reached root start(fill_resume fields)s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In (off,key) fields ->off<104 /\ exists w,has_word s key w) ->
evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,
reached root start(function_body guestFn_frame_start)entry /\ mapped entry /\ globals entry=globals s /\
(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\ stored_fields fields s entry rec /\ evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final.
Proof.
revert s;induction fields as [|[off key] rest IH];intros s Path M Rec Keys E;pose proof(proj1 M) as C.
- destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & u & [= <-] & L & Call & End).
assert(Fn:FLOOKUP guest_table (strlit "frame_start")=Some([],(function_body guestFn_frame_start,One))) by (vm_compute;reflexivity).
assert(Tick:clock s<>0) by exact(returning_call_ticks _ _ _ _ _ _ E).
pose proof L as Lookup; unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,u,rv end;split;[eapply reached_child;[eapply reached_child;[exact Path|apply seq_left_run]|eapply(called_run _ _ _ _ _ _ One);exists [];auto]|];split;[exact M|];split;[reflexivity|split;[intros;reflexivity|split;[intros slot H;reflexivity|auto]]].
- destruct(Keys off key (or_introl eq_refl)) as (Bound & w & W).
destruct(return_after_store _ _ _ _ _ _ E) as (u & Put & Tail).
destruct(stored_word s u _ (Var Local key) _ w (gas_address_eval _ _ _ _ Rec) W Put) as (_ & Cell & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
destruct(IH u (reached_child _ _ _ _ _ _ Path (seq_right_run _ _ _ _ Put)) (mapped_preserved _ _ _ _ Put M) ltac:(rewrite Gu;exact Rec))
as (entry & last & out & At & Code & Cur & Keep & Fields & Start & End).
+ intros i k H;destruct(Keys i k (or_intror H)) as (R & x & X);split;[exact R|exists x;unfold has_word;rewrite Lu;exact X].
+ exact Tail.
+ exists entry,last,out;split;[exact At|];split;[exact Code|];split;[exact(eq_trans Cur Gu)|split;[|split;[|auto]]].
{ intros a A;rewrite Keep by exact A;apply Other;intro Eq;apply A;exists off;auto. }
intros slot S;specialize(Fields slot S);cbn [saved_key];destruct(saved_key rest slot) as [k|] eqn:Which.
* intros v V;apply Fields;unfold has_word;rewrite Lu;exact V.
* destruct(N.eqb_spec off slot) as [->|Diff].
-- intros v V;rewrite Fields;unfold has_word in V,W;rewrite V in W;injection W as <-;exact Cell.
-- rewrite Fields;apply Other;intro Eq;assert (D:104<dimword 64) by (vm_compute;reflexivity);apply (proj1(offset_equal rec slot off ltac:(lia) ltac:(lia))) in Eq;congruence.
Qed.
Theorem resume_credit {F} root (start s t:state 64 F) rec parent prev kind msg sp fp ret:
reached root start after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_link s rec parent prev kind msg ->
has_word s(strlit "child_mark")sp ->has_word s(strlit "child_mem_mark")fp ->scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\frame_link entry rec parent prev kind msg /\
gas_cell entry rec 48=panSem.Word sp /\gas_cell entry rec 56=panSem.Word fp /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof.
intros Path Map Rec Link W SavedFp Keys E;pose proof(proj1 Map) as C;unfold after_open in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
unfold resume_setup in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
assert (Fn:FLOOKUP guest_table (strlit "state_snapshot")=Some([],(panLang.Return (Var Global (strlit "journal_n")),One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct (_ && _)%bool eqn:Good in E;[|discriminate E];destruct (clock s=?0) eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E.
cbn [globals set_locals dec_clock set_clock] in E.
destruct (FLOOKUP (globals s) (strlit "journal_n")) as [v|] eqn:J in E;try discriminate E.
destruct (size_of_sh_with_ctxt _ _ <=? 32) eqn:Bound in E;try discriminate E.
destruct (bool_decide (shape_of v=One) && bool_decide (shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as [OneV _];apply bool_decide_spec in OneV;destruct v as [[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context [evaluate (fill_resume _,?st)]=>set (u:=st) in E end.
destruct (evaluate(fill_resume resume_fields,u)) as [result last] eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key) resume_fields ->off<104 /\ exists x,has_word u key x).
{
intros off key In;cbn [resume_fields List.In] in In.
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;split;try (vm_compute;reflexivity).
all:try solve [exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,has_word _ ?k _ =>destruct (Keys k ltac:(cbn [resume_args List.map List.In];intuition)) as (x & X);exists x end;
unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:reached root start(fill_resume resume_fields)u).
{ unfold u;eapply reached_child.
- eapply reached_child;[eapply reached_child;[exact Path|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
- eapply continuation_run with (body:=panLang.Return (Var Global (strlit "journal_n"))) (rt:=One).
+ exists [];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn [evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity. }
destruct(fill_resume_credit root start resume_fields u last rec ret Here Map Rec Ks Tail) as(entry & final & out & At & Me & Ge & Keep & Fields & Start & End).
exists entry,final,out;split;[exact At|];split;[exact Me|split;[exact Ge|split;[exact Keep|split]]].
- destruct Link as (P & V & K & M).
assert(NoStore:forall i,List.In i [0;8;16;40] ->gas_cell entry rec i=gas_cell u rec i).
{ intros i [<-|[<-|[<-|[<-|[] ]]]];lazymatch goal with |-gas_cell _ _ ?i=_=>exact (Fields i ltac:(lia)) end. }
assert(Zero:memory entry rec=memory u rec) by (pose proof(NoStore 0 ltac:(cbn;auto)) as Z;unfold gas_cell in Z;rewrite (proj1 WORD_ADD_0) in Z;exact Z).
unfold frame_link;rewrite Zero,!NoStore by (cbn;auto);repeat split;assumption.
- split;[|split;[|exact(conj Start End)]].
+ apply(Fields 48 ltac:(lia));unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W.
+ apply(Fields 56 ltac:(lia));unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact SavedFp.
Qed.
End Qz284d.

Module Qz284e.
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
Import Qz284d Qza1 Qzf3 Qze75 Qzd4 Qz2c5 Qz3 Qz2b5 Qz1 Qzd7b Qzf2 Qz4a Qz132e Qz2c2 Qzde Qz8b1 Qz3de Qz7 Qz1beb Qz18 Qz3da Qz2c4 Qze91 Qzf5e Qz81 Qz55 Qz49e Qze43 Qz5 Qz2b6 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Parameters.
Local Opaque guestAst.
Import Qzdbc Qz17c Qz170f Qz236e Qz60f Qz172e Qz172f Qz1b62 Qz4eb Qze50 Qzddd Qz159 Qz31e Qz4e7 Qz378.
Definition opened_transfer_frame {F}(s head:state 64 F) child rec:Prop:=
(exists hp,table_heap_frame s head hp hp) /\
FLOOKUP(globals head)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") /\
scratch_order (w2n rec)(globals head) /\fresh_logs_above head child (rec+n2w 103)%w.

Theorem opened_credit {F} root(start s t:state 64 F) parent prev msg fp gas bank ret:
reached root start(function_body guestFn_start_child)s -> mapped s ->guest_arenas s ->empty_word s ->
active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "cm")msg ->has_word s(strlit "kind")(n2w 1) ->
scalar_locals s resume_args ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) -> FLOOKUP(globals s)scratch_key=Some(ValWord msg) ->
w2n fp<=w2n msg ->w2n msg+176<=w2n prev ->
gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists head last out child rec,
reached root start(function_body guestFn_frame_start)head /\mapped head /\empty_word head /\
active_child head child /\FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) /\
frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\w2n child+280<=w2n msg /\
frame_link head rec parent prev (n2w 1) msg /\gas_cell head child 112=panSem.Word msg /\
gas_cell head child 32=panSem.Word(n2w 0) /\gas_cell head child 64=panSem.Word gas /\
gas_cell head child 192=panSem.Word(n2w 0) /\
(forall a,w2n msg<=w2n a ->memory head a=memory s a) /\
opened_transfer_frame s head child rec /\

evaluate(function_body guestFn_frame_start,head)=(Some(panSem.Return out),last) /\memory_globals t=memory_globals last.
Proof.
intros Path Ms A Empty Ev Cur Cm0 K0 Keys0 Fp Sp Order Below BodyGas BodyBank E.
destruct(ordinary_open_caller_exact_k root start s t msg ret Path Cm0 K0 Keys0 E)
as(fin & Site & Run & Time & Data & Cm & K & Keys).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in *.

change(evaluate(Seq(discard "frame_open" open_arguments)after_open,u)=(Some(panSem.Return ret),fin))in Run.
destruct(call_then_return _ _ _ _ _ _ Run)as(vs & b & ls & sh & value & opened & Args & Lookup & Open & After).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Run Args Lookup Open)as Fall.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Fall))as Ready.
pose proof(evaluate_clock _ _ _ _ Fall)as Earlier.
cbn[open_arguments extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as <-.
unfold lookup_code in Lookup;change(code u) with (code s) in Lookup;rewrite(proj1 Ms),frame_open_lookup in Lookup;
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Open with evaluate(_,?x)=_=>set(entry:=x)in * end.
lazymatch type of After with evaluate(_,?x)=_=>set(ready:=x)in * end.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt prev);lia).
pose proof(load_cell_word entry msg 120)as L.
pose proof(returned_frame_open_length entry opened parent msg fp msg _ value Ms Ev eq_refl Fp Sp Order (or_intror(N.le_refl _)) Room L Open)as Fit.
assert(C:continuation_word entry)by(exists prev;exact Cur).
pose proof(open_preserves_arenas entry opened _ Ms A Open Logic.I)as Arena.
destruct(opened_placed_stack entry opened parent(n2w 1)msg fp msg _ _ Ms Empty Ev C eq_refl eq_refl Fp Sp Order(or_intror(N.le_refl _))Room L Fit Open Arena)
as(child & rec & -> & Act & Current & Bottom & Gap & _).
destruct(frame_open_empty_buffer entry opened parent(n2w 1)msg _ Ms A Ev C eq_refl eq_refl Open)as(ch & [= <-] & _ & Fr & Zero & _).
destruct(frame_open_message_memory entry opened parent(n2w 1)msg fp msg _ gas bank _ Ms Ev C eq_refl eq_refl Fp Sp Order(N.le_refl _)Room L Fit BodyGas BodyBank Open)
as(ch & Far & [= <-] & _ & Top & Ptr & Charge & _).
destruct(frame_open_marks_and_spill entry opened parent(n2w 1)msg fp msg _ gas bank _ Ms Empty Ev C eq_refl eq_refl Fp Sp Order(or_intror(N.le_refl _))Room L Fit BodyGas BodyBank Open)
as(ch & [= <-] & _ & _ & _ & Spill).
destruct(frame_open_saved_link entry opened parent prev(n2w 1)msg _ (proj1 Ms) Ev Cur eq_refl eq_refl Open)
as(c & r & [= <-] & _ & Cr & Link).
rewrite Current in Cr;injection Cr as <-.
destruct(Keys (strlit "child_mark") ltac:(cbn[resume_args List.In List.map];intuition))as(mark & Mark).
destruct(Keys (strlit "child_mem_mark") ltac:(cbn[resume_args List.In List.map];intuition))as(mem & Mem).
destruct(resume_credit root start ready fin rec parent prev(n2w 1)msg mark mem ret Ready (mapped_preserved _ _ _ _ Open Ms) Current Link Mark Mem Keys After)
as(head & last & out & At & Mh & Gl & Keep & Saved & _ & _ & Start & End).
assert(H:forall a,w2n child<=w2n a ->memory head a=memory opened a).
{ intros a I;apply Keep;intros(i & B & ->);rewrite frame_slot_offset in I by lia;lia. }
assert(Fields:forall i,i<280 ->gas_cell head child i=gas_cell opened child i).
{ intros i I;apply H;rewrite frame_slot_offset by lia;lia. }
exists head,last,out,child,rec.
split;[exact At|split;[exact Mh|split]].
- unfold empty_word;rewrite Gl;exact(global_word_after _ entry _ _ (strlit "evm_empty") Empty Open).
- unfold active_child;rewrite Gl.
split;[exact Act|split;[exact Current|split;[exact Fr|split;[exact Bottom|split;[exact Gap|split;[exact Top|split;[exact Saved|]]]]]]].
rewrite !Fields by lia.
split;[exact Ptr|split;[exact Zero|split;[exact Charge|split;[exact Spill|split]]]].
+ intros a B;rewrite H by lia;exact(Far Empty a B).
+ split;[|exact(conj Start(eq_trans Data End))].
destruct A as(hp & f & sp & (Hp & Fp1 & Sp1) & Ord).
unfold frame_key in Fp;unfold scratch_key in Sp.
rewrite Fp in Fp1;injection Fp1 as <-;rewrite Sp in Sp1;injection Sp1 as <-.
assert(PtrA:arena_pointers entry hp fp msg)by(exact(conj Hp(conj Fp Sp))).
destruct(opening_heap_frame entry opened parent (n2w 1) msg hp fp msg _ Ms Empty PtrA Ord
(or_intror(N.le_refl _)) Room Fit Ev C eq_refl eq_refl Open)as(Ho & Heap & _).
assert(Gentry:globals head=globals opened)by exact Gl.
assert(Kept:forall key,List.In key registered_handler_keys ->FLOOKUP(globals head)key=FLOOKUP(globals s)key).
{ intros key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[Check Key].
rewrite Gentry,(run_keeps_key key _ Check (function_body guestFn_frame_open,entry) (proj1 Ms) Key _ _ Open);reflexivity. }
split.
* exists hp;constructor.
-- exact Hp.
-- unfold heap_ptr_at;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Ord)))))).
-- exact(conj(N.le_refl _)(proj1(proj2 Ord))).
-- exact(Kept _ (or_intror(or_introl eq_refl))).
-- exact(Kept _ (or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Mh),(proj2 Ms).
-- exact(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))).
-- intros a Early;assert(Low:w2n a<scratchStart)by(destruct Ord as(_ & Lim & _);lia).
rewrite Keep;[exact(Heap a Low)|intros(i & I & ->);rewrite frame_slot_offset in Low by lia;lia].
* split.
-- assert(Check:call_global_check (strlit "journal")(preserves_key (strlit "journal") 10)(function_body guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(full_globals_sound _ _ (preserves_key_sound _ 10) _ Check entry opened _ (proj1 Ms) Open);reflexivity.
-- split.
++ destruct(frame_open_operand_stack entry opened parent(n2w 1)msg fp msg _ _ Ms Empty Ev C eq_refl eq_refl Fp Sp Order
(or_intror(N.le_refl _))Room L Fit Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Current in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto.
++ destruct(opened_child_handle_layout entry opened parent(n2w 1)msg fp msg(ValWord child)Ms Ev C eq_refl eq_refl Fp Sp
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3) Order ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5) Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Current in Cur3;injection Cur3 as <-.
apply(fresh_log_fields_memory_frame opened head child _ Fr Fo);intros cell Later.
apply Keep;intros(i & I & ->);rewrite !frame_slot_offset in Later by lia;lia.
Qed.
End Qz284e.

Module Qz284f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1372 Qz21b0 Qz21b1 Qzd4 Qz3 Qz17c Qz2b5 Qz2ee Qz3c9 Qz3c8 Qz3e4 Qz172e Qz2c2 Qzde Qz1376 Qz8c Qz8b1 Qz197b Qz3de Qz473 Qz477 Qz18 Qz197a Qz136c Qz2ac Qz616 Qz1973 Qz1be9 Qz3dc Qz197f Qz4ac Qz1894 Qze5f Qze1 Qz81 Qz479 Qz54 Qz55 Qz60c Qze3 Qz5 Qz1e Qz18a1 Qz18ac Qz3db Qze63 Qz159 Qz173.
Import Qz2849 Qz283f Qz2843 Qz4a Qz3c3 Qz3b9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem initialized_prologue_dispatch_debit input ctxt initial k mid ev a r last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial) prologue_dispatch mid ->
FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
scratchStart<=w2n a ->gas_watch ev a ->
evaluate(prologue_dispatch,mid)=(r,last) ->launch_flow r ->
word_amount last a<=word_amount mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=guest_table)by(change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(path_code _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\word_amount s a<=word_amount mid a).
assert(Same:forall s t,memory_globals t=memory_globals s ->P s ->P t).
{ intros s t E;unfold P,word_amount;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:preserves_phrase prologue_dispatch mid P prologue_dispatch).
{ refine(invariant_check_sound _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(read_only_sound _ index_allow_sound p Q s t rr (path_code _ _ C _ _ At) E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=path_code _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+ destruct Enter as(vs & _ & L & _);rewrite Cs in L;apply(Same s t);[|exact H].
exact(index_allow_sound _ Read _ _ _ _ L (set_locals ls(dec_clock s)) t rr Cs Body).
+ apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP guest_table(strlit "run_precompile")=Some([(strlit "idx",One)],(precompile_dispatch,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:Qz81.entry_call s(strlit "run_precompile")args precompile_dispatch ls rt)by(exists vs;auto).
split.
* pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Cs Enter (eq_refl:leaves_active(strlit "run_precompile")=true))as B.
rewrite(run_keeps_key _ _ (proj1 active_writer_table) (_,set_locals ls(dec_clock s)) Cs B rr t Body);exact(proj1 H).
* refine(N.le_trans _ _ _ (initialized_dispatch_debit input ctxt initial k p s args ls rt ev a rr t D
(reached_trans _ _ _ _ _ _ Site At) Here Enter (proj1 H) Record Floor Outside Body Good) _).
exact(proj2 H). }
exact(proj2(Keep mid r last (reached_root _ _)(conj Active (N.le_refl _))Run Flow)).
Qed.

Theorem initialized_quiet_prologue_debit input ctxt initial k en ev msg a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial) prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
scratchStart<=w2n a ->gas_watch ev a ->
gas_cell en ev 112=panSem.Word msg ->quiet_transfer en msg ->
evaluate(prologue,en)=(r,t) ->finish_or_error r ->word_amount t a<=word_amount en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=guest_table)by(change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(path_code _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(quiet_prologue_dispatch en t ev msg r C Active Ptr Quiet Good Run)as[(_ & Same)|(mid & last & Prefix & Msg & Same & Dispatch & End)].
{ unfold word_amount;rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(prologue_domains en t ev msg r Active Ptr Run Good)as(Domain & _).
pose proof(prologue_loads_message en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en (Seq prologue_prefix prologue_dispatch)(prologue_entry en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached Qz1e.entry_call(set_clock k initial)prologue_dispatch mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
unfold word_amount;rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).

rewrite <- (f_equal fst Same:memory mid=memory en).
exact(initialized_prologue_dispatch_debit input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch ltac:(destruct r;exact Flow || contradiction)).
Qed.

Theorem quiet_prologue_spendable input ctxt initial k en ev msg r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial) prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
gas_cell en ev 112=panSem.Word msg ->quiet_transfer en msg ->
evaluate(prologue,en)=(r,t) ->finish_or_error r ->spendable t ev<=spendable en ev.
Proof.
intros D Site Active Record Ptr Quiet Run Flow.
assert(B:forall i,i=64 \/i=192 ->cell_nat t ev i<=cell_nat en ev i).
{ intros i Which.
assert(Above:scratchStart<=w2n(ev+n2w i)%w).
{ pose proof Record as(Lo & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Lo.
rewrite frame_slot_offset by(destruct Which as[->| ->];change(dimword 64)with 18446744073709551616;lia);lia. }
exact(initialized_quiet_prologue_debit input ctxt initial k en ev msg _ r t D Site Active Record Above
(ex_intro _ i(conj Which eq_refl)) Ptr Quiet Run Flow). }
exact(N.add_le_mono _ _ _ _ (B 64(or_introl eq_refl))(B 192(or_intror eq_refl))).
Qed.
End Qz284f.

Module Qz2850.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1372 Qz21b0 Qz21b1 Qzd4 Qz3 Qz17c Qz2b5 Qz2ee Qz3c9 Qz3c8 Qz3e4 Qz172e Qz2c2 Qzde Qz1376 Qz8c Qz8b1 Qz197b Qz3de Qz473 Qz477 Qz18 Qz197a Qz136c Qz2ac Qz616 Qz1973 Qz1be9 Qz3dc Qz197f Qz4ac Qz1894 Qze5f Qze1 Qz81 Qz479 Qz54 Qz55 Qz60c Qze3 Qz5 Qz1e Qz18a1 Qz18ac Qz3db Qze63 Qz159 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz284f Qz27df Qz4a Qz3c3 Qz3b9 Qz1ff0 Qz1fe8 Qz1beb.
Theorem quiet_start_debit input ctxt s0 k s t ev rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_frame_start)s ->
empty_word s ->active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
gas_cell s ev 112=panSem.Word msg ->quiet_transfer s msg ->w2n msg+176<=dimword 64 ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev /\
(forall a,scratchStart<=w2n a ->precompile_observed_cell_bf ev a ->handler_outside ev rec a ->memory t a=memory s a).
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Ptr Quiet Room Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(frame_start_bound_result _ _ _ (proj1 Ms) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite Glo;exact Cur. }

assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\finish_or_error rr /\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "ev")=Some(ValWord ev) /\
spendable before ev<=spendable z ev /\
forall a,handler_outside ev rec a ->memory before a=memory z a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- exists(Some(panSem.Return v));destruct(Bind _ B)as(Ez & Cz).
split;[exact B|split;[exact Logic.I|]].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact Cz|split;[exact Ez|split;[reflexivity|intros;reflexivity]]].
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).

destruct(exception_frame_keys st u ev rec err rv [strlit "ev"] eq_refl Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
exists(Some(panSem.Exception(strlit "EvmErr")v)).
split;[exact B|split;[reflexivity|]].
rewrite(f_equal globals Res:globals before=globals u).
split;[exact Cu|split;[rewrite(Keys _(or_introl eq_refl));exact V|split]].
+ change(spendable(state_frame before)ev<=spendable(state_frame z)ev).
rewrite Res,<-Hst;exact(exception_keys_credit st u ev rec err rv Mst Fr Gap V R Em Loc Hand).
+ intros a Away;rewrite(f_equal memory Res:memory before=memory u),(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr & B & Flow & Rb & Eb & Debit & Kb).
destruct(startup_tail_writes _ _ _ _ Rb Tail)as(G & W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Keep:forall a,a<>(rec+n2w 32)%w ->memory t a=memory before a).
{ intros a Safe;rewrite(f_equal memory End:memory t=memory last);destruct W as[Eq|(_ & H)];[rewrite Eq;reflexivity|exact(H _ Safe)]. }
assert(Q:quiet_transfer en msg)by(exact(quiet_rtrans s en msg Room (f_equal memaddrs Entry) ltac:(intros;now rewrite Mem) Quiet)).
assert(P:gas_cell en ev 112=panSem.Word msg)by(unfold gas_cell;rewrite Mem;exact Ptr).
assert(Ee:active_child en ev)by(unfold active_child;now rewrite Glo).
unfold active_child;rewrite Gt;split;[exact Eb|split;[exact Rb|split]].
- pose proof(quiet_prologue_spendable input ctxt s0 k en ev msg rr z D Ren Ee Fr P Q B Flow)as Z.
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
transitivity(spendable before ev).
+ unfold spendable,cell_nat,gas_cell;rewrite !Keep;[reflexivity| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
+ transitivity(spendable z ev);[exact Debit|].
change(spendable z ev<=spendable(state_frame s)ev);rewrite <-Entry;exact Z.
- intros a Above Out Away;rewrite(Keep a(proj2 Away)),(Kb a Away).
rewrite(initialized_quiet_prologue_observed_bf input ctxt s0 k en ev msg a rr z D Ren Ee Fr Above Out P Q B Flow),Mem;reflexivity.
Qed.
End Qz2850.

Module Qz2851.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz27e1 Qz2231 Qz2243 Qz21bb Qz283a Qz283d Qz1f39 Qz8b7 Qzd4 Qz2c5 Qz3 Qz1 Qz1893 Qz188a Qz44f Qzfb0 Qzde Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qzf45 Qz18 Qzdf7 Qz2ac Qz5d5 Qze5f Qz630 Qz81 Qz54 Qze3 Qz5 Qz1e Qz3c3 Qz8f2 Qz63.
Import Qz284b Qz2520 Qz284c Qz186f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Import Qz284e Qz2850 Qz1beb Qzf2 Qz4a Qz3de Qz3c9 Qz3b9 Qz1fe8.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem child_debit input ctxt s0 k (s en fin:S) value ev rec m fp bank gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->guest_arenas en ->
reached Qz1e.entry_call start(function_body guestFn_start_child) en ->
evaluate(function_body guestFn_start_child,en)=(Some(panSem.Return value),fin) ->
has_word en(strlit "cm")m ->has_word en(strlit "kind")(n2w 1) ->scalar_locals en resume_args ->
active_child en ev ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m) ->
FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n rec ->
gas_cell en m 40=panSem.Word gas ->gas_cell en m 48=panSem.Word bank ->
(quiet_transfer en m \/ (readable_nested_transfer_rows en m /\ exists lower,
unpaired_releases_from Qz1e.entry_call start lower /\saved_pair_words Qz1e.entry_call start lower /\lower<=clock fin)) ->
observed_equal s en ev rec ->len_aligned en ev ->spendable en ev+w2n gas+2<=spendable s ev ->launch_result s fin ev rec.
Proof.
intros D start M Fr Gap Arena Reach Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank Mode Obs Len Credit.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(installed_frame_words input ctxt s0 k _ _ en(strlit "evm_empty") D Reach ltac:(cbn;auto))as Empty.
destruct(opened_credit (function_body guestFn_start_child) en en fin ev rec m fp gas bank value (reached_root _ _) Me Arena Empty Ev Cur Cm Kind Keys Fp Sp Fits Below Gas Bank Child)
as(head & last & out & c & r & LocalSite & Mh & Em & Act & R & Fc & Base & Sep & EndC & Link & Msg & Zero & G & Spill & High & Frame & Run & End).
pose proof(reached_trans _ _ _ _ _ _ Reach LocalSite)as Site.
assert(Room:w2n m+176<=dimword 64)by(pose proof(w2n_lt rec);lia).
assert(Result:active_child last c /\FLOOKUP(globals last)(strlit "cur_cont")=Some(ValWord r) /\
spendable last c<=spendable head c /\
(forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c<=w2n a) ->precompile_observed_cell_bf c a ->handler_outside c r a ->memory last a=memory head a)).
{ destruct Mode as[Quiet|(Rows & lower & U & P & Time)].
- assert(Q:quiet_transfer head m)by(exact(quiet_rtrans en head m Room (eq_trans(proj2 Mh)(eq_sym(proj2 Me))) High Quiet)).
destruct(quiet_start_debit input ctxt s0 k head last c r out m D M Site Em Act R Fc Sep Base Msg Q Room Run)
as(Al & Cl & Paid & Protect).
refine(conj Al(conj Cl(conj Paid _)));intros a A _;apply Protect;lia.
- destruct Frame as ((hp & Heap) & J & SO & Fresh).
assert(Q:readable_start_mode head c r m).
{ refine(conj _ (conj SO Fresh));refine(nested_rows_frame en head m hp Heap J _ _ Rows);
unfold gas_cell;apply High;rewrite frame_slot_offset by lia;lia. }
exact(paid_start_debit input ctxt s0 k lower head last c r out m D M Site Em Act R Fc Sep Base Msg Q U P
(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ LocalSite Child Run)) Run). }
destruct Result as(Al & Cl & Paid & Protect).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
assert(Ext:forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c+280<=w2n a \/a=(c+n2w 32)%w) ->
a<>(r+n2w 32)%w ->memory fin a=memory head a).
{ intros a A Place Apart;rewrite(f_equal fst End:memory fin=memory last).
apply Protect;[exact A| | |].
- destruct Place as[L|[H| ->]];[auto|right;lia|right;rewrite frame_slot_offset by lia;lia].
- destruct Place as[L|[H|Eq]];[left;left;left;lia|left;left;auto|right;exists 32;auto].
- split;[|exact Apart].
intros i I Eq;assert(B:i<280 /\i<>32)by(cbn in I;intuition lia).
destruct Place as[L|[H| ->]].
+ rewrite Eq,frame_slot_offset in L by lia;lia.
+ rewrite Eq,frame_slot_offset in H by lia;lia.
+ apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Above:forall a,w2n m<=w2n a ->memory fin a=memory en a).
{ intros a B;rewrite Ext;[apply High;exact B|lia|right;left;lia|intros ->;rewrite frame_slot_offset in B by lia;lia]. }
assert(Fields:forall i,i<280 ->gas_cell fin ev i=gas_cell en ev i).
{ intros i I;apply Above;rewrite frame_slot_offset by lia;lia. }
split.
- intros a H;rewrite Above;[exact(Obs a H)|].
destruct H as([(i & Small & ->)|Hi] & _);[rewrite frame_slot_offset by lia;lia|lia].
- split;[apply(len_aligned_keep en fin ev Len);exact(Fields 32 ltac:(lia))|].
right;exists c,r,(n2w 1),m.
unfold active_child;rewrite(f_equal snd End:globals fin=globals last).
split;[exact Al|split;[exact Cl|split;[exact Fc|split;[exact Sep|split;[lia|split;[discriminate|]]]]]].
split.
+ assert(K:forall i,i<104 ->i<>32 ->gas_cell fin r i=gas_cell head r i).
{ intros i I Ne;apply Ext;[rewrite frame_slot_offset by lia;lia|left;rewrite frame_slot_offset by lia;lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
unfold frame_link;rewrite !K by lia;rewrite Ext;[exact Link|lia|left;lia|intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia].
+ split.
* apply fresh_len_aligned;unfold gas_cell;rewrite Ext;[exact Zero|rewrite frame_slot_offset by lia;lia|auto|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
* assert(Parent:spendable fin ev=spendable en ev)by(unfold spendable,cell_nat;rewrite !Fields by lia;reflexivity).
assert(Same:spendable fin c=spendable last c)by(unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst End:memory fin=memory last);reflexivity).
assert(Total:spendable head c=w2n gas)by(unfold spendable,cell_nat;rewrite G,Spill;change(w2n gas+0=w2n gas);lia).
lia.
Qed.
End Qz2851.

Module Qz2852.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz27e1 Qz2231 Qz2243 Qz21bb Qz283a Qz283d Qz1f39 Qz8b7 Qzd4 Qz2c5 Qz3 Qz1 Qz1893 Qz188a Qz44f Qzfb0 Qzde Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qzf45 Qz18 Qzdf7 Qz2ac Qz5d5 Qze5f Qz630 Qz81 Qz54 Qze3 Qz5 Qz1e Qz3c3 Qz8f2 Qz63.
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

Theorem priced_start input ctxt s0 k sys lower h op t ret ev rec kb:
let f0:=opcode_decl op in let body:=function_body f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(op=244 \/op=250) ->
state_frame h=state_frame s ->
evaluate(body,h)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
len_aligned s ev ->

(forall en fin value m fp bank gas,
reached main sys (function_body guestFn_start_child) en ->
evaluate(function_body guestFn_start_child,en)=(Some(panSem.Return value),fin) ->
has_word en(strlit "cm")m ->has_word en(strlit "kind")(n2w 1) ->scalar_locals en resume_args ->
active_child en ev ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m) ->
FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n rec ->
gas_cell en m 40=panSem.Word gas ->gas_cell en m 48=panSem.Word bank ->
quiet_transfer en m ->
observed_equal s en ev rec ->len_aligned en ev ->spendable en ev+w2n gas+2<=spendable s ev ->launch_result s fin ev rec) ->

launch_result s t ev rec.
Proof.
intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len Start.
refine(priced_launch s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op t ret ev rec kb D Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len _).
intros en mid gas Path Quiet Arg Stack Obs Align Credit Body.
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as At.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Reach.
pose proof(generic_arenas input ctxt s0 k lower en D U P Reach (N.le_trans _ _ _ Time(reached_exit_clock _ _ _ _ At)))as Ga.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(generic_start_endowment s en mid ev rec gas (proj1(path_mapped _ _ _ _ M Reach)) Fr Gap Ga Stack Obs Align Arg Credit Body)
as(u & fin & value & m & fp & bank & Site & Child & Same & Cm & Kind & Keys & Ev & Cur & Sp & Fp & Floor & Fits & Below & Gas & Bank & Transfer & _ & _ & _ & Seen & Al & Paid).
change(launch_result s (state_frame mid) ev rec);rewrite Same.
exact(Start u fin value m fp bank gas (reached_trans _ _ _ _ _ _ At Site) Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank (Transfer Quiet) Seen Al Paid).
Qed.
End Loss.
End Qz2852.

Module Qz2853.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz27e1 Qz2231 Qz2243 Qz21bb Qz283a Qz283d Qz1f39 Qz8b7 Qzd4 Qz2c5 Qz3 Qz1 Qz1893 Qz188a Qz44f Qzfb0 Qzde Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qzf45 Qz18 Qzdf7 Qz2ac Qz5d5 Qze5f Qz630 Qz81 Qz54 Qze3 Qz5 Qz1e Qz3c3 Qz8f2 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qz283e Qz2851 Qz2852.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem priced_return input ctxt s0 k sys lower h op t ret ev rec kb:
let f0:=opcode_decl op in let body:=function_body f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(op=244 \/op=250) ->
state_frame h=state_frame s ->
evaluate(body,h)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
len_aligned s ev ->

launch_result s t ev rec.
Proof.
intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len.
refine(priced_start s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op t ret ev rec kb D Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len _).
intros en fin value m fp bank gas Site.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Reach.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(child_arenas input ctxt s0 k lower en D U P Reach (N.le_trans _ _ _ Time(reached_exit_clock _ _ _ _ Site)))as Ga.
intros Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank Quiet.
exact(child_debit input ctxt s0 k s en fin value ev rec m fp bank gas D M Fr Gap Ga Reach Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank (or_introl Quiet)).
Qed.
End Loss.
End Qz2853.

Module Qz2854.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz27e1 Qz2243 Qz21bb Qz2816 Qz282a Qz2826 Qz2363 Qz2830 Qz1f39 Qz8b7 Qz3 Qz1 Qz1893 Qz188a Qz44f Qzfb0 Qzde Qz480 Qz127b Qz23 Qzd52 Qzf45 Qz18 Qzdf7 Qz5d5 Qzf57 Qz81 Qz54 Qze3 Qz5 Qz1e Qz3c3 Qz8f2 Qz86c Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qz2834 Qz27e2 Qz2231 Qz630 Qz1cc.
Import Qz2839 Qz2853.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem priced_outcome input ctxt s0 k sys lower h op t ret ev rec kb:
let f0:=opcode_decl op in let body:=function_body f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(op=244 \/op=250) ->
state_frame h=state_frame s ->
evaluate(body,h)=(ret,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
len_aligned s ev ->


match ret with
| Some(panSem.Return _) =>launch_result s t ev rec
| Some(Exception tag _) =>tag=strlit "EvmErr" ->launch_fault s t ev rec
| _ =>True
end.
Proof.
intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len.
destruct ret as[[| | | |value|tag err|event]|];try exact Logic.I.
- exact(priced_return s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op t value ev rec kb D Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len).
- intros ->.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(quiet_priced_sites s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init (proj1 Seed))as Pricing.

assert(W:pricing_write s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec).
{ refine(quiet_price_writers s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec
Kind H Before After Arena Mx Fr Gap St Init Safe Pricing _).
intros site args y p ls rt v z.
exact(lookup_high input ctxt s0 k sys lower h f0 site args y p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Hit U P Time Sponge Order Gap). }
refine(quiet_ready_throw start s h t op ev rec err Op M (reached_trans _ _ _ _ _ _ Sys Hit) Fr Gap Run _ _ _).
2:{ intros en Site.
pose proof(reached_trans _ _ _ _ _ _ Hit Site)as R.
exact(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys R)
(N.le_trans _ _ _ Time(reached_exit_clock _ _ _ _ R))). }
{ intros x Path.
destruct(priced_request s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec x Op H Before After Buf Arena Mx Fr Gap St Layout Init Seed W Path)
as(_ & Fee & View).
split;[exact(View Len)|lia]. }

exact(priced_early s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec t err Op H Before After Buf Arena Mx Fr Gap St Layout Init Seed W Len).
Qed.
End Loss.
End Qz2854.

Module Qz2855.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.

Import Qz4f5 Qz2824 Qz223b Qz23a5 Qz2240 Qz23a4 Qz2e9 Qz15ea Qz1b56 Qz3 Qzde Qz8c Qz8b1 Qz480 Qze0 Qz18 Qz2ac Qz31e Qz81 Qzf7 Qze3 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

Lemma reservoir_view {F} target (o:state 64 F) (u next:state 64 F) q ev (rec:word 64):
mapped next ->frame_record ev ->w2n rec+104<=w2n ev ->active_child next ev ->access_view o ev rec next ->
caller_path funds_mark target u
(Dec(strlit "reservoir")One(gas_load(strlit "ev")72)(Seq reservoir_zero q))next ->
exists x,reached (Dec(strlit "reservoir")One(gas_load(strlit "ev")72)(Seq reservoir_zero q))next q x /\
caller_path funds_mark target u q x /\access_view o ev rec x.
Proof.
intros Mnext Fr Gap Ev View Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _ (Seq _ _) _ |- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(reservoir_zero,?st)=(None,?last) |- _=>
exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];
refine(access_view_keep reservoir_zero st last o ev rec None _ _ Fr Gap View E Logic.I);
[vm_compute;reflexivity|exact Mnext]
end.
Qed.

Definition sender_view_frame {F} op(h o:state 64 F) ev rec:Prop:=
forall site x args b ls rt val z,
caller_path sender_site site x(funds_setup op)h ->sender_site site=true ->
calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
access_view o ev rec x ->access_view o ev rec z.

Lemma view_to_funds {F} op(h next u o:state 64 F) ev (rec:word 64) target:
(op=241 \/op=242) ->mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
sender_view_frame op h o ev rec ->
reached(function_body(opcode_decl op))h(after_transfer_expansion op)next ->
access_view o ev rec next ->caller_path funds_mark target u (after_transfer_expansion op)next ->
access_view o ev rec u.
Proof.
intros Op M Fr Gap Keep R View Path.
pose proof(proj1 M)as C.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as Ev.
pose proof(path_mapped _ _ _ _ M R)as Mnext.
destruct(sender_layout op Op)as(Layout & Bind & Pure & Check & First).
rewrite Layout in R,Path.
destruct(reservoir_view _ o _ _ _ _ _ Mnext Fr Gap Ev View Path)as(x & Site & Tail & Len).
pose proof(reached_trans _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(sender_cut_path _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(sender_head _ _ _ _ _ Tail)as(b & ls & rt & val & z & Entry & Run & After).
pose proof(Keep _ x (sender_args op) b ls rt val z Cut eq_refl (conj eq_refl eq_refl) Entry Run Len)as Same.
destruct(before_mark_state _ _ _ _ _ After)as(y & Eval & Data).
assert(Cz:code z=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(reached_code _ _ _ _ At)C)).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Pure (set_var(strlit "sender")val(set_locals(locals x)z)) y _ Cz Eval)as Back.
exact(access_view_data o z u ev rec (eq_trans(eq_sym Data) Back) Same).
Qed.
End Qz2855.

Module Qz2856.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz4f5 Qz21bc Qz2377 Qz21bf Qz237e Qz2244 Qz21c2 Qz2243 Qz2362 Qz21bb Qz2381 Qz2240 Qz2238 Qz1f39 Qz8b7 Qz1b56 Qz3 Qz1 Qz1197 Qz1899 Qz188a Qz44f Qz4a Qzde Qz1c59 Qzfc Qz8b1 Qz480 Qz23 Qz1ebf Qzd52 Qz12bc Qz1aff Qzf45 Qz1300 Qz18 Qzdf7 Qz12fe Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz54 Qz55 Qze3 Qz5 Qz1cbf Qz1cf9 Qz1e Qz173 Qz63 Qz4f.
Import Qz22eb Qz2517 Qz2522 Qz240b Qz1c4d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Lemma funds_lookup_high input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(before_mark funds_mark(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run (target & Addr & Mode).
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

intros a Bound.
exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys en z target v a top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Path U P Time Sponge Idx Order Addr Mode Sp (N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound) Run).
Qed.

Theorem getter_value_high input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->forall q,w2n rec<=w2n q ->memory z q=memory en q.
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
intros q Hq;apply High;lia.
Qed.

Theorem optional_value_high input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->forall q,w2n rec<=w2n q ->memory z q=memory en q.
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
intros q Hq;apply High;lia.
Qed.

Theorem alive_value_high input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->forall q,w2n rec<=w2n q ->memory z q=memory en q.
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
pose proof(optional_value_high input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl (or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live) B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
intros q Hq;transitivity(memory y q);[exact(f_equal (fun m=>m q)(f_equal fst Data))|exact(Mid q Hq)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem value_account_site input ctxt s0 k sys h op ev rec a lower kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->active_child h ev ->state_frame h=state_frame s ->
guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->Live ev rec a x ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z /\(forall q,w2n rec<=w2n q ->memory z q=memory x q).
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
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
destruct Mode as[Mode|(Al & _ & owns & R & Own)].
2:{ destruct(resident_account input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)) Le Run)as(_ & New & High).
exact(conj New High). }
assert(KeyArg:lookup_key en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+ exact(paid_getter input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(getter_value_high input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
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
+ exact(alive_value_high input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Qz2856.

Module Qz2857.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2825 Qz1d85 Qze0 Qz40 Qz81 Qz54 Qz5.
Open Scope N_scope.

Fixpoint value_straight (allow:mlstring->bool) (p:prog 64):bool:=
match p with
| panLang.Skip|Assign Local _ _=>true
| DecCall _ _ f _ q=>allow f && value_straight allow q
| Seq a b|If _ a b=>value_straight allow a && value_straight allow b
| Call (Some(None,None)) f _=>allow f
| _=>false end.
Fixpoint value_prefix (mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):bool:=
if mark p then true else match p with
| Dec _ _ _ q=>value_prefix mark allow q
| Seq a b=>value_straight allow a && value_prefix mark allow b
| DecCall _ _ f _ q=>allow f && value_prefix mark allow q
| _=>false end.
Section PricePath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,state_frame y=state_frame x ->P x ->P y.
Local Opaque evaluate guest_table.
Lemma value_straight_sound root (start:state 64 F) allow
(env:forall f,allow f=true ->price_call_at P root start f)
p:value_straight allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;cbn [value_straight];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as <-;trivial.
- destruct v;try discriminate.
intros _ s t R E Ps;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
injection E as <-;eapply (Data s);[reflexivity|exact Ps].
- intros H s t R E;apply Bool.andb_true_iff in H as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s)) as [[r|] u] eqn:Run;[discriminate|].
intro Ps;
eapply IHp2;[exact B|eapply reached_child;[exact R|apply seq_right_run,Run]|exact E|].
eapply IHp1;[exact A|eapply reached_child;[exact R|apply seq_left_run]|exact Run|exact Ps].
- intros H s t R E;apply Bool.andb_true_iff in H as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval s e) as [[[w]| | ]|] eqn:Guard;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R (branch_run _ _ _ _ _ Guard)) as At.
destruct(negb _) eqn:Take;[exact(IHp1 A _ _ At E)|exact(IHp2 B _ _ At E)].
- destruct o as [[[dst|] [h|]]|];try discriminate.
intros H s t R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate];destruct(lookup_code _ _ _) as [[body [ls rt]]|] eqn:Look;[|discriminate].
destruct(clock s=?0) eqn:Clock;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[r|] u] eqn:Run;[destruct r|];try discriminate.
destruct(negb _) eqn:Shape;[discriminate|];injection E as <-.
assert(Enter:entry_call s m l body ls rt) by (exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,Clock]]).
intro Ps;refine(Data u (set_locals (locals s) u) eq_refl (env m H _ s l body ls rt u _ _ R Ps Enter Run));split;reflexivity.
- intros H initial t R E Ps;apply Bool.andb_true_iff in H as[A B].
destruct(normally_returned_binding _ _ _ _ _ _ _ E)as(body & ls & rt & val & z & last & Enter & Run & Child & Tail & ->).
refine(Data last (Qz40.leave_local initial last m) eq_refl (IHp B _ _ (reached_child _ _ _ _ _ _ R Child) Tail _)).
refine(Data z (set_var m val (set_locals (locals initial) z)) eq_refl (env _ A _ initial _ body ls rt z val _ R Ps Enter Run));split;reflexivity.
Qed.

Lemma value_prefix_sound root (start:state 64 F) allow
(env:forall f,allow f=true ->price_call_at P root start f) mark target u p s:
caller_path mark target u p s -> value_prefix mark allow p=true ->reached root start p s ->P s ->P u.
Proof.
induction 1;intros Checked R Ps;[exact Ps| | |].
- cbn [value_prefix] in Checked;rewrite H in Checked;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]|eapply (Data s);[reflexivity|exact Ps]].
- cbn [value_prefix] in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as [A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]|].
eapply value_straight_sound;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0|exact Ps].
- cbn [value_prefix] in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as [A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]|].
eapply (Data mid);[reflexivity|];refine((env _ A _ _ _ _ _ _ _ _ _ R Ps H0 H1));split;reflexivity.
Qed.
End PricePath.
End Qz2857.

Module Qz2858.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2824 Qz21bf Qz2227 Qz235a Qz1bf4 Qz21c2 Qz2243 Qz2362 Qz21bb Qz21c0 Qz2821 Qz222b Qz2238 Qz21c1 Qz2226 Qz24c2 Qz2857 Qzfd3 Qz8b7 Qz1b56 Qz1af7 Qzd4 Qz3 Qz188a Qzfb0 Qz4a Qzde Qzfc Qz480 Qzd52 Qz473 Qz1c19 Qz1c29 Qzf21 Qze0 Qz1b27 Qz18 Qz2ac Qz498 Qz31e Qz81 Qz54 Qz55 Qz5 Qz3b9 Qz3c3 Qz176 Qzf9 Qz173 Qz68.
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

Definition value_price_write (h:S) f0 ev rec :=
forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->
Live ev rec (ev+n2w 112)%w x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec (ev+n2w 112)%w z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.

Definition value_middle (f:mlstring):bool:=existsb (fun x=>bool_decide (x=f))
(List.map strlit ["warm_address";"calculate_delegation_cost";"charge_gas";"ext_code_of";"charge_state_gas";"is_account_alive"]).



Lemma value_price_budget h f0 ev rec target x u p:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
value_price_write h f0 ev rec ->
reached(before_mark funds_mark(function_body f0))h p x ->
caller_path request_mark target u p x ->value_prefix request_mark value_middle p=true ->
Live ev rec (ev+n2w 112)%w x ->
Live ev rec (ev+n2w 112)%w u /\spendable u ev<=spendable x ev /\
(forall o,access_view o ev rec x ->access_view o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path (R & C);split.
- intros L Input;exact(refund_rows x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(refund_cache x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,setup_plain x0 z ev ->(Links ev x0 /\Tables x0 /\target_cells s x0 ev msg) ->(Links ev z /\Tables z /\target_cells s z ev msg)).
{ intros x0 z (Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(target_trans s x0 z ev msg Saved(target_plain x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G) Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

set(I:=fun y=>Live ev rec a y /\spendable y ev<=spendable x ev /\
(forall o,access_view o ev rec x ->access_view o ev rec y)).
refine(value_prefix_sound I _ _ _ _ _ _ _ _ _ _ Walk Check Visit (conj Seed (conj (N.le_refl _) (fun _ A=>A)))).
- intros y z E (Ly & Y & V);split.
+ exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After
(f_equal (@memory_globals _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)Ly).
+ split;[|intros o View;exact(access_view_data o y z ev rec (f_equal (@memory_globals _) E)(V o View))].
change(spendable(state_frame z)ev<=spendable x ev);rewrite E;exact Y.
- intros f Name site y args b ls rt z val Here At (Iy & Y & V) Enter Body.
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+ pose proof Iy as(((_ & Sx & _) & Px) & Bf & Ga).
assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
split.
* split.
-- exact(setup_stack s bs tx msg fence first ev rec a Fr Gap Cls
(fun w=>Links ev w /\Tables w /\target_cells s w ev msg) Move _ h site _ args M (or_introl eq_refl) Here y b ls rt _ z At (proj1 Iy) Enter Body Good).
-- exact(proj2(buffer_arenas_stack_invocation _ h ev rec M Fr site _ args (or_intror(or_introl eq_refl)) Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
* split.
2:{ intros o View;destruct(V o View)as((Bank & _) & Len).
split.
- split;[exact(banked_stack_invocation _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(buffer_arenas_stack_invocation _ h ev rec M Fr site _ args (or_intror(or_introl eq_refl)) Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(aligned_writer _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At (conj Sx Len) Enter Body Good)). }
pose proof (charge_credit_call ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At (site_child _ _ _ _ _ _ _ Here Enter)) Body)as Down.
exact(N.le_trans _ _ _ (proj2(Down (proj1(proj1 Sx))))Y).
+ destruct(classic(g=strlit "charge_state_gas"))as[->|Nonstate].
2:{ destruct(Writers site g args y b ls rt val z ltac:(intuition congruence) Here At Iy Enter Body)as(Lz & Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z (ev+n2w i)%w=memory y (ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite frame_slot_offset;[lia|].
destruct Fr as(_ & Room & _);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,cell_nat,gas_cell;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_ & Obs) & _) & Len).
split;[|exact(len_aligned_keep y z ev Len (High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i & Small & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia. }
assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ M At)as My.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Iy))))))as Ev.
split.
* exact(setup_state_charge s bs tx msg fence first ev rec a Fr Gap Hand
(fun w=>Links ev w /\Tables w /\target_cells s w ev msg) Move _ h site args M Here y b ls rt _ z At Iy Enter Body Good).
* split.
-- exact(N.le_trans _ _ _ (state_fee_meter y z ev _ args b ls rt _ My Fr Ev (or_intror eq_refl) Enter Body Good) Y).
-- intros o View;destruct(V o View)as(Rj & Len);split.
++ exact(charge_inv_light _ h o ev rec site args M Fr Gap Here y b ls rt _ z At Rj Enter Body Good).
++ refine(len_aligned_keep y z ev Len _).
destruct Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 My)Qz1c19.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K' & Fw).
unfold gas_cell;apply(slot3_body_keep (set_locals ls(dec_clock y)) z ev _ _ _ (proj1 My) Ev A K' Fw charge_cw Body).
intros j J Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia.
Qed.
End Loss.
End Qz2858.

Module Qz2859.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18d Qz82 Qz2420 Qz281b Qz281e Qzfb Qz1b56 Qz1aed Qzf8 Qzd4 Qz3 Qz1 Qzed Qzde Qz51 Qz50 Qz8c Qz8b1 Qz480 Qz281d Qze0 Qz18 Qze9 Qz16d Qze7 Qz10 Qz81 Qz55 Qz177 Qz5 Qzc Qz3b9 Qz3c3 Qzf9 Qz68.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition transfer_stipend (value:v 64):N:=
if bool_decide(value=zero_value) then 0 else 2300.
Definition value_args:list(exp 64):=[loc "value";loc "gw";gas_load(strlit "ev") 64;Const(n2w 0);Const(n2w 0)].
Definition value_reserve tail:=DecCall (strlit "mcg") (Comb [One;One]) (strlit "calculate_message_call_gas")
value_args (Seq charge_reserved tail).

Definition value_locals (value:v 64) request left:=FEMPTY |++ List.combine
(map strlit ["value";"gas";"gas_left";"memory_cost";"extra_gas"])
[value;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)].
Lemma value_lookup value request left pc ls rt :
lookup_code guest_table (strlit "calculate_message_call_gas")
[value;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)] = Some(pc,(ls,rt)) ->
(pc,ls,rt)=(function_body guestFn_calculate_message_call_gas,value_locals value request left,Comb[One;One]).
Proof.
unfold lookup_code;assert(D:FLOOKUP guest_table (strlit "calculate_message_call_gas")=
Some([(strlit "value",Comb[One;One;One;One]);(strlit "gas",One);(strlit "gas_left",One);(strlit "memory_cost",One);(strlit "extra_gas",One)],
(function_body guestFn_calculate_message_call_gas,Comb[One;One]))) by (vm_compute;reflexivity).
rewrite D;match goal with |- context [bool_decide ?P]=>destruct (bool_decide P) end;
intro E;[injection E as <- <- <-;reflexivity|discriminate E].
Qed.

Lemma value_amount {F} (s t:state 64 F) value request left out :
code s=guest_table -> evaluate(function_body guestFn_calculate_message_call_gas,
set_locals (value_locals value request left) s)=(Some(panSem.Return out),t) ->
exists debit child,out=panSem.RStruct[ValWord debit;ValWord child] /\
w2n child<=w2n debit+transfer_stipend value /\ memory_globals t=memory_globals s.
Proof.
intros C E;set (st:=set_locals (value_locals value request left) s) in *.
destruct(calculate_message_gas_stipend st t left request out C eq_refl eq_refl eq_refl eq_refl E) as
(stipend & Cases & Zero & debit & -> & Clamp).
exists debit,(debit+stipend)%w;split;[reflexivity|split].
- unfold word_add;rewrite w2n_n2w.
eapply N.le_trans;[apply N.Div0.mod_le|].
apply N.add_le_mono_l;unfold transfer_stipend;destruct(bool_decide(value=zero_value))eqn:Z.
+ apply bool_decide_spec in Z;subst value;rewrite(Zero eq_refl);reflexivity.
+ destruct Cases as[->| ->];[apply N.le_0_l|reflexivity].
- exact(arithmetic_body_sound _ (@arithmetic_functions_sound F 2) _ reserve_pure st t _ C E).
Qed.

Theorem value_path_credit {F}(s site:state 64 F) mark target tail ev request value:
mark(Seq charge_reserved tail)=false ->mark(value_reserve tail)=false ->FLOOKUP(locals s)(strlit "value")=Some value ->
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "gw")request ->
caller_path mark target site (value_reserve tail) s ->
exists next debit child,caller_path mark target site tail next /\
FLOOKUP(locals next)(strlit "mcg")=Some(panSem.RStruct[ValWord debit;ValWord child]) /\
reached (value_reserve tail) s tail next /\active_child next ev /\spendable next ev+w2n child<=spendable s ev+transfer_stipend value.
Proof.
intros SeqOff Off Value M Fr Act Gw Path.
pose proof(proj1 M)as C.
unfold value_reserve in Path.
destruct(reserve_binding_path mark target site s (strlit "mcg") (Comb [One;One]) (strlit "calculate_message_call_gas") value_args (Seq charge_reserved tail) Off Path)as(pc & ls & rt & v & mid & (vs & A & L & _) & Calc & More & Visit).
cbn [value_args OPT_MMAP] in A;change (eval s (loc "value")) with (FLOOKUP(locals s)(strlit "value")) in A;rewrite Value in A;
change (eval s (loc "gw")) with (FLOOKUP(locals s)(strlit "gw")) in A;rewrite Gw in A.
destruct(eval s (gas_load(strlit "ev") 64)) as [val|] eqn:G;[|discriminate A].
destruct(read_one_scalar _ _ _ G) as ([left] & ->);injection A as <-.
fold (ValWord left) in L;rewrite C in L;apply value_lookup in L;injection L as -> -> ->.
destruct(value_amount (dec_clock s) mid value request left v C Calc) as (debit & child & -> & Clamp & Frame).
unfold memory_globals in Frame;injection Frame as Mem Gl.
pose proof(evaluate_code_invariant _ _ _ _ Calc) as Cm;change (code mid=code s) in Cm.
set (cont:=set_var (strlit "mcg") (panSem.RStruct[ValWord debit;ValWord child]) (set_locals (locals s) mid)) in *.
destruct(caller_path_seq_inv _ _ _ _ _ _ More SeqOff)as(next & Charge & Rest).
destruct(source_work_total statement_steps charge_reserved cont)as(j & W).
destruct(discard_returned_grade cont next _ _ j Charge W)as(args & sub & ls & sh & rv & paid & grade & Args & Look & Pay & _ & -> & _).
assert(Mcg:FLOOKUP(locals cont)(strlit "mcg")=Some(panSem.RStruct[ValWord debit;ValWord child])) by
(unfold cont;cbn [set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [OPT_MMAP eval loc] in Args;rewrite Mcg in Args;injection Args as <-.
change (code cont) with (code mid) in Look;rewrite Cm,C,literal_charge_lookup in Look;injection Look as <- <- <-.
exists(set_locals(locals cont)paid),debit,child;split;[exact Rest|split;[exact Mcg|]].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Calc M).
assert(E:active_child mid ev)by(unfold active_child;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in * end.
split.
- destruct(regular_slot_defined _ _ _ Pay)as(e & before & Ptr & _ & Read).
change(active_child mid e)in Ptr;unfold active_child in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
destruct(charge_spent_counter entry paid ev before debit rv E eq_refl Read Pay)as(_ & _ & _ & Gp).
change(active_child paid ev);unfold active_child;rewrite Gp;exact E.
- change(spendable paid ev+w2n child<=spendable s ev+transfer_stipend value).
pose proof(charge_spendable entry paid ev debit rv Mid Fr E eq_refl Pay)as Spend;change(spendable paid ev+w2n debit=spendable mid ev)in Spend.
assert(Same:spendable mid ev=spendable s ev)by(unfold spendable,Qz3b9.cell_nat,gas_cell;
change(memory mid=memory s)in Mem;now rewrite Mem);lia.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem value_reservation_at_site (s site:S) op ev request value target:
let body:=function_body(opcode_decl op) in
(op=241 \/op=242) ->FLOOKUP(locals s)(strlit "value")=Some value ->mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "gw")request ->
caller_path funds_mark target site (value_reserve(reserve_tail body)) s ->
exists gas rest,eval site forwarded_field=Some(ValWord gas) /\
caller_path funds_mark target site (after_reserve body) rest /\
reached (value_reserve(reserve_tail body)) s (after_reserve body) rest /\
active_child rest ev /\spendable rest ev+w2n gas<=spendable s ev+transfer_stipend value.
Proof.
intros body Kind V0 M Fr Act Req Path.
destruct(value_path_credit _ _ _ _ _ _ _ _ eq_refl eq_refl V0 M Fr Act Req Path)as(paid & debit & child & Walk & Mcg & Visit & E & Debit).
assert(Stable:preserves_to funds_mark(strlit "mcg")(reserve_tail body)=true).
{ unfold body;destruct Kind as[->| ->];vm_compute;reflexivity. }
pose proof(path_local _ _ _ _ _ _ Walk Stable)as Seen.
rewrite Mcg in Seen.
assert(Shape:reserve_tail body=Seq cancel_reservation(after_reserve body))by(unfold body;destruct Kind as[->| ->];reflexivity).
rewrite Shape in Walk,Visit.
destruct(caller_path_seq_inv _ _ _ _ _ _ Walk ltac:(unfold body;destruct Kind as[->| ->];reflexivity))as(rest & Store & Exit).
exists child,rest;split;[unfold forwarded_field;cbn[eval];rewrite Seen;reflexivity|];split;[exact Exit|split].
{ rewrite Shape;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Store)). }
split.
- unfold active_child;rewrite(proj2(store_keeps_bindings _ _ _ _ Store));exact E.
- destruct(stored_value _ _ _ _ Store)as(v & V).
destruct(subtraction_value _ _ _ _ V)as(a & b & _ & _ & ->).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval paid _ ev 184 E) V Store)as(_ & _ & Keep).
unfold spendable,cell_nat,gas_cell in Debit|-*.
rewrite !Keep by(intro H;apply offset_equal in H;change(dimword 64)with 18446744073709551616 in *;lia);exact Debit.
Qed.
End Qz2859.

Module Qz285a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import Qz18d Qz82 Qz23a2 Qz281e Qz2859 Qzfb Qzee Qzea Qz1aed Qzf8 Qzd4 Qz1b3c Qz3 Qz1 Qzed Qzde Qzfa Qz8b1 Qzd0 Qz281d Qze0 Qz18 Qze9 Qz2ac Qz10 Qz81 Qz55 Qze3 Qz5 Qzc Qz3b9 Qz3c3 Qzf9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma transfer_need_credit {F} target (s site:state 64 F) ev access transfer tail:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "access_cost")access ->
has_word s(strlit "transfer_cost")transfer ->w2n access+w2n transfer<dimword 64 ->
caller_path request_mark target site (need_call tail) s ->
exists next,caller_path request_mark target site tail next /\
reached (need_call tail) s tail next /\active_child next ev /\spendable next ev+(w2n access+w2n transfer)<=spendable s ev.
Proof.
intros M Fr Act A T Fit Path.
pose proof(proj1 M)as C.
unfold need_call in Path.
destruct(reserve_binding_path request_mark target site s (strlit "need") One (strlit "add_sat")
[Op Add [fee_local "access_cost";fee_local "transfer_cost"];RField 0 (fee_local "x")] (Seq (panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "need"]) tail)
eq_refl Path)as(pc & ls & rt & val & mid & (vs & Args & D & _) & Call & More & Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(arithmetic_functions_sound 1 _ Check _ _ _ _ D (set_locals ls (dec_clock s)) _ _ C Call)as Frame.
unfold memory_globals in Frame;injection Frame as Mem Gl.
cbn [OPT_MMAP] in Args.
destruct(eval s (RField 0 (fee_local "x"))) as [memory_cost|] eqn:Cost.
2:{ destruct(eval s (Op Add [fee_local "access_cost";fee_local "transfer_cost"]));discriminate Args. }
cbn [fee_local eval extra.OPT_MMAP] in Args;rewrite A,T in Args.
change (Some[ValWord(access+(transfer+n2w 0))%w;memory_cost]=Some vs) in Args;rewrite (proj1 WORD_ADD_0) in Args;injection Args as <-.
assert (Found:FLOOKUP guest_table (strlit "add_sat")=Some ([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by (vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct (_ && _)%bool;[injection D as <- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct (sat_lower entry mid (access+transfer)%w val ltac:(unfold has_word;change (FLOOKUP ((FEMPTY |+ (strlit "a",ValWord(access+transfer)%w)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord(access+transfer)%w));rewrite !FLOOKUP_UPDATE;reflexivity) Call) as (fee & -> & Bound) end.
unfold word_add in Bound;rewrite w2n_n2w,N.mod_small in Bound by exact Fit.
set (entry:=set_var (strlit "need") (ValWord fee) (set_locals (locals s) mid)) in *.

destruct(caller_path_seq_inv _ _ _ _ _ _ More eq_refl)as(next & Charge & Rest).
destruct(source_work_total statement_steps (panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "need"]) entry)as(j & W).
destruct(discard_returned_grade entry next _ _ j Charge W)as(args & sub & ls & sh & rv & paid & grade & V & Look & Pay & _ & -> & _).
assert (Need:has_word entry (strlit "need") fee) by (unfold has_word,entry;cbn [set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

cbn [fee_local eval extra.OPT_MMAP] in V;rewrite Need in V;injection V as <-.
pose proof(evaluate_code_invariant _ _ _ _ Call) as Cm;change (code mid=code s) in Cm.
change (code entry) with (code mid) in Look;rewrite Cm,C,literal_charge_lookup in Look;injection Look as <- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
assert(E:active_child mid ev)by(unfold active_child;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in * end.
split.
- destruct(regular_slot_defined _ _ _ Pay)as(e & before & Ptr & _ & Read).
change(active_child mid e)in Ptr;unfold active_child in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
destruct(charge_spent_counter debit paid ev before fee rv E eq_refl Read Pay)as(_ & _ & _ & Gp).
change(active_child paid ev);unfold active_child;rewrite Gp;exact E.
- change(spendable paid ev+(w2n access+w2n transfer)<=spendable s ev).
apply N.le_trans with (spendable paid ev+w2n fee);[lia|].
rewrite(charge_spendable debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,Qz3b9.cell_nat,gas_cell.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.

Lemma transfer_region_credit {F} target (s site:state 64 F) ev access vz tail:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "access_cost")access ->
has_word s(strlit "vz")vz ->w2n access<=3000 ->
caller_path request_mark target site (fee_region tail) s ->
exists next,caller_path request_mark target site tail next /\
reached (fee_region tail) s tail next /\active_child next ev /\
spendable next ev+(w2n access+transfer_floor vz)<=spendable s ev.
Proof.
intros M Fr Act A V Small Path.
unfold fee_region in Path.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(init & [= <-] & SeqPath).
set(first:=set_var (strlit "transfer_cost")(ValWord(n2w 0)) s) in *.
assert (First:reached (fee_region tail) s (Seq switch_transfer (need_call tail)) first).
{ eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
destruct(caller_path_seq_inv _ _ _ _ _ _ SeqPath eq_refl)as(after & Step & Next).
pose proof (reached_child _ _ _ _ _ _ First (seq_right_run _ _ _ _ Step)) as Rafter.
assert (Vz:has_word first (strlit "vz") vz) by
(unfold has_word,first;cbn [set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
rewrite (evaluate_eqn (If _ _ _)) in Step;cbn [evaluate_body fee_local eval] in Step;rewrite Vz in Step;cbn [ValWord word_cmp] in Step.
unfold transfer_floor;destruct (bool_decide(vz=n2w 0)).
+ change (bool_decide(n2w 1=n2w 0:>word 64)) with false in Step.
rewrite (evaluate_eqn (Assign _ _ _)) in Step;cbn [evaluate_body eval] in Step;destruct (is_valid_value _ _ _ _) in Step;[|discriminate Step].
injection Step as <-.
destruct(transfer_need_credit _ _ _ _ access (n2w 11300) _ (path_mapped _ _ _ _ M Rafter) Fr Act
ltac:(unfold has_word,first;cbn [set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;exact A)
ltac:(unfold has_word,first;cbn [set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(change(w2n access+11300<18446744073709551616);lia) Next)as(u & Walk & R & Eu & Paid).
exists u;exact(conj Walk(conj(reached_trans _ _ _ _ _ _ Rafter R)(conj Eu Paid))).
+ change (bool_decide(n2w 0=n2w 0:>word 64)) with true in Step.
rewrite (evaluate_eqn panLang.Skip) in Step;injection Step as <-.
destruct(transfer_need_credit _ _ _ _ access (n2w 0) _ (path_mapped _ _ _ _ M Rafter) Fr Act
ltac:(unfold has_word,first;cbn [set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;exact A)
ltac:(unfold has_word,first;cbn [set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(change(w2n access+0<18446744073709551616);lia) Next)as(u & Walk & R & Eu & Paid).
exists u;exact(conj Walk(conj(reached_trans _ _ _ _ _ _ Rafter R)(conj Eu Paid))).
Qed.

(* Reuse the zero test consumed by the fee switch. Only the nonzero arm
   receives the stipend, leaving a further 9000 units after forwarding. *)
Lemma transfer_fee_credit {F} target (s site test tested:state 64 F) ev access vz a b c d tail:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "access_cost")access ->
has_word s(strlit "vz")vz ->100<=w2n access<=3000 ->
FLOOKUP(locals test)(strlit "a")=Some(call_value a b c d) ->
evaluate(function_body guestFn_u256_is_zero,test)=(Some(panSem.Return(ValWord vz)),tested) ->
caller_path request_mark target site (fee_region tail) s ->
exists next,caller_path request_mark target site tail next /\
reached (fee_region tail) s tail next /\active_child next ev /\
spendable next ev+100+transfer_stipend(call_value a b c d)+value_premium(call_value a b c d)<=spendable s ev.
Proof.
intros M Fr Act A V (Low & High) Value Test Path.
destruct(transfer_region_credit _ _ _ _ _ _ _ M Fr Act A V High Path)as(u & More & R & E & Debit).
exists u;split;[exact More|split;[exact R|split;[exact E|]]].
unfold transfer_stipend,value_premium.
destruct(bool_decide(call_value a b c d=zero_value))eqn:Z;[lia|].
assert(NZ:call_value a b c d<>zero_value)by(intro H;apply(proj2(bool_decide_spec _))in H;congruence).
pose proof(nonzero_test _ _ _ _ _ _ _ Value NZ Test)as Flag;injection Flag as ->.
change(spendable u ev+(w2n access+11300)<=spendable s ev)in Debit;lia.
Qed.
End Qz285a.

Module Qz285b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz23a2 Qz281e Qz285a Qz2859 Qzee Qzea Qzd4 Qz1b3c Qz3 Qz1 Qzde Qzfa Qz8b1 Qz281d Qze0 Qz18 Qze9 Qz2ac Qz81 Qz55 Qze3 Qz5 Qz3b9 Qz3c3 Qz176 Qzf9.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition transfer_test {F}(s:state 64 F) a b c d :=
exists test tested vz,has_word s(strlit "vz")vz /\
FLOOKUP(locals test)(strlit "a")=Some(call_value a b c d) /\
evaluate(function_body guestFn_u256_is_zero,test)=(Some(panSem.Return(ValWord vz)),(tested:state 64 F)).

Definition value_check tail:=DecCall(strlit "vz")One(strlit "u256_is_zero")[fee_local "value"]tail.

Lemma value_check_step {F} mark target (s site:state 64 F) a b c d tail:
mark(value_check tail)=false ->code s=guest_table ->FLOOKUP(locals s)(strlit "value")=Some(call_value a b c d) ->
caller_path mark target site (value_check tail) s ->
exists next,caller_path mark target site tail next /\
reached (value_check tail) s tail next /\memory_globals next=memory_globals s /\
(forall k,k<>strlit "vz" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k) /\
transfer_test next a b c d.
Proof.
intros Off C V Path.
destruct(reserve_binding_path mark target site s (strlit "vz") One (strlit "u256_is_zero")
[fee_local "value"] tail Off Path)as(pc & ls & rt & val & mid & (vs & Args & L & _) & Body & More & Visit).
cbn [extra.OPT_MMAP eval fee_local] in Args;rewrite V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(test:=st)in * end.
pose proof(@read_only_sound F (fun _=>false)
ltac:(intros f Bad;discriminate Bad)(function_body guestFn_u256_is_zero)eq_refl test mid _ C Body)as D.
assert(A:FLOOKUP(locals test)(strlit "a")=Some(call_value a b c d))by reflexivity.
assert(W:exists vz,val=ValWord vz).
{ destruct(bool_decide(call_value a b c d=zero_value))eqn:Z.
- apply bool_decide_spec in Z;rewrite Z in A;exists(n2w 1);exact(zero_value_test _ _ _ A Body).
- exists(n2w 0);refine(nonzero_test _ _ _ _ _ _ _ A _ Body).
intro H;apply(proj2(bool_decide_spec _))in H;congruence. }
destruct W as(vz & ->).
eexists;refine(conj More(conj Visit(conj D(conj _ _)))).
- intros k Diff;cbn [set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _);congruence.
- exists test,mid,vz;exact(conj eq_refl(conj A Body)).
Qed.

Lemma paid_region_credit {F} target (s site:state 64 F) ev cc a b c d tail:
mapped s ->frame_record ev ->active_child s ev ->
FLOOKUP(locals s)(strlit "value")=Some(call_value a b c d) ->
(cc=false ->transfer_test s a b c d) ->
caller_path request_mark target site (paid_access_region cc tail) s ->
exists next,caller_path request_mark target site tail next /\
reached (paid_access_region cc tail) s tail next /\active_child next ev /\spendable next ev+100+transfer_stipend(call_value a b c d)+value_premium(call_value a b c d)<=spendable s ev.
Proof.
intros M Fr Act Value Prior Path.
unfold paid_access_region in Path.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(init & [= <-] & SeqPath).
set(first:=set_var (strlit "access_cost")(ValWord(n2w 100)) s) in *.
assert (First:reached (paid_access_region cc tail) s (Seq switch_access (if cc then value_check(fee_region tail) else fee_region tail)) first).
{ eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
destruct(caller_path_seq_inv _ _ _ _ _ _ SeqPath eq_refl)as(after & Step & Next).
pose proof (reached_child _ _ _ _ _ _ First (seq_right_run _ _ _ _ Step)) as Rafter.
assert(A:memory_globals after=memory_globals s /\(forall k,k<>strlit "access_cost" ->FLOOKUP(locals after)k=FLOOKUP(locals s)k) /\exists fee,has_word after(strlit "access_cost")fee /\100<=w2n fee<=3000).
{
rewrite (evaluate_eqn switch_access) in Step;unfold switch_access at 1 in Step;cbn [evaluate_body] in Step.
destruct(eval first _) as [[[w]|vs|nm vs]|];try discriminate Step.
destruct(negb _) in Step.
- rewrite (evaluate_eqn (panLang.Assign _ _ _)) in Step;cbn [evaluate_body eval] in Step;
destruct (is_valid_value _ _ _ _) in Step;[|discriminate Step].
injection Step as <-.

split;[reflexivity|split].
{ intros k Diff;unfold first;cbn [set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;
destruct(decide _);congruence. }
exists(n2w 3000);split;[|split;vm_compute;discriminate || reflexivity].
unfold has_word;cbn [set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Step;injection Step as <-.
split;[reflexivity|split].
{ intros k Diff;unfold first;cbn [set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;
destruct(decide _);congruence. }
exists(n2w 100);split;[|split;vm_compute;discriminate || reflexivity].
unfold has_word,first;cbn [set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
}

destruct A as(Same & Keep & fee & Bind & Bounds).
assert(Ready:exists z,caller_path request_mark target site (fee_region tail)z /\
reached(paid_access_region cc tail)s(fee_region tail)z /\memory_globals z=memory_globals s /\
has_word z(strlit "access_cost")fee /\transfer_test z a b c d).
{ destruct cc.
- assert(Va:FLOOKUP(locals after)(strlit "value")=Some(call_value a b c d))by(rewrite Keep by discriminate;exact Value).
destruct(value_check_step request_mark _ _ _ _ _ _ _ _ eq_refl (proj1(path_mapped _ _ _ _ M Rafter)) Va Next)as(z & N & R & D & K & T).
exists z;refine(conj N(conj(reached_trans _ _ _ _ _ _ Rafter R)(conj(eq_trans D Same)(conj _ T)))).
unfold has_word;rewrite K by discriminate;exact Bind.
- exists after;refine(conj Next(conj Rafter(conj Same(conj Bind _)))).
destruct(Prior eq_refl)as(test & tested & vz & Z & T).
exists test,tested,vz;split;[unfold has_word;rewrite Keep by discriminate;exact Z|exact T]. }
destruct Ready as(z & Walk & Rz & D & A & test & tested & vz & V & Val & Test).
assert(E:active_child z ev)by(unfold active_child;rewrite(f_equal snd D:globals z=globals s);exact Act).
destruct(transfer_fee_credit _ _ _ _ _ _ _ _ _ _ _ _ _ (path_mapped _ _ _ _ M Rz) Fr E A V Bounds Val Test Walk)
as(u & End & R & Eu & Paid).
exists u;split;[exact End|split;[exact(reached_trans _ _ _ _ _ _ Rz R)|split;[exact Eu|]]].
unfold spendable,Qz3b9.cell_nat,gas_cell in Paid|-*;rewrite(f_equal fst D:memory z=memory s)in Paid;exact Paid.
Qed.
End Qz285b.

Module Qz285c.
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
Import Qz82 Qz23a2 Qz2820 Qz2420 Qz281b Qz2859 Qz285b Qz1b56 Qzea Qzd4 Qz3 Qz1 Qzde Qzfa Qz8b1 Qz480 Qze0 Qz18 Qz2c Qz2ac Qzef Qz81 Qz55 Qz177 Qze3 Qz5 Qz3b9 Qz3c3 Qz176 Qzf9 Qz1941.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Definition value_request tail:=DecCall(strlit "gw") One (strlit "sat_word")[Var Local(strlit "gasv")](value_reserve tail).

Lemma value_request_path {F} target(site s:state 64 F) tail:
code s=guest_table ->caller_path funds_mark target site (value_request tail) s ->
exists x request,caller_path funds_mark target site (value_reserve tail) x /\
reached (value_request tail) s (value_reserve tail) x /\
has_word x(strlit "gw")request /\FLOOKUP(locals x)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\memory_globals x=memory_globals s.
Proof.
intros C Path.
unfold value_request in Path.
inversion Path as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(shaped_one _ Sv)as(request & ->).
pose proof Enter as(vs & Args & Look & Tick);rewrite C in Look.
assert(Check:arithmetic_function 1(strlit "sat_word")=true)by(vm_compute;reflexivity).
pose proof(arithmetic_functions_sound 1 _ Check _ _ _ _ Look (set_locals ls (dec_clock s)) _ _ C Call)as Same.
eexists;exists request;split;[exact P|split].
- eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
- split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[reflexivity|exact Same]].
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qz285c.

Module Qz285d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2823 Qz23a2 Qz2820 Qz2420 Qz2243 Qz21bb Qz281b Qz222b Qz2238 Qz285c Qz2857 Qz2858 Qz2859 Qz285b Qz8b7 Qz1b56 Qzee Qzea Qzd4 Qz3 Qz188a Qzde Qzfa Qzfc Qz8b1 Qz480 Qzd52 Qze0 Qz18 Qz2ac Qz81 Qz177 Qze3 Qz5 Qz3b9 Qz3c3 Qz176 Qzf9 Qz1941.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Lemma funds_request_path {F} target (x:state 64 F) body h:
caller_path request_mark target x body h ->
prefix_target (fun p=>funds_mark p ||request_mark p) [] body=Some target ->
funds_mark target=false ->
caller_path request_mark (before_mark funds_mark target) x (before_mark funds_mark body) h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target funds_mark request_mark orb]in Test.
cbn[before_mark funds_mark];eapply after_dec;[reflexivity|eassumption|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(funds_mark (Seq a b))eqn:C;[injection Test as <-;congruence|].
destruct(_ && _)%bool in Test;[|discriminate].
eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(funds_mark(DecCall k sh f args q))eqn:C;[injection Test as <-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.

Lemma value_price_debit {F} (s w:state 64 F) cc ev a b c d tail:
mapped s ->frame_record ev ->active_child s ev ->
FLOOKUP(locals s)(strlit "value")=Some(call_value a b c d) ->
(cc=false ->transfer_test s a b c d) ->
pricing_mark tail=true ->
caller_path pricing_mark tail w (paid_access_region cc tail) s ->
spendable w ev+100+transfer_stipend(call_value a b c d)+value_premium(call_value a b c d)<=spendable s ev.
Proof.
intros M Fr Act Val Prior Hit Path.
assert(P:caller_path request_mark (request_site Skip) w (paid_access_region cc (request_site Skip)) s).
{ unfold paid_access_region,fee_region,need_call in *.
inversion Path;subst;[discriminate|].
eapply after_dec;[reflexivity|eassumption|eassumption|].
destruct cc;cbn beta iota in *.
all: match goal with H:caller_path _ _ _ (Seq _ _) _ |- _ =>inversion H;subst end;[discriminate|eapply after_seq;[reflexivity|eassumption|]].
1: match goal with H:caller_path _ _ _ (DecCall _ _ _ _ _) _ |- _ =>inversion H;subst end;[discriminate|eapply after_bind;[reflexivity|eassumption|eassumption|eassumption|reflexivity|]].
all: match goal with H:caller_path _ _ _ (Dec _ _ _ _) _ |- _ =>inversion H;subst end;[discriminate|eapply after_dec;[reflexivity|eassumption|eassumption|]].
all: match goal with H:caller_path _ _ _ (Seq _ _) _ |- _ =>inversion H;subst end;[discriminate|eapply after_seq;[reflexivity|eassumption|]].
all: match goal with H:caller_path _ _ _ (DecCall _ _ _ _ _) _ |- _ =>inversion H;subst end;[discriminate|eapply after_bind;[reflexivity|eassumption|eassumption|eassumption|reflexivity|]].
all: match goal with H:caller_path _ _ _ (Seq (Call _ _ _) _) _ |- _ =>inversion H;subst end.
all: try solve [destruct tail;first[discriminate Hit|discriminate]].
all: eapply after_seq;[reflexivity|eassumption|].
all: match goal with H:caller_path _ ?t _ ?t _ |- _ =>inversion H;subst;try congruence end.
all: apply at_mark;reflexivity.
}
destruct(paid_region_credit _ _ _ _ _ _ _ _ _ _ M Fr Act Val Prior P)as(u & Q & _ & _ & Paid).
inversion Q;subst;try discriminate;exact Paid.
Qed.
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

Theorem value_region_budget (entry site h:S) op ev rec a b c d target:
let body:=function_body(opcode_decl op) in
let region:=paid_access_region (op=?242) (after_access body) in
(op=241 \/op=242) ->mapped entry ->frame_record ev ->active_child entry ev ->
FLOOKUP(locals entry)(strlit "value")=Some(call_value a b c d) ->
((op=?242)=false ->transfer_test entry a b c d) ->
caller_path funds_mark target site region entry ->
mapped h ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
value_price_write s bs pl rows n bo arr tx log buf address msg fence first lo h (opcode_decl op) ev rec ->
let pre:=before_mark funds_mark body in
reached pre h (paid_access_region (op=?242) (after_access pre)) entry ->
(forall v,caller_path pricing_mark (after_access pre) v (paid_access_region (op=?242)(after_access pre)) entry ->
Live ev rec (ev+n2w 112)%w v) ->
exists gas rest,eval site forwarded_field=Some(ValWord gas) /\
caller_path funds_mark target site (after_reserve body) rest /\
reached region entry (after_reserve body) rest /\active_child rest ev /\
spendable rest ev+w2n gas+100+value_premium(call_value a b c d)<=spendable entry ev.
Proof.
intros body region Kind M Fr Act Val Prior Path Mh Gap Stack Before AfterLog Writers pre At Init.
assert(Cut:prefix_target (fun p=>funds_mark p || request_mark p) [] region=Some(value_request(reserve_tail body)))
by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ Path Cut eq_refl)as(x & Early & After).
pose proof(funds_request_path _ _ _ _ Early Cut eq_refl)as P.
assert(Form:before_mark funds_mark region=paid_access_region (op=?242)(after_access pre))
by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in P.
assert(B:prefix_target (fun p=>request_mark p || pricing_mark p) [] (paid_access_region (op=?242)(after_access pre))=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:request_mark (after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Hit:pricing_mark (after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ P B Off)as(v & R & Middle).
pose proof(value_price_debit _ _ _ _ _ _ _ _ _ M Fr Act Val Prior Hit R)as Fee.
assert(Check:value_prefix request_mark value_middle (after_access pre)=true)
by(unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(value_price_budget s bs pl rows n bo arr tx log buf address msg fence first lo h (opcode_decl op)
ev rec _ v x _ Mh Fr Gap Stack Before AfterLog Writers (reached_trans _ _ _ _ _ _ At (cut_path_reaches _ _ _ _ _ R)) Middle Check (Init v R))as(L & Less & _).
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 L))))))as Ex.
assert(Stable:preserves_to request_mark(strlit "value")region=true)
by(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity).
pose proof(path_local _ _ _ _ _ _ Early Stable)as Value.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(value_request_path _ _ _ _ (proj1 Mx) After)as(u & request & Walk & Step & Req & Keep & Same).
rewrite Value,Val in Keep.
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd Same:globals u=globals x);exact Ex).
destruct(value_reservation_at_site u site op ev request _ target Kind Keep (path_mapped _ _ _ _ Mx Step) Fr Eu Req Walk)
as(gas & rest & Field & More & Rr & Er & Debit).
exists gas,rest;refine(conj Field(conj More(conj(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Step Rr))(conj Er _)))).
assert(Eq:spendable u ev=spendable x ev)by(unfold spendable,Qz3b9.cell_nat,gas_cell;rewrite(f_equal fst Same:memory u=memory x);reflexivity).
lia.
Qed.
End Loss.
End Qz285d.

Module Qz285e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qz4f5 Qz1a8 Qz2823 Qz21be Qz23a2 Qz21bf Qz235a Qz1cfe Qz21c2 Qz2243 Qz2362 Qz21bb Qz2828 Qz281b Qz21c0 Qz222b Qz2238 Qz21c1 Qz2226 Qz1f39 Qz2858 Qz285d Qz285b Qz8b7 Qz1b56 Qzea Qz1ac0 Qzd4 Qz3 Qzfcc Qz3c9 Qz188a Qzd7b Qz4a Qzde Qz2c8 Qzfa Qzfc Qz8b1 Qz480 Qz127b Qzd52 Qz1aff Qz1b51 Qz1bee Qzf21 Qzf45 Qze0 Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz81 Qz54 Qz55 Qz6f5 Qz491 Qz177 Qz5 Qz3c3 Qz176 Qz173 Qz1941 Qz63 Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Definition value_start f0:=before_mark pricing_mark(before_mark funds_mark(function_body f0)).
Lemma value_start_check f0:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
checked_extra_effects (fun _=>false)(effect_function access_bnd 5)(value_start f0)=true.
Proof. intros [->| ->];vm_compute;reflexivity. Qed.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).

Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).

Lemma value_seed_step (e y:state 64 F) f0:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
Live e ->evaluate(value_start f0,e)=(None,y) ->Live y.
Proof.
intros Kind M Ie Run.
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B (((Reg & Cell) & Px) & Bf & Ga).
assert(H:operand_heap x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(regions_operand o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold above_active_frame;intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }

refine(checked_extra_effects_sound _ e Live T _(checked_function_invocation _ _ Live T access_bnd _ M 5)M (fun _=>false) _ _ (value_start_check f0 Kind) e None y(reached_root _ _)Ie Run Logic.I).
2:{ intros q Sp;discriminate. }
intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
unfold access_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;split.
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
apply(T x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split.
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

Qed.
End Prefix.

Lemma join_before_stop {F} (stop cut:prog 64->bool) target (site:state 64 F) body h first x:
caller_path cut first x body h ->
prefix_target (fun p=>stop p || cut p) [] body=Some first ->stop first=false ->
caller_path stop target site first x ->caller_path stop target site body h.
Proof.
intros P;induction P;intros Test Off Tail;[exact Tail| | |].
- cbn[prefix_target]in Test;rewrite H in Test;destruct(stop(Dec k sh e b))eqn:C.
+ injection Test as <-;congruence.
+ eapply after_dec;[exact C|eassumption|eassumption|exact(IHP Test Off Tail)].
- cbn[prefix_target]in Test;rewrite H in Test;destruct(stop(Seq a b))eqn:C.
+ injection Test as <-;congruence.
+ destruct(_ && _)%bool in Test;[|discriminate Test].
eapply after_seq;[exact C|eassumption|exact(IHP Test Off Tail)].
- cbn[prefix_target]in Test;rewrite H in Test;destruct(stop(DecCall k sh f args q))eqn:C.
+ injection Test as <-;congruence.
+ eapply after_bind;[exact C|exact H0|exact H1|exact H2|exact H3|exact(IHP Test Off Tail)].
Qed.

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

Lemma value_seed start0 kb0 h f0 ev rec u:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
storage_layout start0 s bs pl rows n bo arr tx log buf address msg fence first lo kb0 ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->caller_path pricing_mark (after_access(before_mark funds_mark(function_body f0))) u (before_mark funds_mark(function_body f0)) h ->
Live ev rec (ev+n2w 112)%w u.
Proof.
intros Kind H Before After Buffer Arena M Fr Gap Stack
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Alive) Init Seed Walk.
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

destruct(access_cut_frame _ _ _ _ _ Walk)as(y & Run & E).
refine(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y u Fr Gap Cls Before After
(f_equal (@memory_globals _)(eq_sym E))(f_equal (@memaddrs _ _)(eq_sym E))(f_equal (@be _ _)(eq_sym E))_).
refine(value_seed_step s bs tx msg fence first ev rec a Fr Gap Cls
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h y f0 Kind Mh _ Run).
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun k _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
Theorem seeded_value_budget start kb (entry site h:S) op ev rec a b c d target:
let body:=function_body(opcode_decl op) in
let region:=paid_access_region (op=?242) (after_access body) in
(op=241 \/op=242) ->mapped entry ->frame_record ev ->active_child entry ev ->
FLOOKUP(locals entry)(strlit "value")=Some(call_value a b c d) ->
((op=?242)=false ->transfer_test entry a b c d) ->
caller_path funds_mark target site region entry ->
state_frame h=state_frame s ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
value_price_write s bs pl rows n bo arr tx log buf address msg fence first lo h (opcode_decl op) ev rec ->
let pre:=before_mark funds_mark body in
caller_path access_mark (paid_access_region (op=?242) (after_access pre)) entry pre h ->
exists gas rest,eval site forwarded_field=Some(ValWord gas) /\
caller_path funds_mark target site (after_reserve body) rest /\
reached region entry (after_reserve body) rest /\active_child rest ev /\
spendable rest ev+w2n gas+100+value_premium(call_value a b c d)<=spendable entry ev.
Proof.
intros body region Kind M Fr Act Val Prior Path H Buf Arena Ms Layout Root Seed Gap St Before After Writers pre Access.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
refine(value_region_budget s bs pl rows n bo arr tx log buf address msg fence first lo entry site h op ev rec a b c d target
Kind M Fr Act Val Prior Path Mh Gap St Before After Writers (cut_path_reaches _ _ _ _ _ Access) _).
intros v Walk.
refine(value_seed start kb h (opcode_decl op) ev rec v _ H Before After Buf Arena Ms Fr Gap St Layout Root Seed _).
- destruct Kind as[->| ->];[left|right];reflexivity.
- refine(join_before_stop _ _ _ _ _ _ _ _ Access _ eq_refl Walk).
unfold pre,body;destruct Kind as[->| ->];reflexivity.
Qed.
End Loss.
End Qz285e.

Module Qz285f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2822 Qz23a2 Qz2820 Qz2420 Qz2817 Qz2243 Qz23ab Qz21bb Qz281b Qz2821 Qz222b Qz2238 Qz1f39 Qz2858 Qz285e Qz285b Qzc5b Qz8b7 Qz1b56 Qzea Qzd4 Qz3 Qz1 Qz188a Qzde Qzfa Qzfc Qz8b1 Qz480 Qz127b Qzd52 Qz120 Qz281d Qzf45 Qze0 Qz18 Qz179 Qz2ac Qz81 Qz54 Qz55 Qz177 Qze3 Qz5 Qz3b9 Qz3c3 Qz176 Qze6 Qz1941 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Definition value_binding_tail (p:prog 64):=match find_binding (strlit "value") p with
|Some(DecCall _ _ _ _ q)=>q|_=>Skip end.

Lemma value_bound (h u:state 64 HostMemory.HostMemory) op target:
let pre:=before_mark funds_mark(function_body(opcode_decl op)) in
(op=241 \/op=242) ->caller_path access_mark target u pre h ->
exists a b c d,FLOOKUP(locals u)(strlit "value")=Some(call_value a b c d).
Proof.
intros pre Kind Path.
set(tail:=value_binding_tail pre).
assert(Cut:prefix_target (fun p=>access_mark p ||bind_key(strlit "value")p) [] pre=
Some(DecCall(strlit "value")(Comb[One;One;One;One])(strlit "stack_pop")[]tail))
by(unfold tail,pre;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ Path Cut eq_refl)as(x & _ & Rest).
inversion Rest as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(shape_is_quad v Sv)as(a & b & c & d & ->).
exists a,b,c,d;rewrite(path_local _ _ _ _ _ (strlit "value") P ltac:(unfold tail,pre;destruct Kind as[->| ->];vm_compute;reflexivity)).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma operands_before (h u:state 64 HostMemory.HostMemory) ev mark target p:
mapped h ->frame_record ev ->active_child h ev ->
caller_path mark target u p h ->prefix_gas mark before_access_calls p=true ->
active_child u ev /\spendable u ev<=spendable h ev.
Proof.
intros M Fr Act Path Check.
exact(prefix_rel_sound (credit_rel ev) (credit_refl ev) (credit_trans ev) _ _ _
(fun f=>operand_credit (before_mark mark p) h ev f M Fr) _ _ _ _ _ Path Check (reached_root _ _) Act).
Qed.

Definition unguarded_quote:=match find_binding(strlit "vz")(before_mark funds_mark(function_body guestFn_op_call)) with
|Some(DecCall _ _ _ _ (Seq _ q))=>q|_=>Skip end.

Lemma call_prior_test (h u:state 64 HostMemory.HostMemory) ev target a b c d:
let pre:=before_mark funds_mark(function_body guestFn_op_call) in
mapped h ->frame_record ev ->active_child h ev ->
FLOOKUP(locals u)(strlit "value")=Some(call_value a b c d) ->
caller_path access_mark target u pre h ->
active_child u ev /\spendable u ev<=spendable h ev /\transfer_test u a b c d.
Proof.
intros pre M Fr Act Val Path.
assert(Cut:prefix_target (fun p=>access_mark p ||bind_key(strlit "vz")p) [] pre=
Some(value_check(Seq call_guard unguarded_quote)))by reflexivity.
destruct(split_before_stop _ _ _ _ _ _ _ Path Cut eq_refl)as(x & Early & Rest).
destruct(operands_before _ _ _ _ _ _ M Fr Act Early eq_refl)as(Ex & Less).
pose proof(path_mapped _ _ _ _ M (cut_path_reaches _ _ _ _ _ Early))as Mx.
rewrite(path_local _ _ _ _ _ (strlit "value") Rest ltac:(vm_compute;reflexivity))in Val.
destruct(value_check_step access_mark _ _ _ _ _ _ _ _ eq_refl (proj1 Mx) Val Rest)as(y & Y & Ry & Same & _ & test & tested & vz & Flag & Info).
destruct(caller_path_seq_inv _ _ _ _ _ _ Y eq_refl)as(z & Guard & Z).
pose proof(path_mapped _ _ _ _ Mx Ry)as My.
pose proof(@read_only_sound HostMemory.HostMemory (fun _=>false)ltac:(intros f Bad;discriminate Bad)
call_guard eq_refl y z _ (proj1 My) Guard)as G.
assert(Eq:memory_globals z=memory_globals x)by exact(eq_trans G Same).
assert(Ez:active_child z ev)by(unfold active_child;rewrite(f_equal snd Eq:globals z=globals x);exact Ex).
pose proof(reached_child _ _ _ _ _ _ Ry(seq_right_run _ _ _ _ Guard))as Rz.
destruct(operands_before _ _ _ _ _ _ (path_mapped _ _ _ _ Mx Rz) Fr Ez Z eq_refl)as(Eu & I).
split;[exact Eu|split].
- unfold spendable,Qz3b9.cell_nat,gas_cell in I,Less|-*;rewrite(f_equal fst Eq:memory z=memory x)in I;lia.
- exists test,tested,vz;split;[|exact Info].
unfold has_word;rewrite(path_local _ _ _ _ _ (strlit "vz") Y ltac:(vm_compute;reflexivity));exact Flag.
Qed.
Lemma funds_access_path {F} target (x:state 64 F) body h:
caller_path access_mark target x body h ->
prefix_target (fun p=>funds_mark p ||access_mark p) [] body=Some target ->
funds_mark target=false ->
caller_path access_mark (before_mark funds_mark target) x (before_mark funds_mark body) h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target funds_mark orb]in Test.
rewrite H in Test;cbn[before_mark funds_mark];eapply after_dec;[exact H|eassumption|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(funds_mark (Seq a b))eqn:C;[injection Test as <-;congruence|].
destruct(_ && _)%bool in Test;[|discriminate].
eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(funds_mark(DecCall k sh f args q))eqn:C;[injection Test as <-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.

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

Theorem handler_value_budget start kb (site h:S) op ev rec target:
let body:=function_body(opcode_decl op) in
(op=241 \/op=242) ->frame_record ev ->caller_path funds_mark target site body h ->
state_frame h=state_frame s ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
value_price_write s bs pl rows n bo arr tx log buf address msg fence first lo h (opcode_decl op) ev rec ->
exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(call_value a b c d) /\
eval site forwarded_field=Some(ValWord gas) /\
caller_path funds_mark target site (after_reserve body) rest /\
reached body h (after_reserve body) rest /\active_child rest ev /\
spendable rest ev+w2n gas+100+value_premium(call_value a b c d)<=spendable s ev.
Proof.
intros body Kind Fr Path H Buf Arena Ms Layout Root Seed Gap St Before After Writers.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
assert(E:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 St))).
set(pre:=before_mark funds_mark body).
set(region:=paid_access_region (op=?242)(after_access body)).
assert(Cut:prefix_target (fun p=>funds_mark p ||access_mark p) [] body=Some region)
by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ Path Cut eq_refl)as(entry & Early & Rest).
pose proof(cut_path_reaches _ _ _ _ _ Early)as R.
pose proof(funds_access_path _ _ _ _ Early Cut eq_refl)as Access.
assert(Form:before_mark funds_mark region=paid_access_region (op=?242)(after_access pre))
by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in Access.
destruct(value_bound h entry op _ Kind Access)as(a & b & c & d & Val).
assert(Ready:active_child entry ev /\spendable entry ev<=spendable h ev /\
((op=?242)=false ->transfer_test entry a b c d)).
{ destruct Kind as[->| ->].
- destruct(call_prior_test h entry ev _ a b c d Mh Fr E Val Access)as(A & L & T);auto.
- destruct(operands_before _ _ _ _ _ _ Mh Fr E Access eq_refl)as(A & L).
split;[exact A|split;[exact L|discriminate]]. }
destruct Ready as(Act & Less & Prior).
destruct(seeded_value_budget s bs pl rows n bo arr tx log buf address msg fence first lo start kb entry site h op ev rec a b c d target
Kind (path_mapped _ _ _ _ Mh R) Fr Act Val Prior Rest H Buf Arena Ms Layout Root Seed Gap St Before After Writers Access)
as(gas & rest & Field & More & Visit & Er & Debit).
exists a,b,c,d,gas,rest;split.
- rewrite(path_local _ _ _ _ _ (strlit "value") Rest ltac:(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity));exact Val.
- refine(conj Field(conj More(conj(reached_trans _ _ _ _ _ _ R Visit)(conj Er _)))).
change(spendable entry ev<=spendable(state_frame h)ev)in Less;rewrite H in Less;exact(N.le_trans _ _ _ Debit Less).
Qed.
End Loss.
End Qz285f.

Module Qz2860.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz223b Qz235a Qz21c2 Qz2243 Qz2362 Qz2387 Qz21bb Qz223a Qz235c Qz223e Qz281b Qz222b Qz2238 Qz1f39 Qz2856 Qz285f Qz2858 Qz8b7 Qz1b56 Qzea Qz3 Qzf94 Qzf90 Qz1899 Qz188a Qz44f Qzde Qzfa Qzfc Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qz473 Qzf45 Qze0 Qz18 Qzdf7 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz177 Qze3 Qz5 Qz1e Qz3c3 Qz8f2 Qzf73 Qz173 Qz2070 Qz63 Qz68.
Import Qz22eb.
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

Lemma value_writers input ctxt s0 k sys lower h op ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->readable_target bs tx msg fence first s ev ->value_price_write s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(paid_sites_at s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init (proj1 Seed) Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>funds_lookup_high input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Gap)as Lookup.
assert(Ev:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(value_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec (ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

intros site f args x p ls rt val z Fns Here Visit I0 Enter Body.
assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(before_mark funds_mark(function_body f0))h q y ->
Live ev rec a y ->Qz81.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\(forall q,w2n rec<=w2n q ->memory z' q=memory y q)).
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
destruct(classic(f=strlit "is_account_alive"))as[Account|Other].
{ exact(Accounts Cls Cell site f args x p ls rt val z (or_intror Account) Here Visit I0 Enter Body ltac:(congruence)). }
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
destruct Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
split;[|intros q Q;apply High;pose proof(executing_stack_floor x ev rec (proj1(proj2 Wa)));lia].
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark funds_mark(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(price_suffix en z val (fun y=>Live ev rec a y /\(forall q,w2n rec<=w2n q ->memory y q=memory x q)) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E Dom B (Lu & Ru);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
intros i I;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_ & _ & _ & _ & Hi).
intros q Q;rewrite Hi;[exact(Ru q Q)|pose proof(executing_stack_floor s ev rec Stack);lia].
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp).
exact(conj Ly Kp).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp).
exact(conj Lz Kp).

Qed.
Theorem priced_value_budget input ctxt s0 k sys lower h op ev rec kb site target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->w2n(block_key_address bs)+64<=w2n log ->
let body:=function_body f0 in caller_path funds_mark target site body h ->
exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(call_value a b c d) /\
eval site forwarded_field=Some(ValWord gas) /\
caller_path funds_mark target site (after_reserve body) rest /\
reached body h (after_reserve body) rest /\active_child rest ev /\
spendable rest ev+w2n gas+100+value_premium(call_value a b c d)<=spendable s ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap body Path.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(value_writers input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After
Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Writers.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ms:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
exact(handler_value_budget s bs pl rows n bo arr tx log buf address msg fence first lo start kb site h op ev rec target
Op Fr Path H Buffer Arena Ms Layout Init Seed Gap Stack Before After Writers).
Qed.
End Loss.
End Qz2860.

Module Qz2861.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz235a Qz23a0 Qz23a7 Qz21c2 Qz2243 Qz2362 Qz21bb Qz2351 Qz2360 Qz21c0 Qz2240 Qz222b Qz222c Qz2238 Qz21c1 Qz1f39 Qz2856 Qz2860 Qz2e9 Qz8b7 Qz1b56 Qz1623 Qzd4 Qz3 Qz1197 Qz188a Qz44f Qz4a Qzde Qz2c8 Qze50 Qzfc Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qz473 Qz1bee Qzf21 Qzf45 Qze0 Qz18 Qz872 Qzdf7 Qze89 Qz2ac Qz239f Qz5d5 Qz31e Qz81 Qz479 Qz54 Qz55 Qze3 Qz5 Qz1e Qz8f2 Qz63 Qz68.
Import Qz22eb.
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

Lemma value_cuts input ctxt s0 k sys lower h op ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->w2n(block_key_address bs)+64<=w2n log ->
let pre:=before_mark funds_mark(function_body f0) in
forall mark target x,(mark=sender_site \/mark=paid_expand_mark) ->
caller_path mark target x pre h ->
Live ev rec (ev+n2w 112)%w x /\
(mark=paid_expand_mark ->gas_cell x ev 32=gas_cell s ev 32).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap pre mark target x0 CutMark Path0.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(value_writers s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Price.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(value_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec (ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct Layout as(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Alive).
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Inv:=fun x=>Live ev rec a x /\record_words s x rec).
assert(Step:forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
forall x p ls rt v z,reached(before_mark funds_mark(function_body f0))h site x ->
Live ev rec a x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(v,z) ->finish_or_error v ->
Live ev rec a z /\record_words x z rec /\(f<>strlit "extend_memory" ->gas_cell z ev 32=gas_cell x ev 32)).
{ intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ split;[|tauto];exact(record_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

enough(Live ev rec a z /\record_words x z rec /\gas_cell z ev 32=gas_cell x ev 32)as(J0 & J1 & J2)by exact(conj J0(conj J1(fun _=>J2))).
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply member_name_in in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Foot:Live ev rec a z /\forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ destruct(classic(f=strlit "get_account"))as[Account|Other].
- exact(Accounts Cls Cell site f args x p ls rt val z (or_introl Account) Here Visit I0 Enter Body Sender).
- exact(Price site f args x p ls rt val z ltac:(tauto) Here Visit I0 Enter Body). }
destruct Foot as(Lz & W);split;[exact Lz|split].
- intros i I;unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt ev);pose proof(record_low ev rec Gap i I);destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
- unfold gas_cell;apply W;destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Writers:forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
preserves_invocation(before_mark funds_mark(function_body f0))h Inv site f args).
{ intros site f args Name Here Sender x p ls rt v z Visit (I0 & Rx) Enter Body Good.
destruct(Step site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good)as(Lz & W & _).
exact(conj Lz(record_trans s x z rec Rx W)). }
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

pose proof(cut_path_reaches _ _ _ _ _ Path0)as At.
destruct(before_mark_state _ _ _ _ _ Path0)as(y & Exec & Eq).
destruct(paid_cut_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h y f0 None mark
Kind Mh CutMark Writers InitH Exec Logic.I)as(Iy & _).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
split.
- exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x0
Fr Gap Cls Before After (eq_sym Eq) (eq_trans(proj2 Mx)(eq_sym(proj2(mapped_preserved _ _ _ _ Exec Mh))))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte)) Iy).
- intros ->.
assert(Init32:gas_cell h ev 32=gas_cell s ev 32)by(unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s)).
unshelve epose proof(paid_length_step s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h y f0 None Kind Mh _
(conj(proj1 InitH)Init32) Exec Logic.I)as(Iz & Len).
+ intros site f args Name Here x p ls rt v z Visit (I0 & Lx) Enter Body Good.
assert(N:f<>strlit "extend_memory" /\f<>strlit "get_account" /\
(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive")).
{ destruct Name as[Name| ->];[apply member_name_in in Name;cbn in Name;destruct Name as[<-|[<-|[<-|[]]]]|];
(split;[discriminate|split;[discriminate|first[left;reflexivity|right;right;reflexivity]]]). }
destruct N as(Ne & Ng & F).
destruct(Step site f args F Here ltac:(tauto) x p ls rt v z Visit I0 Enter Body Good)as(Ly & _ & L).
exact(conj Ly(eq_trans (L Ne) Lx)).
+ unfold gas_cell;rewrite <-(f_equal fst Eq:memory y=memory x0);exact Len.
Qed.
End Loss.
End Qz2861.

Module Qz2862.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.
Import Qz3 Qz318 Qz2c8 Qz480 Qz44a Qz4f9 Qze0 Qz239f Qz81 Qz177 Qz5 Qz2070.
Open Scope N_scope.
Section Spine.
Variables (mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_sequence_spine(p:prog 64):bool:=
if mark p then match p with Seq a b=>excludes_site mark allowed a &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_sequence_spine b
|Dec _ _ _ b=>checked_sequence_spine b|DecCall _ _ f _ b=>allowed f &&checked_sequence_spine b|_=>false end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Lemma sequence_spine_path {F} p:checked_sequence_spine p=true ->forall(s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(child_code _ _ _ _ C Edge)as Cu;
cbn[checked_sequence_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.

Definition expansion_bad:=Eval vm_compute in grow_bad paid_expand_mark [] 20.
Definition expansion_clear f:=negb(member_name expansion_bad f).
Example expansion_closed:forallb(excluded_entry paid_expand_mark expansion_clear)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem expansion_path {F} op(h rest:state 64 F):
let body:=function_body(opcode_decl op) in
(op=241 \/op=242) ->code h=guest_table ->reached body h (after_reserve body)rest ->
caller_path paid_expand_mark (after_reserve body) rest body h.
Proof.
intros body Kind C R.
refine(sequence_spine_path paid_expand_mark expansion_clear expansion_closed body _ h rest _ C R _);
unfold body;destruct Kind as[->| ->];vm_compute;reflexivity.
Qed.
End Qz2862.

Module Qz2863.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz2243 Qz21bb Qz281b Qz282d Qz222b Qz2238 Qz1f39 Qz2861 Qz2862 Qz2860 Qz8b7 Qz1b56 Qzea Qz3 Qz188a Qz44f Qzfb0 Qzde Qzfa Qzfc Qz8b1 Qz480 Qz127b Qzfa1 Qz23 Qzd52 Qz281d Qz7 Qzf45 Qze0 Qz18 Qzdf7 Qz2ac Qz239f Qz5d5 Qz81 Qz54 Qz177 Qze3 Qz5 Qz1e Qz3c3 Qz8f2 Qz63.
Import Qz22eb.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Lemma funds_expansion_path {F} target (x:state 64 F) body h:
caller_path paid_expand_mark target x body h ->
prefix_target (fun p=>funds_mark p ||paid_expand_mark p) [] body=Some target ->
funds_mark target=false ->
caller_path paid_expand_mark (before_mark funds_mark target) x (before_mark funds_mark body) h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target funds_mark orb]in Test.
rewrite H in Test;cbn[before_mark funds_mark];eapply after_dec;[exact H|eassumption|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(funds_mark (Seq a b))eqn:C;[injection Test as <-;congruence|].
destruct(_ && _)%bool in Test;[|discriminate].
eapply after_seq;[exact H|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(funds_mark(DecCall k sh f args q))eqn:C;[injection Test as <-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.
Definition value_expanded body:=match after_reserve body with Seq _ rest=>rest|_=>Skip end.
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

Theorem expanded_value_budget input ctxt s0 k sys lower h op ev rec kb site target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->w2n(block_key_address bs)+64<=w2n log ->
len_aligned s ev ->let body:=function_body f0 in caller_path funds_mark target site body h ->
exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(call_value a b c d) /\
eval site forwarded_field=Some(ValWord gas) /\
caller_path funds_mark target site (value_expanded body) rest /\
reached body h (value_expanded body) rest /\active_child rest ev /\
spendable rest ev+w2n gas+100+value_premium(call_value a b c d)<=spendable s ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Path.
destruct(priced_value_budget s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb site target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Path)
as(a & b & c & d & gas & rest & Val & Field & Walk & R & Er & Budget).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
pose proof(expansion_path op h rest Op (proj1 Mh) R)as Exp.
assert(Cut:prefix_target (fun p=>funds_mark p ||paid_expand_mark p) [] body=Some(after_reserve body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(funds_expansion_path _ _ _ _ Exp Cut ltac:(unfold body,f0;destruct Op as[->| ->];reflexivity))as E.
destruct(value_cuts s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap
paid_expand_mark _ rest (or_intror eq_refl) E)as((((Wa & St & _) & _) & Bf & Ga) & L).
assert(Aligned:len_aligned rest ev)by exact(len_aligned_keep s rest ev Len (L eq_refl)).
assert(Shape:after_reserve body=Seq(discard "extend_memory"[quote_arg])(value_expanded body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h (after_reserve body)rest)in R.
change(caller_path funds_mark target site (after_reserve body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(caller_path_seq_inv _ _ _ _ _ _ Walk eq_refl)as(z & Call & Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(expansion_credit_at_call start rest z ev rec _ M0 (reached_trans _ _ _ _ _ _ Hit Rc)
Fr Gap (conj St Aligned) Bf Ga Call)as(_ & Ez & Debit).
exists a,b,c,d,gas,z;refine(conj Val(conj Field(conj Next(conj(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))(conj Ez _))))).
lia.
Qed.
End Loss.
End Qz2863.

Module Qz2864.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2823 Qz2824 Qz2820 Qz21c2 Qz2243 Qz21bb Qz222b Qz2238 Qz1f39 Qz285c Qz2863 Qz2862 Qz2857 Qz2858 Qz285e Qz2860 Qz2e9 Qz8b7 Qz1b56 Qz3 Qz188a Qz44f Qzfb0 Qzde Qzfc Qz480 Qz127b Qz23 Qzd52 Qzf45 Qze0 Qz18 Qzdf7 Qz2ac Qz239f Qz5d5 Qz81 Qz54 Qz55 Qz177 Qze3 Qz5 Qz1e Qz8f2 Qz176 Qzf9 Qz1941 Qz63.
Import Qz22eb.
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

Theorem value_view input ctxt s0 k sys lower h op ev rec kb rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->w2n(block_key_address bs)+64<=w2n log ->
len_aligned s ev ->let body:=function_body f0 in reached body h (after_reserve body) rest ->
access_view s ev rec rest.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body R.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(value_writers s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After
Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Writers.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ms:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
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
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
pose proof(value_seed s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v
Kind H Before After Buffer Arena Ms Fr Gap Stack Layout Init Seed Price)as LiveV.
assert(Check:value_prefix request_mark value_middle (after_access pre)=true)
by(unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity).
destruct(value_price_budget s bs pl rows n bo arr tx log buf address msg fence first lo h f0
ev rec _ v x _ Mh Fr Gap Stack Before After Writers (cut_path_reaches _ _ _ _ _ Price) Middle Check LiveV)as(_ & _ & Transfer).
pose proof(path_mapped _ _ _ _ Mh (cut_path_reaches _ _ _ _ _ Price))as Mv.
pose proof(path_mapped _ _ _ _ Mv (cut_path_reaches _ _ _ _ _ Middle))as Mx.
destruct(before_mark_state _ _ _ _ _ EndPath)as(y & Eval & Same).
apply(access_view_data s y rest ev rec (eq_sym Same)).
refine(access_view_keep _ x y s ev rec None _ Mx Fr Gap (Transfer s _) Eval Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
- destruct(before_mark_state _ _ _ _ _ Price)as(z & Exec & Eq).
apply(access_view_data s z v ev rec (eq_sym Eq)).
refine(access_view_keep _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
+ unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
+ refine(access_view_data s s h ev rec (f_equal (@memory_globals _) H) _).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len).
Qed.
End Loss.
End Qz2864.

Module Qz2865.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2824 Qz21bf Qz282c Qz235a Qz21c2 Qz2243 Qz21bb Qz2240 Qz2855 Qz222b Qz2238 Qz1f39 Qz23a4 Qz2861 Qz2863 Qz2856 Qz2864 Qz2860 Qz8b7 Qz1b56 Qz1623 Qz3 Qz188a Qz44f Qzfb0 Qz4a Qzde Qz8b1 Qz480 Qz127b Qzfa1 Qz23 Qzd52 Qz281d Qz7 Qzf45 Qze0 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qz177 Qze3 Qz5 Qz1e Qz8f2 Qz63 Qz68.
Import Qz22eb.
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

Theorem funds_view input ctxt s0 k sys lower h op ev rec kb site target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->w2n(block_key_address bs)+64<=w2n log ->
len_aligned s ev ->let body:=function_body f0 in caller_path funds_mark target site body h ->
access_view s ev rec site.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Path.
destruct(priced_value_budget s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb site target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Path)
as(a & b & c & d & gas & rest & Val & Field & Walk & R & Er & Budget).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
pose proof(value_view s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb rest
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len R)as View.
assert(Shape:after_reserve body=Seq(discard "extend_memory"[quote_arg])(value_expanded body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h (after_reserve body)rest)in R.
change(caller_path funds_mark target site (after_reserve body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(caller_path_seq_inv _ _ _ _ _ _ Walk eq_refl)as(z & Call & Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(expansion_view start rest z s ev rec _ M0 (reached_trans _ _ _ _ _ _ Hit Rc)
Fr Gap View Call)as(_ & Vz & _).
assert(Sh:value_expanded body=after_transfer_expansion op)by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))as At.
rewrite Sh in At,Next.
refine(view_to_funds op h z site s ev rec target Op Mh Fr Gap _ At Vz Next).
assert(Ev:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
intros node x args p ls rt val fin Visit Mark Here Enter Run (((St & Obs) & _) & L).
destruct(value_cuts s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap
sender_site _ x (or_introl eq_refl) Visit)as(Lx & _).
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(ptr:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec ptr).
{ refine(conj K(conj Unt(conj Lev _)));unfold ptr;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

destruct(value_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec ptr lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell node _ args x p ls rt val fin
(or_introl eq_refl) Here (cut_path_reaches _ _ _ _ _ Visit) Lx Enter Run (fun _=>Mark))as((((_ & Sf & _) & _) & Bf & Ga) & Keep).
refine(conj(conj(conj Sf _)(conj Bf Ga))(len_aligned_keep x fin ev L _)).
- intros q I;rewrite <- (Obs q I);apply Keep.
destruct I as([(off & Low & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
- apply Keep;rewrite frame_slot_offset by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Loss.
End Qz2865.

Module Qz2866.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23cd Qz23c5 Qz23cf Qz1bf3 Qz281b Qz281a Qzd4 Qz3 Qz712 Qz1 Qz1ca Qz188a Qzde Qz50 Qz8c Qz8b1 Qz1b26 Qz1c1b Qz1bec Qz1c29 Qz18 Qz40 Qz5c Qz1c Qz491 Qz5 Qz8f Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidReject.
Context (ev rec:word 64).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev).

Lemma clear_empty_length (x z:S):
mapped x ->executing_stack_state x ev rec ->evaluate(clear_empty,x)=(None,z) ->gas_cell z ev 32=gas_cell x ev 32.
Proof.
intros Mx Sx Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(NR:Qz8f.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(ordinary_call_exit _ _ x z None Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
apply Keep;intros i In E;apply offset_equal in E;cbn[List.In]in In;
change(dimword 64)with 18446744073709551616 in *;lia.
Qed.

Lemma reservoir_length (s t:S):
active_child s ev ->evaluate(cr_s2,s)=(None,t) ->gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros Ev E.
change(evaluate(refund_slot 72 "reservoir",s)=(None,t))in E.
destruct(refund_effect _ _ _ _ E)as(e & _ & _ & Act & _ & _ & _ & Other).
unfold active_child in Ev;rewrite Ev in Act;injection Act as <-.
apply Other;intro H;apply offset_equal in H;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.

Lemma funds_return_length (s t:S) p:
(p=cc_reject \/p=call_reject) ->mapped s ->executing_stack_state s ev rec ->
evaluate(p,s)=(None,t) ->gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck & _ & W1 & W2).
destruct(proj2 cr_shape)as(S1 & S2).
assert(Parts:exists q,p=reject_body(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|
exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q & -> & End).
unfold reject_body in Run.
destruct(seq_done _ _ _ _ Run)as(m1 & Push & Rest).
pose proof(refund_phrase_step ev rec Fr Gap cr_push s m1 1 None Ck M Q Push Logic.I)as Q1.
pose proof(mapped_preserved _ _ _ _ Push M)as M1.
destruct(normal_decl _ _ _ _ _ _ Rest)as(v & u & V & Eu & ->).
set(d:=set_var(strlit "empty")v m1)in *.
destruct(seq_done _ _ _ _ Eu)as(m2 & Rc & Stores).
pose proof(clear_empty_local ev rec Fr Gap d m2 M1 (proj1(proj1 Q1)) Rc)as Q2.
pose proof(mapped_preserved _ _ _ _ Rc M1)as M2.
destruct(seq_done _ _ _ _ Stores)as(m3 & St1 & Rest2).
rewrite S1 in St1.
pose proof(refund_store_step ev rec Fr Gap m2 m3 _ _ W1 (proj1(proj1 Q2)) St1)as Q3.
pose proof(phrase_length _ _ _ _ _ _ _ Ck M Fr Gap Q Push Logic.I)as K1.
pose proof(clear_empty_length d m2 M1 (proj1(proj1 Q1)) Rc)as K2.
change(gas_cell m2 ev 32=gas_cell m1 ev 32)in K2.
assert(K3:gas_cell m3 ev 32=gas_cell m2 ev 32).
{ destruct(stored_value _ _ _ _ St1)as(w & Vw).
change(evaluate(panLang.Store(gas_addr(strlit "ev")64)
(Op asm.Add[gas_load(strlit "ev")64;forwarded_field]),m2)=(None,m3))in St1.
change(eval m2 (Op asm.Add[gas_load(strlit "ev")64;forwarded_field])=Some w)in Vw.
destruct(addition_inputs _ _ _ _ Vw)as(reg & g & A & B & ->).
pose proof(gas_address_eval m2 _ ev 64 (proj1(proj1(proj1(proj1 Q2)))))as Addr.
apply(proj2(proj2(stored_word _ _ _ _ _ _ Addr Vw St1))).
intro H;apply offset_equal in H;change(dimword 64)with 18446744073709551616 in *;lia. }
change(gas_cell u ev 32=gas_cell s ev 32).
rewrite <-K1,<-K2,<-K3.
pose proof(proj1(proj1(proj1(proj1 Q3))))as E3.
destruct End as[->| ->].
- exact(reservoir_length m3 u E3 Rest2).
- destruct(seq_done _ _ _ _ Rest2)as(m4 & St2 & IfR).
rewrite <-(reservoir_length m3 m4 E3 St2).
rewrite S2 in St2.
pose proof(refund_store_step ev rec Fr Gap m3 m4 _ _ W2 (proj1(proj1 Q3)) St2)as Q4.
exact(optional_refund_length m4 u ev (mapped_preserved _ _ _ _ St2(mapped_preserved _ _ _ _ St1 M2))
Fr (proj1(proj1(proj1(proj1 Q4)))) IfR).
Qed.

Lemma funds_throw_length (s t:S) p ex:
(p=cc_reject \/p=call_reject) ->mapped s ->executing_stack_state s ev rec ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq cr_push q /\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];
unfold reject_body;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q & -> & Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m & Push & Rest)|(_ & Push)].
- exfalso;exact(evm_error_free_sound _(evm_safe_callee_sound 16)_ Safe m t ex(proj1(mapped_preserved _ _ _ _ Push M))Rest).
- exact(phrase_length _ _ _ _ _ _ _ (proj1 cr_checks) M Fr Gap Q Push eq_refl).
Qed.
End PaidReject.
End Qz2866.

Module Qz2867.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz18d Qze6b Qz27f9 Qz23cd Qz23c5 Qz23cf Qz281b Qzd4 Qz3 Qz712 Qz1 Qz1ca Qz188a Qzde Qz50 Qz8c Qz8b1 Qz15a3 Qz7 Qz1b26 Qz1c1b Qz1bec Qz1c29 Qz18 Qz10 Qz40 Qz5c Qz1c Qz1aec Qze93 Qz81 Qz491 Qz6ff Qz5 Qzc Qz3b9 Qz3c3 Qz8f Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidReject.
Context (ev rec:word 64).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev).

Lemma funds_push_credit (s t:S):
mapped s ->startup_stack s ev rec ->evaluate(cr_push,s)=(None,t) ->
locals t=locals s /\ spendable t ev=spendable s ev.
Proof.
intros M (Ev & Cur & Empty & Stack) Push.
set(args:=[panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(discard "stack_push" args,s)=(None,t))in Push.
destruct(source_work_total statement_steps (discard "stack_push" args) s)as(k & W).
destruct(discard_returned_grade s _ _ _ k Push W)as(vs & p & ls & sh & value & z & j & Args & Lookup & Body & _ & -> & _).
assert(Clock:clock s<>0).
{ intro Zero;unfold discard in Push;rewrite evaluate_eqn in Push;cbn[evaluate_body]in Push;rewrite Args,Lookup,Zero in Push;discriminate. }
assert(Enter:Qz81.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;auto).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
split;[reflexivity|].
exact(push_spendable (set_locals ls(dec_clock s)) z ev _ M Fr Ev Stack Width Body Logic.I).
Qed.

Lemma clear_empty_spendable (x z:S):
mapped x ->executing_stack_state x ev rec ->evaluate(clear_empty,x)=(None,z) ->locals z=locals x /\spendable z ev=spendable x ev.
Proof.
intros Mx Sx Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(NR:Qz8f.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(ordinary_call_exit _ _ x z None Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
split;[reflexivity|].
change(spendable u ev=spendable x ev).
unfold spendable,cell_nat,gas_cell.
rewrite !Keep;[reflexivity| |];intros i In E;apply offset_equal in E;
change(dimword 64)with 18446744073709551616 in *;cbn[List.In]in In;lia.
Qed.

Lemma funds_store_credit (s t:S) gas:
active_child s ev ->eval s forwarded_field=Some(ValWord gas) ->
evaluate(cr_s1,s)=(None,t) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros Ev Gas E.
change(evaluate(panLang.Store(gas_addr(strlit "ev")64)
(Op asm.Add[gas_load(strlit "ev")64;forwarded_field]),s)=(None,t))in E.
destruct(stored_value _ _ _ _ E)as(v & V).
destruct(addition_inputs _ _ _ _ V)as(reg & g & A & B & ->).
rewrite Gas in B;injection B as <-.
pose proof(gas_address_eval s _ ev 64 Ev)as Addr.
pose proof(read_cell_word _ _ _ _ Addr A)as Reg.
destruct(proj2(stored_word _ _ _ _ _ _ Addr V E))as(Total & Keep).
unfold spendable,cell_nat,gas_cell in *.
rewrite(Keep (ev+n2w 192)%w)by(intro H;apply offset_equal in H;change(dimword 64)with 18446744073709551616 in *;lia).
rewrite Total,Reg;pose proof(word_add_no_gain reg gas);lia.
Qed.

Lemma funds_reservoir_credit (s t:S):
active_child s ev ->evaluate(cr_s2,s)=(None,t) ->spendable t ev=spendable s ev.
Proof.
intros Ev E.
change(evaluate(refund_slot 72 "reservoir",s)=(None,t))in E.
destruct(refund_effect _ _ _ _ E)as(e & _ & _ & Act & _ & _ & _ & Other).
unfold active_child in Ev;rewrite Ev in Act;injection Act as <-.
unfold spendable,cell_nat,gas_cell.
rewrite Other,Other by(intro H;apply offset_equal in H;change(dimword 64)with 18446744073709551616 in *;lia).
reflexivity.
Qed.

Lemma funds_return_credit (s t:S) p gas:
eval s forwarded_field=Some(ValWord gas) ->
(p=cc_reject \/p=call_reject) ->mapped s ->executing_stack_state s ev rec ->
evaluate(p,s)=(None,t) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros Gas Kind M Q Run.
destruct cr_checks as(Ck & _ & W1 & W2).
destruct(proj2 cr_shape)as(S1 & S2).
assert(Parts:exists q,p=reject_body(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|
exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q & -> & End).
unfold reject_body in Run.
destruct(seq_done _ _ _ _ Run)as(m1 & Push & Rest).
pose proof(refund_phrase_step ev rec Fr Gap cr_push s m1 1 None Ck M Q Push Logic.I)as Q1.
pose proof(mapped_preserved _ _ _ _ Push M)as M1.
destruct(normal_decl _ _ _ _ _ _ Rest)as(v & u & V & Eu & ->).
set(d:=set_var(strlit "empty")v m1)in *.
destruct(seq_done _ _ _ _ Eu)as(m2 & Rc & Stores).
pose proof(clear_empty_local ev rec Fr Gap d m2 M1 (proj1(proj1 Q1)) Rc)as Q2.
pose proof(mapped_preserved _ _ _ _ Rc M1)as M2.
destruct(seq_done _ _ _ _ Stores)as(m3 & St1 & Rest2).
rewrite S1 in St1.
pose proof(refund_store_step ev rec Fr Gap m2 m3 _ _ W1 (proj1(proj1 Q2)) St1)as Q3.
destruct(funds_push_credit s m1 M (proj1 Q) Push)as(L1 & C1).
destruct(clear_empty_spendable d m2 M1 (proj1(proj1 Q1)) Rc)as(L2 & C2).
assert(G2:eval m2 forwarded_field=Some(ValWord gas)).
{ unfold forwarded_field in *;cbn[eval]in Gas|-*;rewrite L2;unfold d;
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L1;exact Gas. }
pose proof(funds_store_credit m2 m3 gas (proj1(proj1(proj1(proj1 Q2)))) G2 St1)as C3.
change(spendable m2 ev=spendable m1 ev)in C2.
change(spendable u ev<=spendable s ev+w2n gas).
pose proof(proj1(proj1(proj1(proj1 Q3))))as E3.
destruct End as[->| ->].
- rewrite(funds_reservoir_credit m3 u E3 Rest2);lia.
- destruct(seq_done _ _ _ _ Rest2)as(m4 & St2 & IfR).
pose proof(funds_reservoir_credit m3 m4 E3 St2)as C4.
rewrite S2 in St2.
pose proof(refund_store_step ev rec Fr Gap m3 m4 _ _ W2 (proj1(proj1 Q3)) St2)as Q4.
pose proof(conditional_refund_meter m4 u ev (mapped_preserved _ _ _ _ St2(mapped_preserved _ _ _ _ St1 M2))
Fr (proj1(proj1(proj1(proj1 Q4)))) IfR)as C5;lia.
Qed.

Lemma funds_throw_credit (s t:S) p ex:
(p=cc_reject \/p=call_reject) ->mapped s ->executing_stack_state s ev rec ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->spendable t ev=spendable s ev.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq cr_push q /\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];
unfold reject_body;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q & -> & Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m & Push & Rest)|(_ & Push)].
- exfalso;exact(evm_error_free_sound _(evm_safe_callee_sound 16)_ Safe m t ex(proj1(mapped_preserved _ _ _ _ Push M))Rest).
- destruct(proj1 Q)as(Ev & Cur & Empty & Stack).
set(args:=[panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
destruct(discarded_push_throws s t args ev ex M Fr Ev (placed_height_bounds _ _ Stack) Push)as(_ & _ & Data).
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
Qed.
End PaidReject.
End Qz2867.

Module Qz2868.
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
Import Qz2824 Qz27e2 Qz27e1 Qz23cf Qz1bf3 Qz281b Qz281a Qz2866 Qz2867 Qze68 Qz189e Qzfb0 Qzde Qz1b4b Qz1c1b Qz1bec Qz18 Qz1aee Qze6a Qz54 Qz5 Qz3c3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem funds_rejected_return (a site post fin y:S) ev rec p gas value:
(p=cc_reject \/p=call_reject) ->mapped site ->frame_record ev ->w2n rec+104<=w2n ev ->
access_view a ev rec site ->eval site forwarded_field=Some(ValWord gas) ->
spendable site ev+w2n gas<=spendable a ev ->
evaluate(p,site)=(None,post) ->
evaluate(Qz1b4b.after_started,post)=(Some(panSem.Return value),fin) ->
state_frame y=state_frame fin ->launch_result a y ev rec.
Proof.
intros Kind M Fr Gap (((St & Obs) & _) & Len) Gas Budget Run Tail Fy.
pose proof(mapped_preserved _ _ _ _ Run M)as Mp.
destruct(proj1(paid_reject_return ev rec Fr Gap site post p Kind M St Run))as(Live & Watch).
assert(B:bank_words a post ev rec).
{ split;[exact Live|intros addr In;rewrite(Watch addr In);exact(Obs addr In)]. }
destruct(started_bank_keep post fin a ev rec _ Mp Fr Gap B Tail Logic.I)as(((E & R & _) & _) & W).
change(launch_result a (state_frame y) ev rec);rewrite Fy.
split;[exact W|split].
- refine(len_aligned_keep post fin ev _ (phrase_length _ _ _ _ _ _ _ started_tail_checked Mp Fr Gap (proj1 B) Tail Logic.I)).
exact(len_aligned_keep site post ev Len (funds_return_length ev rec Fr Gap site post p Kind M St Run)).
- left;refine(conj E(conj R _)).
assert(Static:checked_effects(effect_function neutral_stack_call 1)Qz1b4b.after_started=true)by reflexivity.
pose proof(proj2(neutral_stack_phrase _ _ _ ev rec _ _ Static Mp Fr (proj1(proj1 B)) Tail Logic.I))as Same.
change(spendable fin ev<=spendable a ev);rewrite Same.
exact(N.le_trans _ _ _ (funds_return_credit ev rec Fr Gap site post p gas Gas Kind M St Run) Budget).
Qed.

Theorem funds_rejected_throw (a site y:S) ev rec p ex:
(p=cc_reject \/p=call_reject) ->mapped site ->frame_record ev ->w2n rec+104<=w2n ev ->
access_view a ev rec site ->spendable site ev<=spendable a ev ->
evaluate(p,site)=(Some(Exception(strlit "EvmErr")ex),y) ->launch_fault a y ev rec.
Proof.
intros Kind M Fr Gap (((St & Obs) & _) & Len) Budget Run.
destruct(proj1(paid_reject_throw ev rec Fr Gap site y p ex Kind M St Run))as(((E & R & Emp & _) & _) & Watch).
refine(conj E(conj R(conj Emp(conj _(conj _ _))))).
- intros addr In;rewrite(Watch addr In);exact(Obs addr In).
- exact(len_aligned_keep site y ev Len (funds_throw_length ev rec Fr Gap site y p ex Kind M St Run)).
- rewrite(funds_throw_credit ev rec Fr site y p ex Kind M St Run);exact Budget.
Qed.
End Qz2868.

Module Qz2869.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2824 Qz27e2 Qz27e1 Qz281b Qz2868 Qz1b56 Qz3 Qzde Qz1b4b Qz1b26 Qz1c1b Qz1bec Qz1bed Qze0 Qz18 Qze89 Qz2c Qz81 Qz5 Qz3c3 Qzf0.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition value_exit (a y:S) ev rec (r:option(result 64)):Prop:=
match r with
| Some(panSem.Return _) =>launch_result a y ev rec
| Some(Exception _ _) =>launch_fault a y ev rec
| _ =>False end.

Theorem value_decision (a h u last:S) f target r ev rec gas:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->
prefix_target funds_mark [] (function_body f)=Some target ->
mapped u ->frame_record ev ->w2n rec+104<=w2n ev ->access_view a ev rec u ->
eval u forwarded_field=Some(ValWord gas) ->spendable u ev+w2n gas<=spendable a ev ->
reached(function_body f)h target u ->evaluate(target,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
value_exit a last ev rec r \/
exists pay,(pay=cc_pay \/pay=call_pay) /\ reached(function_body f)h pay u /\
((exists v m,r=Some(panSem.Return v) /\evaluate(pay,u)=(None,m) /\evaluate(after_started,m)=(r,last)) \/
(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(pay,u)=(r,last))).
Proof.
intros Kind Cut Mu Fr Gap View Gas Budget Site Run Flow.
assert(Parts:exists reject pay,(reject=cc_reject \/reject=call_reject) /\
(pay=cc_pay \/pay=call_pay) /\target=Seq(If check_funds reject pay)after_started /\
falls_through(If check_funds reject pay)=true).
{ destruct Kind as[->| ->].
- destruct call_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
exists call_reject,call_pay;rewrite call_tail_shape in Sh;auto.
- destruct cc_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
exists cc_reject,cc_pay;rewrite cc_tail_shape in Sh;auto. }
destruct Parts as(reject & pay & Reject & Pay & -> & FT).
set(test:=If check_funds reject pay)in *.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
destruct(seq_split _ _ _ _ _ Run)as[(m & Test & Tail)|(_ & Test)].
- destruct Flow as[(v & ->)|(ex & ->)].
2:{ exfalso;refine(evm_free_sound (after_started,_) _ (eq_refl:evm_free evm_quiet_fn after_started=true) _ _ Tail ex eq_refl).
exact(proj1(mapped_preserved _ _ _ _ Test Mu)). }
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ left;exact(funds_rejected_return a u m last last ev rec reject gas v Reject Mu Fr Gap View Gas Budget Test Tail eq_refl).
+ right;exists pay;split;[exact Pay|split;[exact Reach|left;exists v,m;auto]].
- pose proof(falls_through_sound test FT u last r Test)as Fall.
destruct Flow as[(v & ->)|(ex & ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ left;exact(funds_rejected_throw a u last ev rec reject ex Reject Mu Fr Gap View ltac:(lia) Test).
+ right;exists pay;split;[exact Pay|split;[exact Reach|right;exists ex;auto]].
Qed.
End Qz2869.

Module Qz286a.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.

Import Qz4f5 Qz223b Qz23a5 Qz2240 Qz23a4 Qz2e9 Qz15ea Qz1b56 Qzd4 Qz3 Qzde Qz50 Qz8c Qz8b1 Qz480 Qze0 Qz31e Qz81 Qzf7 Qze3 Qz5 Qz3b9 Qz3c3 Qz68.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

Lemma reservoir_spendable {F} target (u next:state 64 F) q ev (rec:word 64):
frame_record ev ->w2n rec+104<=w2n ev ->active_child next ev ->
caller_path funds_mark target u
(Dec(strlit "reservoir")One(gas_load(strlit "ev")72)(Seq reservoir_zero q))next ->
exists x,reached (Dec(strlit "reservoir")One(gas_load(strlit "ev")72)(Seq reservoir_zero q))next q x /\
caller_path funds_mark target u q x /\spendable x ev=spendable next ev.
Proof.
intros Fr Gap Ev Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _ (Seq _ _) _ |- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(reservoir_zero,?st)=(None,?last) |- _=>
exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];
destruct(stored_word _ _ _ _ _ _ (gas_address_eval st _ ev 72 Ev)
(eq_refl:eval st (panLang.Const(n2w 0))=Some(ValWord(n2w 0))) E)as(_ & _ & Keep);
unfold spendable,cell_nat,gas_cell;rewrite !Keep by(intro Bad;apply offset_equal in Bad;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity
end.
Qed.

Definition sender_spendable_frame {F} op(h:state 64 F) ev:Prop:=
forall site x args b ls rt val z,
caller_path sender_site site x(funds_setup op)h ->sender_site site=true ->
calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
spendable z ev=spendable x ev.

Lemma spendable_to_funds {F} op(h next u:state 64 F) ev (rec:word 64) target:
(op=241 \/op=242) ->code h=guest_table ->frame_record ev ->w2n rec+104<=w2n ev ->
sender_spendable_frame op h ev ->
reached(function_body(opcode_decl op))h(after_transfer_expansion op)next ->
active_child next ev ->caller_path funds_mark target u (after_transfer_expansion op)next ->
spendable u ev=spendable next ev.
Proof.
intros Op C Fr Gap Keep R Ev Path.
destruct(sender_layout op Op)as(Layout & Bind & Pure & Check & First).
rewrite Layout in R,Path.
destruct(reservoir_spendable _ _ _ _ _ _ Fr Gap Ev Path)as(x & Site & Tail & Len).
pose proof(reached_trans _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(sender_cut_path _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(sender_head _ _ _ _ _ Tail)as(b & ls & rt & val & z & Entry & Run & After).
pose proof(Keep _ x (sender_args op) b ls rt val z Cut eq_refl (conj eq_refl eq_refl) Entry Run)as Same.
destruct(before_mark_state _ _ _ _ _ After)as(y & Eval & Data).
assert(Cz:code z=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(reached_code _ _ _ _ At)C)).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Pure (set_var(strlit "sender")val(set_locals(locals x)z)) y _ Cz Eval)as Back.
rewrite <-Len,<-Same;unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst (eq_trans(eq_sym Data) Back):memory u=memory z).
Qed.
End Qz286a.

Module Qz286b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz235a Qz21c2 Qz2243 Qz21bb Qz281b Qz2240 Qz222b Qz2238 Qz1f39 Qz23a4 Qz2861 Qz2863 Qz2856 Qz286a Qz8b7 Qz1b56 Qzea Qz1623 Qzd4 Qz3 Qz188a Qz44f Qzfb0 Qz4a Qzde Qzfa Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qzf45 Qze0 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz3b9 Qz3c3 Qz8f2 Qz63 Qz68.
Import Qz22eb.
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

Theorem funds_value_budget input ctxt s0 k sys lower h op ev rec kb site target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->w2n(block_key_address bs)+64<=w2n log ->
len_aligned s ev ->let body:=function_body f0 in caller_path funds_mark target site body h ->
exists a b c d gas,FLOOKUP(locals site)(strlit "value")=Some(call_value a b c d) /\
eval site forwarded_field=Some(ValWord gas) /\
spendable site ev+w2n gas+100+value_premium(call_value a b c d)<=spendable s ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Path.
destruct(expanded_value_budget s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb site target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Path)
as(a & b & c & d & gas & rest & Val & Field & Walk & R & Er & Budget).
exists a,b,c,d,gas;split;[exact Val|split;[exact Field|]].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ev:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Shape:value_expanded (function_body(opcode_decl op))=after_transfer_expansion op)
by(destruct Op as[->| ->];reflexivity).
unfold f0 in Walk,R;rewrite Shape in Walk,R.
enough(sender_spendable_frame op h ev)as W by
(rewrite(spendable_to_funds op h rest site ev rec target Op (proj1 Mh) Fr Gap W R Er Walk);exact Budget).
intros node x args p ls rt val z Visit Mark Here Enter Call.
destruct(value_cuts s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap
sender_site _ x (or_introl eq_refl) Visit)as(Lx & _).
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(ptr:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec ptr).
{ refine(conj K(conj Unt(conj Lev _)));unfold ptr;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

destruct(value_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec ptr lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell node _ args x p ls rt val z
(or_introl eq_refl) Here (cut_path_reaches _ _ _ _ _ Visit) Lx Enter Call (fun _=>Mark))as(_ & Keep).
unfold spendable,Qz3b9.cell_nat,gas_cell.
destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite !Keep by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.
End Loss.
End Qz286b.

Module Qz286c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import ListNotations.
Import Qzd4 Qz4f5 Qz1f3c Qz281b Qz2e9 Qz1cd Qzd7f Qz3 Qz1 Qz1b58 Qzfc Qz1c1b Qz1bec Qz1bed Qze0 Qze89 Qz81 Qz54 Qz55 Qz491 Qzf7 Qz5 Qz101f Qz1b4c Qz1d8d.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst function_body.

Lemma paid_gas_run {F} gas pay root(start u m:state 64 F):
eval u forwarded_field=Some(ValWord gas) ->(pay=cc_pay \/ pay=call_pay) ->code u=guest_table ->reached root start pay u ->evaluate(pay,u)=(None,m) ->
exists en flag mid,reached root start(function_body guestFn_generic_call)en /\memory_globals en=memory_globals u /\
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\state_frame m=state_frame mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\paid_addresses u en /\has_word en(strlit "gas")gas.
Proof.
intros Gas Pay C R Run.
assert(Sh:pay_shape pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1 & E2 & E3 & E4 & E5).
rewrite E1 in R,Run;destruct(sat_bind_keys _ _ _ _ _ _ _ _ C R Run)as(e1 & l1 & R1 & M1 & C1 & Run1 & -> & Slots1).
rewrite E2 in R1,Run1;destruct(sat_bind_keys _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2 & l2 & R2 & M2 & C2 & Run2 & -> & Slots2).
rewrite E3 in R2,Run2;destruct(sat_bind_keys _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3 & l3 & R3 & M3 & C3 & Run3 & -> & Slots3).
rewrite E4 in R3,Run3;destruct(sat_bind_keys _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4 & l4 & R4 & M4 & C4 & Run4 & -> & Slots4).
rewrite E5 in R4,Run4.
destruct(acall_none _ _ _ e4 l4 Run4)as(b & ls & rt & flag & mid & Entry & Body & ->).
pose proof Entry as(vs & _ & Look & _);rewrite C4 in Look;apply generic_body_lookup in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(memory_globals e4=memory_globals u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ split.
1:{ pose proof Entry as(vs' & Eval & L & _);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in *.
assert(A3:List.nth_error args 3=Some from_target \/List.nth_error args 3=Some to_target)
by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(generic_address_actuals _ _ _ _ _ _ A3 A4 Eval L)as(sender & recipient & From & To & LocalTo & Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold has_word in LocalTo;rewrite Slots4,Slots3,Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold gas_cell;rewrite <-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold has_word;rewrite Slots4,Slots3,Slots2,Slots1 by discriminate;exact Mm. }
pose proof Entry as(vs' & Eval & L & _);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in *.
assert(A0:List.nth_error args 0=Some forwarded_field)
by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(generic_forwarded_actual _ _ _ _ _ _ A0 Eval L)as(g & Amount & LocalGas).
unfold forwarded_field in Gas,Amount;cbn[eval]in Gas,Amount.
rewrite Slots4,Slots3,Slots2,Slots1 in Amount by discriminate.
rewrite Gas in Amount;injection Amount as <-;exact LocalGas. }
rewrite !leave_local_key by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.

Lemma paid_gas_throw {F} gas pay root(start u m:state 64 F) err:
eval u forwarded_field=Some(ValWord gas) ->(pay=cc_pay \/pay=call_pay) ->
code u=guest_table ->reached root start pay u ->evaluate(pay,u)=(Some(Exception evm_tag err),m) ->
exists en mid,reached root start(function_body guestFn_generic_call)en /\memory_globals en=memory_globals u /\
evaluate(function_body guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\state_frame m=state_frame mid /\
has_word en(strlit "gas")gas.
Proof.
intros Gas Kind C R Run.
assert(Cut:prefix_target gen_mark [] pay=Some(dc_q(dc_q(dc_q(dc_q pay)))) /\
evm_error_free(evm_safe_callee 16)(before_mark gen_mark pay)=true /\
arithmetic_read_only(arithmetic_reader 5)(before_mark gen_mark pay)=true)
by(destruct Kind as[->| ->];[exact cc_pay_cut|exact call_pay_cut]).
destruct Cut as(CutG & Safe & RO).
assert(Sh:pay_shape pay)by(destruct Kind as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(_ & _ & _ & _ & E5).
destruct(throwing_prefix_path _ _ _ CutG _ _ _ _ _ _ R Run)as[Early|(v & last & Path & Site & Bind)].
{ exfalso;exact(evm_error_free_sound _(evm_safe_callee_sound 16)(before_mark gen_mark pay)Safe u m err C Early). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 5)_ RO u pre None C Exec)as Keep.
rewrite E5 in Bind,Site.
destruct(acall_exn _ _ _ v last _ _ Bind)as(b & ls & rt & zz & Entry & Body & SF).
assert(Cv:code v=guest_table)by(rewrite(reached_code _ _ _ _ Site),<-(reached_code _ _ _ _ R);exact C).
pose proof Entry as(vs & Eval & Look & _);rewrite Cv in Look.
assert(A0:List.nth_error (call_args(dc_q(dc_q(dc_q(dc_q pay))))) 0=Some forwarded_field)
by(destruct Kind as[->| ->];reflexivity).
destruct(generic_forwarded_actual _ _ _ _ _ _ A0 Eval Look)as(g & Amount & LocalGas).
assert(Keys:prefix_target gen_mark [strlit "mcg"] pay=Some(dc_q(dc_q(dc_q(dc_q pay)))))
by(destruct Kind as[->| ->];reflexivity).
pose proof(checked_path_slots _ _ _ _ _ _ Path Keys (strlit "mcg") (or_introl eq_refl))as Slot.
unfold forwarded_field in Gas,Amount;cbn[eval]in Gas,Amount.
rewrite Slot,Gas in Amount;injection Amount as <-.
apply generic_body_lookup in Look;subst b.
exists(set_locals ls(dec_clock v)),zz;split;[exact(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(memory_globals v=memory_globals u);rewrite<-Data;exact Keep|split;[exact Body|rewrite Exit;exact(conj SF LocalGas)]].
Qed.
End Qz286c.

Module Qz286d.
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
Import Qz2824 Qz27e2 Qz281b Qz281a Qz2833 Qz286c Qz2869 Qz1b56 Qzd4 Qz3 Qz1 Qzfb0 Qzde Qz1b4b Qz1bee Qze0 Qz18 Qz2c Qz2ac Qz81 Qz54 Qz55 Qz5 Qz3b9 Qz3c3 Qz86c.
Import Qz1f3c.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma funds_view_transfer (a u en:S) ev rec (gas:word 64):
memory_globals en=memory_globals u ->access_view a ev rec u ->
spendable u ev+w2n gas<=spendable a ev ->
access_view a ev rec en /\spendable en ev+w2n gas<=spendable a ev.
Proof.
intros D (B & L) Budget.
pose proof(f_equal fst D:memory en=memory u)as Mem.
split;[split;[exact(rjbL_data a u en ev rec D B)|apply(len_aligned_keep u en ev L);now rewrite Mem]|].
unfold spendable,cell_nat,gas_cell;rewrite Mem;exact Budget.
Qed.

Theorem value_suffix (a h u last:S) f target r ev rec (gas:word 64):
(f=guestFn_op_call \/f=guestFn_op_callcode) ->
prefix_target funds_mark [] (function_body f)=Some target ->
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->access_view a ev rec u ->
eval u forwarded_field=Some(ValWord gas) ->spendable u ev+w2n gas<=spendable a ev ->
reached(function_body f)h target u ->evaluate(target,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
value_exit a last ev rec r \/
exists en mid,reached(function_body f)h begin_generic en /\memory_globals en=memory_globals u /\
paid_addresses u en /\has_word en(strlit "gas")gas /\access_view a ev rec en /\
spendable en ev+w2n gas<=spendable a ev /\
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
state_frame last=state_frame mid /\(exists v,r=Some(panSem.Return v)).
Proof.
intros Kind Cut M Fr Gap View Gas Budget Site Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(value_decision a h u last f target r ev rec gas Kind Cut Mu Fr Gap View Gas Budget Site Run Flow)
as[Done|(pay & Pay & R & [(v & post & -> & Exec & Tail)|(ex & -> & Exec)])].
- now left.
- destruct(paid_gas_run gas pay _ h u post Gas Pay (proj1 Mu) R Exec)
as(en & flag & mid & Reach & Data & Body & Frame & Started & Addr & Amount).
destruct(funds_view_transfer a u en ev rec gas Data View Budget)as(V & B).
destruct(classic(flag=ValWord(n2w 1)))as[->|Reject].
+ right;pose proof(Qz1b4b.started_skip _ _ _ (Started:has_word post(strlit "started")(n2w 1)) Tail)as ->.
exists en,mid;exact(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj B(conj Body(conj Frame(ex_intro _ v eq_refl))))))))).
+ left;destruct V as(((Stack & Obs) & _) & Len).
exact(rejected_launch_result a en mid post last last ev rec flag gas v
(path_mapped _ _ _ _ M Reach) Fr Gap Stack Amount Obs Len B Body Reject Frame
(mapped_preserved _ _ _ _ Exec Mu) Tail eq_refl).
- left;destruct(paid_gas_throw gas pay _ h u last ex Gas Pay (proj1 Mu) R Exec)
as(en & mid & Reach & Data & Body & Frame & Amount).
destruct(funds_view_transfer a u en ev rec gas Data View Budget)as((((Stack & Obs) & _ & Ga) & Len) & B).
change(launch_fault a (state_frame last) ev rec);rewrite Frame.
exact(thrown_generic_result a en mid ev rec ex gas (path_mapped _ _ _ _ M Reach) Ga Fr Gap Stack Amount Obs Len B Body).
Qed.
End Qz286d.

Module Qz286e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2824 Qz2865 Qz27e2 Qz27e1 Qz21c2 Qz2243 Qz21bb Qz281b Qz222b Qz2238 Qz1f39 Qz2869 Qz286b Qz286d Qz8b7 Qz1b56 Qzea Qzd7f Qzd4 Qz3 Qz1 Qz188a Qz44f Qzfb0 Qzde Qzfa Qzfc Qz480 Qz127b Qz23 Qzd52 Qz1c1b Qz1bec Qz1bed Qzf45 Qze0 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qz3b9 Qz3c3 Qz8f2 Qz86c Qz1b4c Qz63.
Import Qz1f3c.
Import Qz22eb.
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

Theorem value_cases input ctxt s0 k sys lower h op ev rec kb t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->w2n(block_key_address bs)+64<=w2n log ->
len_aligned s ev -> let body:=function_body f0 in
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
value_exit s t ev rec r \/
(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\
evaluate(before_mark funds_mark body,h)=(r,t)) \/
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
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Run Flow.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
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
destruct Split as[Early|(u & last & Path & Site & Bind)];[right;now left|].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(funds_value_budget s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb u target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Path)
as(a & b & c & d & gas & Val & Field & Budget).
pose proof(funds_view s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb u target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Path)as View.
destruct(value_suffix s h u last f0 target r ev rec gas Kind Cut Mh Fr Gap View Field ltac:(lia) Site Bind Flow)
as[Done|(en & mid & Reach & Data & Addr & Amount & V & _ & Gen & Frame & Ret)].
- left;destruct Flow as[(v & ->)|(ex & ->)].
+ change(launch_result s (state_frame t) ev rec);rewrite Exit;exact Done.
+ change(launch_fault s (state_frame t) ev rec);rewrite Exit;exact Done.
- right;right;exists u,target,a,b,c,d,gas,en,mid.
refine(conj Path(conj Val(conj Field(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj _(conj Gen(conj (eq_trans Exit Frame) Ret))))))))))).
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Data:memory en=memory u);exact Budget.
Qed.
End Loss.
End Qz286e.

Module Qz286f.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2857 Qz2858 Qz1b56 Qz3 Qz2c8 Qzfc Qz872 Qze89 Qz176.
Open Scope N_scope.

Definition value_names f:=value_middle f ||setup_reader f.
Lemma value_fault_check f0:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
value_prefix(evm_free evm_quiet_fn)value_names (after_access(before_mark funds_mark(function_body f0)))=true.
Proof. intros [->| ->];vm_compute;reflexivity. Qed.

Lemma value_quiet f:value_names f=true ->f<>strlit "charge_gas" ->f<>strlit "charge_state_gas" ->evm_quiet_fn f=true.
Proof.
intros N Diff State;unfold value_names in N;apply Bool.orb_true_iff in N as[N|N].
- apply List.existsb_exists in N as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try contradiction;vm_compute;reflexivity.
- unfold setup_reader in N;apply member_name_in in N.
assert(C:List.forallb evm_quiet_fn setup_readers=true)by(vm_compute;reflexivity).
exact(proj1(List.forallb_forall _ _) C f N).
Qed.
End Qz286f.

Module Qz2870.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2825 Qz2857 Qze89 Qze1 Qz31e Qz81 Qz54 Qz5.
Open Scope N_scope.

Section FaultPath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,state_frame y=state_frame x ->P x ->P y.
Context (root:prog 64)(start:state 64 F)(allow:mlstring->bool).
Hypothesis Normal:forall f,allow f=true ->price_call_at P root start f.
Hypothesis Fault:forall f,allow f=true ->forall site s args p ls rt t v,
calls_here site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->
evaluate(p,set_locals ls (dec_clock s))=(Some(Exception evm_tag v),t) ->P t.
Local Opaque evaluate guest_table.
Lemma straight_value_fault p:value_straight allow p=true ->forall s t err,reached root start p s ->
evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;cbn [value_straight];try discriminate 1.
- intros _ s t err R E;rewrite evaluate_eqn in E;discriminate E.
- destruct v;try discriminate 1.
intros _ s t err R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(is_valid_value _ _ _ _)in E;discriminate E.
- intros H s t err R E Ps;apply Bool.andb_true_iff in H as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s)) as [[r|] u] eqn:Run.
+ injection E as -> ->;exact(IHp1 A _ _ _ (reached_child _ _ _ _ _ _ R(seq_left_run _ _ _)) Run Ps).
+ exact(IHp2 B _ _ _ (reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run)) E
(value_straight_sound P Data root start allow Normal p1 A s u(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps)).
- intros H s t err R E;apply Bool.andb_true_iff in H as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval s e) as [[[w]| | ]|] eqn:Guard;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ R (branch_run _ _ _ _ _ Guard)) as At.
destruct(negb _) eqn:Take;[exact(IHp1 A _ _ _ At E)|exact(IHp2 B _ _ _ At E)].
- destruct o as [[[dst|] [h|]]|];try discriminate 1.
intros H s t err R E Ps;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate E];destruct(lookup_code _ _ _) as [[body [ls rt]]|] eqn:Look;[|discriminate E].
destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[r|] u] eqn:Run;[destruct r|];try discriminate E.
+ destruct(negb _)in E;discriminate E.
+ injection E as -> -> <-.
assert(Enter:entry_call s m l body ls rt) by (exists vs;auto).
refine(Data u _ _ _);[reflexivity|];refine(Fault m H _ s l body ls rt u err _ R Ps Enter Run);split;reflexivity.
- intros Q st t err Reach E Ps;apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ injection E as -> -> <-;refine(Data z _ _ _);[reflexivity|];refine(Fault m0 A _ st l b ls rt z err _ Reach Ps Called Call);split;reflexivity. }
destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
refine(Data endst _ _ _);[reflexivity|];apply(IHp B _ _ _ R Tail).
refine(Data z _ _ _);[reflexivity|];refine(Normal m0 A _ st l b ls rt z _ _ Reach Ps Called Call);split;reflexivity.
Qed.

Hypothesis Code:code start=guest_table.
Lemma prefix_value_fault (mark:prog 64->bool) (Stop:forall p,mark p=true ->evm_free evm_quiet_fn p=true)
p:value_prefix mark allow p=true ->forall s t err,reached root start p s ->
evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;intros Q st t err Reach E Ps;cbn [value_prefix] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[match type of Reach with reached _ _ ?q _=>exfalso;exact(evm_free_sound (q,st) (path_code _ _ Code _ _ Reach) (Stop q Mark) _ _ E err eq_refl) end];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
refine(Data z _ _ _);[reflexivity|];exact(IHp Q _ _ _ (reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ _ _ V Shape)) Tail (Data st (set_var _ _ st) eq_refl Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:Left.
+ injection E as -> ->;exact(straight_value_fault _ A _ _ _ (reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _)) Left Ps).
+ exact(IHp2 B _ _ _ (reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ Left)) E
(value_straight_sound P Data root start allow Normal p1 A st z(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ injection E as -> -> <-;refine(Data z _ _ _);[reflexivity|];refine(Fault m0 A _ st l b ls rt z err _ Reach Ps Called Call);split;reflexivity. }
destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
refine(Data endst _ _ _);[reflexivity|];apply(IHp B _ _ _ R Tail).
refine(Data z _ _ _);[reflexivity|];refine(Normal m0 A _ st l b ls rt z _ _ Reach Ps Called Call);split;reflexivity.
Qed.
End FaultPath.
End Qz2870.

Module Qz2871.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz4f5 Qz2824 Qz21bf Qz2227 Qz235a Qz1bf4 Qz21c2 Qz2243 Qz2362 Qz21bb Qz21c0 Qz2821 Qz222b Qz2238 Qz21c1 Qz2226 Qz24c2 Qz286f Qz2870 Qz2857 Qz2858 Qzfd3 Qz8b7 Qz1b56 Qz1af7 Qzd4 Qz3 Qz188a Qzfb0 Qz4a Qzde Qz2c8 Qzfc Qz11ff Qzd52 Qz473 Qz1c19 Qz1b51 Qz1c29 Qzf21 Qz1b27 Qz18 Qz872 Qze89 Qz2ac Qz47a Qz498 Qze1 Qz81 Qz55 Qz5 Qz3b9 Qz3c3 Qz49a Qz173 Qz68.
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

Lemma value_fault_budget h f0 ev rec err x u p:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
value_price_write s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->
reached(before_mark funds_mark(function_body f0))h p x ->
evaluate(p,x)=(Some(Exception evm_tag err),u) ->value_prefix (evm_free evm_quiet_fn) value_names p=true ->
Live ev rec (ev+n2w 112)%w x ->
Live ev rec (ev+n2w 112)%w u /\spendable u ev<=spendable x ev /\
(forall o,access_view o ev rec x ->access_view o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path (R & C);split.
- intros L Input;exact(refund_rows x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(refund_cache x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,setup_plain x0 z ev ->(Links ev x0 /\Tables x0 /\target_cells s x0 ev msg) ->(Links ev z /\Tables z /\target_cells s z ev msg)).
{ intros x0 z (Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(target_trans s x0 z ev msg Saved(target_plain x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G) Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

set(I:=fun y=>Live ev rec a y /\spendable y ev<=spendable x ev /\
(forall o,access_view o ev rec x ->access_view o ev rec y)).

assert(Transfer:forall y z,memory_globals z=memory_globals y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z).
{ intros y z E Dom Byte (Ly & Y & V);split.
- exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After E Dom Byte Ly).
- split;[|intros o View;exact(access_view_data o y z ev rec E(V o View))].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst E:memory z=memory y);exact Y. }
refine(prefix_value_fault I _ _ _ value_names _ _ (proj1 M) (evm_free evm_quiet_fn) (fun _ A=>A) p Check x u err Visit Walk
(conj Seed (conj (N.le_refl _) (fun _ A=>A)))).
- intros y z E;exact(Transfer y z (f_equal (@memory_globals _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)).
- intros f Name site y args b ls rt z val Here At (Iy & Y & V) Enter Body.
unfold value_names in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
2:{ assert(Ar:Qz4f5.arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At(conj Iy(conj Y V))Enter Body Logic.I). }
unfold value_middle in Name;apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+ pose proof Iy as(((_ & Sx & _) & Px) & Bf & Ga).
assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
split.
* split.
-- exact(setup_stack s bs tx msg fence first ev rec a Fr Gap Cls
(fun w=>Links ev w /\Tables w /\target_cells s w ev msg) Move _ h site _ args M (or_introl eq_refl) Here y b ls rt _ z At (proj1 Iy) Enter Body Good).
-- exact(proj2(buffer_arenas_stack_invocation _ h ev rec M Fr site _ args (or_intror(or_introl eq_refl)) Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
* split.
2:{ intros o View;destruct(V o View)as((Bank & _) & Len).
split.
- split;[exact(banked_stack_invocation _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(buffer_arenas_stack_invocation _ h ev rec M Fr site _ args (or_intror(or_introl eq_refl)) Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(aligned_writer _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At (conj Sx Len) Enter Body Good)). }
pose proof (charge_credit_call ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At (site_child _ _ _ _ _ _ _ Here Enter)) Body)as Down.
exact(N.le_trans _ _ _ (proj2(Down (proj1(proj1 Sx))))Y).
+ destruct(classic(g=strlit "charge_state_gas"))as[->|Nonstate].
2:{ destruct(Writers site g args y b ls rt val z ltac:(intuition congruence) Here At Iy Enter Body)as(Lz & Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z (ev+n2w i)%w=memory y (ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite frame_slot_offset;[lia|].
destruct Fr as(_ & Room & _);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,cell_nat,gas_cell;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_ & Obs) & _) & Len).
split;[|exact(len_aligned_keep y z ev Len (High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i & Small & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia. }
assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ M At)as My.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Iy))))))as Ev.
split.
* exact(setup_state_charge s bs tx msg fence first ev rec a Fr Gap Hand
(fun w=>Links ev w /\Tables w /\target_cells s w ev msg) Move _ h site args M Here y b ls rt _ z At Iy Enter Body Good).
* split.
-- exact(N.le_trans _ _ _ (state_fee_meter y z ev _ args b ls rt _ My Fr Ev (or_intror eq_refl) Enter Body Good) Y).
-- intros o View;destruct(V o View)as(Rj & Len);split.
++ exact(charge_inv_light _ h o ev rec site args M Fr Gap Here y b ls rt _ z At Rj Enter Body Good).
++ refine(len_aligned_keep y z ev Len _).
destruct Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 My)Qz1c19.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K' & Fw).
unfold gas_cell;apply(slot3_body_keep (set_locals ls(dec_clock y)) z ev _ _ _ (proj1 My) Ev A K' Fw charge_cw Body).
intros j J Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia.
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(path_code _ _ (proj1 M) _ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+ assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Transfer y z (charge_exception_unchanged (set_locals ls(dec_clock y)) z _ _ Cy Body) D B Iy).
+ destruct(classic(f=strlit "charge_state_gas"))as[->|OtherState].
* pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ Cy Enter Qz1c19.charge_lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Transfer y z (state_charge_exception_unchanged (set_locals ls(dec_clock y)) z _ Cy Body) D B Iy).
* exfalso;exact(evm_free_sound(b,set_locals ls(dec_clock y))Cy(quiet_callee y f args b ls rt Cy Enter(value_quiet f Name Other OtherState))_ _ Body val eq_refl).
Qed.
End Loss.
End Qz2871.

Module Qz2872.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2835 Qz2823 Qz2824 Qz27e2 Qz2243 Qz21bb Qz2828 Qz222b Qz2238 Qz1f39 Qz2871 Qz286f Qz2858 Qz285e Qz8b7 Qz1b56 Qzd7f Qz1ac0 Qz3 Qz188a Qzfb0 Qzde Qzfc Qz8b1 Qz480 Qz127b Qzd52 Qz1b51 Qzf45 Qze0 Qz18 Qze89 Qze6a Qz81 Qz54 Qz55 Qz5 Qz3c3 Qz176 Qz1b4c Qz63.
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

Lemma value_early start kb h op ev rec t err:
let f0:=opcode_decl op in let body:=function_body f0 in let pre:=before_mark funds_mark body in
(op=241 \/op=242) ->state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->value_price_write s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->

len_aligned s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->launch_fault s t ev rec.
Proof.
intros f0 body pre Op H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Writers Len Run.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(E:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).

assert(Start:access_view s ev rec h).
{ apply(access_view_data s s h ev rec (f_equal (@memory_globals _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,access_view s ev rec z ->spendable z ev<=spendable h ev ->launch_fault s z ev rec).
{ intros z (((((Ez & Cz & Em & _) & _) & Obs) & _) & Al) Pay.
change(spendable z ev<=spendable(state_frame h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target pricing_mark [] pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ (reached_root _ h) Run)as[Early|(v & last & Init & Site & Body)].
- apply(Final t).
+ assert(Check:checked_extra_effects launch_store(effect_function access_bnd 5)(value_start f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(access_view_keep _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+ exact(checked_access_credit h t _ ev _ (value_start_check f0 Kind) Mh Fr E Early eq_refl).
- destruct(caller_path_exit_frame _ _ _ _ _ Init _ _ Body)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
pose proof(value_seed s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v
Kind H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Init)as V.
destruct(value_fault_budget s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec err v last _
Mh Fr Gap Stack Before After Writers Site Body (value_fault_check f0 Kind) V)as(_ & J & Keep).
destruct(access_cut_frame _ _ _ _ _ Init)as(y & Eval & Same).
change(launch_fault s (state_frame t) ev rec);rewrite Exit;apply(Final last).
+ apply Keep;apply(access_view_data s y v ev rec (f_equal (@memory_globals _)(eq_sym Same))).
assert(Check:checked_extra_effects launch_store(effect_function access_bnd 5)(value_start f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(access_view_keep _ h y s ev rec _ Check Mh Fr Gap Start Eval Logic.I).
+ transitivity(spendable v ev);[exact J|].
change(spendable(state_frame v)ev<=spendable h ev);rewrite <-Same.
exact(checked_access_credit h y _ ev _ (value_start_check f0 Kind) Mh Fr E Eval Logic.I).
Qed.
End Loss.
End Qz2872.

Module Qz2873.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2824 Qz21c2 Qz2243 Qz21bb Qz281b Qz222b Qz2238 Qz1f39 Qz286e Qz2869 Qz2872 Qz2860 Qz8b7 Qz1b56 Qzea Qz3 Qz1 Qz188a Qz44f Qzfb0 Qzde Qzfa Qz480 Qz127b Qz23 Qzd52 Qzf45 Qze0 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qz3c3 Qz8f2 Qz86c Qz63.
Import Qz1f3c.
Import Qz22eb.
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

Theorem value_outcome input ctxt s0 k sys lower h op ev rec kb t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->w2n(block_key_address bs)+64<=w2n log ->
len_aligned s ev -> let body:=function_body f0 in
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
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Run Flow.
destruct(value_cases s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb t r
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len Run Flow)as[Done|[(ex & -> & Early)|Launch]].
- now left.
- left.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(value_writers s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After
Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Writers.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ms:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
exact(value_early s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec t ex
Op H Before After Buffer Arena Ms Fr Gap Stack Layout Init Seed Writers Len Early).
- now right.
Qed.
End Loss.
End Qz2873.

Module Qz2874.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1f3c Qz23a8 Qz21c2 Qz2243 Qz21bb Qz2517 Qz251e Qz222b Qz2238 Qz1f39 Qz1f3a Qz2e9 Qz8b7 Qz1b56 Qz3 Qz188a Qz44f Qzde Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qzf45 Qze0 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qz8f2 Qz86c Qz63.
Import Qz22eb Qz2524.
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

Theorem value_rows input ctxt s0 k sys lower h op ev rec kb target u en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->w2n(block_key_address bs)+64<=w2n log ->
let body:=function_body f0 in
caller_path funds_mark target u body h ->reached body h begin_generic en ->
memory_globals en=memory_globals u ->paid_addresses u en ->readable_launch_rows en.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap body Path Site Data Addr.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Same).
refine(handler_readable_launch_rows _ _ _ _ _ _ Exec Site Same (eq_trans Data(eq_sym Same)) Addr _).
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
destruct(readable_paid_joint s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op None ev rec kb D Sys Handler U P Time Floor Order Op H Exec Logic.I
Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)
as(((((Pres & _) & ((Carry & _) & _) & (Ix & OrderPre & Marks) & Cells) & _) & _) & _).
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Rows).
destruct(row_transfer_tables pre bs pl rows n bo arr tx log buf address msg fence first lo L
(Carry L Rows) (proj1 Ix) OrderPre Marks)as(TablesPre & Journal).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
refine(readable_input_rows h pre u ev f0 target bs pl rows n bo arr tx log builder msg fence first _
(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Sys Handler)) Fr _ Path TablesPre Journal _).
- unfold f0;destruct Op as[->| ->];[now left|now right].
- change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack)).
- exact(located_readable_current_key s h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed
Target Cells Pres).
Qed.
End Loss.
End Qz2874.

Module Qz2875.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2824 Qz21c2 Qz2243 Qz21bb Qz281b Qz222b Qz2238 Qz1f39 Qz286e Qz2869 Qz2872 Qz2860 Qz8b7 Qz1b56 Qzea Qz3 Qz1 Qz188a Qz44f Qzfb0 Qzde Qzfa Qz480 Qz127b Qz23 Qzd52 Qzf45 Qze0 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qz3c3 Qz8f2 Qz86c Qz63.
Import Qz1f3c.
Import Qz2873 Qz2874 Qz283d Qz284c Qz2851 Qz283e Qz27e1 Qz630 Qz186f.
Import Qz22eb.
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

Theorem value_launch input ctxt s0 k sys lower h op ev rec kb t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->w2n(block_key_address bs)+64<=w2n log ->
len_aligned s ev -> let body:=function_body f0 in
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
value_exit s t ev rec r.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Run Flow.
destruct(value_outcome s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb t r
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Run Flow)
as[Done|(u & target & a & b & c & d & gas & en & mid & Path & _ & _ & Hit & Data & Addr & Arg &
(((StackEn & Obs) & _ & Ga) & Align) & Credit & Body & Frame & v & ->)];[exact Done|].
pose proof(value_rows s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb target u en
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Path Hit Data Addr)as Rows.
pose proof(reached_trans _ _ _ _ _ _ Handler Hit)as At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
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
End Loss.
End Qz2875.

Module Qz2876.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23b8 Qz21bf Qz23be Qz23bd Qz2383 Qz23b6 Qz2375 Qz2382 Qz23bf Qz23b7 Qz2378 Qz1f3c Qz2244 Qz2243 Qz2362 Qz21bb Qz2389 Qz2517 Qz22eb Qz2351 Qz240b Qz2381 Qz222b Qz2238 Qz1f39 Qz15ea Qz8b7 Qzd4 Qz1b3c Qz3 Qz17c Qz1 Qz1197 Qz450 Qz3c9 Qz188a Qz44f Qz1a9 Qz4a Qzde Qz8c Qz8b1 Qz127b Qz23 Qzd52 Qz12bc Qz1aff Qz1be1 Qz41a Qz1c1d Qz477 Qzf45 Qz18 Qzdf7 Qze89 Qz1c4d Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz44e Qz5 Qz1e Qzd3 Qz173 Qz63.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz2856 Qz2518.
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem creation_getter_high input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->state_frame h=state_frame s ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
forall site args x p ls rt val z,calls_here site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->gas_cell x ev 112=gas_cell s ev 112 ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\readable_key bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(readable_create_argument h x ev bs tx msg fence first site args p ls rt Mh (proj1(proj1(proj1 Cell))) At Here Enter _ _).
2:{ unfold gas_cell;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(located_readable_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al & _ & owns & R & Own)].
2:{ destruct(resident_account input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)) Le Run)as(_ & New & High).
exact High. }
assert(KeyArg:lookup_key en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
exact(getter_value_high input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Qz2876.

Module Qz2877.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz223b Qz235a Qz2384 Qz21c2 Qz2243 Qz2362 Qz2374 Qz2387 Qz21bb Qz223a Qz235c Qz223e Qz2351 Qz2360 Qz21c0 Qz222b Qz222c Qz2238 Qz21c1 Qz1f39 Qz8b7 Qz1b56 Qzd4 Qz3 Qz1197 Qzf94 Qzf90 Qz188a Qz44f Qzde Qz2c8 Qzfc Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qz477 Qz1bee Qzf21 Qzf45 Qz18 Qzdf7 Qze89 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qzf73 Qz173 Qz2070 Qz63 Qz68.
Import Qz479 Qz4a Qz473.
Import Qz2375 Qz1c1d.
Import Qz2389.
Import Qz1aff Qz3c9 Qz21bf.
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



Import Qz2382 Qz2376 Qz4f5 Qz1b51 Qz872 Qz1ac0 Qze6a Qz1c1e.
Definition getter_start f:=(launch_bnd f &&negb(member_name setup_writers f)) ||create_rd f ||
bool_decide(f=strlit "extend_memory").
Definition before_creation_getter:=before_mark account_mark(creation_body false).
Lemma getter_start_checked:
checked_extra_effects (fun _=>false)(effect_function getter_start 5)before_creation_getter=true.
Proof. vm_compute;reflexivity. Qed.

Lemma creation_getter_context (start h pre:S) r ev rec watch:
code start=guest_table ->
reached Qz1e.entry_call start
(creation_body false)h ->
mapped h ->state_frame h=state_frame s ->
evaluate(before_creation_getter,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Live ev rec watch pre /\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed.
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
refine(checked_record_boundary s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h pre _ _ (fun _=>false) _ r
getter_start_checked _ Mh _ _ InitH Run Flow).
- intros f B;unfold getter_start in B;rewrite !orb_true_iff in B.
destruct B as[[Core|Rd]|Ex].
+ left;apply andb_true_iff in Core;exact(proj1 Core).
+ right;left;unfold create_rd in Rd;rewrite !orb_true_iff in Rd;
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity.
+ apply bool_decide_spec in Ex;subst f;left;reflexivity.
- intros site f args B [W|Bad] Here x p ls rt v z Visit (I0 & Rx) Enter Body Good;[|discriminate Bad].
assert(Name:f=strlit "extend_memory").
{ unfold getter_start in B;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R].
- unfold create_rd in R;rewrite !orb_true_iff in R;
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W.
- now apply bool_decide_spec in R. }
subst f.
{ destruct(reached_cut_call account_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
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

- intros q Bad;discriminate Bad.
Qed.
End Loss.
End Qz2877.

Module Qz2878.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23b8 Qz21bf Qz23be Qz23bd Qz2383 Qz23b6 Qz2375 Qz2382 Qz23bf Qz23b7 Qz2378 Qz1f3c Qz2244 Qz2243 Qz2362 Qz21bb Qz2389 Qz2517 Qz22eb Qz2351 Qz240b Qz2381 Qz222b Qz2238 Qz1f39 Qz15ea Qz8b7 Qzd4 Qz1b3c Qz3 Qz17c Qz1 Qz1197 Qz450 Qz3c9 Qz188a Qz44f Qz1a9 Qz4a Qzde Qz8c Qz8b1 Qz127b Qz23 Qzd52 Qz12bc Qz1aff Qz1be1 Qz41a Qz1c1d Qz477 Qzf45 Qz18 Qzdf7 Qze89 Qz1c4d Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz44e Qz5 Qz1e Qzd3 Qz173 Qz63.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz2856 Qz2518.
Import Qze0 Qz55 Qz68 Qz2876 Qz2877 Qz23f3 Qz2376 Qz1f3c Qz2389 Qz2382 Qz1941 Qzfc Qz1649 Qz21bf Qz235a.
Definition creation_account_node:=DecCall(strlit "a")One(strlit "get_account")[from_target](ca_node false).
Lemma creation_getter_path {F} target (x:state 64 F) body h:
caller_path account_mark target x body h ->
prefix_target (fun p=>create_mark p ||account_mark p) [] body=Some target ->
create_mark target=false ->
caller_path account_mark (before_mark create_mark target) x (before_mark create_mark body) h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target create_mark account_mark orb]in Test.
cbn[before_mark create_mark];eapply after_dec;[reflexivity|eassumption|eassumption|auto].
- cbn[prefix_target create_mark account_mark orb]in Test.
destruct(_ && _)%bool in Test;[|discriminate].
cbn[before_mark create_mark];eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(create_mark(DecCall k sh f args q))eqn:C;[injection Test as <-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.

Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem creation_getter_site input ctxt s0 k sys h ev rec lower kb:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->state_frame h=state_frame s ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->

placed_frame_buffer s ev ->guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
forall x p ls rt val z,caller_path account_mark creation_account_node x(creation_body false)h ->
Qz81.entry_call x(strlit "get_account")[from_target]p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec (ev+n2w 112)%w z /\(forall q,w2n rec<=w2n q ->memory z q=memory x q).
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack
Buffer Arena Init x p ls rt val z Path Enter Run.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(before_mark_frame _ _ _ _ _ Path)as(y & Eval & Same).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(creation_getter_context s bs pl rows n bo arr tx log buf address msg fence first lo start h y None ev rec a
(proj1 M0)(reached_trans _ _ _ _ _ _ Sys Handler) Mh E Eval Logic.I Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed)
as(L & _).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x
Fr Gap Cls Before After (f_equal (@memory_globals _) (eq_sym Same))(f_equal (@memaddrs 64 _)(eq_sym Same))(f_equal (@be 64 _)(eq_sym Same)) L)as Lx.
pose proof(creation_getter_path _ _ _ _ Path eq_refl eq_refl)as Cut.
split.
- refine(proj1(readable_create_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Cls
(before_mark create_mark creation_account_node) [from_target] x p ls rt val z (conj eq_refl eq_refl)(cut_path_reaches _ _ _ _ _ Cut)Lx _ Enter Run)).
exact(proj2(proj2(proj2(proj1(proj1 Lx))))).
- refine(creation_getter_high s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Cls
(before_mark create_mark creation_account_node) [from_target] x p ls rt val z (conj eq_refl eq_refl)(cut_path_reaches _ _ _ _ _ Cut)Lx _ Enter Run).
exact(proj2(proj2(proj2(proj1(proj1 Lx))))).
Qed.
End Loss.
End Qz2878.

Module Qz2879.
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
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Local Opaque evaluate guest_table.

Import Qzd0.
Definition creation_base (second:bool):exp 64:=
Op Add (panLang.Const(n2w 12000)::(if second then
[Panop Mul [panLang.Const(n2w 6);Var Local(strlit "w")];Panop Mul [panLang.Const(n2w 2);Var Local(strlit "w")]]
else [Panop Mul [panLang.Const(n2w 2);Var Local(strlit "w")]])).
Lemma creation_base_bound {F}(s:state 64 F) second w v:
has_word s(strlit "w")w ->w2n w<=576460752303423487 ->eval s(creation_base second)=Some v ->
exists fee,v=ValWord fee /\12000<=w2n fee.
Proof.
intros W Limit E;destruct second;cbn [creation_base eval extra.OPT_MMAP] in E;rewrite W in E.
- change(Some(ValWord(n2w 12000+(n2w 6*w+(n2w 2*w+n2w 0)))%w)=Some v)in E.
injection E as <-;eexists;split;[reflexivity|].
rewrite(proj1 WORD_ADD_0);unfold word_add,word_mul;rewrite !w2n_n2w.
change(12000<=(12000+((6*w2n w)mod 18446744073709551616+(2*w2n w)mod 18446744073709551616)mod 18446744073709551616)mod 18446744073709551616).
rewrite !N.mod_small by lia;lia.
- change(Some(ValWord(n2w 12000+(n2w 2*w+n2w 0))%w)=Some v)in E.
injection E as <-;eexists;split;[reflexivity|].
rewrite(proj1 WORD_ADD_0);unfold word_add,word_mul;rewrite !w2n_n2w.
change(12000<=(12000+(2*w2n w)mod 18446744073709551616)mod 18446744073709551616).
rewrite !N.mod_small by lia;lia.
Qed.
End Qz2879.

Module Qz287a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18d Qz2ef Qz82 Qz4b0 Qz2879 Qz281e Qzfb Qzee Qz1aed Qzf8 Qzd4 Qz3 Qz1 Qzed Qzde Qz8b1 Qzd0 Qz281d Qz1c1d Qze0 Qz18 Qz2ac Qz10 Qz81 Qz55 Qze3 Qz5 Qzc Qz3b9 Qz3c3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_cost_mark(p:prog 64):bool:=
match p with
|Seq (panLang.Call _ f _) _ =>bool_decide(f=strlit "extend_memory")
|DecCall k _ _ _ _ =>bool_decide(k=strlit "salt")
|_=>false end.

Definition charge_stop (early:bool):prog 64->bool:=if early then after_cost_mark else create_mark.
Definition creation_charge second (tail:prog 64):=
DecCall(strlit "cost")One(strlit "add_sat")[creation_base second;RField 0(fee_local "x")]
(Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "cost"])tail).
Lemma creation_charge_credit {F} early target (s site:state 64 F) ev second w tail:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "w")w ->w2n w<=576460752303423487 ->
caller_path (charge_stop early) target site (creation_charge second tail) s ->
exists next,caller_path (charge_stop early) target site tail next /\
reached (creation_charge second tail) s tail next /\active_child next ev /\spendable next ev+12000<=spendable s ev.
Proof.
intros M Fr Act A Limit Path.
pose proof(proj1 M)as C.
unfold creation_charge in Path.
destruct(reserve_binding_path (charge_stop early) target site s (strlit "cost") One (strlit "add_sat")
[creation_base second;RField 0 (fee_local "x")] (Seq (panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "cost"]) tail)
ltac:(destruct early;reflexivity) Path)as(pc & ls & rt & val & mid & (vs & Args & D & _) & Call & More & Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(arithmetic_functions_sound 1 _ Check _ _ _ _ D (set_locals ls (dec_clock s)) _ _ C Call)as Frame.
unfold memory_globals in Frame;injection Frame as Mem Gl.
cbn [OPT_MMAP] in Args;
destruct(eval s(creation_base second))as[v|]eqn:Base;[|discriminate Args].
destruct(creation_base_bound s second w v A Limit Base)as(access & -> & Lower).
destruct(eval s (RField 0 (fee_local "x"))) as [memory_cost|];[|discriminate Args];injection Args as <-.
assert (Found:FLOOKUP guest_table (strlit "add_sat")=Some ([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by (vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct (_ && _)%bool;[injection D as <- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct (sat_lower entry mid access val ltac:(unfold has_word;change (FLOOKUP ((FEMPTY |+ (strlit "a",ValWord access)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord access));rewrite !FLOOKUP_UPDATE;reflexivity) Call) as (fee & -> & Bound) end.
set (entry:=set_var (strlit "cost") (ValWord fee) (set_locals (locals s) mid)) in *.

destruct(caller_path_seq_inv _ _ _ _ _ _ More ltac:(destruct early;reflexivity))as(next & Charge & Rest).
destruct(source_work_total statement_steps (panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "cost"]) entry)as(j & W).
destruct(discard_returned_grade entry next _ _ j Charge W)as(args & sub & ls & sh & rv & paid & grade & V & Look & Pay & _ & -> & _).
assert (Need:has_word entry (strlit "cost") fee) by (unfold has_word,entry;cbn [set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

cbn [fee_local eval extra.OPT_MMAP] in V;rewrite Need in V;injection V as <-.
pose proof(evaluate_code_invariant _ _ _ _ Call) as Cm;change (code mid=code s) in Cm.
change (code entry) with (code mid) in Look;rewrite Cm,C,literal_charge_lookup in Look;injection Look as <- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
assert(E:active_child mid ev)by(unfold active_child;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in * end.
split.
- destruct(regular_slot_defined _ _ _ Pay)as(e & before & Ptr & _ & Read).
change(active_child mid e)in Ptr;unfold active_child in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
destruct(charge_spent_counter debit paid ev before fee rv E eq_refl Read Pay)as(_ & _ & _ & Gp).
change(active_child paid ev);unfold active_child;rewrite Gp;exact E.
- change(spendable paid ev+12000<=spendable s ev).
apply N.le_trans with (spendable paid ev+w2n fee);[lia|].
rewrite(charge_spendable debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,Qz3b9.cell_nat,gas_cell.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.

Definition creation_words second (tail:prog 64):=
DecCall(strlit "w")One(strlit "words_of")[fee_local "n"](creation_charge second tail).
Lemma creation_words_credit {F} early target (s site:state 64 F) ev second tail:
mapped s ->frame_record ev ->active_child s ev ->
caller_path (charge_stop early) target site (creation_words second tail) s ->
exists next,caller_path (charge_stop early) target site tail next /\
reached (creation_words second tail) s tail next /\active_child next ev /\spendable next ev+12000<=spendable s ev.
Proof.
intros M Fr Act Path.
unfold creation_words in Path.
destruct(reserve_binding_path (charge_stop early) target site s (strlit "w") One(strlit "words_of")
[fee_local "n"](creation_charge second tail)ltac:(destruct early;reflexivity) Path)as(pc & ls & rt & val & mid & (vs & Args & D & _) & Call & More & Visit).
rewrite(proj1 M)in D.
pose proof(arithmetic_read_env (strlit "words_of") eq_refl _ _ _ _ D (set_locals ls(dec_clock s)) mid _ (proj1 M) Call) as Read.
assert(Fn:FLOOKUP guest_table(strlit "words_of")=Some([(strlit "n",One)],(function_body guestFn_words_of,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn D)as(n & -> & Arg & ->).
destruct(words_length (set_locals ls(dec_clock s)) mid n val (proj1 M) Arg Call)as(w & -> & _ & Limit).
set(a:=set_var(strlit "w")(ValWord w)(set_locals(locals s)mid))in *.
assert(W:has_word a(strlit "w")w)by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(memory_globals a=memory_globals s)in Read.
assert(E:active_child a ev)by(unfold active_child;rewrite(f_equal snd Read:globals a=globals s);exact Act).
destruct(creation_charge_credit early target a site ev second w tail (path_mapped _ _ _ _ M Visit) Fr E W Limit More)as(next & Rest & Hit & On & Debit).
exists next;refine(conj Rest(conj(reached_trans _ _ _ _ _ _ Visit Hit)(conj On _))).
unfold spendable,Qz3b9.cell_nat,gas_cell in Debit;rewrite(f_equal fst Read:memory a=memory s)in Debit;exact Debit.
Qed.
End Qz287a.

Module Qz287b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2376 Qz1 Qz19ce Qz19d2 Qz1c1d Qze0 Qz18 Qz2c Qz2ac Qz81 Qz5 Qz159 Qz1941 Qz4f.
Import Qz2389 Qz238a Qz23f2 Qz1c1f Qz1649 Qz2382 Qz54 Qzfc.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import Qz287a.
Import Qz1a8 Qz2817 Qz1bf6 Qz2821 Qzd4 Qz3 Qzfcc Qz14b Qz1387 Qz4a Qzde Qz8b1 Qz11ff Qz18 Qz2ac Qz18e Qz54 Qz5 Qz3b9 Qz3c3 Qz190.
Import Qze3 Qz4f5 Qzf9 Qz55 Qz179 Qz2822.
Definition price_operand f:=bool_decide(f=strlit "stack_pop") || arithmetic_reader 5 f.
Lemma price_operands_credit root(start:S)ev:mapped start ->frame_record ev ->
forall f,price_operand f=true ->rel_call_at(credit_rel ev)root start f.
Proof.
intros M Fr f B;apply orb_true_iff in B as[Eq|Ar].
- apply bool_decide_spec in Eq;subst f;exact(operand_credit root start ev (strlit "stack_pop") M Fr eq_refl).
- intros x args body ls rt z v (vs & Args & Look & _) At Body.
pose proof(proj1(path_mapped _ _ _ _ M At))as C;change(code x=guest_table)in C;rewrite C in Look.
pose proof(arithmetic_reader_sound 5 f Ar _ _ _ _ Look (set_locals ls(dec_clock x)) z _ C Body)as Read.
change(memory_globals z=memory_globals x)in Read.
change(credit_rel ev x z);unfold credit_rel,active_child,spendable,Qz3b9.cell_nat,gas_cell.
rewrite(f_equal fst Read:memory z=memory x),(f_equal snd Read:globals z=globals x);intros;split;[assumption|reflexivity].
Qed.
Definition words_mark(p:prog 64):bool:=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "words_of")|_=>false end.
Definition price_node second:=match first_mark words_mark(creation_body second)with Some p=>p|_=>panLang.Skip end.
Definition price_tail second:=match price_node second with
|DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.
Import Qz2820 Qz142c.
Definition before_price second:=before_mark(fun p=>after_cost_mark p ||words_mark p)(creation_body second).
Lemma price_shape second:
first_mark(fun p=>after_cost_mark p ||words_mark p)(creation_body second)=Some(price_node second) /\
words_mark(price_tail second)=false /\words_mark(price_node second)=true /\
price_node second=creation_words second(price_tail second).
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.

Theorem creation_charge_site (h u:S) second ev:
mapped h ->frame_record ev ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
active_child h ev ->
exists next,caller_path create_mark(creation_binding second)u(price_tail second)next /\
caller_path after_cost_mark(price_tail second)next(creation_body second)h /\
reached(creation_body second)h(price_tail second)next /\active_child next ev /\
spendable next ev+12000<=spendable h ev.
Proof.
intros M Fr P Pre;destruct(price_shape second)as(First & Different & Marked & Shape).
assert(Cut:prefix_target (fun p=>create_mark p ||after_cost_mark p) [] (creation_body second)=Some(price_tail second))
by(destruct second;reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ P Cut ltac:(destruct second;reflexivity))as(site & ToTail & Tail).
destruct(caller_path_split_gen after_cost_mark words_mark _ _ _ _ ToTail)as[L|(nd & x & _ & To & Rest)].
{ pose proof(caller_path_first _ _ _ _ _ L)as F;rewrite First in F;injection F as Eq;rewrite Eq in Marked;congruence. }
pose proof(caller_path_first _ _ _ _ _ To)as F;rewrite First in F;injection F as <-.
pose proof(cut_path_reaches _ _ _ _ _ To)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx.
assert(Check:prefix_gas (fun p=>after_cost_mark p ||words_mark p) price_operand (creation_body second)=true)
by(destruct second;vm_compute;reflexivity).
pose proof(prefix_rel_sound (credit_rel ev)(credit_refl ev)(credit_trans ev) _ _ _
(price_operands_credit (before_price second) h ev M Fr) _ _ _ _ _ To Check(reached_root _ h))as Seen.
change(credit_rel ev h x)in Seen;destruct(Seen Pre)as(Act & C).
rewrite Shape in Rest,R.
destruct(creation_words_credit true _ x site ev second _ Mx Fr Act Rest)as(next & More & Visit & E & Debit).
assert(Here:caller_path (charge_stop true)(price_tail second)next(price_tail second)next)
by(apply at_mark;destruct second;reflexivity).
pose proof(caller_path_deterministic _ _ _ _ _ _ More Here)as Eq;subst site.
exists next;refine(conj Tail(conj ToTail(conj(reached_trans _ _ _ _ _ _ R Visit)(conj E _)))).
exact(N.le_trans _ _ _ Debit C).
Qed.
End Qz287b.

Module Qz287c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz238e Qz238d Qz229a Qz235a Qz2244 Qz2243 Qz2362 Qz22eb Qz240b Qz1f39 Qz2856 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz2ec Qz1893 Qz188b Qz188a Qz44f Qz4a Qzde Qzd52 Qz12bc Qzdf7 Qze67 Qz5d5 Qz81 Qz54 Qze3 Qz1828 Qz5 Qz1e Qz3b9 Qz3c3 Qz68.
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

Theorem creation_getter_credit input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached Qz1e.entry_call start main sys ->reached main sys gc_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
state_frame pre=state_frame en ->Live ev rec a pre ->clear_step en x ev ->
reached gc_body en(function_body guestFn_get_account)g ->
has_word g(strlit "addr")target ->readable_key bs tx msg fence first en target ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
observed_equal pre post ev rec /\gas_cell post ev 32=gas_cell pre ev 32 /\
spendable post ev=spendable pre ev.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:clear_step pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold clear_step;rewrite(f_equal globals E:globals pre=globals en),(f_equal (@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal (@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(clear_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ destruct Mode as[Mode|Mode].
- assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
exact(getter_value_high input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ R (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr (proj1 Key) (proj2(proj2 Key)) Le Run)as(_ & Lz & High).
exact High. }
assert(Watch:forall q,w2n rec<=w2n q ->(forall i,List.In i [144;152;216] ->q<>(ev+n2w i)%w) ->
memory post q=memory pre q).
{ intros q I Away;transitivity(memory x q);[exact(High q I)|exact(proj2(proj2(proj2 Frame))q Away)]. }
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
split.
- intros q (See & _);apply Watch.
+ destruct See as[(i & I & ->)|Hi];[rewrite frame_slot_offset by lia|];lia.
+ intros i I;apply separated_live_slot;[exact(observation_outside ev rec q Gap See)|exact Top|cbn in I;lia].
- assert(W:forall i,i=32 \/i=64 \/i=192 ->gas_cell post ev i=gas_cell pre ev i).
{ intros i I;apply Watch;[rewrite frame_slot_offset by lia;lia|].
intros j J Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
split;[apply W;auto|unfold spendable,cell_nat;rewrite !W by auto;reflexivity].
Qed.
End Loss.
End Qz287c.

Module Qz287d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import asm.
Import Qz23fa Qz2406 Qz2407 Qzd4 Qz1 Qz51 Qz50 Qz8c Qz8b1 Qz1b26 Qz18 Qz16d Qz2c Qz81 Qz54 Qz5 Qz3b9 Qz3c3 Qz68.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.


Definition create_share:=Op asm.Sub [Var Local(strlit "gl");panLang.Shift ast.Lsr (Var Local(strlit "gl"))(panLang.Const(n2w 6))]:exp 64.
Definition create_debit:=panLang.Store(gas_addr(strlit "ev")64)
(Op asm.Sub [Var Local(strlit "gl");Var Local(strlit "create_gas")]).
Definition create_budget:=Dec(strlit "gl") One (gas_load(strlit "ev")64)
(Dec(strlit "create_gas") One create_share (Seq create_debit deploy_site)).



Theorem create_budget_split (s t:S) ev r:
mapped s ->active_child s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(create_budget,s)=(r,t) ->
exists u last gas,reached create_budget s deploy_site u /\gas_step s u ev /\gas_locals s u /\
has_word u(strlit "create_gas")gas /\spendable u ev+w2n gas=spendable s ev /\
evaluate(deploy_site,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Act F E.
unfold create_budget in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(gas_load(strlit "ev")64))as[v|]eqn:A in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
destruct(read_one_scalar _ _ _ A)as([gl] & ->).
pose proof(read_cell_word _ _ _ _ (gas_address_eval s _ ev 64 Act) A)as Reg.
set(x:=set_var(strlit "gl")(ValWord gl)s).
set(gas:=(gl-word_lsr gl 6)%w).
assert(G:has_word x(strlit "gl")gl)by(unfold x,has_word,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(B:eval x create_share=Some(ValWord gas)).
{ unfold create_share;cbn[eval extra.OPT_MMAP];rewrite !G;reflexivity. }
destruct(bool_decide _)in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
lazymatch type of E with context[evaluate(Dec _ _ _ _,?st)]=>change st with x in E end.
destruct(evaluate(Dec(strlit "create_gas") One create_share (Seq create_debit deploy_site),x))as[o z]eqn:D in E;injection E as -> <-.
rewrite evaluate_eqn in D;cbn[evaluate_body]in D;rewrite B in D.
set(y:=set_var(strlit "create_gas")(ValWord gas)x).
destruct(bool_decide _)in D;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate D].
lazymatch type of D with context[evaluate(Seq _ _,?st)]=>change st with y in D end.
destruct(evaluate(Seq create_debit deploy_site,y))as[o last]eqn:R in D;injection D as -> <-.
destruct(seq_split _ _ _ _ _ R)as[(u & Store & Run)|(Ne & Store)].
2:{
unfold create_debit in Store;rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store.
destruct(eval y _)as[[[ptr]| |]|]in Store;try(destruct F as[(v0 & ->)|(v0 & ->)];discriminate Store).
destruct(eval y _)in Store;try(destruct F as[(v0 & ->)|(v0 & ->)];discriminate Store).
destruct(mem_stores _ _ _ _)in Store;[injection Store as Eq _;congruence|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Store]. }
exists u,last,gas.
assert(Y:has_word y(strlit "create_gas")gas)by(unfold y,has_word,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(X:has_word y(strlit "gl")gl)by(unfold y,has_word,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact G]).
split.
- unfold create_budget;refine(reached_child _ _ _ _ _ _ _ (seq_right_run _ _ _ _ Store)).
eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact A|repeat constructor]]|eapply dec_run;[exact B|repeat constructor]].
- split;[exact(gas_store y u ev (gas_addr(strlit "ev")64) (Op asm.Sub [Var Local(strlit "gl");Var Local(strlit "create_gas")]) eq_refl Act Store)|].
split.
+ intros name I;rewrite(proj1(store_keeps_bindings _ _ _ _ Store)).
unfold y,x,set_var;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity.
+ split;[unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Store));exact Y|].
split;[|exact(conj Run eq_refl)].
assert(V:eval y(Op asm.Sub [Var Local(strlit "gl");Var Local(strlit "create_gas")])=Some(ValWord(gl-gas)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite X,Y;reflexivity. }
destruct(stored_word _ _ _ _ _ _ (gas_address_eval y _ ev 64 Act) V Store)as(_ & Balance & Keep).
unfold spendable,cell_nat,gas_cell;rewrite Balance,Reg,Keep by(intro Bad;apply offset_equal in Bad;change(dimword 64)with 18446744073709551616 in *;lia).
assert(L:w2n gas<=w2n gl).
{ unfold gas;rewrite word_sub_w2n;[lia|apply WORD_LS;rewrite w2n_lsr;change(w2n gl/64<=w2n gl);apply N.div_le_upper_bound;lia]. }
rewrite word_sub_w2n by(now apply WORD_LS);unfold y,x;cbn[set_var set_locals memory];lia.
Qed.
End Qz287d.

Module Qz287e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23fa Qz2406 Qz23f9 Qz3 Qz1c1f Qz51 Qz2c8 Qz8b1 Qz7 Qz1b26 Qz1c19 Qz18 Qz2c Qz2ac Qz81 Qz54 Qz5 Qz173.
Import Qz2407 Qz287d Qz24c2 Qzde Qz3c3.
Import Qz1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.


Import ListNotations.


Definition creation_fee ev (p:prog 64):=forall (s t:S) r,mapped s ->frame_record ev ->active_child s ev ->
(r=None \/ (exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(p,s)=(r,t) ->spendable t ev<=spendable s ev.

Lemma creation_charge ev args:creation_fee ev(panLang.Call(Some(None,None))(strlit "charge_state_gas")args).
Proof.
intros s t r M Fr Act F E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
destruct(clock s=?0)eqn:Tick in E;[(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)|];rewrite fix_clock_evaluate in E.
assert(Entry:Qz81.entry_call s(strlit "charge_state_gas")args b ls rt).
{ exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
destruct(evaluate(b,set_locals ls(dec_clock s)))as[o z]eqn:Body in E.
pose proof(state_fee_meter s z ev _ args b ls rt o M Fr Act (or_intror eq_refl) Entry Body)as Bound.
destruct o as[[| | | |v|tag ex|evt]|];try (destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E).
- destruct(negb _)in E;[(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)|];injection E as _ <-;exact(Bound Logic.I).
- injection E as <- <-;apply Bound.
destruct F as[Bad|[(z0 & Bad)|(ex0 & Eq)]];[discriminate Bad|discriminate Bad|injection Eq as -> _;reflexivity].
Qed.

Lemma creation_assignment ev k e:creation_fee ev(Assign Local k e).
Proof.
intros s t r M Fr Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]in E;[|(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
repeat match type of E with context[if ?b then _ else _]=>destruct b eqn:? in E;try (destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E) end.
injection E as <- <-;reflexivity.
Qed.

Lemma creation_fee_pair ev c k e args:
creation_fee ev(If c (Seq (Assign Local k e)(panLang.Call(Some(None,None))(strlit "charge_state_gas")args)) panLang.Skip).
Proof.
intros s t r M Fr Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[[[w]| |]|]in E;try (destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E).
destruct(negb _)in E.
2:{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;reflexivity. }
destruct(seq_split _ _ _ _ _ E)as[(u & A & B)|(N & A)].
- assert(Au:active_child u ev).
{ rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(eval s e)in A;[|discriminate A].
repeat match type of A with context[if ?b then _ else _]=>destruct b eqn:? in A;try discriminate A end.
injection A as <-;exact Act. }
exact(N.le_trans _ _ _ (creation_charge ev args u t r(mapped_preserved _ _ _ _ A M)Fr Au F B)
(creation_assignment ev k e s u None M Fr Act(or_introl eq_refl) A)).
- exact(creation_assignment ev k e s t r M Fr Act F A).
Qed.

Definition creation_charge_site:=match after_alive with
| Dec _ _ _ (Seq q _) =>q | _=>panLang.Skip end.

Lemma creation_charge_checked ev:
gas_phrase ev creation_charge_site /\creation_fee ev creation_charge_site.
Proof.
split.
- apply gas_if,gas_seq;[apply gas_assign;unfold gas_name;intros [H|H];discriminate H|apply gas_charge].
- apply creation_fee_pair.
Qed.

Theorem creation_fee_split (s t:S) ev r:
mapped s ->frame_record ev ->active_child s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_alive,s)=(r,t) ->
(gas_step s t ev /\spendable t ev<=spendable s ev) \/
exists u last gas,reached after_alive s deploy_site u /\gas_step s u ev /\gas_locals s u /\
has_word u(strlit "create_gas")gas /\spendable u ev+w2n gas<=spendable s ev /\
evaluate(deploy_site,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Fr Act F E.
change(evaluate(Dec(strlit "new_account_charged") One (panLang.Const(n2w 0))
(Seq creation_charge_site create_budget),s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
set(x:=set_var(strlit "new_account_charged")(ValWord(n2w 0))s).
lazymatch type of E with context[evaluate(Seq _ _,?st)]=>change st with x in E end.
destruct(evaluate(Seq creation_charge_site create_budget,x))as[o z]eqn:R in E;injection E as -> <-.
destruct(creation_charge_checked ev)as[Steps Debit].
destruct(seq_split _ _ _ _ _ R)as[(y & A & B)|(N & A)].
- destruct(Steps x y None M Act (or_introl eq_refl) A)as(Move & Loc).
pose proof(Debit x y None M Fr Act (or_introl eq_refl) A)as Bound.
assert(Ay:active_child y ev)by(unfold active_child;rewrite(proj1 Move);exact Act).
destruct(create_budget_split y z ev r (mapped_preserved _ _ _ _ A M) Ay F B)
as(u & last & gas & Visit & Tail & Names & Arg & Credit & Run & End).
right;exists u,last,gas.
split.
+ refine(reached_trans _ _ _ _ _ _ _ Visit).
refine(reached_child _ _ _ _ _ _ _ (seq_right_run _ _ _ _ A)).
eapply reached_child;[apply reached_root|eapply dec_run;reflexivity].
+ split;[exact(gas_chain x y u ev Move Tail)|].
split.
* intros k H;rewrite (Names k H),(Loc eq_refl k H);destruct H as[->| ->];reflexivity.
* refine(conj Arg(conj _ (conj Run End)));rewrite Credit;exact Bound.
- left;exact(conj(proj1(Steps x z r M Act (or_intror F) A))(Debit x z r M Fr Act (or_intror F) A)).
Qed.
End Qz287e.

Module Qz287f.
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
Import Qz2405 Qz2406 Qz238f Qz2407 Qz23c5 Qz2243 Qz2351 Qz8b7 Qzd4 Qz1 Qz4a Qzde Qz1b44 Qzd52 Qz18 Qz2ac Qz81 Qz54 Qze3 Qzf0d Qz5 Qz68.
Import Qz287e Qz3c3 Qz3b9.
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




(* The deployment check sees the actual debit and the same surviving
   sender and contract bindings as the post-warming state. *)
Definition creation_frame (post u:S) ev (rec:word 64):Prop:=
forall q,w2n rec<=w2n q ->(forall i,List.In i [64;72;192] ->q<>(ev+n2w i)%w) ->
memory u q=memory post q.

Theorem creation_budget_site post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
(Live ev rec (ev+n2w 112)%w last /\creation_frame post last ev rec /\spendable last ev<=spendable post ev) \/
exists u stop gas,
reached after_sender post deploy_site u /\has_word u(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w u /\creation_frame post u ev rec /\
(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
has_word u(strlit "create_gas")gas /\spendable u ev+w2n gas<=spendable post ev /\
evaluate(deploy_site,u)=(o,stop) /\state_frame last=state_frame stop.
Proof.
intros M Fr Gap Before After F (v & final & At & Key & L & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Same:spendable v ev=spendable post ev).
{ destruct Fr as(_ & End & _);change(w2n ev+280<=2965299200)in End.
unfold spendable,cell_nat,gas_cell;rewrite !High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
destruct(creation_fee_split v final ev o(path_mapped _ _ _ _ M At) Fr (proj1(proj1 St)) F Run)
as[(Step & Bound)|(u & stop & gas & Site & Move & Loc & Arg & Bound & Tail & End)].
- left.
assert(StepLast:gas_step v last ev)by(change(gas_step v (state_frame last) ev);rewrite Exit;exact Step).
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v last Fr Gap Before After StepLast L)as(Next & Keep & _).
split;[exact Next|split].
+ intros q H Away;rewrite Keep by assumption;exact(High q H).
+ change(spendable(state_frame last)ev<=spendable post ev);rewrite Exit,<-Same;exact Bound.
- right;exists u,stop,gas.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & Keep & Hold).
rewrite Same in Bound.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj _ (conj Arg(conj Bound(conj Tail(eq_trans Exit End))))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ intros q H Away;rewrite Keep by assumption;exact(High q H).
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qz287f.
