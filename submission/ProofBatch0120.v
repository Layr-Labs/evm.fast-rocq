From Candidate Require Import ProofBatch0119 ProofBatch0066 ProofBatch0013 ProofBatch0007 ProofBatch0061 ProofBatch0001 ProofBatch0082 ProofBatch0053 ProofBatch0089 ProofBatch0000 ProofBatch0023 ProofBatch0003 ProofBatch0006 ProofBatch0034 ProofBatch0045 ProofBatch0046 ProofBatch0002 ProofBatch0093 ProofBatch0096 ProofBatch0080 ProofBatch0084 ProofBatch0079 ProofBatch0100 ProofBatch0086 ProofBatch0072 ProofBatch0064 ProofBatch0057 ProofBatch0054 ProofBatch0024 ProofBatch0059 ProofBatch0040 ProofBatch0073 ProofBatch0110 ProofBatch0095 ProofBatch0097 ProofBatch0044 ProofBatch0094 ProofBatch0085 ProofBatch0033 ProofBatch0075 ProofBatch0039 ProofBatch0062 ProofBatch0060 ProofBatch0012 ProofBatch0011 ProofBatch0051 ProofBatch0088 ProofBatch0056 ProofBatch0081 ProofBatch0004 ProofBatch0009 ProofBatch0101 ProofBatch0091 ProofBatch0074 ProofBatch0076 ProofBatch0010 ProofBatch0083 ProofBatch0014 ProofBatch0035 ProofBatch0022 ProofBatch0021 ProofBatch0077 ProofBatch0098 ProofBatch0099 ProofBatch0090 ProofBatch0087 ProofBatch0067 ProofBatch0092 ProofBatch0018 ProofBatch0028 ProofBatch0063 ProofBatch0113 ProofBatch0005 ProofBatch0026 ProofBatch0025 ProofBatch0019 ProofBatch0043 ProofBatch0070 ProofBatch0038 ProofBatch0037 ProofBatch0055 ProofBatch0032 ProofBatch0071 ProofBatch0042 ProofBatch0069 ProofBatch0058 ProofBatch0020 ProofBatch0068 ProofBatch0078 ProofBatch0052 ProofBatch0102 ProofBatch0036 ProofBatch0107 ProofBatch0105 ProofBatch0047 ProofBatch0048 ProofBatch0116 ProofBatch0115 ProofBatch0111 ProofBatch0112 ProofBatch0118 ProofBatch0103.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.

Module Qz2e80.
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
Import Qz2e5e Qz13ce Qz1bf Qze5 Qz113c Qz22 Qz1ba9 Qz1baa Qzd57 Qz1f25 Qz2e65 Qz17 Qz2ff Qz7e Qzd6c Qz5 Qz1d.
Import Qz1f28 Qz2e6a Qz2e58 Qz13d6 Qzdb Qz45b Qz2e7d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3 Qz2e7e Qz2e7f Qz2e62 Qz946 Qz9ec Qz1a3 Qz50.

Definition store_sites lower (s:S)(ev rec:word 64):=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->table_store_frames s h ev rec lower.

Theorem store_initialized_target input ctxt s0 k (s t:S) ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->store_sites lower s ev rec ->store_observation s ev rec t.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(dispatch_key_limits input ctxt s0 k s D Site)as(bs & kb & Bs & Key & Fit & Fits).
assert(Handler:forall h z r,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(r,z) ->finish_or_error r ->
store_observation s ev rec z).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:store_observation s ev rec h).
{ split;[exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
unfold gas_cell;rewrite(f_equal memory E:memory h=memory s);reflexivity. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
refine(store_light s h z ev rec kb bs lower r Mh Fr Gap _ Fit Fits _ (Frames h At E) Live Body Flow ltac:(lia)).
- rewrite(f_equal (@globals _ _) E:globals h=globals s);exact Key.
- intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & B & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in B;injection B as <-;exact Sk.
}
split.
- refine(store_dispatch_handler s t ev rec Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh I z r Body Good;exact(proj1(Handler h z r At E Body Good)).
- destruct(target_slot s ev rec Fr Gap St)as(_ & Hand & _).
refine(routed_target_cell frame_dispatch_call s s t ev rec 85 _ _ _ sstore_route sstore_fn
(reached_root _ _) Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Hand _ Run).
intros h z r At E Body Good.
destruct(Handler h z r At E Body Good)as(((Stack & Obs) & Bz) & Slot).
destruct(target_slot z ev rec Fr Gap Stack)as(_ & _ & Cells).
unfold gas_cell in Slot;now rewrite <-Slot.
Qed.
End Qz2e80.

Module Qz2e81.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz214a Qz22b5 Qz216a Qz2f5 Qz1a94 Qz1a9d Qz1cb1 Qz1f25 Qz17 Qz7e Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Definition store_allow f:=gs_allow f ||gallow["get_account_optional";"get_pre_state_account_optional";"get_storage_original";"htab_has";"htab_new";"jset";"set_storage";"warm_storage_key"]f.
Lemma store_allow_checked:List.forallb store_allow storage_table_writers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma store_keys_checked:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
List.forallb(Qz2f5.entry_ok k store_allow)(functions guestAst))Qz1cb1.frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem table_write_keys {F}(s x z:state 64 F) ev rec f args body ls rt v:
mapped x ->List.In f storage_table_writers ->qbb s ev rec x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall k,List.In k Qz1cb1.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros M In Live En Run k K.
pose proof(proj1(List.forallb_forall _ _)store_keys_checked k K)as Check.
apply orb_true_iff in Check as[E|Chk].
- apply bool_decide_spec in E;subst k.
destruct(proj1(proj2(proj1(proj1 Live))))as(base & cap & top & _ & _ & Ptr & _).
assert(W:List.In f sstore_writers)by(exact(or_intror(or_intror In))).
rewrite Ptr;exact(write_scratch x z top f args body ls rt v M W Ptr En Run).
- pose proof(proj1(List.forallb_forall _ _)store_allow_checked f In)as A.
exact(Qz2f5.run_keeps_key k store_allow Chk(body,set_locals ls(dec_clock x))(proj1 M)
(Qz2f5.allowed_callee k store_allow Chk x f args body ls rt (proj1 M) En A)_ _ Run).
Qed.
End Qz2e81.

Module Qz2e82.
Import Qz1a59 Qz2485.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1d93 Qz2132 Qz2135 Qz2136 Qz3 Qz16f5 Qze5 Qz12dd Qzf1e Qz17 Qzdfe Qz31f Qz50 Qz51 Qz1154 Qz5 Qz100d Qz9ec Qz6b7 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem store_warm_reserved {F}(h x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b site args:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
preserves_reservations h x bs tx msg fence first /\
exists c d,linked_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev c d.
Proof.
intros M Links Ev Fr Kb Lo Hi Order All At Here.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
set(Q:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
preserves_reservations h u bs tx msg fence first /\
exists c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(Move:forall u z,state_frame z=state_frame u ->Q u ->Q z).
{ intros u z Eq (E & Pass & c & d & L).
split;[rewrite (f_equal (@globals 64 _) Eq:globals z=globals u);exact E|].
split;[intros X R;exact(preserve_reservations_frame u z _ _ _ _ _ Eq X (Pass X R))|exists c,d].
exact(linked_driver_same_data u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal (@memory_globals _) Eq)(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq)L). }
assert(Initial:Q h)by(split;[exact Ev|split;[exact(fun _ R=>R)|now exists a,b]]).
assert(Calls:lexical_frame_calls opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move (state_frame u) u eq_refl Pre)as(E & Pass & c & d & Lu).
destruct(prefix_effect h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Allowed En Run E (All q u Visit))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(Move z (state_frame z) eq_refl);split;[rewrite Gl;exact E|].
split.
{ intros X R.
refine(buffer_reservations u z kb bs pl rows n bo arr tx log builder msg fence first
(proj1 Lu) Lo Hi Order Gl D B _ X (Pass X R)).
intros addr Low Clear KeyClear.
destruct Eff as[Stack|[Key|Sk]].
- apply Stack;intro Bad;pose proof(stack_cells_high ev addr Fr Bad).
change scratchStart with (w2n heap_limit)in Low;lia.
- exact(Key addr Clear).
- exact(Sk addr KeyClear). }
refine(sstore_links_step u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr Lo Hi Order Lu _ D B Eff).
pose proof(Qz1d93.rfq_of bs pl rows n bo arr tx log builder msg fence first ev kb Lo Hi u (proj1 Lu))as R.
destruct Eff as[Stack|[Key|Sk]].
- refine(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_same u z _ _ _ _ _ _ _ _ _ _ _ _ _ R Gl D B _)).
intros addr (Low & _);apply Stack;intro Bad;pose proof(stack_cells_high ev addr Fr Bad);change scratchStart with (w2n heap_limit)in Low;lia.
- exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_same u z _ _ _ _ _ _ _ _ _ _ _ _ _ R Gl D B(fun addr H=>Key addr(proj2 H)))).
- exact(runtime_storage_key_frame u z bs pl rows n bo arr tx log builder msg fence first
(proj1 Lu)(proj1 Order)(proj2 Order)Gl D B Sk). }
exact(proj2(Move (state_frame x) x eq_refl(sstore_before_warm h x Q site args(proj1 M)
(Move h (state_frame h)eq_refl Initial)Calls At Here))).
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
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz216a Qz1cc1 Qz3 Qz2e5e Qz2e62 Qz13d6 Qz13ce Qz16f6 Qz1710 Qz1bf Qze5 Qz22 Qz1ba9 Qz1baa Qz1688 Qz1f25 Qz2e80 Qzf1e Qz17 Qz2ff Qz31f Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz2e81 Qz2e82.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import asm.
Import alignment.
Import Qz1a59 Qz29a7 Qz2e5a.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition store_memory lower(s:S)(ev rec:word 64):=
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site f args x body ls rt v z,List.In f (List.tl storage_table_writers) ->
lreach opcode h site x ->calls_here site f args ->qbb s ev rec x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr.

Import Qz2e7e Qz2e6e Qzdb.

Lemma warm_store_words input ctxt s0 k (s:S) ev rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
executing_stack_state s ev rec ->frame_record ev ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site args x body ls rt v z,
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->qbb s ev rec x ->
Qz7e.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
(preserves_reservations s x bs tx msg fence first /\
packet_reservations x z bs tx msg fence first (fun _ _=>True)) /\
gas_cell z msg 32=gas_cell x msg 32 /\(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr).
Proof.
intros D start Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Vis))as Mx.
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(linked_driver_same_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u H;pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ H))as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site Path)as(bl & Bh & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in Bh;injection Bh as <-;exact Sk. }
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
destruct(store_warm_reserved h x bs pl rows n bo arr tx log builder msg fence first ev kb a b site args
Mh Rh ltac:(rewrite G;exact(proj1(proj1 Ex))) Fr ltac:(rewrite G;exact Key)
ltac:(change sourceBase with 2701131776 in Lo;lia) Space Order All Vis Here)as(Pass & c & d & R & Car & Links).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
split.
{ split.
- intros X R0;exact(Pass X (preserve_reservations_frame s h _ _ _ _ _ E X R0)).
- assert(Base:216<=w2n bs)by(change sourceBase with 2701131776 in Lo;lia).
destruct(linked_driver_same_data x (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first ev c d
eq_refl eq_refl eq_refl (conj R(conj Car Links)))as(_ & (fl & Rows) & _).
pose proof(packet_warm_storage (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first
ev fl c d v Base Mx Fr (proj1(proj1(proj1(proj1 Q)))) (All site x Vis) Rows Links Order R' Run)as Keep.
intros X R0;exact(Keep X (preserve_reservations_frame x (set_locals ls(dec_clock x)) _ _ _ _ _ eq_refl X R0)). }
split.
- exact(storage_warm_root (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first ev v
Mx Fr (proj1(proj1(proj1(proj1 Q)))) (All site x Vis) Links Order R' Run).
- intros addr Low.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' (proj1(proj1(proj1(proj1 Q)))) Fr Links (All site x Vis) Order Run addr
(N.le_trans _ _ _(executing_stack_floor x ev rec(proj1(proj1 Q))) Low)).
Qed.

Theorem store_sites_warm input ctxt s0 k (s:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
executing_stack_state s ev rec ->frame_record ev ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
store_memory lower s ev rec ->store_sites lower s ev rec.
Proof.
intros D start Site Ex Fr L Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Vis))as Mx.
split;[exact(table_write_keys s x z ev rec f args body ls rt v Mx In Q En Run)|].
destruct In as[<-|Other].
2:{ exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time). }
exact(proj2(proj2(warm_store_words input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))).
Qed.

Definition store_packet_calls {F} lower(s:state 64 F)(ev rec watch:word 64):=
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site f args x body ls rt v z,List.In f (List.tl storage_table_writers) ->
lreach opcode h site x ->calls_here site f args ->qbb s ev rec x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
memory z watch=memory x watch.

Definition store_recipient_calls {F} lower(s:state 64 F)(ev rec msg:word 64):=
store_packet_calls lower s ev rec (msg+n2w 32)%w.

Theorem store_recipient_frames input ctxt s0 k (s:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
executing_stack_state s ev rec ->frame_record ev ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
store_recipient_calls lower s ev rec msg ->
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
store_table_word s h ev rec lower (msg+n2w 32)%w.
Proof.
intros D start Site Ex Fr L Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
destruct In as[<-|Other].
- exact(proj1(proj2(warm_store_words input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))).
- exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time).
Qed.

Import Qz2e76.
Theorem store_packet_frames input ctxt s0 k (s:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
executing_stack_state s ev rec ->frame_record ev ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
packet_word s bs tx msg fence first watch ->store_packet_calls lower s ev rec watch ->
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
store_table_word s h ev rec lower watch.
Proof.
intros D start Site Ex Fr L WordAt Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
destruct In as[<-|Other].
- destruct(proj1(warm_store_words input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))as(Pass & Keep).
destruct WordAt as(X & base & len & RT & Own & High & Cell).
exact(proj2(Keep X (Pass X RT)) base len watch Own I High Cell).
- exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time).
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
Import list.
Import pan_commonProps.
Import Qz9b7 Qz222d Qz22b1 Qz1a59 Qz2333 Qz233a Qz115a Qz6b0 Qz889 Qz222e Qz21e4 Qz1d6e Qz2110 Qzdb Qz3 Qz1 Qz16f6 Qz436 Qz1a85 Qz22 Qzd57 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qz7e Qz50 Qz2e73 Qz1a3 Qzd6c Qz1183 Qz5 Qz1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Definition receipt_write_layout {F}(s:state 64 F)msg:=
exists bs pl rows n bo arr tx log builder fence first target kb,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
has_word s(strlit "addr")target /\has_word s(strlit "key")kb /\
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) /\
forall account after v,reached body s(function_body guestFn_get_account_optional)account ->
state_frame account=state_frame s ->has_word account(strlit "addr")target ->
evaluate(function_body guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->
exists prior address lo items,
floored_rows after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Theorem set_storage_recipient input ctxt s0 k lower s t msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
receipt_write_layout s msg ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start Visit U P (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & target & kb &
Tables & Sponge & B & L & Addr & Key & Route & Post) Run Time.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
destruct(Post account after v At Entry Arg Read)as(prior & address & lo & items & Ra).
pose proof(rt_same s account _ _ _ _ _ _ _ _ _ _ _ _ Tables (f_equal (@memory 64 _) Entry)
(f_equal (@globals 64 _) Entry)(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry))as Ta.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
assert(Witness:forall x y rv,reached body s after_block_read x ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->
records_effect bs pl rows n bo arr tx log builder msg fence first x y).
{
intros x y rv AtW Rm Wit.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Where)as(bs' & nib & Found & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in Found;injection Found as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Wit)as Tl.
destruct(returning_witness_block_heap_effect input ctxt s0 k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) ltac:(lia) Nib Before Wit)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(records_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt s0 k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm ltac:(lia) Nib Before Wit) H Dom Be Keep). }
assert(Both:call_records account after tx msg /\
(created_key en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64))).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- pose proof(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)as Ca.
destruct(created_key_reads account bs tx msg fence first target Ca
(read_indexes_state_frame s account bs tx Entry Ix))as(Kp & Kb).
split.
+ refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first body s M
(fun z=>call_records account z tx msg) _ _ _ _ account after target v At Ta Kp Kb Arg Read
(call_records_frame account account tx msg eq_refl))).
* intros x y _ E I;exact(call_records_trans account x y tx msg I(call_records_frame x y tx msg E)).
* intros x y addr R T Mx _ A Mark I.
exact(call_records_trans account x y tx msg I(call_records_read x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr R T (or_introl eq_refl)(or_introl eq_refl) Mx A Mark)).
* intros x y addr rv R T Mx _ _ Mark I.
exact(call_records_trans account x y tx msg I(call_records_block x y bs pl rows n bo arr tx log builder msg fence first rv R T Mx Mark)).
* intros x y rv Reach R Body I;destruct(Witness x y rv Reach R Body)as(T & Pass).
exact(conj T(call_records_trans account x y tx msg I Pass)).
+ left;refine(created_key_keep after en bs tx msg fence first target
(preserve_reservations_frame after en bs tx msg fence first Frame) _).
refine(created_key_keep account after bs tx msg fence first target _ Ca).
exact(resident_reservations input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target Kp Kb Arg Ta).
- split;[|right;exact Pos].
exact(proj2(records_optional bs pl rows n bo arr tx log builder msg fence first body s M Witness
account after target v At Ta
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Read)). }
destruct Both as(Pass & Pos).
pose proof(call_records_trans s account after tx msg (call_records_frame s account tx msg Entry) Pass)as Save.
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
pose proof(rows_frame_step after en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Frame Ra)as Re.
assert(Low:88<=w2n log)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
pose proof(receipt_storage_update en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
Me Re B Low L Ad K Ox Pos Tail)as Keep.
destruct Save as(Saved & _);unfold gas_cell in *.
rewrite(f_equal memory Exit:memory t=memory fin),Keep,(f_equal memory Frame:memory en=memory after);exact Saved.
Qed.
End Qz2e84.

Module Qz2e85.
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
Import Qz1cc4 Qz216a Qz1cc2 Qz109f Qzdb Qz3 Qz1 Qz1bf Qz1baa Qz1688 Qz1f25 Qzdfe Qz1aa8 Qz60f Qz19d Qz31f Qz7e Qz12f9 Qz50 Qz2e7b Qz2e7c Qz2e7a Qz1a3 Qz5 Qz9fd Qz100d Qz1d Qz2e83.
Import Qz248f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import list.
Import ListNotations.
Import Qz2e84.

Definition store_read_layout {F}(start c:state 64 F)msg (original:bool):=
exists ws item kb bs pl rows n bo arr tx log builder fence first,
witness_cache_after_workspaces start ws /\w2n ws<=w2n msg /\apart_from(recipient_region msg)item /\
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first /\
if original then exists addr,readable_block c bs addr /\has_word c(strlit "addr")addr
else storage_key_order bs tx.

Definition store_table_duties {F}(start:state 64 F) lower (s:state 64 F) ev rec msg:=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
forall site f args x body ls rt v z,List.In f (List.tl storage_table_writers) ->
lreach (function_body guestFn_op_sstore)h site x ->calls_here site f args ->qbb s ev rec x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(f=strlit "get_storage_original" ->store_read_layout start(set_locals ls(dec_clock x))msg true) /\
(f=strlit "get_storage" ->store_read_layout start(set_locals ls(dec_clock x))msg false) /\
(f=strlit "set_storage" ->receipt_write_layout(set_locals ls(dec_clock x))msg).

Theorem store_calls_from_layout input ctxt s0 k lower (s:S) ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
store_table_duties start lower s ev rec msg ->store_recipient_calls lower s ev rec msg.
Proof.
intros D start Site U P Cut Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time)as(Old & Current & Write).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Enter.
pose proof(reached_trans _ _ _ _ _ _ At Enter)as Visit.
assert(Cs:code s=guest_table)by exact(path_code Qz1d.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Site).
pose proof(lreach_code _ _ _ _ (path_code _ _ Cs _ _ At) Lex)as C.
destruct In as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP guest_table(strlit "get_storage_original")=Some
([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_get_storage_original,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Old eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & Work & Low & Sep & Cache & addr & Key & Addr).
exact(original_recipient input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first addr v ws item kb
D Site Visit U P Cut Work Low Sep Cache Key Addr Run).
- assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Current eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & Work & Low & Sep & Cache & Order).
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site Visit)as(b & Hb & Sk).
pose proof Cache as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
rewrite Bs in Hb;injection Hb as <-.
exact(current_recipient input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first v ws item kb
D Site Visit U P Cut Work Low Sep Cache Sk Order Run).
- assert(Fn:FLOOKUP guest_table(strlit "set_storage")=Some
([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(function_body guestFn_set_storage,One)))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
exact(set_storage_recipient input ctxt s0 k lower _ z msg v D
(reached_trans _ _ _ _ _ _ Site Visit) U P (Write eq_refl) Run Time).
Qed.
End Qz2e85.

Module Qz2e86.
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
Import Qz1cc4 Qz216a Qz1cc2 Qz109f Qzdb Qz3 Qz1 Qz1bf Qz1baa Qz1688 Qz1f25 Qzdfe Qz1aa8 Qz60f Qz19d Qz31f Qz7e Qz12f9 Qz50 Qz2e7b Qz2e7c Qz2e7a Qz1a3 Qz5 Qz9fd Qz100d Qz1d Qz2e83.
Import Qz248f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import list.
Import ListNotations.
Import Qz2e75 Qzf0b Qz67b.

Definition packet_read_layout {F}(start c:state 64 F)msg watch (original:bool):=
exists ws item kb bs pl rows n bo arr tx log builder fence first X base len,
runtime_tables_owning c bs tx msg fence first X /\X base len /\contained_word base len watch /\
w2n msg+176<=w2n base /\216<=w2n bs /\
witness_cache_after_workspaces start ws /\w2n ws<=w2n base /\apart_from(watched_region base len)item /\
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first /\
if original then exists addr,readable_block c bs addr /\has_word c(strlit "addr")addr
else storage_key_order bs tx.

Definition packet_table_duties {F}(start:state 64 F) lower (s:state 64 F) ev rec msg watch:=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
forall site f args x body ls rt v z,List.In f (List.tl storage_table_writers) ->
lreach (function_body guestFn_op_sstore)h site x ->calls_here site f args ->qbb s ev rec x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(f=strlit "get_storage_original" ->packet_read_layout start(set_locals ls(dec_clock x))msg watch true) /\
(f=strlit "get_storage" ->packet_read_layout start(set_locals ls(dec_clock x))msg watch false) /\
(f=strlit "set_storage" ->receipt_write_packet_layout(set_locals ls(dec_clock x))msg watch).

Theorem packet_calls_from_layout input ctxt s0 k lower (s:S) ev rec msg watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
packet_table_duties start lower s ev rec msg watch ->store_packet_calls lower s ev rec watch.
Proof.
intros D start Site U P Cut Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time)as(Old & Current & Write).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Enter.
pose proof(reached_trans _ _ _ _ _ _ At Enter)as Visit.
assert(Cs:code s=guest_table)by exact(path_code Qz1d.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Site).
pose proof(lreach_code _ _ _ _ (path_code _ _ Cs _ _ At) Lex)as C.
destruct In as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP guest_table(strlit "get_storage_original")=Some
([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_get_storage_original,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Old eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & X & base & len & RT & Own & Cell & High & Floor & Work & Low & Sep & Cache & addr & Key & Addr).
exact(original_packet_word input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first addr v ws item kb X base len watch
D Site Visit U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Current eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & X & base & len & RT & Own & Cell & High & Floor & Work & Low & Sep & Cache & Order).
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site Visit)as(b & Hb & Sk).
pose proof Cache as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
rewrite Bs in Hb;injection Hb as <-.
exact(current_packet_word input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch
D Site Visit U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run).
- assert(Fn:FLOOKUP guest_table(strlit "set_storage")=Some
([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(function_body guestFn_set_storage,One)))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
exact(set_storage_packet input ctxt s0 k lower _ z msg watch v D
(reached_trans _ _ _ _ _ _ Site Visit) U P (Write eq_refl) Run Time).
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
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz216a Qz3 Qz1bf Qz1f25 Qz31f Qz7e Qz50 Qz2e75 Qz2e85 Qz2e86 Qz2e7a Qzf0b Qz5 Qz67b Qz9fd Qz100d Qz162 Qzc31.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import list.
Import ListNotations.
Definition cache_packet_word {F}(c:state 64 F)msg watch:=
exists bs tx fence first X base len,
216<=w2n bs /\runtime_tables_owning c bs tx msg fence first X /\
X base len /\w2n msg+176<=w2n base /\contained_word base len watch /\
forall hp ws item,witness_storage_cache c hp ws item ->apart_from(watched_region base len)item.

(* The frame boundaries are existential in store_read_layout. Only the
   block and transaction handles must agree, via the two globals. *)
Lemma packet_read_owned {F}(start c:state 64 F)msg original watch:
store_read_layout start c msg original ->cache_packet_word c msg watch ->
packet_read_layout start c msg watch original.
Proof.
intros (ws & item & kb & bs' & pl & rows & n & bo & arr & tx' & log & builder & f & i &
Work & Low & _ & Cache & Read)
(bs & tx & fence & first & X & base & len & Floor & RT & Own & High & Cell & Gap).
pose proof Cache as((hp & _ & _ & _ & _ & Ready) & _ & _ & top & _ & _ & _ &
(P & _ & _ & _ & TF & FM & MF & FH & B & T & _) & _).
pose proof RT as(h & os & fs & ws0 & H & A & Max & BL & _ & _ & _ & _ & Bs & Ts & Rest).
rewrite Bs in B;injection B as <-.
rewrite Ts in T;injection T as <-.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(R:runtime_tables_owning c bs tx msg f i X).
{ exists h,os,fs,ws0;do 10(split;[assumption|]);exact Rest. }
exists ws,item,kb,bs,pl,rows,n,bo,arr,tx,log,builder,f,i,X,base,len.
assert(Lo:w2n ws<=w2n base)by lia.
exact(conj R(conj Own(conj Cell(conj High(conj Floor(conj Work(conj Lo
(conj (Gap hp ws item Ready)(conj Cache Read))))))))).
Qed.

Definition packet_store_sites {F}(s:state 64 F) lower ev rec msg watch:=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
forall site f args x body ls rt v z,List.In f (List.tl storage_table_writers) ->
lreach (function_body guestFn_op_sstore)h site x ->calls_here site f args ->qbb s ev rec x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(f=strlit "get_storage_original" \/f=strlit "get_storage" ->
cache_packet_word (set_locals ls(dec_clock x))msg watch) /\
(f=strlit "set_storage" ->receipt_write_packet_layout(set_locals ls(dec_clock x))msg watch).

Lemma packet_duties_from_reads {F}(start s:state 64 F) lower ev rec msg watch:
store_table_duties start lower s ev rec msg ->packet_store_sites s lower ev rec msg watch ->
packet_table_duties start lower s ev rec msg watch.
Proof.
intros Tables Sites h At E site f args x b ls rt v z In L Call Q En Run Time.
destruct(Tables h At E site f args x b ls rt v z In L Call Q En Run Time)as(Old & Current & _).
destruct(Sites h At E site f args x b ls rt v z In L Call Q En Run Time)as(Own & Write).
split;[|split;[|exact Write]].
- intro Is;exact(packet_read_owned _ _ _ _ _ (Old Is)(Own(or_introl Is))).
- intro Is;exact(packet_read_owned _ _ _ _ _ (Current Is)(Own(or_intror Is))).
Qed.
End Qz2e87.

Module Qz2e88.
Import Qz2132 Qz2133.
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
Import Qz1ace Qz1cba Qz1ef2 Qz1a59 Qzdb Qz3 Qz2e5e Qz2e62 Qz1bf Qz22 Qz1baa Qz1f25 Qzf23 Qz17 Qz2ff Qz31f Qz7e Qz50 Qzefa Qz2e6f Qz2e71 Qz2e72 Qz2e87 Qz2e75 Qz1b90 Qz1b0a Qz9fa Qz1a3 Qz5 Qz67b Qz9fd Qz100d Qz1d Qz9ec Qz6b7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Import ListNotations.

Definition high_cache_gap {F}(s:state 64 F) (msg:word 64) (frames:list(word 64*word 64)) :=
forall ws item,live_cache s ws item ->forall p r,List.In(p,r)frames ->
forall base len,relocated_segment s p base len ->
forall d size,instance_segments item d size ->w2n msg+176<=w2n d ->segment_apart base len d size.

Theorem packet_at_original input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first frames:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain s bs tx msg fence first frames ->high_cache_gap s msg frames ->
forall p r,List.In(p,r)frames ->forall base len,relocated_segment s p base len ->
forall watch,contained_word base len watch ->
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site x args ls,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
cache_packet_word (set_locals ls(dec_clock x))msg watch.
Proof.
intros D start Sys (ev & rec & a & b & Fr & _ & _ & Stack & L) Head (X & RX & Bound) Clear
p r I base len Rel watch Cell h At E site x args ls Lex Here.
destruct(Bound p r I base len Rel)as(Own & High).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Sys)as(block & kb & Low & _ & BL & Key & Fit).
pose proof(proj1 L)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in BL;injection BL as <-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb))in Key.
change(2701131776<=w2n kb)in Low.
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Sys Head Key)
as(Order & ws & cache & WS & Work & PW & Loc & Placed & Cache & _).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St & Lh).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u Visit.
pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Visit))as Hit.
destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Sys Hit)as(bs0 & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Hit),Bs in Hb;injection Hb as <-;exact Sk. }
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal (@globals _ _) E:globals h=globals s)).
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
pose proof(reservations_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
Mh Lh (proj1 St) Fr Kb ltac:(lia) Fit Order All Ch x site args ls Lex Here X
(preserve_reservations_frame s h bs tx msg fence first E X RX))as Rc.
assert(Min:216<=w2n bs)by lia.
exists bs,tx,fence,first,X,base,len;refine(conj Min(conj Rc(conj Own(conj High(conj Cell _))))).
destruct(receipt_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
Mh Lh (proj1 St) Fr Kb ltac:(lia) Fit Order All Ch x site args Lex Here)as(_ & Cx & _).
set(c:=set_locals ls(dec_clock x)).
pose proof(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)as Cc.
destruct(proj1 Cc)as(top & _ & _ & _ & _ & K & (_ & Sl) & _ & _ & B & V & Str & T).
intros hp w q (K' & (_ & Sl') & _ & _ & B' & V' & Str' & T').
change(FLOOKUP(globals c)(strlit "ws")=Some(ValWord w))in K'.
rewrite K in K';injection K' as <-.
assert(Eq:q=cache).
{ refine(reusable_address_unique c hp top q cache
(conj B'(conj V'(conj Str'(fresh_contents_reusable _ _ _ _ _ _ T'))))
(conj B(conj V(conj Str(fresh_contents_reusable _ _ _ _ _ _ T)))) _).
change(gas_cell c ws 32=panSem.Word(table_address q))in Sl';congruence. }
subst q;intros u m d size (-> & ->) Hit;destruct(proj2(proj2(Loc d size Hit)))as[Above|Below].
- exact(Clear ws cache (proj1 Cache) p r I base len Rel d size Hit Above).
- right;lia.
Qed.

Definition packet_store_write {F}(s:state 64 F) lower ev rec msg watch:=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
forall site args x body ls rt v z,
lreach (function_body guestFn_op_sstore)h site x ->calls_here site (strlit "set_storage") args ->qbb s ev rec x ->
Qz7e.entry_call x (strlit "set_storage") args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
receipt_write_packet_layout(set_locals ls(dec_clock x))msg watch.

Lemma store_sites_with_original {F}(s:state 64 F) lower ev rec msg watch:
(forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site x args ls,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
cache_packet_word (set_locals ls(dec_clock x))msg watch) ->
(forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site args x body ls rt v z,lreach opcode h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(forall u ol,lreach opcode h original_phrase u ->cache_packet_word(set_locals ol(dec_clock u)) msg watch) ->
cache_packet_word(set_locals ls(dec_clock x))msg watch) ->
packet_store_write s lower ev rec msg watch ->
packet_store_sites s lower ev rec msg watch.
Proof.
intros Original Current Later h At Eq site f args x body ls rt v z Which Lex Here Frame En Run Low.
destruct Which as[<-|Rest].
- split;[intro;exact(Original h At Eq site x args ls Lex Here)|intro Bad;discriminate Bad].
- destruct Rest as[<-|[<-|[]]].
+ split;[|intro Bad;discriminate Bad].
intros _. apply(Current h At Eq site args x body ls rt v z Lex Here En Run Low).
intros u ol Visit;exact(Original h At Eq original_phrase u read_args ol Visit (conj eq_refl eq_refl)).
+ split;[intros[Bad|Bad];discriminate Bad|].
intros _;exact(Later h At Eq site args x body ls rt v z Lex Here Frame En Run Low).
Qed.
End Qz2e88.

Module Qz2e89.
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
Import Qzdb Qzd9 Qz3 Qz455 Qz1 Qz7f Qzd8a Qz50 Qz5 Qz1a2 Qz8c Qz131.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma payment_flag {F}(s:state 64 F) child w:
has_word s(strlit "child")child ->
eval s(Cmp asm.Equal(child_gas_load 160)(panLang.Const(n2w 0)))=Some(ValWord w) ->
negb(bool_decide(w=n2w 0))=true ->
gas_cell s child 160=panSem.Word(n2w 0).
Proof.
intros Kid Test B;cbn[eval]in Test.
destruct(eval s(child_gas_load 160))as[[[err]| | ]|]eqn:Read;try discriminate Test.
change(Some(ValWord(if asm.word_cmp asm.Equal err(n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
cbn[asm.word_cmp]in Test;destruct(bool_decide(err=n2w 0))eqn:C in Test.
- apply bool_decide_spec in C;subst err.
exact(read_cell_word _ _ _ _ (Qz1.increment_eval s _ _ (n2w 160) Kid) Read).
- injection Test as <-;discriminate B.
Qed.

Lemma payment_clean_epilogue {F}(mid ep:state 64 F) child:
code mid=guest_table ->active_child mid child ->gas_cell mid child 160=panSem.Word(n2w 0) ->
evaluate(Qz455.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid.
Proof.
intros C Active Flag Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock mid))in *.
cbv[function_body guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(seq_return_after _ _ _ _ _(fun x y v H=>falls_through_sound p eq_refl x y _ H)Body)as(m & Choose & End)end.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-.

rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of Choose with context[eval en ?test]=>
change test with (Cmp asm.NotEqual(gas_load(strlit "ev")160)(panLang.Const(n2w 0))) in Choose end.
cbn[eval]in Choose.
destruct(eval en(gas_load(strlit "ev")160))as[[[err]| | ]|]eqn:Read;try discriminate Choose.
pose proof(read_cell_word _ _ _ _ (gas_address_eval en _ child 160 Active) Read)as E.
change(gas_cell mid child 160=panSem.Word err)in E;rewrite Flag in E;injection E as <-.
change(evaluate(panLang.Skip,en)=(None,m))in Choose.
rewrite evaluate_eqn in Choose;injection Choose as <-;reflexivity.
Qed.
End Qz2e89.

Module Qz2e8a.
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
Import Qz66d Qz2504 Qz2503 Qz2505 Qz2029 Qzdb Qz3 Qz1 Qz46 Qze5 Qzdf8 Qzd8a Qz45b Qz17 Qz1793 Qz2ff Qz67e Qz7e Qz9ff Qz51 Qz1a74 Qz18a4 Qz1a3 Qzf0b Qz67b Qz256b Qz162 Qzde9 Qz189c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Lemma payment_reserved_query {F}(x:state 64 F)bs tx msg fence first key:
reserved_address_key x bs tx msg fence first key ->
exists wide,runtime_tables_owning x bs tx msg fence first wide /\owned_query 20 wide key.
Proof.
intros(Al & wide & Tables & Held);exists wide;split;[exact Tables|].
destruct Tables as(hp & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits key 24 Held)as(_ & _ & Bound);pose proof(w2n_lt hp).
split;[lia|];intros a(j & J & ->);exists key,24;split;[exact Held|].
unfold Qz67b.contained_word;rewrite(query_cell_address key 20 j)by lia.
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.div_mod(w2n key+j)8 ltac:(lia)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(lia));lia.
Qed.

Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
(* A nested creation can allocate its target after the outer message.
   Reserve that target only during the code update. *)
Definition payment_code_target (x:state 64 F):=exists key (wide:word 64->N->Prop),
has_word x(strlit "addr")key /\
runtime_tables_owning x bs tx msg fence first wide /\owned_query 20 wide key.

Definition payment_publications(root:prog 64):=forall x fin hp len v,
reached root entry(function_body guestFn_set_code)x ->
payment_code_target x ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
reg x /\caller_table_links x ->reg fin /\caller_table_links fin.

Definition payment_deposit_targets child:=exists pm key,
has_word entry(strlit "child")child /\has_word entry(strlit "msg")pm /\
gas_cell entry pm 32=Word key /\w2n child+280<=w2n(pm+n2w 32)%w /\
reserved_address_key entry bs tx msg fence first key.

Theorem payment_child_deposit (last:state 64 F) child r:
mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet ->
active_child entry child ->frame_record child ->
(forall v,r=Some(panSem.Return v) ->payment_deposit_targets child) ->
payment_publications (function_body guestFn_create_finish) ->evaluate(function_body guestFn_create_finish,entry)=(r,last) ->
finish_or_error r ->lower<=clock last ->reg entry /\caller_table_links entry ->reg last /\caller_table_links last.
Proof.
intros M Owned Room Active ChildPlaced Targets Publish Run Flow Time Init.
set(P:=fun s:state 64 F=>reg s /\caller_table_links s).
assert(P0:P entry)by exact Init.
assert(Heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit).
{ intros s ((G & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I (R & W);split;[exact(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
exact(payment_runtime_frame s t bs tx msg fence first owns h h (proj1 R) Fr W). }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as(pm & key & Ch & Ms & Cell & Above & Held).
destruct(normal_install_prefix entry last child pm ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
destruct(Heap _ P0)as(hp & H & Al & Cap).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(proj1 Fee);exact H).
destruct(install_target c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Fr & Gl & Body & Close & (m & addr & LocalMsg & Addr & Read) & High).
unfold has_word in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(fee_then_install entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(install_high entry c x child _ Fee Gl High)as(_ & Keep).
unfold gas_cell in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_ & Roof & _);rewrite(frame_slot_offset child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:payment_code_target x).
{ destruct(payment_reserved_query entry bs tx msg fence first key Held)as(wide & Tables & Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:reg x).
{ refine(registered_table_heap_frame entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M (proj1 Init) Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(conj Rx(payment_runtime_frame entry x bs tx msg fence first owns _ _ (proj1(proj1 Init)) Step (proj2 Init))))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
apply(Move y last (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M Hit)));[| | |exact Py].
+ rewrite <-Back;exact(f_equal (@memory_globals _)Close).
+ rewrite D,<-(f_equal (@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+ rewrite B,<-(f_equal (@be _ _)Close:be done_=be y),Bi,(Qzdf8.reached_byte_order _ _ _ _ Visit);reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(caught_deposit_prefix P child ChildPlaced Move Heap Transfer entry last err M (conj P0 Active) Run).
Qed.
End Registration.

Lemma payment_publications_reach {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop) root p y:
reached root entry p y ->payment_publications entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns root ->
payment_publications y lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p.
Proof.
intros Path All x fin hp len v Hit.
exact(All x fin hp len v(reached_trans _ _ _ _ _ _ Path Hit)).
Qed.
End Qz2e8a.

Module Qz2e8b.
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
Import Qz1c81 Qz100e.
Import Qz100d Qz1c80 Qz101c Qz151 Qzdb Qz31f Qz5 Qz3 Qz1.
Import Qz2058 Qz1c2b Qzd8a Qz50 Qz7e.
Import extra.
Import Qz1a59 Qz256b Qz2e8a.
Import Qz2e89.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Lemma payment_creation_caller {F}(e u:state 64 F) q args rec kind child pm:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 16=panSem.Word kind ->active_child e child ->
gas_cell e rec 40=panSem.Word pm ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "create_finish")args ->
kind=n2w 2 /\gas_cell e child 160=panSem.Word(n2w 0) /\state_frame u=state_frame e /\
args=[Var Local(strlit "msg");Var Local(strlit "child")] /\
has_word u(strlit "msg")pm /\has_word u(strlit "child")child.
Proof.
intros Cur Tag Active Field R Here.
destruct(decide(kind=n2w 2))as[Eq|Other].
2:{ exfalso;exact(Qz2058.message_no_create e u q args rec kind Cur Tag Other R Here). }
split;[exact Eq|].
pose proof(Qz100d.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;contradiction. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.

change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;unfold active_child in Active;rewrite Active in Ev0;injection Ev0 as <-.
lazymatch type of Ev3 with eval ?sn _=Some ?a =>
assert(T:a=ValWord pm)by(apply(record_value sn rec 40 pm a);[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3]) end.
subst v3.
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Br in Rb,Pb.
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(k & Test2 & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
split.
{ lazymatch type of Test2 with eval ?sn _=Some _=>
refine(payment_flag sn child k _ Test2 Br2);
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity end. }
adv Pa Ra Here.
destruct(lreach_first_step _ _ _ _ Ra)as[(-> & ->)|(p & s & Step & Sub)].
- split;[reflexivity|split;[exact(eq_sym(proj2 Here))|]].
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- inversion Step;subst;exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Sub Here)as I;vm_compute in I;exact I.
Qed.

Definition payment_creation_record {F}(e:state 64 F)bs tx msg fence first (child:word 64) rec:=
exists kind pm,gas_cell e rec 16=panSem.Word kind /\gas_cell e rec 40=panSem.Word pm /\
(kind=n2w 2 ->gas_cell e child 160=panSem.Word(n2w 0) ->exists key,gas_cell e pm 32=panSem.Word key /\
w2n child+280<=w2n(pm+n2w 32)%w /\reserved_address_key e bs tx msg fence first key).

Theorem payment_creation_at_finish {F}(e u:state 64 F) q args rec child bs tx msg fence first b ls rt:
code u=guest_table ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->active_child e child ->
payment_creation_record e bs tx msg fence first child rec ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "create_finish")args ->
Qz7e.entry_call u(strlit "create_finish")args b ls rt ->
let call:=set_locals ls(dec_clock u)in
active_child call child /\payment_deposit_targets call bs tx msg fence first child.
Proof.
intros C Cur Active (kind & pm & Tag & Field & Held) R Here (vs & V & L & _) call.
destruct(payment_creation_caller e u q args rec kind child pm Cur Tag Active Field R Here)
as(Eq & Clean & Frame & -> & Message & Kid).
destruct(Held Eq Clean)as(key & Cell & Above & Own).
cbn[extra.OPT_MMAP eval]in V;rewrite Message,Kid in V;injection V as <-.
assert(Fn:FLOOKUP guest_table(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(function_body guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as <- <- <-|discriminate L].
split;[change(active_child(state_frame u)child);rewrite Frame;exact Active|].
exists pm,key;split;[reflexivity|split;[reflexivity|]].
split;[change(gas_cell(state_frame u)pm 32=panSem.Word key);rewrite Frame;exact Cell|].
split;[exact Above|].
exact(reserved_address_key_keep e call bs tx msg fence first key
(preserve_reservations_frame e call bs tx msg fence first Frame) Own).
Qed.
End Qz2e8b.

Module Qz2e8c.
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

Import Qz22b1 Qz1a59 Qz1a6b Qz2304 Qz1f55 Qzdb Qz455 Qz44c Qz150 Qz46 Qze5 Qz2e3 Qzd8a Qz50 Qz2e89 Qz2e8b Qz5 Qz256b Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition payment_finish_frames {F}(en:state 64 F)bs tx msg fence first:=
exists child rec parent,active_child en child /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record child /\frame_record parent /\
payment_creation_record en bs tx msg fence first child rec.

Definition payment_created_head {F}(pre:state 64 F)bs tx msg fence first:=
forall child rec parent prev pm rest,
current_chain pre child rec ((parent,prev)::rest) ->
frame_link pre rec parent prev (n2w 2) pm ->
gas_cell pre child 160=panSem.Word(n2w 0) ->
exists key,gas_cell pre pm 32=panSem.Word key /\
w2n child+280<=w2n(pm+n2w 32)%w /\reserved_address_key pre bs tx msg fence first key.

(* In the only arm needing the target, frame_epilogue did not run
   state_restore. The key reservation therefore comes directly from pre. *)
Lemma payment_finish_head {F}(start pre a ep en:state 64 F)bs tx msg fence first:
code a=guest_table ->state_frame a=state_frame pre ->
banked_buffer_head start pre ->payment_created_head pre bs tx msg fence first ->
evaluate(Qz455.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->state_frame en=state_frame ep ->
epilogue_protected a ep ->payment_finish_frames en bs tx msg fence first.
Proof.
intros C Same Bank Held Run Test Entry Protected.
pose proof(epilogue_trans pre a en(epilogue_frame pre a Same)
(epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as Through.
destruct(selected_parent start pre ep en Bank Test Entry Through)
as(child & rec & parent & prev & kind & pm & rest & Chain & Link & _ & Fc & _ & _ & _ & Fp & _ & Act & Cur & Par & _ & Kind & Message).
exists child,rec,parent;refine(conj Act(conj Cur(conj Par(conj Fc(conj Fp _))))).
exists kind,pm;refine(conj Kind(conj Message _)).
intros Eq Clean;subst kind.
assert(Zero:gas_cell pre child 160=panSem.Word(n2w 0)).
{ unfold gas_cell in Clean;rewrite(proj1 Through)in Clean;[exact Clean|].
change(w2n heap_limit)with scratchStart.
destruct Fc as(Low & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
assert(A:active_child a child)by(change(active_child(state_frame a)child);rewrite Same;exact(proj1 Chain)).
assert(Z:gas_cell a child 160=panSem.Word(n2w 0))by(change(gas_cell(state_frame a)child 160=panSem.Word(n2w 0));rewrite Same;exact Zero).
pose proof(eq_trans Entry(eq_trans(payment_clean_epilogue a ep child C A Z Run) Same))as Frame.
destruct(Held child rec parent prev pm rest Chain Link Zero)as(key & Cell & Above & Al & Own).
exists key;split;[exact(eq_trans(f_equal(fun z:state 64 F=>gas_cell z pm 32) Frame) Cell)|].
split;[exact Above|exact(reserved_address_key_keep pre en bs tx msg fence first key
(preserve_reservations_frame pre en bs tx msg fence first Frame)(conj Al Own))].
Qed.
End Qz2e8c.

Module Qz2e8d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qz21c2 Qz22b1 Qz2313 Qzdb Qz13d2 Qz13cd Qz46 Qz1c5 Qz1c6 Qz2e3 Qzd8a Qzf43 Qzf Qz13a3 Qz2e8c Qz463 Qz2cd Qz2db Qz1b08.
Import Qz256b.
Open Scope N_scope.
Local Opaque evaluate.

Section Targets.
Context {F:Type}(bs tx msg fence first:word 64).
Local Abbreviation S:=(state 64 F).

Definition payment_saved_key (s:S) p r:=
gas_cell s r 16=panSem.Word(n2w 2) ->
forall pm,gas_cell s r 40=panSem.Word pm ->
exists key,gas_cell s pm 32=panSem.Word key /\
w2n (p:word 64)+280<=w2n(pm+n2w 32)%w /\created_key s bs tx msg fence first key.

Definition payment_key_stack (s:S):=
forall ev rec tail,current_chain s ev rec tail ->
forall p r,List.In(p,r)((ev,rec)::tail) ->payment_saved_key s p r.

Lemma payment_active_key s:payment_key_stack s ->payment_created_head s bs tx msg fence first.
Proof.
intros Keys child rec parent prev pm rest Chain (_ & _ & Tag & Field) _.
destruct(Keys child rec _ Chain child rec (or_introl eq_refl) Tag pm Field)as(key & Addr & Gap & Al & _ & Held).
exists key;exact(conj Addr(conj Gap(conj Al Held))).
Qed.

Lemma payment_key_seed (s:S):root_structure s ->payment_key_stack s.
Proof.
intros(e & r & E & R & Tag) ev rec tail (A & B & Ch).
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root s e r Tag))as Eq.
injection Eq as ->;intros p q [Z|[]] T;injection Z as <- <-.
rewrite Tag in T;discriminate T.
Qed.

Lemma payment_key_chain (s:S) ev rec tail:
current_chain s ev rec tail ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->payment_saved_key s p r) ->payment_key_stack s.
Proof.
intros (A & B & Chain) Good e r fs (E & R & Other).
rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Chain _ Other)as Eq;injection Eq as <-;exact Good.
Qed.

Lemma payment_key_observed (s t:S) ev rec tail root stack:
nested_frames root stack ((ev,rec)::tail) ->observed_equal s t ev rec ->
preserves_regions s t bs tx msg fence first ->
forall p r,List.In(p,r)((ev,rec)::tail) ->payment_saved_key s p r ->payment_saved_key t p r.
Proof.
intros N Obs Pass p r I Old Tag pm Field.
pose proof(proj1(nested_link_cells _ _ _ _ _ N))as Links.
assert(Keep:forall i,List.In i link_offsets ->gas_cell t r i=gas_cell s r i)
by(intros i W;exact(Obs _ (Links (p,r) I i W))).
rewrite Keep in Tag,Field by(cbn;tauto).
destruct(Old Tag pm Field)as(key & Cell & Above & Held).
exists key;split;[|exact(conj Above(created_key_regions s t bs tx msg fence first key Pass Held))].
unfold gas_cell;rewrite Obs;[exact Cell|].
pose proof(nested_pair_gap _ _ _ N ev rec (or_introl eq_refl)).
assert(High:w2n ev+280<=w2n(pm+n2w 32)%w).
{ destruct I as[E|J];[now injection E as <- <-|].
pose proof(proj1(nested_records_above _ _ _ _ _ N p r J)).
pose proof(nested_pair_gap _ _ _ N p r (or_intror J));lia. }
split;[now right|intro Eq];rewrite Eq in High.
rewrite frame_slot_offset in High by(pose proof(w2n_lt ev);lia);lia.
Qed.

Lemma payment_key_local (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
active_child t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
observed_equal s t ev rec ->preserves_regions s t bs tx msg fence first ->
payment_key_stack s ->payment_key_stack t.
Proof.
intros C N A R Obs Pass Old.
pose proof(proj1(nested_link_cells _ _ _ _ _ N))as Links.
apply(payment_key_chain t ev rec tail(conj A(conj R(transport_spill_links s t ev rec _ _ (proj2(proj2 C)) Links Obs)))).
intros p r I;exact(payment_key_observed s t ev rec tail root stack N Obs Pass p r I (Old ev rec tail C p r I)).
Qed.

Lemma payment_key_pop (s t:S) child top parent prev tail root stack:
current_chain s child top ((parent,prev)::tail) ->nested_frames root stack ((parent,prev)::tail) ->
current_chain t parent prev tail ->observed_equal s t parent prev ->
preserves_regions s t bs tx msg fence first ->payment_key_stack s ->payment_key_stack t.
Proof.
intros C N Ct Obs Pass Old;apply(payment_key_chain _ _ _ _ Ct).
intros p r I;exact(payment_key_observed s t parent prev tail root stack N Obs Pass p r I (Old child top _ C p r (or_intror I))).
Qed.

Lemma payment_key_push (s t:S) ev rec tail root stack child top:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
current_chain t child top ((ev,rec)::tail) ->observed_equal s t ev rec ->
preserves_regions s t bs tx msg fence first ->payment_saved_key t child top ->
payment_key_stack s ->payment_key_stack t.
Proof.
intros C N Ct Obs Pass New Old;apply(payment_key_chain _ _ _ _ Ct).
intros p r [Eq|I];[injection Eq as <- <-;exact New|].
exact(payment_key_observed s t ev rec tail root stack N Obs Pass p r I (Old ev rec tail C p r I)).
Qed.

(* Only iterations returning to an enabled loop head need the reservation.
   The final iteration can release the message and all suspended targets. *)


End Targets.
End Qz2e8d.

Module Qz2e8e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c5 Qz1c6 Qzf43 Qzf Qz2a3 Qz2c4 Qz10 Qz7e Qz50 Qz5 Qzc Qz9d3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
(* Every earlier enabled iteration in the same execution already returned
   the live invariant. A later site can use those states without assuming
   preservation for arbitrary starts or subsequent iterations. *)
Inductive live_history {F}(Live:state 64 F->Prop)(s:state 64 F):state 64 F ->Prop:=
| history_entry:live_history Live s (initial_frames s)
| history_next x y:live_history Live s x ->Qzf43.driver_prefix s x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
Live x ->(enters_loop frame_guard y=true ->Live y) ->live_history Live s y.

Theorem history_continuing_invariant {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,state_frame y=state_frame x ->Live x ->Live y) ->
(forall x y:state 64 F,state_frame y=state_frame x ->Result x ->Result y) ->
Live s ->Result s ->
(forall x y j,(exists pre,Qzf43.driver_prefix s pre /\live_history Live s pre /\enters_loop frame_guard pre=true /\x=dec_clock pre) ->reached driver s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->
source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->Live x ->
Result y /\(enters_loop frame_guard y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(source_work_total statement_steps driver s)as(k & W).
destruct(run_frames_trace s t rv k Run W)as(fin & j & Trace & End & _);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->Qzf43.driver_prefix s u ->live_history Live s u ->reached driver s frame_loop u ->Result u ->(enters_loop frame_guard u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix History At Before More;[exact Before|].
destruct(frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step (dec_clock x)y j' (ex_intro _ x(conj Prefix(conj History(conj On eq_refl)))) Inside Iter Cost ltac:(lia) (Lf x (dec_clock x) eq_refl (More On)))as(R & L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|exact(history_next Live s x y History Prefix On Iter (More On) L)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter (or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace (prefix_entry s) (history_entry Live s) (reaches_frame_loop s));[exact(Rf s (initial_frames s) eq_refl R0)|intros _;exact(Lf s (initial_frames s) eq_refl L0)].
Qed.
End Qz2e8e.

Module Qz2e8f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz1 Qz1bf Qz1c5 Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz1a74 Qz18a4 Qz18a9 Qz5 Qz162 Qzde9 Qz189c Qz13e8.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition payment_origin (Live:state 64 F->Prop) (s a:state 64 F) lower:=exists pre,
Qzf43.driver_prefix s pre /\enters_loop frame_guard pre=true /\
lower+1<=clock pre /\state_frame a=state_frame pre /\live_history Live s pre.

Definition payment_driver_sites(s:state 64 F)lower :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin L s a lower ->L a ->G b /\(has_word b(strlit "go")(n2w 0) \/L b)) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a lower ->L a ->L b).

Lemma payment_below_heap a out hp:
mapped a ->owns packet bytes ->w2n msg+176<=w2n packet ->
memaddrs out=memaddrs a ->be out=be a ->heap_ptr_at a hp ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->G a ->G out.
Proof.
intros Ma Owned Room Dom Byte H Keys Words (Reg & Links).
pose proof(proj1 Reg)as(h & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
assert(Frame:table_heap_frame a out hp hp).
{ constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words]. }
split.
+ refine(registered_table_heap_frame a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(payment_runtime_frame a out bs tx msg fence first owns hp hp (proj1 Reg) Frame Links).
Qed.

Theorem payment_driver_return(s t:state 64 F)rv lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
L s ->payment_driver_sites s lower ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros M Owned Room Init (Finish & Other) Run Time.
assert(Gf:forall x y,state_frame y=state_frame x ->G x ->G y).
{ intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y E W). }
assert(Lf:forall x y,state_frame y=state_frame x ->L x ->L y).
{ intros x y E (R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y)ev rec);now rewrite E]]]]. }
apply(history_continuing_invariant L G s t rv lower Lf Gf Init (proj1 Init));[|exact Run|exact Time].
intros x y j (pre & Prefix & History & On0 & ->) At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(frame_loop_enter _ On0)as(w & _ & _ & Pos);lia. }
destruct(iteration_launch_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- assert(Origin:payment_origin L s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj Frame History))))).
destruct(Finish _ _ Site Done End Cut Origin (Lf _ _ Frame Before))as(Z & [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact Z]].
+ intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word (dec_clock pre) fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Origin:payment_origin L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj eq_refl History))))).
assert(Next:L out).
{ destruct(classic(priced_stack_at a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Cut Origin La)].
destruct La as(Ga & ev & rec & Fr & Low & Gap & St).
pose proof(proj1(proj1 Ga))as(hp & os & fs & ws0 & Ptr & _ & Max & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(priced_dispatch_footprint a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
split;[exact(payment_below_heap a out hp Ma Owned Room Dom Byte Ptr K W Ga)|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Driver.
End Qz2e8f.

Module Qz2e90.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qz1c53 Qz21c2 Qz239d Qz239f Qz235d Qz22b1 Qz242c Qz23ef Qz1a59 Qz2387 Qz1f55 Qzdb Qz13d2 Qz13cd Qz2e3 Qzd8a Qz13a3 Qz1c3f Qz7e Qz50 Qz2e8d Qz2cd Qz2db.
Import Qz256b.
Open Scope N_scope.
Local Opaque evaluate.

Lemma payment_key_frame {F}(s t:state 64 F)bs tx msg fence first:
state_frame t=state_frame s ->payment_key_stack bs tx msg fence first s ->payment_key_stack bs tx msg fence first t.
Proof.
intros Frame Keep ev rec tail (A & B & Ch) p r I Tag pm Field.
pose proof(f_equal (@memory _ _)Frame:memory t=memory s)as Mem.
rewrite(f_equal (@globals _ _)Frame:globals t=globals s)in A,B.
pose proof(spill_chain_memory t s _ _ _ (eq_sym Mem) Ch)as Sp.
unfold gas_cell in Tag,Field;rewrite Mem in Tag,Field.
destruct(Keep ev rec tail(conj A(conj B Sp))p r I Tag pm Field)as(key & Cell & Gap & Held).
exists key;split;[unfold gas_cell;now rewrite Mem|].
exact(conj Gap(created_key_keep s t bs tx msg fence first key
(preserve_reservations_frame s t bs tx msg fence first Frame) Held)).
Qed.

Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs tx msg fence first:word 64).
Local Abbreviation Keys:=(payment_key_stack bs tx msg fence first).










Lemma payment_key_return (start s t:S) child top parent prev tail:
banked_buffer_head start s ->current_chain s child top ((parent,prev)::tail) ->
active_child t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
observed_equal s t parent prev ->preserves_regions s t bs tx msg fence first ->
Keys s ->Keys t.
Proof.
intros (ev & r & fs & root & stack & Ex & N & Spill & _) Chain.
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.

intros Act Cur Obs Pass Old.
refine(payment_key_pop bs tx msg fence first s t child top parent prev tail root stack0 Chain Sub _ Obs Pass Old).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest & L);injection L as <- <- <-.
exact(transport_spill_links s t parent prev _ _ More (proj1(nested_link_cells _ _ _ _ _ Sub)) Obs).
Qed.



End Switch.
End Qz2e90.

Module Qz2e91.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1f46 Qz1f56 Qz1f55 Qz13d3 Qz1c5 Qz1c6 Qz113c Qzf43 Qzf Qz2a3 Qz2c4 Qz60f Qz10 Qz1ffd Qz1fed Qz1ecd Qz1b2a Qz7e Qz2e8d Qz1e18 Qz5 Qz1fcf Qz1d Qzc.
Import Qz2e8e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Carry both facts only while this invocation stays above the cut.
   No banked_prefixes assumption about the entire execution is needed. *)
Definition payment_key_steps {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Definition payment_companion_steps {F}(start head:state 64 F) cut bs tx msg fence first (Live I:state 64 F->Prop) :=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->I x ->I y.
End Qz2e91.

Module Qz2e92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b66 Qz1fff Qz2002 BBPc Qz1f55 Qz437 Qz1403 Qz13d6 Qz13ce Qz1c5 Qz1c6 Qz1c2 Qz22 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz1793 Qz2ff Qz1c3f Qz60f Qz62f Qz10 Qz1911 Qz1bec Qz7e Qz2e91 Qz2e8d Qz2e90 Qz1a3 Qz5 Qz1d Qzc Qz2005 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem payment_bank_keys {F}(start s t:state 64 F)bs tx msg fence first hp j:
mapped s ->banked_buffer_head start s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some j ->
payment_key_stack bs tx msg fence first s ->
payment_key_stack bs tx msg fence first t \/unplaced_iteration s t j.
Proof.
intros M (ev & rec & tail & root & stack & Live & Nest & Spill & _) H Max Run W Old.
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(pc & u & b & k & Pc & Fetch & Call & Grade & End & Cost)].
{ right;now left. }
destruct(extended_bank_byte(w2n b))eqn:Cb;[left|right;right;exists pc,b;auto].
set(en:=frame_call_state(before_selection s)pc)in *.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
pose proof(executing_stack_data s en ev rec eq_refl Live)as Entry.
destruct(extended_bank_byte_frame en u ev rec hp (w2n b) Cb Fetch M Fr Low Gap H Max Entry Call)as(Next & Obs).
destruct(priced_dispatch_footprint en u ev rec hp b (or_introl(bank_priced b Cb)) Fetch M Fr Low Gap (proj1 Entry) H Max Call)
as(_ & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Be & _).
pose proof(proj1 Next)as(Et & Ct & _).
pose proof(proj1 Entry)as(E & C & _).
refine(payment_key_frame u t bs tx msg fence first End _).
refine(payment_key_local bs tx msg fence first en u ev rec tail root stack
(conj E(conj C(spill_chain_memory s en ev rec _ eq_refl Spill))) Nest Et Ct Obs _
(payment_key_frame s en bs tx msg fence first eq_refl Old)).
intros owns R;exists owns;split;[|auto].
pose proof R as(h & os & fs & ws & Ptr & Al & _).
assert(He:heap_ptr_at en hp)by exact H.
unfold heap_ptr_at in Ptr,He;rewrite He in Ptr;injection Ptr as <-.
refine(reserved_tables_across_older_frame en u bs tx msg fence first hp hp owns R H _ Al
(conj(N.le_refl _)Max) _ _ D Be Keep).
- unfold heap_ptr_at;rewrite Keys;[exact He|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
Qed.

Definition payment_unplaced_steps {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
unplaced_iteration(dec_clock x)y j ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Theorem payment_placed_sound input ctxt s0 k lower head bs tx msg fence first Inv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
payment_unplaced_steps start head lower bs tx msg fence first Inv ->
payment_key_steps start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(classic(unplaced_iteration(dec_clock x)y j))as[Rest|Placed].
{ exact(Other x y j Past On Run Next Lx Ly Cut W Bank Keys Rest). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
split.
- refine(bb_dispatch_step5 input ctxt s0 k lower head x y j D U P At Past On Run Cut Bank W _ _).
+ intros pc u op a Pc Site Body End Fetch _ Miss Live.
assert(Check:extended_bank_byte(w2n op)=true).
{ destruct(extended_bank_byte _)eqn:E;[reflexivity|exfalso;apply Placed;right;exists pc,op;auto]. }
assert(Ex:w2n op=231 \/w2n op=232).
{ apply(extended_split op Check);intros[Test|Range];apply Miss;[left;left;exact Test|right;exact Range]. }
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
* exact(extended_swap_keeps_buffer false a u(path_mapped _ _ _ _ M Site)Fetch Body Live).
* exact(extended_swap_keeps_buffer true a u(path_mapped _ _ _ _ M Site)Fetch Body Live).
+ intros [[[Cases _] _] _];exfalso;apply Placed.
destruct Cases as[[Cl|[Cases _]] _];[now left|].
destruct Cases as[Done|(pc & b & Pc & Fetch & Bad & _)];[now left|right;exists pc,b;auto].
- pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia))
as(hp & fp & sp & (H & _) & _ & Max & _).
destruct(payment_bank_keys start(dec_clock x)y bs tx msg fence first hp j
(path_mapped _ _ _ _ M Visit)(bb_tick start x Bank) H Max Run W
(payment_key_frame x(dec_clock x)bs tx msg fence first eq_refl Keys))as[End|Fail].
+ exact End.
+ contradiction.
Qed.
End Qz2e92.

Module Qz2e93.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1be7 Qz2007 BBPc Qz2088 Qz1f55 Qz11ab Qz1bea Qz1403 Qz13d6 Qz13ce Qz1bf Qz250 Qz1c5 Qz1c6 Qze5 Qz1c2 Qzd8a Qz113c Qz22 Qz13c1 Qz2003 Qz1bd7 Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz457 Qz2c4 Qz2ff Qz1c3f Qz60f Qz10 Qz1911 Qz1bec Qz7e Qz2e92 Qz2e8d Qz2e90 Qz1c99 Qz1a3 Qz5 Qz1d Qzc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Lemma payment_small_dispatch input ctxt s0 k a u ev rec (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
w2n op=86 \/w2n op=87 \/w2n op=53 ->
mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
placed_frame_buffer a ev ->evaluate(frame_dispatch_call,a)=(None,u) ->
bank_words a u ev rec /\placed_frame_buffer u ev.
Proof.
intros D start Site Fetch Byte M Fr Gap Live Buf Run.
assert(Entry:active_buffered_frame a)by(exists ev,rec;exact(conj Fr(conj Gap(conj(proj1 Live)Buf)))).
assert(Both:bank_words a u ev rec /\active_buffered_frame u).
{ pose proof Fetch as F0;unfold w2w in Fetch.
destruct Byte as[Eq|[Eq|Eq]];rewrite Eq in Fetch.
- exact(conj(jump_frame_banks false a u ev rec Fetch M Fr Gap Live Run)
(jump_keeps_buffer false a u M Fetch Run Entry)).
- exact(conj(jump_frame_banks true a u ev rec Fetch M Fr Gap Live Run)
(jump_keeps_buffer true a u M Fetch Run Entry)).
- exact(conj(calldata_frame_bank input ctxt s0 k a u ev rec D Site Fetch M Fr Gap Live Run)
(arithmetic_family_keeps_buffer input ctxt s0 k a u op D Site F0 ltac:(rewrite Eq;right;now left) M Run Entry)). }
destruct Both as(B & p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold active_child in Act,A;rewrite Act in A;injection A as <-;exact(conj B Out).
Qed.

Definition payment_after_calldata {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
after_calldata_cases(dec_clock x)y j ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Theorem payment_small_steps input ctxt s0 k lower head bs tx msg fence first Inv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
payment_after_calldata start head lower bs tx msg fence first Inv ->
payment_unplaced_steps start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.

intros Bad.
destruct(classic(after_calldata_cases(dec_clock x)y j))as[Rest|Small].
{ exact(Other x y j Past On Run Next Lx Ly Cut W Bank Keys Rest). }
assert(NC:~cleanup_step(dec_clock x)y j)by(intro H;apply Small;now left).
destruct Bad as[C|(pc & b & Pc & Fetch & Check)];[contradiction|].
assert(Byte:w2n b=86 \/w2n b=87 \/w2n b=53).
{ destruct(classic(w2n b=86 \/w2n b=87 \/w2n b=53))as[Yes|N];[exact Yes|exfalso];apply Small;right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
split.
- refine(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(payment_small_dispatch input ctxt s0 k _ u ev rec b D Site Fetch Byte Ma Fr Gap Live Buf Call).
- pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(Qz2c4.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(iteration_launch_results_pc _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q & u & Q & Site & Call & ->)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(payment_small_dispatch input ctxt s0 k a u ev rec b D Site Fetch Byte Ma Fr Gap Entry Buf Call)
as((End & Obs) & _).
pose proof(proj1 End)as(Et & Ct & _);pose proof(proj1 Entry)as(E & Cur & _).
refine(payment_key_frame u (leave_dispatch(dec_clock x)u pc) bs tx msg fence first eq_refl _).
refine(payment_key_local bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest Et Ct Obs _
(payment_key_frame x a bs tx msg fence first eq_refl Keys)).
assert(Pr:priced_stack_at a b).
{ left;right;right;right;destruct Byte as[J|[J|J]];[right;left;exists false|right;left;exists true|left];exact J. }
intros owns R;exists owns;split;[|auto].
exact(proj1(placed_runtime a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr
(executing_stack_floor a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End Qz2e93.

Module Qz2e94.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2007 Qz1be3 Qz1be6 Qz1c58 Qz21c2 Qz2088 Qz2095 Qz1f55 Qz1bea Qz1403 Qz13d6 Qz13ce Qz1bf Qz250 Qz1c5 Qz1c6 Qze5 Qz1c2 Qz7f Qzd8a Qz22 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz2c4 Qz2ff Qz1c3f Qz60f Qz10 Qz1be8 Qz7e Qz50 Qz2e93 Qz2e8d Qz2e90 Qz1a3 Qz5 Qz1d Qzc Qz1c56.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Definition payment_read_byte (b:word 8):=read_arithmetic b \/w2n b=64 \/w2n b=92.

Lemma payment_arithmetic_step input ctxt s0 k lower head x y j pc (b:word 8)
bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
payment_read_byte b ->
(forall a u,state_frame a=state_frame x ->reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
preserves_regions a u bs tx msg fence first) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Ar Pass.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Member:List.In(w2n b)buffer_or_arithmetic_bytes).
{ destruct Ar as[[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]]|[->| ->]];unfold buffer_or_arithmetic_bytes;cbn[List.In];tauto. }
assert(Watch:forall u ev rec,let a:=frame_call_state(before_selection(dec_clock x))pc in
reached Qz1d.entry_call start frame_dispatch_call a ->mapped a ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->evaluate(frame_dispatch_call,a)=(None,u) ->bank_words a u ev rec).
{ intros u ev rec a Caller M0 Fr Gap L Call.
destruct Member as[B|[B|Arith]].
- change(eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w(w2n b))))in Fetch;rewrite <-B in Fetch.
exact(tload_frame_bank input ctxt s0 k _ u ev rec D Caller Fetch M0 Fr Gap L Call).
- change(eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w(w2n b))))in Fetch;rewrite <-B in Fetch.
exact(calldata_frame_bank input ctxt s0 k _ u ev rec D Caller Fetch M0 Fr Gap L Call).
- assert(C:priced_arithmetic_byte(w2w b)=true)by(exact(proj1(forallb_forall _ _) arithmetic_bank_bytes (w2n b) Arith)).
exact(arithmetic_frame_banks input ctxt s0 k _ u ev rec (w2w b) D Caller C Fetch M0 Fr Gap L Call). }
split.
- refine(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
pose proof(Watch u ev rec Site Ma Fr Gap Live Call)as B.
split;[exact B|].
destruct(arithmetic_family_keeps_buffer input ctxt s0 k _ u b D Site Fetch
Member Ma Call
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 Live)Buf))))))as(p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold active_child in Act,A;rewrite Act in A;injection A as <-;exact Out.
- pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(Qz2c4.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(reached_iteration_dispatch _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(frame_iteration_split _ _ _ (proj1 Mi) Run W)as[Finish|(q & u & byte & cost & Q & _ & Call & _ & End & _)];[contradiction|].
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl Live)as Entry.
pose proof(executing_stack_floor a ev rec Entry)as Small.
destruct(Watch u ev rec Site Mi Fr Gap Entry Call)
as((Et & More) & Obs).
pose proof(proj1 Entry)as(E & Cur & _).
refine(payment_key_frame u y bs tx msg fence first End _).
refine(payment_key_local bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest (proj1 Et)(proj1(proj2 Et)) Obs _
(payment_key_frame x a bs tx msg fence first eq_refl Keys)).
exact(Pass a u eq_refl Site Fetch Call).
Qed.

Import HostMemory.
Definition payment_after_arithmetic {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j \/exists pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
extended_bank_byte(w2n b)=false /\w2n b<>86 /\w2n b<>87 /\w2n b<>53 /\~payment_read_byte b) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Theorem payment_arithmetic_steps input ctxt s0 k lower head bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
(forall x a u (b:word 8),Live x ->payment_read_byte b ->state_frame a=state_frame x ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
preserves_regions a u bs tx msg fence first) ->
payment_after_arithmetic start head lower bs tx msg fence first Live ->
payment_after_calldata start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Pass Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(cleanup_step(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & Bad & J & Ji & Data)];[contradiction|].
destruct(classic(payment_read_byte b))as[Ar|Not].
- exact(payment_arithmetic_step input ctxt s0 k lower head x y j pc b bs tx msg fence first
D U P At Past On Run Cut W Bank Keys NC Pc Fetch Ar (fun a u=>Pass x a u b Lx Ar)).
- apply Other;right;exists pc,b;tauto.
Qed.
End Qz2e94.

Module Qz2e95.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c55 BBCopy Qz2088 Qz20c9 Qz1a59 Qz1f55 Qz2010 Qz437 Qz1403 Qz13d6 Qz13ce Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qze5 Qz1c2 Qz7f Qzd8a Qz113c Qz22 Qz13c1 Qz2012 Qz2069 Qzf43 Qzf Qz17 Qz2011 Qz2a3 Qz1c68 Qz1bfd Qz1c08 Qz13a3 Qz2c4 Qz200e Qz2ff Qz1c3f Qz60f Qz62f Qz10 Qz1be8 Qz7e Qz2e94 Qz2e8d Qz2e90 Qz1a3 Qzf0b Qz5 Qz1d Qzc Qz1414 Qz162 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Lemma payment_memory_bank input ctxt s0 k a u v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start frame_dispatch_call a ->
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

Lemma payment_memory_step input ctxt s0 k lower head x y j pc (b:word 8)
bs tx msg fence first (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
read_memory_code (frame_call_state(before_selection(dec_clock x))pc)(w2n b) ->
w2n sponge_frontier<=w2n bs ->runtime_tables_owning x bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge R Prefix.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
split.
- refine(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(payment_memory_bank input ctxt s0 k _ u (w2n b) ev rec D M Site Test Fetch Call Ma Arena Live Buf Fr Gap).
- pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(Qz2c4.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(reached_iteration_dispatch _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(frame_iteration_split _ _ _ (proj1 Mi) Run W)as[Finish|(q & u & byte & cost & Q & _ & Call & _ & End & _)];[contradiction|].
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl Live)as Entry.
pose proof(executing_stack_floor a ev rec Entry)as Small.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:guest_arenas a)by exact(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(proj1(payment_memory_bank input ctxt s0 k a u (w2n b) ev rec D M Site Test Fetch Call Mi Arena Entry Buf Fr Gap))
as((Et & More) & Obs).
pose proof(proj1 Entry)as(E & Cur & _).
refine(payment_key_frame u y bs tx msg fence first End _).
refine(payment_key_local bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest (proj1 Et)(proj1(proj2 Et)) Obs _
(payment_key_frame x a bs tx msg fence first eq_refl Keys)).
pose proof(preserve_reservations_frame x a bs tx msg fence first eq_refl owns R)as Ra.
pose proof Ra as(hp & old & fresh & warm & Hp & Al & Max & _).
destruct(memory_read_interval input ctxt s0 k a u (w2n b) ev rec hp D Site Test
(keccak_ready_at_dispatch start a M (declaration_base guestAst _ s0 D) Site) Mi Arena Entry Buf Fetch Fr Small Gap Hp Max Call)
as(_ & Ks & Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
intros extra T;exists extra;split;[|auto].
refine(arith_runtime a u bs tx msg fence first extra owns(w2n bs)T Ra Prefix (N.le_refl _) _ _ _ Dom Be _).
+ apply Ks;cbn;tauto.
+ apply Ks;cbn;tauto.
+ apply Ks;cbn;tauto.
+ intros h H addr Low Bound;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;apply Keep;lia.
Qed.

Import HostMemory.
Definition payment_after_memory {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j \/exists pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
extended_bank_byte(w2n b)=false /\w2n b<>86 /\w2n b<>87 /\w2n b<>53 /\~payment_read_byte b /\
~read_memory_code (frame_call_state(before_selection(dec_clock x))pc)(w2n b)) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Theorem payment_memory_steps input ctxt s0 k lower head bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop) (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
w2n sponge_frontier<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns) ->
payment_after_memory start head lower bs tx msg fence first Live ->
payment_after_arithmetic start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Sponge Prefix Tables Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(cleanup_step(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & Bad & J & Ji & Data & Ar)];[contradiction|].
destruct(classic(read_memory_code (frame_call_state(before_selection(dec_clock x))pc)(w2n b)))as[Test|Not].
- exact(payment_memory_step input ctxt s0 k lower head x y j pc b bs tx msg fence first owns
D U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge (Tables x Lx) Prefix).
- apply Other;right;exists pc,b;tauto.
Qed.
End Qz2e95.

Module Qz2e96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1be7 Qzed7 BBPc Qz2088 Qz20c9 Qz1d6d Qz2095 Qz1f55 Qz1403 Qz13d6 Qz13ce Qz1bf Qz250 Qz1c5 Qz1c6 Qze5 Qz1c2 Qz7f Qzd8a Qz113c Qz22 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz457 Qz2c4 Qzed6 Qz2ff Qz1c3f Qz60f Qz10 Qzf08 Qz1911 Qz1bec Qz7e Qz2e8d Qz2e90 Qz2e95 Qz1a3 Qz5 Qz2009 Qz1fcd Qz190e Qz1d Qzc Qzf2b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Lemma payment_rejected {F}(a u:state 64 F) ev rec (b:word 8):
early_dispatch_exit a b \/short_stack_at a b ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->
mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
placed_frame_buffer a ev ->evaluate(frame_dispatch_call,a)=(None,u) ->
bank_words a u ev rec /\placed_frame_buffer u ev.
Proof.
intros [Early|Short] Fetch M Fr Gap L Buf Call.
- exact(conj(early_bank a u ev rec b Early Fetch M Fr Gap L Call)
(early_buffer a u ev rec b Early Fetch M Fr Gap L Buf Call)).
- pose proof Short as(other & Active & Test).
pose proof(proj1(proj1 L))as Ev;unfold active_child in Active,Ev;rewrite Ev in Active;injection Active as <-.
pose proof(short_operand_dispatch_bank a u ev rec b M Fr Gap L Test Fetch Call)as B.
split;[exact B|].
destruct(short_keeps_buffer a u b M Short Fetch Call
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold active_child in Act,A;rewrite Act in A;injection A as <-;exact Out.
Qed.

Lemma payment_unpriced_byte (b:word 8):
extended_bank_byte(w2n b)=false ->w2n b<>86 ->w2n b<>87 ->w2n b<>53 ->~priced_stack_opcode b.
Proof.
intros Bad J Ji Data.
unfold extended_bank_byte,swap_byte_check,placed_byte_check in Bad.
repeat rewrite orb_false_iff in Bad.
repeat rewrite N.eqb_neq in Bad.
destruct Bad as((Ex & Sw) & NotSwap & Push & Effect).
intros [C|[P|[S|[D|[([] & Jump)|([] & X)]]]]].
- change(opcode_effect_check stack_effect 3(w2w b)=false)in Effect;congruence.
- apply andb_false_iff in Push;destruct Push as[H|H];apply N.leb_gt in H;lia.
- apply andb_false_iff in NotSwap;destruct NotSwap as[H|H];apply N.leb_gt in H;lia.
- contradiction.
- exact(Ji Jump).
- exact(J Jump).
- exact(Sw X).
- exact(Ex X).
Qed.

Import HostMemory.
Definition payment_after_rejection {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j \/exists pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
let a:=frame_call_state(before_selection(dec_clock x))pc in
~priced_stack_at a b /\read_writer a(w2n b) /\~read_memory_code a(w2n b) /\
reached driver head frame_dispatch_call a /\
exists u,evaluate(frame_dispatch_call,a)=(None,u) /\y=leave_dispatch(dec_clock x)u pc) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.
Theorem payment_rejected_steps input ctxt s0 k lower head bs tx msg fence first Inv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
payment_after_rejection start head lower bs tx msg fence first Inv ->
payment_after_memory start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.

intros Cases;specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(cleanup_step(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & Bad & J & Ji & Data & Ar & Read)];[contradiction|].
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(buffer_prefix_reached head x Past)as Visit.
destruct(Qz2c4.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Inside))as Mi.
destruct(iteration_launch_results_pc _ head(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q & u & Q & Site & Call & End)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
destruct(classic(early_dispatch_exit a b \/short_stack_at a b))as[Reject|OK].
2:{ assert(No:~priced_stack_at a b)by(intros [Price|R];[exact(payment_unpriced_byte b Bad J Ji Data Price)|contradiction]).
pose proof(pending_read_byte a b (fun H=>Ar(or_introl H)) (fun H=>Ar(or_intror(or_introl H)))
(fun H=>Ar(or_intror(or_intror H))) No)as K.
apply Other;right;exists pc,b.
exact(conj Pc(conj Fetch(conj No(conj(memory_partition a _ Read K)(conj Read(conj Site(ex_intro _ u(conj Call End)))))))). }
split.
- refine(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros v Here E Ma Arena ev rec Live Buf Fr Gap.
exact(payment_rejected a v ev rec b Reject Fetch Ma Fr Gap Live Buf E).
- subst y.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Site))as Ma.
destruct(payment_rejected a u ev rec b Reject Fetch Ma Fr Gap Entry Buf Call)
as((End & Obs) & _).
pose proof(proj1 End)as(Et & Ct & _);pose proof(proj1 Entry)as(E & Cur & _).
refine(payment_key_frame u (leave_dispatch(dec_clock x)u pc) bs tx msg fence first eq_refl _).
refine(payment_key_local bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest Et Ct Obs _
(payment_key_frame x a bs tx msg fence first eq_refl Keys)).
assert(Pr:priced_stack_at a b)by(now right).
intros owns R;exists owns;split;[|auto].
exact(proj1(placed_runtime a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr
(executing_stack_floor a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End Qz2e96.

Module Qz2e97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20c9 Qz2094 Qz2095 Qz1f55 Qzdb Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd8a Qz190c Qzf43 Qzf Qz2a3 Qz457 Qz10 Qz1911 Qz7e Qz50 Qz51 Qz2e8f Qz2e8d Qz2e8e Qz2e96 Qz5 Qzc Qz2cd Qz1414.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Definition payment_history {F}(Live:state 64 F->Prop) head x:=Live x /\live_history Live head x.

Lemma payment_history_lift {F}(Live:state 64 F->Prop) head x:
live_history Live head x ->live_history (payment_history Live head) head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run (conj La H) _).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.

Definition payment_writer_keys {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j \/exists pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
let a:=frame_call_state(before_selection(dec_clock x))pc in
~priced_stack_at a b /\List.In(w2n b)packet_writers /\~read_memory_code a(w2n b) /\
reached driver head frame_dispatch_call a /\
exists u,evaluate(frame_dispatch_call,a)=(None,u) /\y=leave_dispatch(dec_clock x)u pc) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.
End Qz2e97.

Module Qz2e98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1d99 Qz1d94 Qz1d86 Qz1cc1 Qz1d87 Qz1cc2 Qz1d95 Qz3 Qz2a5 Qz2e57 Qz13d6 Qz16f6 Qz1710 Qze5 Qz1cb1 Qz1f29 Qz1688 Qz45b Qz1017 Qz1f25 Qzf1e Qz17 Qzdfe Qz944 Qz390 Qz945 Qz7e Qz5 Qz100d Qz9ec Qz6b7 Qz4b.
Import Qz2ff Qz1f28 Qz46 Qzdb Qz464 Qzed7 Qz1f11 Qz466 Qz1233 Qz224b Qz1b14 Qz2e58 Qz51 Qz113c Qz45f Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.
Import Qz31f Qz1403 Qz2e59 Qz2e6e Qz2e78 Qz2e67.
Local Lemma storage_lookup_body:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Definition recipient_read_sites {F}(h:state 64 F)(rec:word 64) bs pl rows n bo arr tx log builder msg fence first ev:=
forall site x args b ls rt z v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
sinv bs pl rows n bo arr tx log builder msg fence first ev x ->
bank_words h x ev rec ->
world_read_recipient(set_locals ls(dec_clock x))msg.

Theorem sload_recipient {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
recipient_read_sites h rec bs pl rows n bo arr tx log builder msg fence first ev ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
qbb h ev rec t /\gas_cell t msg 32=gas_cell h msg 32.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames World Live Run Good.
pose proof(All _ _ (reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(block_key_address bs)+52<=scratchStart)by(destruct Order;lia).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Low:w2n(msg+n2w 32)%w+8<=scratchStart)by lia.
set(Q:=fun y:state 64 F=>qbb h ev rec y /\gas_cell y msg 32=gas_cell h msg 32).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y _ Eq _ _ (B & Ptr);split;[exact(qbb_data h x y ev rec Eq B)|unfold gas_cell;rewrite(f_equal (@fst _ _) Eq:memory y=memory x);exact Ptr]).
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move load_allowed _ M load_allowed_ok r t (conj Live eq_refl) Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold load_allowed in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply lexical_invocation_from_reached;intros x b ls rt o z At (W & Ptr) En Body Flow.
split;[exact(stack_inv_q _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(below_slot x ev rec _ Fr Gap (proj1(proj1 W)) Low)as(Clear & _ & Sx).
exact(eq_trans(proj2(proj2(packet_stack_writer _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x b ls rt o z At W (vs & VsArgs & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W). }
unfold load_writers in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (W & Keep) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
destruct(storage_key_around guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
split;[|rewrite <-Keep;apply Words;right;lia].
refine(high_keys_banks h x z ev rec Fr Gap _ _ (proj1 W)(proj2 W));[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At (W & Keep) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
split;[|rewrite <-Keep;apply Words;right;destruct Order;lia].
refine(high_keys_banks h x z ev rec Fr Gap _ _ (proj1 W)(proj2 W));[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits (N.le_trans _ _ _ Floor A)))).
+ destruct(sload_site h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
split.
2:{ exact(eq_trans(storage_warm_root (set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first ev v
Mx Fr E K Links Order R' Body)Keep). }
refine(high_keys_banks h x z ev rec Fr Gap _ _ (proj1 W)(proj2 W)).
-- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
-- intros addr A;exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body addr (N.le_trans _ _ _ Floor A)).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(World site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as Wsite.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(storage_returns_scratch (set_locals ls(dec_clock x))z top v Mx Ptr Body). }
split.
2:{ exact(eq_trans(storage_read_recipient (set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first v
Mx R' K Order Wsite Body)Keep). }
refine(high_keys_banks h x z ev rec Fr Gap _ _ (proj1 W)(proj2 W)).
-- exact(read_frame_keys (set_locals ls(dec_clock x)) z _ C Body Scratch).
-- exact(storage_read_high (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first (w2n rec) v
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W)))
(read_frames_from_world (set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first (w2n rec)
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W))) H) Body).
Qed.
End Qz2e98.

Module Qz2e99.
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
Import Qz1ace Qzdb Qz3 Qz2f5 Qz2e5e Qz13d6 Qz13ce Qz436 Qz1bf Qze5 Qzd8a Qz113c Qz22 Qz99a Qz1ba9 Qz1baa Qz1f25 Qz1f28 Qz2e6b Qzf1e Qz17 Qz2ff Qz9e5 Qz7e Qz50 Qz51 Qz2e67 Qz2e98 Qz2e6a Qz1a3 Qz5 Qz1d Qz9ec Qz6b7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sload_dispatch_recipient input ctxt s0 k (s t:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n bs ->
storage_read_frames s ev rec ->(forall h,reached frame_dispatch_call s(function_body guestFn_op_sload)h ->state_frame h=state_frame s ->
recipient_read_sites h rec bs pl rows n bo arr tx log builder msg fence first ev) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap (e & rr & a & b & _ & _ & _ & (E0 & _) & L) Sponge Frames World.
pose proof St as((A0 & _) & _).
unfold active_child in E0,A0;rewrite A0 in E0;injection E0 as <-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(receipt_root_low s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(below_slot s ev rec _ Fr Gap St Below)as(_ & Hand & _).
refine(simple_target_cell frame_dispatch_call s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _) Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(linked_driver_same_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
assert(All:forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u A;pose proof(reached_trans _ _ _ _ _ _ At A)as R.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal (@globals _ _) E:globals h=globals s);exact Key. }
pose proof(sload_recipient h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh
(proj1(proj1(proj1(proj1 Live)))) Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia) Space All Order
(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh) (World h At E)
(conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live)) Body Flow)as(((Stack & Obs) & Bz) & Slot).
refine(below_cell z ev rec _ _ Below Stack _).
unfold gas_cell in Slot;rewrite(f_equal memory E:memory h=memory s)in Slot.
exact Slot.
Qed.
End Qz2e99.

Module Qz2e9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cc3 Qz1cc4 Qz1d93 Qz1d94 Qz2107 Qz1cc2 Qz3 Qz2e5e Qz2e62 Qz2e6d Qz13ce Qz1bf Qze5 Qz22 Qz1ba9 Qz1baa Qz1688 Qzf1e Qz17 Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qz50 Qz51 Qz2e98 Qz2e7a Qz1a3 Qzd6c Qz5 Qz9fd Qz100d Qz1d Qz162 Qzc31.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.

Import list.
Import ListNotations.
Local Opaque evaluate.

Definition recipient_cache_gap {F}(s:state 64 F)msg:=
forall hp ws item,witness_storage_cache s hp ws item ->
w2n ws<=w2n msg /\apart_from(recipient_region msg)item.

Theorem dispatch_recipient_sites input ctxt s0 k lower sys ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
executing_stack_state sys ev rec ->frame_record ev ->load_cache_head start sys ev rec ->
recipient_cache_gap (state_frame sys) msg ->
forall h,reached frame_dispatch_call sys(function_body guestFn_op_sload)h ->state_frame h=state_frame sys ->
forall bs pl rows n bo arr tx log builder fence first,
runtime_message_tables h bs pl rows n bo arr tx log builder msg fence first ->
recipient_read_sites h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start Site U P Cut St Fr (bs & pl & rows & n & bo & arr & tx & log & builder & other & fence & first & a & b & L & Head)
Gap h At E b1 p1 r1 n1 o1 a1 t1 l1 g1 f1 i1 R1 site x args bd ls rt z v Lex Call En Run _ _.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k sys D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(linked_driver_same_data sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
destruct(initialized_dispatch_storage_key input ctxt s0 k sys _ _ D Site At)as(block & B & Sk).
rewrite(dispatch_block_same sys h _ (proj1 Ms) At),Bs in B;injection B as <-.
assert(G:globals h=globals sys)by exact(f_equal (@globals _ _) E).

pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(lreach_code _ _ _ _ (proj1 Mh) Lex)as C.
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(function_body guestFn_op_sload)h read_storage_body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
refine(dispatch_world_recipient input ctxt s0 k lower sys _ msg D Site (reached_trans _ _ _ _ _ _ At Enter) U P Cut _).
intros y Inside.
pose proof(reached_trans _ _ _ _ _ _ Enter(lreach_reached _ _ _ _ Inside))as ToY.
destruct R1 as(h0 & _ & _ & _ & Ptr & _ & Bound & _ & _ & _ & Size0 & First0 & _).
destruct(sload_witness_floor h y h0 (proj1 Mh) Ptr Bound ToY)as(top & Htop & Grow & Max).
destruct(Head kb Key)as(ws & item & Work & _ & Prefix).
destruct(proj1 Prefix)as(oldhp & _ & _ & _ & _ & Ready0).
destruct(Gap oldhp ws item Ready0)as(Low & Sep).
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite <-E in Prefix.
pose proof(cache_prefix_frame (state_frame h) h ws item kb bs pl rows n bo arr tx log builder other fence first Prefix ltac:(lia) Space Order eq_refl eq_refl eq_refl (fun _ _ _ _=>eq_refl))as Input.
pose proof(linked_cold h bs pl rows n bo arr tx log builder other fence first ev kb a b Rh ltac:(lia) Space)as Ready.
destruct(Qz1d93.sload_calls_cached h bs pl rows n bo arr tx log builder other fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))
Kb ltac:(lia) Space Sk Order Ready x site (strlit "get_storage") args Lex Call (or_intror eq_refl))as((_ & _ & (_ & Skx) & _) & Out).
pose proof(proj1(proj2 Input))as Apart.
pose proof(cached_key_frame x (set_locals ls(dec_clock x)) ws item bs pl rows n bo arr tx log builder other fence first
(Out eq_refl ws item Input) Apart Order eq_refl eq_refl eq_refl (fun _ _=>eq_refl))as Layout.
destruct(cache_at_world_call (set_locals ls(dec_clock x)) y ws item bs pl rows n bo arr tx log builder other fence first
after_storage_mark [Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter) Apart Layout Skx Order Inside (conj eq_refl eq_refl))
as(last & Heap & _ & Limit & _ & Cache).
unfold heap_ptr_at in Htop,Heap;rewrite Htop in Heap;injection Heap as <-.
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj Low(conj _ Sep))))));lia.
Qed.

Import Qzdb Qzd8a Qz436 Qz2e6c Qz2e99 Qz113c Qz1ace.
Theorem sload_cache_recipient input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock t ->load_cache_head start s ev rec ->recipient_cache_gap (state_frame s)msg ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap Warm Sponge U P Time Head Apart.
pose proof(dispatch_cache_of_head input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
refine(sload_dispatch_recipient input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first
D Site Fetch Run St Buf Fr Gap Warm Sponge
(dispatch_cache_frames input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache) _).
intros h At E.
refine(dispatch_recipient_sites input ctxt s0 k lower s ev rec msg D Site U P _ St Fr Head Apart
h At E bs pl rows n bo arr tx log builder fence first _).
- rewrite Run;exact Time.
- destruct Warm as(e & r & aa & ak & _ & _ & _ & _ & L).
exact(proj1(linked_driver_same_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)).
Qed.
End Qz2e9a.

Module Qz2e9b.
Import Qz472.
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
Import Qzdb Qz3 Qz1 Qz2df Qz13ce Qz1bf Qz46 Qze5 Qz45b Qz1bed Qz17 Qz90 Qz10 Qz7e Qz50 Qz51 Qz1919 Qz5 Qz1cd2 Qzc Qzed0.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Theorem routed_place_dispatch {F}(s t:state 64 F) ev rec l op name body:
(exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP guest_table name=Some([], (body,One)) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y o,reached frame_dispatch_call s(body)h ->
state_frame h=state_frame s ->evaluate(body,h)=(o,y) ->
finish_or_error o ->placeP y ev rec l) ->
evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Route Fn Fetch M Fr Gap WW Call.
pose proof(reached_dispatch_entry _ s s t(n2w op)(proj1 M)(reached_root frame_dispatch_call s) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }

assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(n2w op))=(r,z) ->finish_or_error r ->
placeP z ev rec l).
{ intros z r Run Fl.
assert(Done:forall h t' o,reached frame_dispatch_call s(body)h ->
state_frame h=state_frame s ->evaluate(body,h)=(o,t') ->
state_frame z=state_frame t' ->Qz45b.finish_or_error o ->placeP z ev rec l).
{ intros h t' o At En Exec End Flow.
exact(placeP_data t' z ev rec l (f_equal (@memory_globals _) End) (WW h t' o At En Exec Flow)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(handler_return_gen _ s (dispatch_entry s(n2w op)) z op _ _ rv Route Fn (proj1 M)Hop DL Run)
as(h & t' & value & At & En & Exec & End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(handler_exception_gen _ s (dispatch_entry s(n2w op)) z op _ _ exn Route Fn (proj1 M)Hop DL Run)
as(h & t' & At & En & Exec & End).
exact(Done h t' _ At En Exec End eq_refl).
}
set(en:=dispatch_entry s(n2w op)).
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t (n2w op) kk(proj1 M)Fetch Call W)as(z & j & Cost & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Theorem simple_place_dispatch {F}(s t:state 64 F) ev rec l op:
List.In op simple_ops ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y o,reached frame_dispatch_call s(function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(o,y) ->
finish_or_error o ->placeP y ev rec l) ->
evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Byte.
exact(routed_place_dispatch s t ev rec l op (simple_name op) (function_body(simple_decl op))
(simple_route op Byte)(simple_fn op Byte)).
Qed.
End Qz2e9b.

Module Qz2e9c.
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
Import Qz21c2 Qz29a7 Qz223c Qz2b2e Qz224c Qz2b4b Qz3 Qz2f5 Qz2e5e Qz2e6d Qz2e6c Qz13d2 Qz13d6 Qz1b19 Qz1bf Qze5 Qz113c Qz22 Qz99a Qz1ba9 Qz1baa Qz45b Qz1bed Qz1f25 Qz1f28 Qz2e6b Qz2e59 Qzf1e Qz17 Qz946 Qz13a3 Qz1b00 Qz2ff Qz60f Qz9e5 Qz31f Qz7e Qz50 Qz51 Qz2e5d Qz2e67 Qz2e9b Qz2e6a Qz1b90 Qz1b0a Qz1a3 Qz5 Qz67b Qz100d Qz1d Qz1b14 Qz9ec Qz6b7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Definition load_packet_reads (s:S) lower bs tx msg fence first ev rec tail:=
let sel:=fun b len=>exists p r,List.In(p,r)((ev,rec)::tail) /\relocated_segment s p b len in
let Pass:=fun x y=>packet_reservations x y bs tx msg fence first sel in
forall g,reached frame_dispatch_call s(function_body guestFn_op_sload)g ->state_frame g=state_frame s ->
forall x z site args body ls rt v,
lreach(function_body guestFn_op_sload)g site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lower<=clock z ->qbb g ev rec x ->Pass g x ->load_words x z bs tx msg fence first sel.

Theorem packet_sload input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock t ->load_cache_head start s ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->preserves_regions s t bs tx msg fence first ->
load_packet_reads s lower bs tx msg fence first ev rec tail ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Head Nest Buf C Move Get.
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(dispatch_cache_of_head input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(dispatch_cache_frames input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached frame_dispatch_call s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u R.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }

assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
destruct(storage_load_target input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Fetch Run St Buf Fr Gap L Frames)as(((_ & Obs) & _) & _).
set(sel:=fun base len=>exists p r,List.In(p,r)((ev,rec)::tail) /\relocated_segment s p base len).
set(I:=fun x:S=>placeP x ev rec l /\
forall p,kept_class ev rec p ->w2n rec<=w2n p ->cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p)).
assert(Handler:forall g y r,reached frame_dispatch_call s(function_body guestFn_op_sload)g ->
state_frame g=state_frame s ->evaluate(function_body guestFn_op_sload,g)=(r,y) ->finish_or_error r ->load_words g y bs tx msg fence first sel /\I y).
{ intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(linked_driver_same_data s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(qbb_frame s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg & _) & Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))
by(rewrite(f_equal (@globals _ _) E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(function_body guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(intros p u At;exact(Sk p u(reached_trans _ _ _ _ _ _ Hit At))).
split.
{ refine(packet_load_body sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg (proj1(proj1(proj1(proj1 Q)))) Fr Gap Kg LoK Space Sg Order
(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg) _ Q Act Flow).
intros x z site args body ls rt v Lex Call En Body.
refine(Get g Hit E x z site args body ls rt v Lex Call En Body _).
assert(Enter:reached(function_body guestFn_op_sload)g body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit Enter) Run Body)). }
refine(proj2(sload_frame I g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg (proj1(proj1(proj1(proj1 Q)))) Fr Gap Kg LoK Space Sg Order
(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg) _ _ _ _ Q Act Flow)).
- intros x z Eq (B & W);split;[exact(placeP_data x z ev rec l Eq B)|].
intros p Cl Hi Cell;exact(cellP_data x z ev rec p _ Eq(W p Cl Hi Cell)).
- intros site f args Stack Here x body ls rt o z At (Banks & B & W) En Body Good.
split;[exact(stack_inv_q _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Banks En Body Good)|].
split;[exact(placement_stack_writer _ g ev rec l Mg Fr Gap site f args Stack Here x body ls rt o z At B En Body Good)|].
intros p Cl Hi Cell;exact(packet_stack_writer _ g ev rec p _ Mg Fr Gap Cl site f args Stack Here
x body ls rt o z At (W p Cl Hi Cell) En Body Good).
- intros x z Banks (B & W) Keys Words.
split;[exact(proj1(sload_place_record x z ev rec l Fr Gap (conj B(proj2 Banks)) Keys Words))|].
intros p Cl Hi Cell;exact(read_cell_high x z ev rec p _ Fr Gap Hi (W p Cl Hi Cell) Keys Words).
- split;[exact(placeP_data s g ev rec l (f_equal (@memory_globals _) E)(conj St Place))|].
intros p _ _ Cell;exact(cellP_data s g ev rec p _ (f_equal (@memory_globals _) E) Cell). }
pose proof(simple_place_dispatch s t ev rec l 84 ltac:(cbn;tauto) Fetch Ms Fr Gap
(fun g y r Hit E Act Flow=>proj1(proj2(Handler g y r Hit E Act Flow))) Run)as Post.
pose proof(executing_stack_floor s ev rec St)as Low.
assert(Keep:forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
refine(simple_target_cell frame_dispatch_call s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _) Fetch Ms Fr Gap Low Hand _ Run).

intros g y r Hit E Act Flow;exact(proj2(proj2(Handler g y r Hit E Act Flow))addr Clear Above Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,relocated_segment s p base len ->
forall addr,contained_word base len addr ->memory t addr=memory s addr).
{ intros p rr Member base len Seg addr Cell.
destruct C as(owns & Rt & All).
destruct(All p rr Member base len Seg)as(Own & Floor).
assert(Below:w2n addr+8<=scratchStart).
{ destruct Rt as(top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold contained_word in Cell;lia. }
destruct(below_slot s ev rec addr Fr Gap St Below)as(_ & Hand & _).
refine(simple_target_cell frame_dispatch_call s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _) Fetch Ms Fr Gap Low Hand _ Run).
intros g y r Hit E Act Flow.
destruct(Handler g y r Hit E Act Flow)as(Pass & (Sy & _) & _).
refine(below_cell y ev rec addr _ Below Sy _).
destruct(packet_reservations_frame s g bs tx msg fence first sel E owns Rt)as(Rg & Frame).
rewrite(Pass owns Rg base len addr Own (ex_intro _ p(ex_intro _ rr(conj Member Seg))) Floor Cell).
exact(Frame base len addr Own (ex_intro _ p(ex_intro _ rr(conj Member Seg))) Floor Cell). }
pose proof(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End Qz2e9c.

Module Qz2e9d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cc3 Qz1cc4 Qz1a59 Qz1d93 Qz20cd Qz1d94 Qz2107 Qz1cc2 Qz3 Qz2e5e Qz2e62 Qz13ce Qz16f6 Qz1bf Qze5 Qz22 Qz1ba9 Qz1baa Qz1688 Qzf1e Qz17 Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qz50 Qz51 Qz2e9a Qz2e5d Qz2e9c Qz2e78 Qz2e7a Qz1b90 Qz1b0a Qz1a3 Qz5 Qz9fd Qz100d Qz1d Qz162 Qzc31.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.

Import list.
Import ListNotations.
Local Opaque evaluate.

Definition load_packet_gap {F}(s:state 64 F)(frames:list(word 64*word 64)) :=
forall hp ws item,witness_storage_cache (state_frame s) hp ws item ->
apart_from (fun base len=>exists p r,List.In(p,r)frames /\relocated_segment s p base len)item.

Theorem dispatch_packet_reads input ctxt s0 k lower sys ev rec tail bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
executing_stack_state sys ev rec ->frame_record ev ->
linked_driver_memory sys bs pl rows n bo arr tx log builder msg fence first ev a b ->
sload_head_cache start (state_frame sys) bs pl rows n bo arr tx log builder msg fence first ->
recipient_cache_gap (state_frame sys)msg ->
reserved_chain sys bs tx msg fence first ((ev,rec)::tail) ->load_packet_gap sys ((ev,rec)::tail) ->
load_packet_reads sys lower bs tx msg fence first ev rec tail.
Proof.
intros D start Site U P Cut St Fr L Head Gap (owns & R0 & All) Disjoint. unfold load_packet_reads. intros h At E
x z site args bd ls rt v Lex Call En Run _ _ _. unfold load_words. intros X RX base len watch Own Pick High Cell.
pose proof Pick as(p & r & Member & Seg).
destruct(All p r Member base len Seg)as(Old & _).
pose proof R0 as(h0 & _ & _ & _ & Ptr & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Old)as(_ & SizeB & TopB).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k sys D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(linked_driver_same_data sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
destruct(initialized_dispatch_storage_key input ctxt s0 k sys _ _ D Site At)as(block & B & Sk).
rewrite(dispatch_block_same sys h _ (proj1 Ms) At),Bs in B;injection B as <-.
assert(G:globals h=globals sys)by exact(f_equal (@globals _ _) E).

pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(lreach_code _ _ _ _ (proj1 Mh) Lex)as C.
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(function_body guestFn_op_sload)h read_storage_body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }

destruct(Head kb Key)as(ws & item & Work & _ & Prefix).
destruct(proj1 Prefix)as(oldhp & _ & _ & _ & _ & Ready0).
destruct(Gap oldhp ws item Ready0)as(Low & _).
pose proof(Disjoint oldhp ws item Ready0)as Sep.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite <-E in Prefix.
pose proof(cache_prefix_frame (state_frame h) h ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix ltac:(lia) Space Order eq_refl eq_refl eq_refl (fun _ _ _ _=>eq_refl))as Input.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Rh ltac:(lia) Space)as Ready.
destruct(Qz1d93.sload_calls_cached h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))
Kb ltac:(lia) Space Sk Order Ready x site (strlit "get_storage") args Lex Call (or_intror eq_refl))as((Mx & Rx & (_ & Skx) & _) & Out).

pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
refine(storage_read_packet_word (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first watch v
Mx Rx' Skx Order ltac:(lia) _ _ Run).
- exists X,base,len;exact(conj (preserve_reservations_frame x (set_locals ls(dec_clock x)) _ _ _ _ _ eq_refl X RX)
(conj Own(conj High Cell))).
- refine(dispatch_world_word input ctxt s0 k lower sys _ base len watch D Site (reached_trans _ _ _ _ _ _ At Enter) U P Cut _).
intros y Inside.
pose proof(reached_trans _ _ _ _ _ _ Enter(lreach_reached _ _ _ _ Inside))as ToY.
assert(Ph:heap_ptr_at h h0)by(unfold heap_ptr_at;rewrite G;exact Ptr).
destruct(sload_witness_floor h y h0 (proj1 Mh) Ph Bound ToY)as(top & Htop & Grow & Max).
pose proof(proj1(proj2 Input))as Apart.
pose proof(cached_key_frame x (set_locals ls(dec_clock x)) ws item bs pl rows n bo arr tx log builder msg fence first
(Out eq_refl ws item Input) Apart Order eq_refl eq_refl eq_refl (fun _ _=>eq_refl))as Layout.
destruct(cache_at_world_call (set_locals ls(dec_clock x)) y ws item bs pl rows n bo arr tx log builder msg fence first
after_storage_mark [Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter) Apart Layout Skx Order Inside (conj eq_refl eq_refl))
as(last & Heap & _ & Limit & _ & Cache).
unfold heap_ptr_at in Htop,Heap;rewrite Htop in Heap;injection Heap as <-.

split;[exact Cell|];split;[exact SizeB|].
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj _ (conj _ _))))));try lia.
intros u m c l (-> & ->) Hit;exact(Sep base len c l Pick Hit).
Qed.

Import Qz1c6 Qzd8a Qzf43 Qzf Qz2e3 Qz2e71.
Definition load_packet_site {F}(start head:state 64 F) lower bs pl rows n bo arr tx log builder msg fence first (Live:state 64 F->Prop):=
forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a u,state_frame a=state_frame x ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
forall ev rec tail,current_chain x ev rec tail ->reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
receipt_cache_owner a bs pl rows n bo arr tx log builder msg fence first /\load_packet_gap a ((ev,rec)::tail).
End Qz2e9d.

Module Qz2e9e.
Import Qz1aa8 Qz1aa4 Qz2e75 Qzf0b Qz9fd Qz67b.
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
Import Qz1cb5 Qz226f Qz22b1 Qz2292 Qz22a1 Qzdb Qz436 Qz1a85 Qze5 Qz1ebf Qzd57 Qz17 Qz946 Qz7e Qz115a Qz50 Qz2e84 Qzd6c Qz5 Qz100d Qz4b Qz3 Qz1 Qz31f.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* The table membership and the watched interval are needed only at
   entry. The account read preserves the same storage directory rows. *)
Definition setter_region {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb watch:=
exists X base len prior address lo items,
runtime_tables_owning s bs tx msg fence first X /\X base len /\w2n msg+176<=w2n base /\contained_word base len watch /\
(forall q,List.In q items ->apart_from X q) /\
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Definition setter_rows {F} lower (s:state 64 F)bs pl rows n bo arr tx log builder msg fence first target kb:=
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
read_indexes s bs tx /\
(exists prior address lo items,floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) /\
forall account after v,reached (function_body guestFn_set_storage) s(function_body guestFn_get_account_optional)account ->
state_frame account=state_frame s ->has_word account(strlit "addr")target ->
evaluate(function_body guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->lower<=clock after ->
forall prior address lo items,floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
floored_rows after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.


Theorem receipt_write_entry {F}(h x:state 64 F) ev cm target kb site args p ls rt v z lower
bs pl rows n bo arr tx log builder msg fence first:
let s:=set_locals ls(dec_clock x)in
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
Qz7e.entry_call x(strlit "set_storage")args p ls rt ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(separated_block_account_key bs target \/created_key s bs tx msg fence first target) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
setter_rows lower s bs pl rows n bo arr tx log builder msg fence first target kb ->
receipt_write_layout s msg /\
(forall watch,setter_region s bs pl rows n bo arr tx log builder msg fence first kb watch ->
receipt_write_packet_layout s msg watch).
Proof.
intros s Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Query Run Time (Tables & Ix & Initial & Post).
destruct(located_write_entry h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body & Addr & Key);subst p.
assert(ModeKey:(created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qz1192.lookup_key s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(key_facts_of_lookup s bs tx target Ix Mode)as(T & Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb.
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
destruct Initial as(prior & address & lo & items & Rows).
exists prior,address,lo,items.
exact(Post account after rv Reach Same Arg Read (N.le_trans _ _ _ Time
(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run Read)) prior address lo items Rows).
- intros watch (X & base & len & prior & address & lo & items & RT & Own & High & CellW & Away & Rows).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb,X,base,len.
refine(conj RT(conj Own(conj High(conj CellW _)))).
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
exists prior,address,lo,items;refine(conj Away _).
exact(Post account after rv Reach Same Arg Read (N.le_trans _ _ _ Time
(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run Read)) prior address lo items Rows).
Qed.
End Qz2e9e.

Module Qz2e9f.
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
Import Qz1cb5 Qz226f Qz22b1 Qz212c Qz1a59 Qz233e Qz1d6e Qz109f Qz3 Qz436 Qz1a85 Qz1ebf Qzd57 Qz1192 Qz60f Qz31f Qz7e Qz115a Qz2e9e Qz1a3 Qz100d Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* Use the same journal and storage rows at entry and after the optional
   account lookup. The key may live in the heap of a newly created frame. *)
Theorem setter_rows_from_entry input ctxt s0 k lower s bs pl rows n bo arr tx log builder msg fence first target kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_set_storage)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(separated_block_account_key bs target \/created_key s bs tx msg fence first target) ->
read_indexes s bs tx ->
(exists prior address lo items,floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) ->
setter_rows lower s bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Query Ix Initial.
pose proof Initial as(p0 & a0 & l0 & i0 & Rows).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
refine(conj Tables(conj Ix(conj Initial _))).
clear Rows.
intros account after v At Entry Arg Run Time prior address lo items Rows.
pose proof(rows_frame_step s account bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Entry Rows)as Ra.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Site At)as Hit.
pose proof(read_indexes_state_frame s account bs tx Entry Ix)as Ia.
destruct Query as[Sep|Created].
- assert(Mode:Qz1192.lookup_key account bs tx target).
{ destruct Sep as[Early|High];[|now left].
pose proof Ra as(_ & (_ & _ & _ & _ & _ & Ta & _) & _).
exact(transfer_low_key account bs pl rows n bo arr tx log builder msg fence first target Ta Ia Early). }
destruct(key_facts_of_lookup account bs tx target Ia Mode)as(T & Bl).
exact(optional_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
D Hit U P Run Time Low B L target T Bl Arg Ra).
- pose proof(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)as Ca.
destruct(created_key_reads account bs tx msg fence first target Ca Ia)as(T & Bl).
exact(resident_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
D Hit U P Run Time Low B L target T Bl Arg Ra).
Qed.

Definition setter_input {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb :=
read_indexes x bs tx /\
exists prior address lo items,floored_rows x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Theorem setter_at_call input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_op_sstore)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
Qz7e.entry_call x(strlit "set_storage")args body ls rt ->
body=function_body guestFn_set_storage ->
(separated_block_account_key bs target \/created_key x bs tx msg fence first target) ->
setter_input x bs pl rows n bo arr tx log builder msg fence first kb ->
let en:=set_locals ls(dec_clock x)in
(separated_block_account_key bs target \/created_key en bs tx msg fence first target) /\
setter_rows lower en bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Lex Here En -> Q (Ix & prior & address & lo & items & Rows) en.
assert(Query:separated_block_account_key bs target \/created_key en bs tx msg fence first target).
{ destruct Q as[A|A];[now left|right].
exact(created_key_keep x en bs tx msg fence first target (preserve_reservations_frame x en bs tx msg fence first eq_refl) A). }
split;[exact Query|].
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Visit.
refine(setter_rows_from_entry input ctxt s0 k lower en bs pl rows n bo arr tx log builder msg fence first target kb
D (Qz1a3.reached_trans _ _ _ _ _ _ Site Visit) U P Low B L Query (read_indexes_state_frame x en bs tx eq_refl Ix) _).
exists prior,address,lo,items.
exact(rows_frame_step x en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L eq_refl Rows).
Qed.
End Qz2e9f.

Module Qz2ea0.
Import Qz9fd.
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
Import Qz1cb5 Qz226f Qz22b1 Qz212c Qz1a59 Qz233e Qz1d6e Qz109f Qz3 Qz436 Qz1a85 Qz1ebf Qzd57 Qz1192 Qz60f Qz31f Qz7e Qz115a Qz2e9e Qz1a3 Qz100d Qz1d.
Import Qzd62 Qz2147 Qz2485 Qz1f13 Qz1d6f Qz1f0f Qzdfe Qza4 Qz2e9f Qz9ec Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* A created address and the packet reservations travel along the
   same execution. Keep the whole frame rule for later clients. *)
Definition row_guard:=word 64 ->list table_instance ->Prop.
Definition guarded_input {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb (Gd:row_guard) :=
read_indexes x bs tx /\
exists prior address lo items,Gd address items /\
floored_rows x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Definition setter_origin (F:Type):= ((state 64 F * word 64) * row_guard)%type.
Definition setter_mode {F}(x:state 64 F)bs tx msg fence first (origin:setter_origin F):=
preserves_reservations (fst(fst origin)) x bs tx msg fence first /\
(separated_block_account_key bs (snd(fst origin)) \/created_key x bs tx msg fence first (snd(fst origin))).

Lemma setter_mode_keep {F}(x y:state 64 F)bs tx msg fence first origin:
preserves_reservations x y bs tx msg fence first ->
setter_mode x bs tx msg fence first origin ->setter_mode y bs tx msg fence first origin.
Proof.
intros Pass (Before & Key).
split;[exact(preserve_reservations_trans _ _ _ _ _ _ _ _ Before Pass)|].
destruct Key as[Old|New];[now left|right].
exact(created_key_keep x y bs tx msg fence first _ Pass New).
Qed.

Section Step.
Context {F:Type}(bs pl rows:word 64)(n:word 64)(bo arr tx log:word 64)
(builder:Qzd62.builder_region)(msg fence first kb:word 64)(origin:setter_origin F).
Local Abbreviation Input:=(fun x:state 64 F=>guarded_input x bs pl rows n bo arr tx log builder msg fence first kb (snd origin)).
Local Abbreviation Mode:=(fun x:state 64 F=>setter_mode x bs tx msg fence first origin).

Lemma setter_buffer_step (x y:state 64 F):
88<=w2n kb ->w2n kb+128<=w2n bs ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n heap_limit ->memory y a=memory x a) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52) ->
Input x ->Mode x ->Input y /\Mode y.
Proof.
intros Low Fit Order Gap After G D B W (Ix & prior & address & lo & items & OK & Rows) Query.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split;[exact(storage_buffer_indexes x y bs pl rows n bo arr tx log builder msg fence first kb
Tables Ix ltac:(lia) Order G D B W)|].
exists prior,address,lo,items;split;[exact OK|].
destruct Order as(Before & _).
destruct W as[Heap|[Early|Key]].
+ exact(operand_rows x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
ltac:(lia) After (conj G(conj D(conj B Heap))) Rows).
+ exact(evm_buffer_rows x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb
Low ltac:(lia) ltac:(lia) After G D B Early Rows).
+ exact(key_buffer_rows x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before Gap After G D B Key Rows).
- refine(setter_mode_keep x y bs tx msg fence first origin
(buffer_reservations x y kb bs pl rows n bo arr tx log builder msg fence first Tables Low Fit Order G D B _) Query).
intros a End Away Clear;destruct W as[Heap|[Early|Key]];[exact(Heap a End)|exact(Early a Away)|exact(Key a Clear)].
Qed.
End Step.
End Qz2ea0.

Module Qz2ea1.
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
Import Qz1cba Qz1f40 Qz2e71 Qzd6c Qz1a88 Qzc31 Qz18b6 Qz9fd Qz67b Qzdfe Qzc2d Qz9f7.
Open Scope N_scope.

(* Before relocation, all cache segments end before the block record.
   The runtime group already reserves the entire band below this record. *)
Lemma receipt_cache_initial {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->cache_placed s ws bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Low Placed (hp & old & fresh & warm & H & A & Cap & BT & TF & FM & MF & FH & Bs & Ts &
Bl & Tx & W & Group & ND & Bounds).
pose proof(cache_regions_fit s bs ws item Low C)as Fit.
exists ws,item;split.
{ intros c len Seg;destruct(Fit c len (or_intror Seg))as(_ & _ & End);unfold segment_apart;lia. }
split;[exact Placed|];split.
{ exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(cache_regions_frame s s bs hp ws item C ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _ (proj2 Group))(conj ND _))))))))))))))).
- intros r I;destruct(proj1 Group r I)as(R & Sep);split;[exact R|].
intros b len c k [Old|Cache] Seg;[exact(Sep b len c k Old Seg)|].
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r c k Group I Seg).
specialize(Fit b len Cache);left;lia.
- intros b len [Old|Cache];[exact(Bounds b len Old)|].
specialize(Fit b len Cache);lia.
Qed.




(* Earlier growth stays valid for a subsequent freshly allocated tx. *)
Lemma receipt_cache_fresh_tx {F}(s:state 64 F)hp bs tx msg tx' msg' item:
cache_record_gaps bs tx msg item ->instance_ready s hp item ->
w2n hp<=w2n tx' ->w2n tx'+72<=w2n msg' ->cache_record_gaps bs tx' msg' item.
Proof.
intros Old Ready Floor Gap b len Seg.
split;[exact(proj1(Old b len Seg))|].
pose proof(instance_span s hp item b len Ready Seg);unfold segment_apart;lia.
Qed.
End Qz2ea1.

Module Qz2ea2.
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
Import Qz253f Qz21b3 Qz1f4f Qz1f57 Qzdb Qz1f52 Qz2e3 Qzd8a Qz1adc Qz1911 Qz1c99.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import ListNotations.

(* Both LOG and SELFDESTRUCT write into the active frame's packet. Only
   heap allocations need a lower bound relative to the root message. *)
Definition receipt_packet_floor {F}(x:state 64 F) ev (msg:word 64):=
forall b len,packet_allocations x ev b len ->w2n msg+176<=w2n b.




Lemma packet_floor_log {F}(x s:state 64 F) ev msg Q:
memory s=memory x ->receipt_packet_floor x ev msg ->owned_merge_log s ev Q ->
forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data.
Proof.
intros E Floor (l & data & count & cap & Slot & (Ptr & _ & Size) & _ & _ & _ & _ & Bound & _) l' d S D Low.
rewrite Slot in S;injection S as <-;rewrite Ptr in D;injection D as <-.
apply(Floor data (8*cap));right;exists l,cap.
unfold gas_cell in Slot,Ptr,Size;rewrite E in Slot,Ptr,Size.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
exact(conj Slot(conj Ptr(conj Size(conj Small(conj Low eq_refl))))).
Qed.
End Qz2ea2.

Module Qz2ea3.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import SourceSemantics.
Import Parameters.

Import Qz1f57 Qz21ba Qz21b7 Qzdb Qz3 Qz2f5 Qz352 Qz13ae Qz46 Qz2b2 Qze5 Qz1b09 Qzd8a Qz22 Qz1688 Qz2f0 Qz17 Qz2a3 Qz1b00 Qz2ff Qz60f Qz1b8f Qz1b33 Qz2ee Qz19d Qz1b2a Qz947 Qz7e Qz50 Qz51 Qz1919 Qz322 Qz1b25 Qz5 Qz1d Qz13b2 Qz1a2 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.







Import Qz2ea2 Qz2e3 Qz2c4 Qz463 Qz1b90 Qz2cd Qz1b0a Qz1f52 Qzdb.

Definition receipt_packet_stack {F}(x:state 64 F) msg:=
forall ev rec tail,current_chain x ev rec tail ->
forall p r,List.In (p,r)((ev,rec)::tail) ->receipt_packet_floor x p msg.

Lemma receipt_packet_start {F}(head:state 64 F) msg:
root_structure(initial_frames head) ->beacon_packet_fields head ->
receipt_packet_stack (initial_frames head) msg.
Proof.
intros(e & top & E & R & Tag) Fields ev rec tail (A & C & Ch) p r I.
rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
pose proof(chain_determined _ e top _ Ch _(spill_root(initial_frames head)e top Tag))as Eq.
injection Eq as ->;destruct I as[Pair|[]];injection Pair as <- <-.
destruct(Fields e top E R)as(l & _ & _ & Slot & Scr & _ & Above).
intros b len Hit;change(packet_allocations head e b len)in Hit.
destruct Hit as[D|(v & cap & Name & Data & _ & _ & Low & _)].
- exfalso;exact(scratch_owned_no_relocation head e b len Scr D).
- rewrite Slot in Name;injection Name as <-;pose proof(Above b Data);lia.
Qed.
End Qz2ea3.

Module Qz2ea4.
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
Import Qzf61 Qz1f53 Qz20b8 Qz2061 Qz1f57 Qzdb Qz13d2 Qz13cd Qz1b19 Qz1f52 Qz46 Qze5 Qz1b09 Qz2e3 Qzd8a Qz13a3 Qz2c4 Qz1b00 Qz1c3f Qzef9 Qz50 Qz463 Qz5 Qz2cd Qz2db Qz1b08.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Definition ample_log {F}(s:state 64 F) ev:=
forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
gas_cell s l 16<>panSem.Word(n2w 1).

(* Every packet in the chain can be resumed. Its heap allocations
   follow the still-live allocations of every older frame. *)
Fixpoint packet_order {F}(s:state 64 F)(frames:list(word 64*word 64)):Prop:=
match frames with
| []=>True
| (ev,_)::tail => ample_log s ev /\packet_order s tail /\
forall b len,packet_allocations s ev b len ->
forall p r,List.In(p,r)tail ->forall a n,packet_allocations s p a n ->w2n a+n<=w2n b
end.

Definition receipt_order {F}(s:state 64 F):=
forall ev rec tail,current_chain s ev rec tail ->packet_order s ((ev,rec)::tail).

Lemma receipt_order_start {F}(head:state 64 F):
root_structure(initial_frames head) ->beacon_packet_fields head ->receipt_order(initial_frames head).
Proof.
intros(e & top & E & R & Tag) Fields ev rec tail (A & C & Ch).
rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
pose proof(chain_determined _ e top _ Ch _(spill_root(initial_frames head)e top Tag))as Eq.
injection Eq as ->.
destruct(Fields e top E R)as(l & _ & _ & Slot & _ & Cap & _).
split;[|split;[exact Logic.I|intros b len Item p r []]].
intros q d Name _;change(gas_cell head e 88=panSem.Word q)in Name;rewrite Slot in Name;injection Name as <-.
change(gas_cell head l 16<>panSem.Word(n2w 1));rewrite Cap;discriminate.
Qed.

Lemma receipt_order_log {F}(s:state 64 F) ev rec tail l:
receipt_order s ->current_chain s ev rec tail ->xinv ev rec tail l s ->
log_tail_apart s ev tail /\gas_cell s l 16<>panSem.Word(n2w 1).
Proof.
intros Order Chain (_ & ((tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(q & data & n & cap & Slot & (Data & _) & _) & _) & _) & _ & L).
destruct(Order ev rec tail Chain)as(Big & _ & Older).
split.
- intros h d c A B C Small Low p r b len I R;right.
exact(Older d (8*c) (or_intror(ex_intro _ h(ex_intro _ c(conj A(conj B(conj C(conj Small(conj Low eq_refl))))))))
p r I b len (or_introl R)).
- rewrite L in Slot;injection Slot as <-;exact(Big l data L Data).
Qed.

Lemma packet_order_back {F}(s t:state 64 F) frames:
packet_order s frames ->
(forall p r,List.In(p,r)frames ->ample_log s p ->ample_log t p) ->
(forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
packet_order t frames.
Proof.
induction frames as[|[e c] tl IH];[intros;exact Logic.I|].
intros(Big & Old & Before) Next Back;split;[exact(Next e c (or_introl eq_refl) Big)|].
split.
- exact(IH Old (fun p r I=>Next p r(or_intror I))(fun p r I=>Back p r(or_intror I))).
- intros b len A p r I a n B;exact(Before b len (Back e c (or_introl eq_refl)b len A)
p r I a n (Back p r (or_intror I)a n B)).
Qed.

Lemma ample_parked {F}(s t:state 64 F) ev parent previous:
above_active_frame s t ev ->frame_record parent ->w2n ev+280<=w2n previous ->
full_packet s parent previous ->ample_log s parent ->ample_log t parent.
Proof.
intros Hi (_ & Roof & _) Gap (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) Big h d Name Data Cap.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->gas_cell t p i=gas_cell s p i).
{ intros p i H Bound;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in Name by lia;rewrite L in Name;injection Name as <-.
rewrite High in Data,Cap by lia;exact(Big l d L Data Cap).
Qed.

Lemma receipt_order_advance {F}(s t:state 64 F) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->receipt_order s ->startup_stack t ev rec ->observed_equal s t ev rec ->
(ample_log s ev ->ample_log t ev) ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/
forall p r,List.In(p,r)tail ->forall a n,packet_allocations s p a n ->w2n a+n<=w2n b) ->
receipt_order t.
Proof.
intros Current N Full Old (Et & Ct & _) Obs Big Advance e top rest (E & R & Chain).
pose proof(proj2(proj2 Current))as C.
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ C
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
destruct(Old ev rec tail Current)as(Ample & Prior & Before).
assert(Back:forall p r,List.In(p,r)tail ->forall b len,packet_allocations t p b len ->packet_allocations s p b len).
{ intros p r I;destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(parked_allocations_high s t ev p r High Fr Above (Full p r I)). }
split;[exact(Big Ample)|];split.
- refine(packet_order_back s t tail Prior _ Back).
intros p r I;destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(ample_parked s t ev p r High Fr Above (Full p r I)).
- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|exact(Fresh p r I a n Back)].
Qed.

Lemma receipt_order_frame {F}(s t:state 64 F):
state_frame t=state_frame s ->receipt_order s ->receipt_order t.
Proof.
intros Eq Old ev rec tail (E & R & Ch).
rewrite(f_equal (@globals 64 _) Eq:globals t=globals s)in E,R.
pose proof(spill_chain_memory t s ev rec _ (eq_sym (f_equal (@memory 64 _)Eq)) Ch)as Chain.
refine(packet_order_back s t _ (Old ev rec tail (conj E(conj R Chain))) _ _).
- intros p r I Big;change(ample_log(state_frame t)p);rewrite Eq;exact Big.
- intros p r I b n A;change(packet_allocations(state_frame s)p b n);rewrite <-Eq;exact A.
Qed.

Lemma ample_headers {F}(s t:state 64 F) ev rec:
active_child s ev ->active_child t ev ->frame_record ev ->full_packet s ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
ample_log s ev ->ample_log t ev.
Proof.
intros A B Fr Full Keep Big.
assert(Unique:forall e,active_child t e ->e=ev)by(intros e E;unfold active_child in B,E;rewrite B in E;now injection E).
refine(capacity_headers s t ev rec A Unique _ Fr Full Keep ev B).
intros e E;unfold active_child in A,E;rewrite A in E;injection E as <-;exact Big.
Qed.
End Qz2ea4.

Module Qz2ea5.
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
Import Qzf61 Qz22d8 Qz1d6d Qz2093 Qz2061 Qz22d9 Qz22da Qz1bfe Qz1bf6 Qzdb Qz13d2 Qz13cd Qz1403 Qz13d6 Qz1b19 Qz1bf Qz46 Qz1b09 Qz2e3 Qzd8a Qz17 Qz13a3 Qz90 Qz1b00 Qz1911 Qz1beb Qzef9 Qz2ea2 Qz2ea3 Qz13e8 Qz1b0a Qz5 Qz1fcd Qz190e Qz2cd Qz2db Qz162 Qz1b08 Qz4b.
Import Qz1b10 Qz1b0f Qz1b03 Qz67b Qz1bed.
Import Qz1f52.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.

(* Keep the segment property fixed across non-allocating instructions.
   This also transports ownership witnesses indexed by the input state. *)
Definition packet_segments {T}(x:state 64 T)(Q:word 64->N->Prop):=
forall ev rec tail,current_chain x ev rec tail ->
forall p r,List.In (p,r)((ev,rec)::tail) ->
forall b len,packet_allocations x p b len ->Q b len.

Definition above_message (msg b:word 64) (_:N):=w2n msg+176<=w2n b.

Lemma packet_survivor (s t:S) ev rec tail root stack PropertyOfSegment:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->packet_segments s PropertyOfSegment ->
startup_stack t ev rec ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->PropertyOfSegment b len) ->packet_segments t PropertyOfSegment.
Proof.
intros Current N Full Old (Et & Ct & _) Obs Advance e top rest (E & R & Chain).
pose proof(proj2(proj2 Current))as C.
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ C
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
intros p r [Pair|I].
- injection Pair as <- <-;exact Advance.
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
intros b len Alloc;exact(Old ev rec tail Current p r (or_intror I) b len
(parked_allocations_high s t ev p r High Fr Above (Full p r I) b len Alloc)).
Qed.

Import Qz2ea4.
Definition ordered_segments (s:S) Q:=packet_segments s Q /\receipt_order s.

Lemma ordered_steady (s t:S) ev rec tail root stack Q:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->ordered_segments s Q ->startup_stack t ev rec ->observed_equal s t ev rec ->
(ample_log s ev ->ample_log t ev) ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len) ->
ordered_segments t Q.
Proof.
intros C N Tl (Old & Order) St Obs Cap Back.
split.
- refine(packet_survivor s t ev rec tail root stack Q C N Tl Old St Obs _).
intros b len A;exact(Old ev rec tail C ev rec (or_introl eq_refl) b len (Back b len A)).
- exact(receipt_order_advance s t ev rec tail root stack C N Tl Order St Obs Cap
(fun b len A=>or_introl(Back b len A))).
Qed.

Lemma packet_bank_dispatch (s t:S)ev rec tail root stack l (op:word 8) hp PropertyOfSegment:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
extended_bank_byte(w2n op)=true ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
evaluate(frame_dispatch_call,s)=(None,t) ->current_chain s ev rec tail ->
ordered_segments s PropertyOfSegment ->xinv ev rec tail l t /\observed_equal s t ev rec /\ordered_segments t PropertyOfSegment.
Proof.
intros H Max Check Fetch M N X Run Chain Old.
pose proof(proj1 X)as Exec.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(logFields_refl s ev))Run)as(_ & _ & _ & Logs).
destruct(xinv_extended_bank_byteQ(relocated_segment s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(fun b len R=>R))Run)as(Xt & Del).
destruct(extended_bank_byte_frame s t ev rec hp (w2n op) Check Fetch M Fr Low Gap H Max Exec Run)as(End & Obs).
split;[exact Xt|split;[exact Obs|]].
refine(ordered_steady s t ev rec tail root stack PropertyOfSegment Chain N (proj1(proj2(proj1(proj2 X)))) Old (proj1 End) Obs _ _).
- intros Big h d P D Cap;destruct(Logs h d 1 P D Cap)as(A & B & K);exact(Big h d A B K).
- intros b len Item.
destruct Item as[S|(header & cap & Slot & Data & Size & Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P & R & C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.

Lemma packet_short_dispatch (en out:S)root stack ev rec tail l (op:word 8) hp PropertyOfSegment:
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
(early_dispatch_exit en op \/short_stack_at en op) ->
eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped en ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l en ->
evaluate(frame_dispatch_call,en)=(None,out) ->current_chain en ev rec tail ->
ordered_segments en PropertyOfSegment ->xinv ev rec tail l out /\observed_equal en out ev rec /\ordered_segments out PropertyOfSegment.
Proof.
intros Hp Hi Short Fetch M N Live Call Chain Old.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof Ps as(Act & Tl & _).
pose proof(executing_stack_floor en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
change(w2n hp<=scratchStart)in Hi.
destruct(short_keeps_headers en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J & Cells).
assert(Foot:(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\
forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(early_exit_frame_catalog en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(short_stack_frame_catalog en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys & W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->gas_cell out ev i=gas_cell en ev i).
{ intros i I;destruct(operand_header ev rec i Fe Gap I);now apply Cells. }
assert(Bank:bank_words en out ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(early_bank en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold active_child in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as <-.
exact(short_operand_dispatch_bank en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo & Obs).
assert(Own:forall a,owned_packet_cell en ev a ->memory out a=memory en a).
{ intros a A;destruct(active_cell_shape_hp en ev rec hp a(full_pair en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(anc_active_cell ev rec a Fe Low Gap X)as(_ & Hd & _).
destruct X as[(_ & Lt & _)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite frame_slot_offset in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
{ split;[exact Wo|split].
2:{ split;[intros b c B C;apply Pl;[rewrite <- (Fields 8) by auto;exact B|rewrite <- (Fields 232) by auto;exact C]|rewrite Fields by auto;exact L88]. }
apply(packet_state_precise en out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- exact Own.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite frame_slot_offset in A by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia].
- intros p r b len I Rs x Cw.
destruct(reserved_allocated en p r b len x (full_pair en p r(Tl p r I)) Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-;apply W;lia. }
split;[exact Obs|].
exact(ordered_steady en out ev rec tail root stack PropertyOfSegment Chain N Tl Old (proj1 Wo) Obs
(ample_headers en out ev rec Ev (proj1(proj1 Wo)) Fe Act (fun a A _=>Own a A))
(active_packet_back en out ev rec Act Own)).
Qed.

Import Qz1bea Qz24d2 Qz1bd7 Qz13ff Qz7e Qz1d Qzed6 Qzed7.
Local Opaque opcode_effect_check stack_effect.

Lemma packet_unchanged (s t:S) ev rec tail root stack l PropertyOfSegment:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_segments s PropertyOfSegment ->bank_words s t ev rec ->
(forall a,owned_packet_cell s ev a ->memory t a=memory s a) ->
ordered_segments t PropertyOfSegment.
Proof.
intros C N (_ & (Act & Tl & _) & _) Old (Exec & Obs) Keep.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _) & _).
exact(ordered_steady s t ev rec tail root stack PropertyOfSegment C N Tl Old (proj1 Exec) Obs
(ample_headers s t ev rec (proj1 C) (proj1(proj1 Exec)) Fr Act (fun a A _=>Keep a A))
(active_packet_back s t ev rec Act Keep)).
Qed.

Theorem packet_priced input ctxt s0 k (s t:S) root stack ev rec tail (op:word 8) hp l PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
priced_stack_at s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
mapped s ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->current_chain s ev rec tail ->
evaluate(frame_dispatch_call,s)=(None,t) ->ordered_segments s PropertyOfSegment ->xinv ev rec tail l t /\observed_equal s t ev rec /\ordered_segments t PropertyOfSegment.
Proof.
intros D start Site Price Fetch M N X Hp Hi C Call Old.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(B:extended_bank_byte(w2n op)=true ->xinv ev rec tail l t /\observed_equal s t ev rec /\ordered_segments t PropertyOfSegment)
by(intro Test;exact(packet_bank_dispatch s t ev rec tail root stack l op hp PropertyOfSegment Hp Hi Test Fetch M N X Call C Old)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[[cond Jump]|[ex E]]]]]]|Short].
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check.
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push.
- apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap.
- change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite LoadOp in Fetch.
split;[exact(calldata_xinv input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)|].
split;[exact(proj2(calldata_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap (proj1 X) Call))|].
exact(packet_unchanged s t ev rec tail root stack l PropertyOfSegment C N X Old
(calldata_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap (proj1 X) Call)
(calldata_owned input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)).
- change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Jump in Fetch.
split;[exact(jump_xinv cond s t root stack ev rec tail l Fetch M N X Call)|].
split;[exact(proj2(jump_frame_banks cond s t ev rec Fetch M Fr Gap (proj1 X) Call))|].
exact(packet_unchanged s t ev rec tail root stack l PropertyOfSegment C N X Old
(jump_frame_banks cond s t ev rec Fetch M Fr Gap (proj1 X) Call)
(jump_owned cond s t root stack ev rec tail l Fetch M N X Call)).
- apply B;rewrite E;destruct ex;reflexivity.
- exact(packet_short_dispatch s t root stack ev rec tail l op hp PropertyOfSegment Hp Hi Short Fetch M N X Call C Old).
Qed.
End Qz2ea5.

Module Qz2ea6.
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
Import Qz21c2 Qz1f4f Qz1f57 Qz1f52 Qz2e3 Qz2c4 Qz1c41 Qz2ea5 Qz2ea3 Qz1c99 Qz1b90 Qz463 Qzf0b.
Open Scope N_scope.
Import ListNotations.

(* One runtime witness covers every packet, including suspended frames. *)
Definition packet_owner {F}(x:state 64 F)bs tx msg fence first:=
exists owns,runtime_tables_owning x bs tx msg fence first owns /\
packet_segments x owns.

Lemma packet_owner_start {F}(head:state 64 F)bs tx msg fence first owns:
root_structure(initial_frames head) ->beacon_packet_fields head ->
runtime_tables_owning (initial_frames head) bs tx msg fence first owns ->
packet_owner (initial_frames head) bs tx msg fence first.
Proof.
intros Root Fields Rt;exists owns;split;[exact Rt|].
intros ev rec tail Chain p r I b len Item.
(* The initial bound holds for every base, including b itself. *)
pose proof(receipt_packet_start head b Root Fields ev rec tail Chain p r I b len Item);lia.
Qed.

Lemma packet_owner_move {F}(x y:state 64 F)bs tx msg fence first:
packet_owner x bs tx msg fence first ->
preserves_regions x y bs tx msg fence first ->
(forall Q:word 64->N->Prop,packet_segments x Q ->packet_segments y Q) ->
packet_owner y bs tx msg fence first.
Proof.
intros(owns & Rt & Old) Move Keep.
destruct(Move owns Rt)as(more & R & Sub).
exists more;split;[exact R|].
intros ev rec tail Chain p r I b len Item.
exact(Sub b len (Keep owns Old ev rec tail Chain p r I b len Item)).
Qed.

Theorem packet_owner_reserved {F}(start x:state 64 F)bs tx msg fence first:
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->
reserved_full_head start x bs tx msg fence first /\
forall ev rec tail,current_chain x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->
reserved_log x bs tx msg fence first p.
Proof.
intros Full Floor (owns & R & All).
split.
- split;[exact Full|];intros ev rec tail C;exists owns;split;[exact R|].
intros p r I b len D.
exact(conj(All ev rec tail C p r I b len (or_introl D))
(Floor ev rec tail C p r I b len (or_introl D))).
- intros ev rec tail C p r I l data cap Slot Data Size Small Low.
assert(Item:packet_allocations x p data (8*cap)).
{ right;exists l,cap;exact(conj Slot(conj Data(conj Size(conj Small(conj Low eq_refl))))). }
split;[exact(Floor ev rec tail C p r I data _ Item)|].
exists owns;exact(conj R(All ev rec tail C p r I data _ Item)).
Qed.
End Qz2ea6.

Module Qz2ea7.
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
Import Qzd6b Qz1924 Qz1a7d Qzd62 Qz18f8 Qz1733 Qz1920 Qzd57 Qz260 Qz17 Qzefa Qz1684 Qzf0b Qz5 Qz6b0 Qz162 Qz189c.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma group_separated {F}(x:state 64 F)tx log b len:
journal_group x log b len ->journal_separated x tx log b len.
Proof.
intros(h & items & count & _ & _ & _ & N & Gr & _ & Cover & _) cnt i hp r E Lt Slot H Ready _.
rewrite N in E;injection E as <-.
pose proof(Cover i _ Lt Slot)as Inside;apply in_map_iff in Inside as(q & A & I).
destruct(proj1 Gr q I)as(Rq & Aq).
assert(q=r)by(exact(reusable_address_unique x h hp q r Rq Ready A));subst q.
intros c k S;exact(Aq b len c k (or_introl(conj eq_refl eq_refl)) S).
Qed.

Lemma replay_live_end {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
witer journal_guard journal_body en last ->
rollback_live last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first.
Proof.
intros builder M Links (Before & After & Bo & Arr & _) (rn & prior & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) W.
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
pose proof(restore_head_live_p en last tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia) Ord Low Cap N Dir Hist Regs Before ltac:(lia) Rt O Ext Cv W)as(cnt & items & Next).
exists cnt,prior,items;exact Next.
Qed.

Lemma replay_separation_end {F}(x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first owns b len:
rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first ->
runtime_tables_owning x bs tx msg fence first owns ->owns b len ->
journal_separated x tx log b len ->group_pass x y log ->journal_separated y tx log b len.
Proof.
intros(rn & prior & items & Live) Rt O Sep Group.
pose proof(tracked_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior owns b len
(fun _=>False) (ex_intro _ rn (ex_intro _ items Live)) Rt O Sep
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct Rt as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds b len O)as(Low & Size & End).
apply group_separated;refine(proj1(Group b len (fun _=>False) Low Size _ G)).
intros hp H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H as <-.
Qed.
End Qz2ea7.

Module Qz2ea8.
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
Import Qz18a0 Qz1924 Qz1a7d Qz1a6b Qzd62 Qz455 Qz18f8 Qz1735 Qz1733 Qz46 Qze5 Qz1b09 Qz2e3 Qz260 Qz17 Qz50 Qz1a7e Qz2ea6 Qz2ea7 Qz1b90 Qz1b0a Qz1684 Qz5 Qz162 Qz189c Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Definition parked_journal {F}(x:state 64 F) (frames:list(word 64*word 64)) bs pl rows n bo arr tx log buf msg fence first:Prop:=
(exists address,rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment x p b len ->journal_separated x tx log b len).

Lemma parked_journal_end {F}(x mid ep en:state 64 F) child rec frames bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->current_chain x child rec frames ->packet_owner x bs tx msg fence first ->
(forall p q,List.In(p,q)frames ->frame_record p) ->tail_full x frames ->
caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
state_frame mid=state_frame x ->
evaluate(Qz455.epilogue_call,mid)=(None,ep) ->
state_frame en=state_frame ep ->
parked_journal x frames bs pl rows n bo arr tx log buf msg fence first ->
parked_journal en frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M C (owns & Rt & Seg) Frames Pack Links Bounds Mid Call End ((address & Live) & Sep).
assert(Mm:mapped mid)by(change(mapped(state_frame mid));now rewrite Mid).
assert(Path:exists e last,state_frame e=state_frame x /\witer journal_guard journal_body e last /\state_frame en=state_frame last).
{ destruct(epilogue_exit mid ep (proj1 Mm) Call)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
- exists mid,mid;exact(conj Mid(conj (wi0 _ _ mid)(eq_trans End Eq))).
- exists e,last;split;[now rewrite Fe,Mid|split;[exact W|now rewrite End,Fl]]. }
destruct Path as(e & last & Xe & W & Ye).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Xe).
pose proof(caller_table_links_frame x e Xe Links)as Le.
pose proof(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Re.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)
as(_ & _ & H & _ & Groups).
split.
- exists address;exact(rollback_live_frame last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ye
(replay_live_end e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)).
- pose proof(proj1(epilogue_trans x e en(epilogue_frame x e Xe)(epilogue_trans e last en H(epilogue_frame last en Ye))))as High.
intros p q I b len L.
destruct(Frames p q I)as(P & Roof & _).
destruct(Pack p q I)as(tab & k & nodes & o & cap & z & w & Pub & _ & (Lo & ON & NK & KT & TE) & _).
change scratchEnd with 2965299200 in Roof;change(w2n heap_limit)with scratchStart in High.
assert(Back:relocated_segment x p b len).
{ refine(relocated_back_five x en p tab b len Pub _ _ L).
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i [<-|[<-|[<-|[<-|[]]]]];apply High;
rewrite frame_slot_offset by(pose proof(w2n_lt p);lia);lia. }
refine(replay_separation_end x en bs pl rows n bo arr tx log buf address msg fence first owns b len Live Rt
(Seg child rec _ C p q (or_intror I) b len (or_introl Back)) (Sep p q I b len Back) _).
apply(pass_end x last en log Ye).
intros base size extra Low Size Fit Gr.
assert(Bound:forall h,heap_ptr_at e h ->w2n base+size<=w2n h).
{ intros h Ptr;apply Fit;unfold heap_ptr_at in Ptr;now rewrite(f_equal globals Xe:globals e=globals x)in Ptr. }
destruct(Groups base size extra Low Size Bound (Qz1924.group_frame x e _ _ _ _ Xe Gr))as(G & Keep).
split;[exact G|intros a Cell;rewrite(Keep a Cell);now rewrite(f_equal memory Xe:memory e=memory x)].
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
Import Qzd6b Qzdb Qz1155 Qz11d3 Qzd63 Qz115a Qz843 Qzd6c Qz5 Qz9ec Qz6b0 Qzd66.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

(* The block's protected prefix rules out an earlier warm-table header. *)
Lemma runtime_handle_order {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall spec,List.In spec message_access_rows ->
w2n bs<=w2n(load_table(memory s)msg(record_offset spec)).
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) spec In.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(row_binding_member s msg message_access_rows warm spec Warm In)as(pr & actual & po & Eq & Slot & _).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
destruct Slot as(_ & Cell);unfold gas_cell in Cell;unfold load_table;rewrite Cell;cbn[theWord].
destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];
change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia.
Qed.

Definition live_lookup_core {F}(s:state 64 F):=
exists bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
linked_code_cache s tx (block_key_address bs) /\read_indexes s bs tx.

Lemma handles_from_core {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
live_lookup_core s ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R (bs' & tx' & B & T & Rest).
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
split;[exact(conj R Rest)|split].
- exact(runtime_handle_order s bs pl rows n bo arr tx log builder msg fence first R (Build_record_table 152 20 24 4)(or_introl eq_refl)).
- exact(runtime_handle_order s bs pl rows n bo arr tx log builder msg fence first R (Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End Qz2ea9.

Module Qz2eaa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz2ff.
Import Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz60 Qz2a0 Qz1605.
Import Qz1607 Qz1606.

Import Qz1608.
Import Qz1609 Qz160d Qz160c Qz160b Qzc77 Qz316 Qz319 Qz2f4 Qz78e Qz40a Qz1d.
Import Qz1612 Qz1613.
Import Qz1614 Qzf76 Qzd59 Qz2f5 Qz99a.
Import Qz1615 Qz1566 Qzde3 Qz8c.
Import Qz1619 Qz1227.
Theorem account_mark_framed_word {F}(s t:state 64 F)(block:bool)bs tx hp target addr b len x:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
leaf_table_slot s (if block then bs else tx)(if block then 72 else 8)(table_address target) ->
reusable_instance_ready s hp target ->apart_from(fun c k=>c=b /\k=len)target ->
mapped s ->has_word s(strlit "addr")addr ->evaluate(catalog_read_mark block,s)=(None,t) ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->contained_word b len x ->memory t x=memory s x.
Proof.
intros Hp Fit Ts Bs Slot Ready Sep M Addr Run Low Len End Cell.
set(kind:=if block then BlockRead else TransactionRead).
assert(Dest:eval s(writer_field kind)=Some(ValWord(table_address target))).
{ destruct block;[exact(withdrawal_field_value s "bs" bs 72 _ Bs Slot)|exact(withdrawal_field_value s "ts" tx 8 _ Ts Slot)]. }
change(evaluate(withdrawal_write_call kind (Var Local(strlit "addr"))(panLang.Const(n2w 1)),s)=(None,t))in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field kind;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=function_body guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Entry:state_frame en=state_frame s)by reflexivity.
assert(Tab:has_word en(strlit "t")(table_address target))by(destruct block;reflexivity).
assert(K:has_word en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:has_word en(strlit "value")(n2w 1))by(destruct block;reflexivity).
assert(Able:reusable_instance_ready en hp target).
{ destruct Ready as(L & W & Wide & Rep);refine(conj L(conj W(conj Wide _))).
apply(reusable_contents_frame s en hp hp _ _ _ (table_lanes target)_ Rep(N.le_refl _)W eq_refl);[reflexivity|reflexivity|intros;reflexivity]. }
change(memory last x=memory en x);apply(separated_row_set_word en last hp target addr(n2w 1)v x Able Hp Fit M Tab K V Eval).
exists b,len;exact(conj Low(conj Len(conj End(conj (proj1(apart_as_segments _ _)Sep b len(conj eq_refl eq_refl)) Cell)))).
Qed.
End Qz2eaa.

Module Qz2eab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2eaa Qzd6b Qz1ef2 Qz1cc4 Qz1f3a Qz1f40 Qz20fd Qz6b5 Qzc62 Qz3 Qz1 Qz1710 Qz17 Qzc60 Qz50 Qzd6c Qz5 Qz67b Qzd66.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import SourceSemantics.
Lemma original_mark_slab {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return v),t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M (hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds) Addr Run a Low High.
destruct(row_binding_member _ _ _ _ account_index_table Bl ltac:(apply in_or_app;right;now left))
as(xs & q & ys & Eq & Slot & _ & Str).
assert(Q:List.In q((old++fresh)++warm)).
{ apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt. }
destruct(Items q Q)as(Ready & Clear).
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88)).
{ left;left;do 5 right;auto. }
destruct(Bounds _ _ Own)as(A & B & C).
cbn[function_body guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Mark & End).
rewrite(proj1(ret_const _ _ _ _ End)).
refine(account_mark_framed_word s mid true bs tx hp q addr (n2w 88)(w2n bs+80-88) a H Lim Ts Bs Slot Ready _ M Addr Mark A B C _).
- intros b len d size (-> & ->) Seg;exact(Clear _ _ _ _ Own Seg).
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem original_mark_forest {F}(s mark marked before:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first addr v:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->mapped mark ->state_frame mark=state_frame s ->has_word mark(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,mark)=(Some(panSem.Return v),marked) ->
state_frame before=state_frame marked ->
cache_prefix before ws item kb bs pl rows n bo arr tx log builder msg fence first ->
exists lo hi,88<=lo /\hi<=w2n ws /\published_witness_forest before ws lo hi.
Proof.
intros C Placed M Entry A Run Next Cb.
assert(R:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(cache_frame_eq s mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry C)
as(_ & _ & _ & hp & o & f & w & Lay & _);exists hp,o,f,w;exact Lay. }
pose proof(original_mark_slab mark marked bs pl rows n bo arr tx log builder msg fence first addr v M R A Run)as Keep.
pose proof(proj1 C)as(_ & _ & _ & _ & Base & _);unfold sourceBase in Base.
assert(P:cache_placed before ws bs).
{ apply(cache_placed_slab s before ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a L U;rewrite(f_equal (@memory 64 _) Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal (@memory 64 _) Entry:memory mark=memory s). }
destruct P as(lo & hi & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
destruct Cb as((top & _ & _ & _ & _ & Ready) & _ & _ & hp & o & f & w & (H & _ & Limit & BT & TF & FM & MF & FH & Bs & _) & _).
assert(Block:block_witness_forest before ws bs lo hi).
{ refine(forest_graph_frame before before ws bs lo hi bound kinds live child Graph Bs _ (proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
exists lo,hi;exact(conj Min(conj(proj2(proj2(proj2 Block)))(block_witness_forest_at_state before ws bs lo hi Block))).
Qed.
End Qz2eab.

Module Qz2eac.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qz20fb Qz20f5 Qzfd7 Qz29d Qz2e60 Qz437 Qz1bf Qz46b Qz22 Qz1702 Qz99b Qz17 Qz10eb Qz20f9 Qz60f Qz62f Qzc60 Qz13d7 Qz7e Qz12f9 Qz1a3 Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition before_output_dispatch:=outside_names(map strlit ["process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).

Example dispatch_after_output_checked:
forallb(cut_entry alloc_output_mark invokes_dispatch before_output_dispatch)(functions guestAst)=true /\
before_cut alloc_output_mark invokes_dispatch before_output_dispatch Qz1d.entry_call=true /\
before_cut alloc_output_mark invokes_dispatch before_output_dispatch frame_dispatch_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem dispatch_reader_ready input ctxt s0 k sys s lower ws lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached Qz1d.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->lower<=clock s ->
88<=lo ->hi<=w2n ws ->published_witness_forest s ws lo hi ->reader_ready s ws.
Proof.
intros D start main Sys At U P Work Time Lo High Forest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct dispatch_after_output_checked as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Sys)as(q & out & Mark & Init & Before).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Init Mark)as Member.
destruct block_output_dominates_messages as(_ & _ & _ & Unique & _).
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Before At)as Path.
split.
- refine(paired_source_arena storage_read_mark start s after_storage_mark lower (proj1 ProofBatch0092.Qz20fb.read_excluded)(proj2 ProofBatch0092.Qz20fb.read_excluded)
eq_refl eq_refl _ _ _ M Base U P _ (reached_trans _ _ _ _ _ _ Sys At) Time).
+ vm_compute;reflexivity.
+ destruct tag;reflexivity.
+ intros tag tail;destruct tag;reflexivity.
+ vm_compute;reflexivity.
- split;[exact(output_descendant_sponge start out s output_init after_storage_mark M Base eq_refl Init Path)|].
destruct(output_descendant_root_constants start out output_init after_storage_mark s M Base eq_refl Init Path)
as(root & hash & nib & T & H & K & Low & End).
destruct Work as(_ & _ & _ & n & Kn & Fit).
pose proof(eq_trans(eq_sym K)(eq_trans (dispatch_nibble_origin input ctxt s0 k sys after_storage_mark s D Sys At) Kn))as E;injection E as <-.
exists lo,hi,root,hash;split;[exact Forest|].
split;[exact T|split;[exact H|]].
unfold sourceBase in Low;lia.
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
Import list.
Import pan_commonProps.
Import Qzd6b Qz1cba Qz1cc4 Qz248f Qz2495 Qz1a59 Qz3 Qz1 Qz1cb9 Qz17 Qz50 Qz51 Qzefa Qz2e87 Qz2e7a Qz18bb Qz9fa Qzf0b Qz9fd Qz162.
Open Scope N_scope.

Lemma cache_word_frame {F}(s t:state 64 F) msg:
state_frame t=state_frame s ->forall watch,cache_packet_word s msg watch ->cache_packet_word t msg watch.
Proof.
intros E watch (bs & tx & f & i & X & b & n & Low & Rt & O & High & Cell & Clear).
exists bs,tx,f,i,X,b,n;refine(conj Low(conj(preserve_reservations_frame s t bs tx msg f i E X Rt)
(conj O(conj High(conj Cell _))))).
intros hp ws item W;apply(Clear hp ws item).
exact(cache_transfer t s hp ws item (eq_sym(f_equal (@memory_globals _) E))
(eq_sym(f_equal (@memaddrs 64 _) E))(eq_sym(f_equal (@be 64 _) E))W).
Qed.

(* An arbitrary reservation may come from a different choice of fence
   and first. The global handles still identify the same bs and tx. *)
Lemma cache_word_move {F}(s t:state 64 F)bs tx msg fence first ws item next:
(exists Y,runtime_tables_owning s bs tx msg fence first Y) ->
live_cache s ws item ->live_cache t ws next ->
preserves_reservations s t bs tx msg fence first ->
(forall hp,heap_ptr_at s hp ->forall b len,
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
apart_from(watched_region b len)item ->apart_from(watched_region b len)next) ->
forall watch,cache_packet_word s msg watch ->cache_packet_word t msg watch.
Proof.
intros (Y & hp & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & B & T & _)
(old & Ptr & _ & _ & _ & C) (top & _ & _ & _ & _ & K & (_ & Sl) & _ & _ & V & Size & Str & Ready)
Move Next watch (bs0 & tx0 & f & i & X & b & n & Low & Rt & O & High & Cell & Clear).
destruct Rt as(h & os & fs & ws0 & P & A & Max & BL & _ & _ & _ & _ & Bs & Ts & Rest).
rewrite B in Bs;injection Bs as <-;rewrite T in Ts;injection Ts as <-.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(R:runtime_tables_owning s bs tx msg fence first X).
{ exists hp,os,fs,ws0;do 10(split;[assumption|]);exact Rest. }
exists bs,tx,fence,first,X,b,n;refine(conj Low(conj(Move X R)(conj O(conj High(conj Cell _))))).
intros stop w q (K' & (_ & Sl') & _ & _ & V' & Size' & Str' & Ready').
rewrite K in K';injection K' as <-.
assert(E:q=next).
{ refine(reusable_address_unique t stop top q next
(conj V'(conj Size'(conj Str'(fresh_contents_reusable _ _ _ _ _ _ Ready'))))
(conj V(conj Size(conj Str(fresh_contents_reusable _ _ _ _ _ _ Ready)))) _).
congruence. }
subst q.
destruct Rest as(_ & _ & _ & _ & _ & Fit).
destruct(Fit b n O)as(L & Len & End).
exact(Next hp H b n L Len End(Clear old ws item C)).
Qed.

Lemma cache_word_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item kb addr rv:
mapped s ->readable_block s bs addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first ->
forall watch,cache_packet_word s msg watch ->cache_packet_word t msg watch.
Proof.
intros M Ready K Run (Live & _ & _ & h & o & f & w & Lay & _) Post.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(RM:runtime_tables_owning s bs tx msg fence first base)by(exists h,o,f,w;exact Lay).
refine(cache_word_move s t bs tx msg fence first ws item item (ex_intro _ base RM) Live
(proj1 Post) _ (fun _ _ _ _ _ _ _ A=>A)).
intros X Rx.
set(O:=fun b len=>base b len \/X b len).
pose proof(join_reservations s bs tx msg fence first base X RM Rx)as Tables.
apply(runtime_table_restriction t bs tx msg fence first O X(fun b len P=>or_intror P)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(readable_storage_mark_owned s t bs tx msg fence first addr rv O M Ready K Run Tables BsR TxR MsgR)).
Qed.
End Qz2ead.

Module Qz2eae.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qzc2d Qz1eea Qz20f1 Qz20f5 Qz20e0 Qz20f4 Qz20f0 Qz20f3 Qz2f5 Qz2e60 Qz437 Qz436 Qz1bf Qz22 Qz400 Qz17 Qz2ff Qz60f Qz62f Qzc60 Qz13d7 Qz7e Qz12f9 Qz50 Qz12cf Qzc77 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz13d8 Qz165e Qz1d85 Qz162 Qz5f Qz4b Qzc31.
Import Qz2e79.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The caller may be an ordinary transaction. Recover the workspace from the
   dispatch prefix and reuse the checked suffix footprint and trie export. *)
Theorem dispatch_trie_tail input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached Qz1d.entry_call start main sys ->reached main sys trie_suffix s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->witness_storage_cache s hp ws item ->
evaluate(trie_suffix,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists h,heap_ptr_at t h /\witness_storage_cache t h ws item.
Proof.
intros D start main Sys At U P Work H Limit C Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
destruct(returning_marked_heap_floor trie_suffix s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists top;split;[exact Ptr|].
refine(witness_cache_segment_frame s t hp top ws item C Grow Dom Byte
(run_keeps_key _ _ (proj1 ProofBatch0092.Qz20f4.ws_frame)(trie_suffix,s)Code(proj2 ProofBatch0092.Qz20f4.ws_frame)_ _ Run) _).
intros b n a Region Cell.
destruct Work as(Floor & _ & _ & nib & K & Low).
pose proof(dispatch_nibble_origin input ctxt s0 k sys trie_suffix s D Sys At)as Eq.
destruct C as(_ & _ & _ & End & Ready).
assert(Range:w2n ws<=w2n a /\w2n a+8<=w2n hp).
{ unfold contained_word in Cell;destruct Region as[(-> & ->)|Seg].
- pose proof(proj2(instance_span s hp item _ _ Ready (or_introl(conj eq_refl eq_refl))));lia.
- destruct(instance_span s hp item b n Ready Seg);lia. }
exact(trie_older_word start s t ret nib hp a lower M (declaration_base _ _ _ D) Root U P H Limit
(eq_trans Eq K) ltac:(lia) ltac:(lia) (proj2 Range) Run Time).
Qed.

Theorem dispatch_trie_reader input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item (owns:word 64->N->Prop) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached Qz1d.entry_call start main sys ->reached main sys cache_reader_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->witness_storage_cache s hp ws item ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
published_witness_forest s ws lo hi ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->
apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(cache_reader_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\apart_from owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(trie_route s t ret (proj1 Ms) Run)as(x & z & v & Read & Frame & Get & Cases).
assert(H:heap_ptr_at x hp)by(change(heap_ptr_at(state_frame x)hp);rewrite Frame;exact(proj1 A)).
destruct(dispatch_root_cache input ctxt s0 k sys x z lower hp hp ws item v D Sys
(reached_trans _ _ _ _ _ _ At Read) U P H (conj(N.le_refl _)(proj1(proj2 O))) Work (witness_cache_frame_eq s x hp ws item Frame WC) Get
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Read Run Get)))as(h & Hz & Bz & Cz & _).
destruct Cases as[Done|(e & y & u & last & out & Into & Entry & Call & Site & Next & Body & Exit)].
- exists h,item;split;[change(heap_ptr_at(state_frame t)h);rewrite Done;exact Hz|exact(conj(witness_cache_frame_eq z t h ws item Done Cz)Sep)].
- assert(Ae:guest_arenas e).
{ refine(paired_source_arena cache_entry_mark start e cache_body lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M (declaration_base _ _ _ D) U P _ (reached_trans _ _ _ _ _ _ Root Into) _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (trie_child_clock _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_ & _ & _ & Weak & Ready).
pose proof(proj2(instance_span s hp item _ _ Ready (or_introl(conj eq_refl eq_refl))));lia. }
assert(He:heap_ptr_at e h)by(change(heap_ptr_at(state_frame e)h);rewrite Entry;exact Hz).
destruct(published_trie_export s e y hp fp sp lo hi ws nib empty code_hash item owns out Ms A O Layout Forest (proj1 Work)
Nib Room Default Hash Lo Hi W EL EH Into Ae (ex_intro _ h(conj He(conj(proj1 Bz)(witness_cache_frame_eq z e h ws item Entry Cz))))
Sep Bounds Call)as(top & next & Hy & Grow & Cy & Away & _).
assert(Hu:heap_ptr_at u top)by(change(heap_ptr_at(state_frame u)top);rewrite Next;exact Hy).
destruct(dispatch_trie_tail input ctxt s0 k sys u last lower top ws next ret D Sys (reached_trans _ _ _ _ _ _ At Site) U P Work Hu (proj2 Grow)(witness_cache_frame_eq y u top ws next Next Cy) Body
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Site Run Body)))as(fin & Hf & Cf).
exists fin,next;split;[change(heap_ptr_at(state_frame t)fin);rewrite Exit;exact Hf|exact(conj(witness_cache_frame_eq last t fin ws next Exit Cf)Away)].
Qed.

Theorem dispatch_after_mark_cache input ctxt s0 k sys s t lower hp ws item (owns:word 64->N->Prop) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached Qz1d.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s hp ->witness_storage_cache s hp ws item ->
reader_ready s ws ->apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\apart_from owns next /\
(forall base len a,owns base len ->contained_word base len a ->
w2n sponge_frontier<=w2n a ->
(forall nib,FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n a) ->
memory t a=memory s a).
Proof.
intros D start main Sys At U P Work H WC ((h & fp & sp & A & O) & Layout & lo & hi & empty & code_hash & Forest & Default & Hash & Lo & Hi & EL & EH) Sep Bounds Run Time.
unfold heap_ptr_at in H.
assert(Same:h=hp)by(unfold arena_pointers in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_ & _ & _ & nib & K & Room).
pose proof(dispatch_nibble_origin input ctxt s0 k sys after_storage_mark s D Sys At)as Eq.
destruct(returning_local_binding _ _ _ _ _ s t ret Run)as(b & ls & rt & v & z & last & En & Get & Edge & Tail & Exit).
assert(Decl:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & L & _);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in *.
assert(Path:reached after_storage_mark s cache_reader_body e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:published_witness_forest e ws lo hi).
{ apply(published_witness_forest_frame s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(dispatch_trie_reader input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item owns v D Sys
(reached_trans _ _ _ _ _ _ At Path) U P Work (witness_cache_frame_eq s e hp ws item eq_refl WC) A O Layout Fe
(eq_trans Eq K) Room Default Hash Lo Hi EL EH Sep Bounds Get Cut)as(top & next & Ptr & Ready & Away).
assert(Frame:state_frame t=state_frame z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;reflexivity. }
exists top,next;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Ptr|split;[exact(witness_cache_frame_eq z t top ws next Frame Ready)|split;[exact Away|]]].
intros base len a Own Cell Floor Low.
rewrite(f_equal (@memory 64 _) Frame:memory t=memory z).
assert(End:lower<=clock(snd(evaluate(after_storage_mark,s))))by(rewrite Run;exact Time).
refine(dispatch_storage_word input ctxt s0 k sys s e z v nib hp a lower owns D Sys At U P H
(proj1(proj2 O)) (eq_trans Eq K) Floor (Low nib (eq_trans Eq K)) _
(dispatch_cache_owned input ctxt s0 k sys s hp ws item lower owns D Sys At U P H (proj1(proj2 O)) Work WC Sep End)
Path Get End).
exists base,len;exact(conj Own(conj Cell(Bounds base len Own))).
Qed.
End Qz2eae.

Module Qz2eaf.
Import Qz2ead Qz2e87 Qz2e7a Qz1a59 Qzd6b.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qz1cc3 Qz1cba Qz1f39 Qz1aa1 Qz1a93 Qz20f5 Qz319 Qz2f5 Qz2e60 Qz437 Qz1a88 Qz1bf Qz22 Qz43d Qz11fa Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qz12f9 Qz2e85 Qz2eae Qzc77 Qz1a3 Qzdea Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz162.
Import Qz2e71 Qz1cc4 Qz20dc Qz1f40 Qzc2d Qzdb Qz14f4 Qzc31.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition read_segments bs tx msg (tables:list table_instance) (b:word 64)(len:N):=
(b=bs /\len=80) \/ (b=tx /\len=72) \/ (b=msg /\len=176) \/
exists r,List.In r tables /\instance_segments r b len.

Definition resume_segments bs tx msg kb tables b len:=
read_segments bs tx msg tables b len \/ (b=block_key_address bs /\len=64) \/ (b=kb /\len=32).

Theorem dispatch_resume_prefix input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=resume_segments bs tx msg kb tables in
reached Qz1d.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n msg ->storage_key_order bs tx ->
live_cache s ws item ->cache_key_apart ws item bs ->
(forall b len,cache_regions ws item b len ->segment_apart b len kb 32) ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->apart_from(cache_regions ws item)r) ->
reader_ready s ws ->cache_record_gaps bs tx msg item ->
w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall watch,cache_packet_word s msg watch ->cache_packet_word t msg watch) /\
exists next,cache_record_gaps bs tx msg next /\
(cache_placed s ws bs ->cache_placed t ws bs) /\
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start tables X Sys At U P Work Low Order (h & Ptr & _ & _ & Min & WC) Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
pose proof Lay as(H & Align & Limit & BT & TF & FM & MF & FH & _ & _ & _ & _ & _ & Group & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Sponge & _ & _ & nib & K & Space).
pose proof(dispatch_nibble_origin input ctxt s0 fuel sys after_storage_mark s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(ReadFit:forall b len,read_segments bs tx msg tables b len ->
w2n bs<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]];try solve[lia].
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base & _ & Stride & Ready) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Fit:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct Order;intros b len [I|[(-> & ->)|(-> & ->)]];[specialize(ReadFit b len I)| |];lia. }
assert(Clear:apart_from X item).
{ intros b len c k [I|[(-> & ->)|(-> & ->)]] Seg.
- destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & In & Part)]]].
+ destruct(proj1(Loc c k Seg));destruct Order;unfold segment_apart;lia.
+ exact(proj1(proj2(Loc c k Seg))).
+ exact(proj2(proj2(Loc c k Seg))).
+ destruct(Sep r In c k b len (or_intror Seg) Part);[right|left];assumption.
- destruct(Key c k(or_intror Seg));[right|left];assumption.
- destruct(Kb c k(or_intror Seg));[right|left];assumption. }
pose proof WC as(_ & (_ & Slot) & _ & Span0 & Ready0).
pose proof(proj2(instance_span s hp item (table_address item)88 Ready0 (or_introl(conj eq_refl eq_refl))))as Space0.
assert(Lo:88<=w2n ws)by(change(2701132496<=w2n ws)in Sponge;lia).
set(hold:=fun b len=>X b len \/ (b=ws /\len=w2n(table_address item)-w2n ws) \/
(b=bs /\len=w2n(block_key_address bs)+64-w2n bs)).
assert(Hold:apart_from hold item).
{ intros b len c width [Own|[(-> & ->)|(-> & ->)]] Seg.
- exact(Clear b len c width Own Seg).
- left;pose proof(instance_segment_after_header s hp item Ready0 c width Seg);lia.
- destruct(proj1(Loc c width Seg));destruct Order;unfold segment_apart;lia. }
assert(Range0:forall b len,hold b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Own|[(-> & ->)|(-> & ->)]];[exact(Fit b len Own)|lia|destruct Order;lia]. }
set(protected:=fun b len=>88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\apart_from(watched_region b len)item).
assert(Extend:forall b len,hold b len ->protected b len).
{ intros b len I;destruct(Range0 b len I)as(L & W & E);refine(conj L(conj W(conj E _))).
intros u m c k (-> & ->) Seg;exact(Hold b len c k I Seg). }
destruct(dispatch_after_mark_cache input ctxt s0 fuel sys s t lower hp ws item protected ret D Sys At U P Work H WC Reader
(fun b len c k I=>proj2(proj2(proj2 I)) b len c k (conj eq_refl eq_refl))
(fun b len I=>conj(proj1 I)(conj(proj1(proj2 I))(proj1(proj2(proj2 I))))) Run Time)
as(stop & next & Top & Ready & AllSep & AllKeep).
pose proof(fun b len c k I=>AllSep b len c k(Extend b len I))as Protected.
pose proof(fun b len a I=>AllKeep b len a(Extend b len I))as Keep.
assert(Away:apart_from X next)by(intros b len c k I;exact(Protected b len c k(or_introl I))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al).
unfold heap_ptr_at in Top;rewrite Top in Ptr;injection Ptr as <-.
assert(Names:forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qz1aa1.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names (strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q & Q & Span).
unfold heap_ptr_at in Q;rewrite Top in Q;injection Q as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(LayoutKeep:forall a,lookup_layout_cell bs tx msg tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,read_segments bs tx msg tables b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(ReadFit b len I).
refine(Keep b len a(or_introl(or_introl I))Cell _ _);unfold contained_word in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
intros a [C|[C|[C|(r & b & len & I & Sg & C)]]].
- apply(Frame bs 80 a);[left;auto|exact C].
- apply(Frame tx 72 a);[right;left;auto|exact C].
- apply(Frame msg 176 a);[right;right;left;auto|exact C].
- apply(Frame b len a);[do 3 right;exists r;auto|exact C].
}
split.
{ refine(cache_word_move s t bs tx msg fence first ws item next _
(ex_intro _ hp(conj H(conj Align(conj Limit(conj Min WC)))))
(ex_intro _ stop(conj Top(conj Al(conj(proj2 Span)(conj Min Ready)))))
(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay Top Al Span Bs Ts Dom Byte LayoutKeep) _).
- exists (message_table_regions bs pl rows n bo arr tx log builder fence first),hp,old,fresh,warm;exact Lay.
- intros h0 P0 b len L Width End Disj c k d size (-> & ->) Seg.
unfold heap_ptr_at in P0;rewrite H in P0;injection P0 as <-.
exact(AllSep b len d size (conj L(conj Width(conj End Disj))) Seg). }
exists next;split.
- intros c k Sg;split.
+ pose proof(Protected bs (w2n(block_key_address bs)+64-w2n bs)c k (or_intror(or_intror(conj eq_refl eq_refl))) Sg)as Zone.
unfold segment_apart in Zone;destruct Order;lia.
+ split.
* apply(Away tx 72 c k);[left;right;left;auto|exact Sg].
* apply(Away msg 176 c k);[left;right;right;left;auto|exact Sg].
- split.
1:{ intros(lo & hi & Minimum & Placed).
exists lo,hi;split;[exact Minimum|].
apply(cache_bounded_frame s t ws bs lo hi _ Placed Slot Span0).
intros a L U0.
refine(Keep ws (w2n(table_address item)-w2n ws) a (or_intror(or_introl(conj eq_refl eq_refl))) _ _ _).
- unfold contained_word;lia.
- lia.
- intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
split;[exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))|].
split.
+ intros b len [Ws|Sg];[apply Key;now left|].
destruct(Away _ _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) Sg);[right|left];assumption.
+ split.
* intros b len [Ws|Sg];[apply Kb;now left|].
destruct(Away _ _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) Sg);[right|left];assumption.
* exists stop,old,fresh,warm;split.
-- apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Top Al Span Bs Ts Dom Byte).
exact LayoutKeep.
-- intros r I c k b len [Ws|Sg] Rw;[apply(Sep r I c k b len);[now left|exact Rw]|].
assert(Z:X b len)by(left;do 3 right;exists r;auto).
destruct(Away b len c k Z Sg);[right|left];assumption.
Qed.

Theorem dispatch_resume_layout input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=resume_segments bs tx msg kb tables in
reached Qz1d.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n msg ->storage_key_order bs tx ->
live_cache s ws item ->cache_key_apart ws item bs ->
(forall b len,cache_regions ws item b len ->segment_apart b len kb 32) ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->apart_from(cache_regions ws item)r) ->
reader_ready s ws ->cache_record_gaps bs tx msg item ->
w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
store_read_layout start t msg false.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
destruct(dispatch_resume_prefix input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_ & next & Gaps & _ & Cache).
exists ws,next,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj _ (conj Cache Order)))).
intros b len c k (-> & ->) Seg;exact(proj2(proj2(Gaps c k Seg))).
Qed.
End Qz2eaf.

Module Qz2eb0.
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
Import Qz1ef2 Qz1cc4 Qz2292 Qz20dd Qz229e Qz2133 Qz213a Qz1f22 Qz109f Qzdb Qz3 Qz1 Qz1bf Qze5 Qz1f25 Qzf1e Qz17 Qzdfe Qz19a2 Qz1aa8 Qz1aaa Qz2ff Qz13d7 Qz19d Qz31f Qz7e Qz12f9 Qz50 Qz2e84 Qz2e85 Qz2e7a Qz5 Qz9fd Qz100d Qz9ec Qz6b7 Qz1175 Qz4b.
Import Qz2eab Qz2e6f Qz1f40 Qz20fd Qz1a3 Qz67b Qz1f39 Qzc60 Qz2eac Qz2eaf Qz9ff Qz22 Qz60f Qz1d.
Import Qz248f Qz2490.
Import Qz2e71.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem store_original_layout {F}(h x:state 64 F) bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt:
mapped h ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed h ws bs ->w2n kb+128<=w2n ws ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
Qz7e.entry_call x(strlit "get_storage_original")args p ls rt ->
p=function_body guestFn_get_storage_original /\
let c:=set_locals ls(dec_clock x)in
cache_placed c ws bs /\cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
readable_block c bs target /\has_word c(strlit "addr")target.
Proof.
intros M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW At Here En.
destruct(receipt_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 KB Order All Cache x site args At Here)
as(Slab & Cx & Keys & Shape & _).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
split;[reflexivity|].
split.
{ refine(cache_placed_slab h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed _).
intros ptr L H;exact(Slab ptr ltac:(lia) H). }
split;[exact(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)|].
exact(conj(readable_block_frame x c bs target eq_refl (Keys target Key)) Addr).
Qed.

Definition store_read_seed {F}(start h:state 64 F)msg:=
exists bs pl rows n bo arr tx log builder fence first ev kb a b ws cache cm target,
w2n ws<=w2n bs /\witness_cache_after_workspaces start ws /\
cache_record_gaps bs tx msg cache /\
cache_placed h ws bs /\w2n kb+128<=w2n ws /\
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b /\
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\frame_record ev /\
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\88<=w2n kb /\
storage_key_order bs tx /\
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) /\
target_slot_safe ev cm kb /\
gas_cell h ev 112=Word cm /\gas_cell h cm 32=Word target /\readable_block h bs target /\
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first.

Lemma current_layout_frame {F}(start s t:state 64 F)msg:
state_frame t=state_frame s ->store_read_layout start s msg false ->store_read_layout start t msg false.
Proof.
intros E (ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & W & L & A & C & O).
exists ws,item,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj W(conj L(conj A(conj(cache_frame_eq s t ws item kb bs pl rows n bo arr tx log builder msg fence first E C) O)))).
Qed.

Theorem store_read_sites input ctxt s0 k lower sys h msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
mapped h ->store_read_seed start h msg ->
forall site x args p ls rt f,lreach(function_body guestFn_op_sstore)h site x ->
calls_here site f args ->Qz7e.entry_call x f args p ls rt ->
(f=strlit "get_storage_original" ->store_read_layout start(set_locals ls(dec_clock x))msg true) /\
(f=strlit "get_storage" ->store_read_layout start(set_locals ls(dec_clock x))msg false).
Proof.
intros D start Sys VisitH U P Cut M (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ev & kb & a & b & ws & cache & cm & target &
WS & Work & Loc & Placed & PW & Links & Ev & Fr & Kb & K88 & Order & All & Safe & Ptr & Cell & Key & Cache)
site x args p ls rt f At Here En.
assert(Lo:w2n bs+80<=w2n msg).
{ pose proof(proj1 Links)as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _);lia. }
assert(Low:w2n ws<=w2n msg)by lia.
assert(Sep:apart_from(recipient_region msg)cache).
{ intros c len d size (-> & ->) Seg;exact(proj2(proj2(Loc d size Seg))). }
assert(Old:forall u site0 args0 body ol ort,
lreach(function_body guestFn_op_sstore)h site0 u ->calls_here site0(strlit "get_storage_original")args0 ->
Qz7e.entry_call u(strlit "get_storage_original")args0 body ol ort ->
body=function_body guestFn_get_storage_original /\
let c:=set_locals ol(dec_clock u)in
cache_placed c ws bs /\cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
readable_block c bs target /\has_word c(strlit "addr")target).
{ intros u site0 args0 body ol ort;exact(store_original_layout h u bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site0 args0 body ol ort M Links Ev Fr Kb K88 ltac:(lia) Order All Safe Ptr Cell Key Cache Placed PW). }
split;intro Eq;subst f.
- destruct(Old _ _ _ _ _ _ At Here En)as(_ & _ & C & K & Addr).
exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj Sep(conj C _)))).
exists target;exact(conj K Addr).
- destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & z & Visit & Called & Enter & Read & E).
refine(current_layout_frame start z (set_locals ls(dec_clock x)) msg ltac:(rewrite E;reflexivity) _).
destruct(Old _ _ _ _ _ _ Visit Called Enter)as(-> & Pc & C & K & Addr).
set(c:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Hit.
destruct(original_read_split _ h c z target value Hit (path_code _ _ (proj1 M) _ _ Hit) Addr Read)
as[Frame|(mark & marked & before & done_ & val & AtMark & Entry & A & Write & Next & B & AtWitness & Run & Exit)].
+ exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj Work(conj Low(conj Sep(conj(cache_frame_eq c z ws cache kb bs pl rows n bo arr tx log builder msg fence first Frame C) Order)))).
+ refine(current_layout_frame start done_ z msg Exit _).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb target val
(cache_frame_eq c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry C)
(readable_block_frame c mark bs target Entry K) (path_mapped _ _ _ _ M AtMark) A Write)as Ck.
destruct(cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)
as(Live & Gap & KB & hp & o & f & w & Lay & Apart).
pose proof(reached_trans _ _ _ _ _ _ VisitH AtWitness)as Path.
pose proof(reached_return_time _ _ _ _ Path)as Time;rewrite Run in Time.
destruct(original_mark_forest c mark marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first target val
C Pc (path_mapped _ _ _ _ M AtMark) Entry A Write Next
(cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck))
as(lo & hi & Minimum & Bound & Forest).
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ (N.le_trans _ _ _ Cut Time)(evaluate_clock _ _ _ _ Run)).
pose proof(dispatch_reader_ready input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
exact(dispatch_resume_layout input ctxt s0 k sys before done_ lower ws cache kb bs pl rows n bo arr tx log builder msg fence first
hp o f w value D Sys Path U P Work Low Order Live Gap KB Lay Apart Ready Loc WS K88
ltac:(lia) Run (N.le_trans _ _ _ Cut Time)).
Qed.

Definition store_handler_duties {F}(start:state 64 F) lower (s:state 64 F) ev rec msg:=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
store_read_seed start h msg /\
forall site args x body ls rt v z,
lreach (function_body guestFn_op_sstore)h site x ->calls_here site(strlit "set_storage")args ->qbb s ev rec x ->
Qz7e.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
receipt_write_layout(set_locals ls(dec_clock x))msg.

Theorem handler_table_duties input ctxt s0 k lower s ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
mapped s ->store_handler_duties start lower s ev rec msg ->store_table_duties start lower s ev rec msg.
Proof.
intros D start Sys U P Cut M Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame)as(Seed & Write).
destruct(store_read_sites input ctxt s0 k lower s h msg D Sys At U P Cut (path_mapped _ _ _ _ M At) Seed site x args body ls rt f Lex Here En)
as(Old & Current).
refine(conj Old(conj Current _)).
intro E;subst f;exact(Write site args x body ls rt v z Lex Here Q En Run Time).
Qed.
End Qz2eb0.

Module Qz2eb1.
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
Import alignment.
Import SourceSemantics.
Import alignment.
Import Qz1502 Qzd59 Qz2f5 Qz437 Qz1bf Qz46b Qz22 Qz5db Qz5d9 Qz1702 Qzd57 Qzced Qz99b Qz1ba8 Qz2e66 Qz17 Qz9e5 Qz19d Qz7e Qzd6c Qz5 Qz1d Qz9ec Qz6b7 Qz1ba7 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Theorem dispatch_journal_bounds input ctxt s0 k s bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->w2n bs<=w2n heap_limit ->
exists log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
w2n(block_key_address bs)+64<=w2n log /\w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx.
Proof.
intros D start Site Bs Ts Fit Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block & B & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From))in Bs;rewrite B in Bs;injection Bs as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D) Visit)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
assert(Floor:pointer_property(above_floor(w2n log+journal_bytes))st).
{ exists stop;split;[exact Pt|unfold above_floor;lia]. }
destruct(tx_floor_in_attempt st _ Cs Floor (initialized_attempt_tx_zero input ctxt s0 k st D Visit) _ _ From)as(w & W & Bound).
rewrite Ts in W;injection W as <-.
assert(Keep:forall key,fixed_journal_global key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key [Stable All];exact(proj2(reached_keeps_key _ _ All _ _ _ _ Cs Stable From)). }
destruct journal_globals_fixed as[J0 Cap0].
exists log;rewrite(Keep _ J0),(Keep _ Cap0).
refine(conj J(conj Cap(conj Pre(conj _ _)))).
- pose proof(block_key_above_record _ Limit);lia.
- destruct Bound as[->|Ok];[change(w2n block+80<=0)in Fit;lia|exact Ok].
Qed.

Definition transient_table (s:state 64 HostMemory.HostMemory)(ev rec:word 64):=
exists bs pl rows n bo arr tx log builder msg fence first,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).

Theorem transient_table_bounds input ctxt s0 k s ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
transient_table s ev rec ->transient_journal s ev rec.
Proof.
intros D start Site (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & J).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(dispatch_journal_bounds input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))
as(l & H & Cap & _ & Before & After).
rewrite J in H;injection H as <-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.
End Qz2eb1.

Module Qz2eb2.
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
Import Qz1cb5 Qz226f Qz22b1 Qz212c Qz1a59 Qz233e Qz1d6e Qz109f Qz3 Qz436 Qz1a85 Qz1ebf Qzd57 Qz1192 Qz60f Qz31f Qz7e Qz115a Qz2e9e Qz1a3 Qz100d Qz1d.
Import Qzd62 Qz2147 Qz2485 Qz1f13 Qz1d6f Qz1f0f Qzdfe Qza4 Qz2e9f Qz9ec Qz4b.
Import Qz2165 Qz2132 Qz214a Qz2135 Qz2136 Qz352 Qze5 Qz1c2b Qz17 Qz2ea0 Qz5 Qz6b7 Qz50 Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition tracked_setter {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin :=
guarded_input x bs pl rows n bo arr tx log builder msg fence first kb (snd origin) /\
setter_mode x bs tx msg fence first origin.

Theorem setter_prefix {F}(h t:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first kb origin lower
r site0 x0 args0:
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=scratchStart ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->calls_here site f args ->I x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->I x0.
Proof.
intros I M Ev Fr Kb Low Fit Room Order Gap After All Writers Init Run Time At Here.
refine(sstore_write_flow h t ev I r lower site0 x0 args0 M Ev Fr _ _ _ Init Run Time At Here).
- intros x y E ((Ix & prior & address & lo & items & OK & Rows) & Q).
split.
+ split;[exact(read_indexes_state_frame x y bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
ltac:(destruct Order;lia) After E Rows).
+ exact(setter_mode_keep x y bs tx msg fence first origin (preserve_reservations_frame x y bs tx msg fence first E) Q).
- intros x y _ (G & D & B & W) (Rows & Q).
exact(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb origin x y
Low Fit Order Gap After G D B (or_introl W) Rows Q).
- intros site f args x body ls rt v z [Prefix|Other] Lex Call Pre En Body End.
2:{ exact(Writers site f args x body ls rt v z Other Lex Call Pre En Body End). }
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active Lex))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args body ls rt v M Kb Room ltac:(pose proof(w2n_lt log);lia)
Lex Call Prefix En Body Ex (All site x Lex))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb origin x z
Low Fit Order Gap After Gl D B _ (proj1 Pre)(proj2 Pre)).
destruct Eff as[S|W];[left|now right].
intros a EndA;apply S;intro Bad;pose proof(stack_cells_high ev a Fr Bad);lia.
Qed.
End Qz2eb2.

Module Qz2eb3.
Import Qz2ea0 Qz1a85 Qz1d6e.
Import Qz1a59.
Import Qz1f25 Qz2e84 Qz2e75.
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
Import Qz1ace Qz1ef2 Qz1cc4 Qz1f40 Qz20fd Qz248f Qz242d Qz1f39 Qzdb Qz3 Qz2e5e Qz2e62 Qz1bf Qzd8a Qz1baa Qz1192 Qz1f25 Qzf23 Qz19a2 Qz2ea9 Qz19d Qz31f Qz7e Qz12f9 Qz50 Qz2eb0 Qz2e84 Qz1a3 Qz5 Qz100d Qz1d Qz1175.
Import Qz2e71 Qz2e9e Qz22b1 Qz2292 Qz436 Qzd57 Qz17 Qze5 Qz4b Qz2ff.
Import Qz1ebf Qz60f Qz2e9f Qz22a1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition store_cache_head {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first.

Theorem dispatch_store_seed input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
reached frame_dispatch_call s (function_body guestFn_op_sstore) h ->state_frame h=state_frame s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->readable_target bs tx msg fence first s ev ->
store_cache_head s bs pl rows n bo arr tx log builder msg fence first ->
store_read_seed start h msg /\
exists kb cm target,frame_record ev /\FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\w2n kb+32<=scratchStart /\
target_slot_safe ev cm kb /\gas_cell h ev 112=Word cm /\gas_cell h cm 32=Word target /\
readable_key bs tx msg fence first h target.
Proof.
intros D start Site At E Ev (child & rec & a & b & Fr & Lo & Gap & Stack & L)
(bs0 & tx0 & B & T & Code & Reads) Target Head.
pose proof(proj1 Stack)as Ch;unfold active_child in Ev,Ch;rewrite Ev in Ch;injection Ch as <-.
pose proof(proj1 L)as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
assert(Ix:lookup_indexes s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Reads)).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & _ & BL & Kb & Fit).
rewrite Bs in BL;injection BL as <-.
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Kb)
as(Order & ws & cache & WS & Work & PW & Loc & Placed & Cache & _).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm & target & Ptr & Cell & Safe & Key).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St & Lh).
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(Mem:memory h=memory s)by exact(f_equal (@memory _ _) E).
split.
2:{ exists kb,cm,target.
refine(conj Fr(conj(proj1 St) _)).
split;[rewrite G;exact Kb|].
split;[change(w2n heap_limit)with scratchStart in Max;lia|].
split;[exact Safe|].
destruct(readable_target_frame bs tx msg fence first s h ev E Target)
as(p & value & P & C & KeyAt & _).
unfold gas_cell in P,C;rewrite Mem in P,C;unfold gas_cell in Ptr,Cell.
rewrite Ptr in P;injection P as <-;rewrite Cell in C;injection C as <-.
unfold gas_cell;rewrite Mem;exact(conj Ptr(conj Cell KeyAt)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ev,kb,a,b,ws,cache,cm,target.
refine(conj WS(conj Work(conj Loc(conj(cache_placed_eq s h ws bs E Placed)(conj PW(conj Lh(conj(proj1 St)(conj Fr _)))))))).
split;[rewrite G;exact Kb|].
change(2701131776<=w2n kb)in Low.
assert(K88:88<=w2n kb)by lia.
refine(conj K88(conj Order _)).
split.
- intros q u Lex.
pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Lex))as Visit.
destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site Visit)as(other & Bo & Sk).
assert(C:code s=guest_table)by exact(path_code Qz1d.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Site).
rewrite(dispatch_block_same s u _ C Visit),Bs in Bo;injection Bo as <-;exact Sk.
- split;[exact Safe|].
split;[unfold gas_cell;rewrite Mem;exact Ptr|].
split;[unfold gas_cell;rewrite Mem;exact Cell|].
exact(conj(readable_block_frame s h bs target E Key)(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)).
Qed.

Definition store_driver_duties {F}(start:state 64 F) lower (s:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
store_cache_head s bs pl rows n bo arr tx log builder msg fence first /\

forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
forall site args x body ls rt v z,
lreach (function_body guestFn_op_sstore)h site x ->calls_here site(strlit "set_storage")args ->qbb s ev rec x ->
Qz7e.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
(created_key h bs tx msg fence first target ->created_key x bs tx msg fence first target) /\
guarded_input x bs pl rows n bo arr tx log builder msg fence first kb Gd /\
preserves_reservations h x bs tx msg fence first.

Definition joint_store_duties {F}(start:state 64 F) lower (s:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
store_read_seed start h msg /\
forall site args x body ls rt v z,
lreach (function_body guestFn_op_sstore)h site x ->calls_here site(strlit "set_storage")args ->qbb s ev rec x ->
Qz7e.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
receipt_write_layout(set_locals ls(dec_clock x))msg /\
(forall watch,(forall kb,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
preserves_reservations s (set_locals ls(dec_clock x)) bs tx msg fence first ->
forall prior address lo items,Gd address items ->
floored_rows x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
setter_region (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first kb watch) ->
receipt_write_packet_layout(set_locals ls(dec_clock x))msg watch).

Lemma ordinary_store_duties {F}(start:state 64 F) lower s ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
joint_store_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->
store_handler_duties start lower s ev rec msg.
Proof.
intros Both h At E;destruct(Both h At E)as(Read & Write).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
exact(proj1(Write site args x body ls rt v z Lex Here Q En Run Time)).
Qed.

Theorem dispatch_store_duties input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->readable_target bs tx msg fence first s ev ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
mapped s ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
store_driver_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->
joint_store_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target U P M Low B L (Seed & Write) h At Frame.
destruct(dispatch_store_seed input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site At Frame Ev Warm Core Target Seed)as(Read & kb & cm & target & Fr & Name & Kb & Fit & Safe & Ptr & Cell & Query).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
destruct(Write h At Frame site args x body ls rt v z Lex Here Q En Run Time kb cm target Kb Ptr Cell)as(Carry & (Indexes & prior & address & lo & items & OK & Data) & Pass).
assert(Rows:setter_input x bs pl rows n bo arr tx log builder msg fence first kb).
{ split;[exact Indexes|exists prior,address,lo,items;exact Data]. }
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(proj1(located_write_entry h x ev cm target kb site args body ls rt Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En))as Body.
assert(Qx:separated_block_account_key bs target \/created_key x bs tx msg fence first target).
{ destruct Query as[Old|New];[now left|right;exact(Carry New)]. }
destruct(setter_at_call input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb
D (Qz1a3.reached_trans _ _ _ _ _ _ Site At) U P Low B L Lex Here En Body Qx Rows)as(Mode & Ready).
destruct(receipt_write_entry h x ev cm target kb site args body ls rt v z lower bs pl rows n bo arr tx log builder msg fence first
Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En Low B L Mode Run Time Ready)as(Ordinary & Packet).
split;[exact Ordinary|intros watch R;apply Packet;refine(R kb Kb _ prior address lo items OK Data)].
refine(preserve_reservations_trans s h _ bs tx msg fence first (preserve_reservations_frame s h _ _ _ _ _ Frame) _).
exact(preserve_reservations_trans h x _ bs tx msg fence first Pass (preserve_reservations_frame x (set_locals ls(dec_clock x)) _ _ _ _ _ eq_refl)).
Qed.
End Qz2eb3.

Module Qz2eb4.
Import Qz2ea0.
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
Import Qz22b1 Qz2583 Qz20b9 Qz1a59 Qz6b5 Qz1a85 Qzd57 Qz260 Qz11fb Qz11fa Qz2eb2 Qz5 Qz6b0 Qz162 Qz4b.
Import Qz21e4 Qz46 Qzefa Qzdb Qzd66 Qz889 Qz67b Qz9fd.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem setter_after_read {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb (origin:setter_origin F) stop prior address lo items hp old fresh warm:
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
heap_ptr_at t stop ->aligned 3 stop ->w2n stop<=w2n heap_limit ->
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n stop) ->
snd origin address items ->
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall a,log_row_cell bs tx msg log (items++(old++fresh)++warm)a ->memory t a=memory s a) ->
(tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb origin ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb origin) /\
call_records s t tx msg /\
floored_rows t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Proof.
intros After D B Names Bs Ts P Al Limit Grow
OK Rows Lay Frame.
pose proof(proj1 Lay)as H.
specialize(Grow hp H).
pose proof(emitter_rows_post s t stop bs pl rows n bo arr tx prior log kb address builder msg fence first lo hp old fresh warm items
Rows Lay After D B Names Bs Ts Frame P Al (conj Grow Limit))as Post.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
{ intros a A;apply Frame;left.
destruct A as[X|[X|[X|(r & b & len & I & Sg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
2:{ split;[|exact Post].
pose proof Post as(_ & (_ & _ & _ & _ & _ & Rt & _) & _).
pose proof Lay as(_ & _ & Max & _ & TF & FM & Top & Fit & _ & _ & _ & Tx & _ & Group & _).
refine(call_records_rows s t bs pl rows n bo arr tx log builder msg fence first Rt D B _ _ _).
- unfold gas_cell;apply Keep;right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s hp hp r q (proj1 Tr) (proj1(proj1 Group q I)) Same)as Id;subst q.
apply Keep;do 3 right;exists r,b,len;auto. }
intros ((Ix & _) & Q).
split.
- split.
+ destruct Ix as((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb).
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(layout_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false
(Build_record_table 8 20 24 32) a Lay (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra Grow D B Keep)as(As & Ar).
destruct(layout_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true
_ b Lay Bin ltac:(change(72+8<=80);lia) Sb Rb Grow D B Keep)as(Bs' & Br).
split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs'(conj Br Wb)))].
+ exists prior,address,lo,items;split;[exact OK|].
exact Post.
- exact(setter_mode_keep s t bs tx msg fence first origin
(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay P Al (conj Grow Limit) Bs Ts D B Keep) Q).
Qed.
End Qz2eb4.

Module Qz2eb5.
Import Qz2ea0.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qz1cc3 Qz1cba Qz1f39 Qz1aa1 Qz1a93 Qz20f5 Qz319 Qz2f5 Qz2e60 Qz437 Qz1a88 Qz1bf Qz22 Qz43d Qz11fa Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qz12f9 Qz2e85 Qz2eae Qzc77 Qz1a3 Qzdea Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz162.
Import Qz2e71 Qz21b1.
Import Qz436 Qz20b9 Qz1a85 Qzd57 Qz260 Qz2eaf Qz2eb4 Qz2eb2 Qz4b.
Import Qz21e4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

(* Use the actual storage members, since an arbitrary extension could
   also list tables whose contents are changed by the witness lookup. *)
Definition separated_setter_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb item (Gd:row_guard) :=
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) /\
exists prior address lo inner,Gd address inner /\
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner /\
forall r,List.In r inner ->apart_from(instance_segments item)r.

Definition setter_read_segments bs tx msg log tables b len :=
read_segments bs tx msg tables b len \/ (b=log /\len=journal_bytes).

Theorem setter_after_mark input ctxt s0 fuel sys s t lower ws item kb (target:setter_origin HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
live_cache s ws item ->reader_ready s ws ->
(exists prior address lo inner hp old fresh warm,snd target address inner /\
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner /\
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
apart_from(setter_read_segments bs tx msg log(inner++(old++fresh)++warm))item) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb target ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb target) /\
call_records s t tx msg /\
(forall next,live_cache t ws next ->
separated_setter_rows t bs pl rows n bo arr tx log builder msg fence first kb next (snd target)).
Proof.
intros D start Sys At U P Work WS Before After (h & Ptr & _ & _ & Min & WC) Reader
(prior & address & lo & inner & hp & old & fresh & warm & OK & Rows & Lay & Clear) Run Time.
set(tables:=inner++(old++fresh)++warm)in *.
set(X:=setter_read_segments bs tx msg log tables)in *.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
pose proof Lay as(H & Align & Limit & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Sponge & _ & _ & nib & K & Space).
pose proof(dispatch_nibble_origin input ctxt s0 fuel sys after_storage_mark s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]]|(-> & ->)];try solve[lia].
2:{ change(journal_bytes)with 16777216;change(journal_bytes)with 16777216 in After;lia. }
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base & _ & Stride & Ready) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n sponge_frontier)with 2701132496 in Sponge;lia. }
destruct(dispatch_after_mark_cache input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)
as(stop & next & Top & Ready & Away & Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al).
unfold heap_ptr_at in Top;rewrite Top in Ptr;injection Ptr as <-.
assert(Names:forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qz1aa1.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names (strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q & Q & Span).
unfold heap_ptr_at in Q;rewrite Top in Q;injection Q as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Counters:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name I;apply Names;destruct I as[<-|[<-|[<-|[]]]];unfold storage_witness_keys;cbn[List.In];tauto. }
assert(Cells:forall a,log_row_cell bs tx msg log tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,X b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold contained_word in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
intros a [[C|[C|[C|(r & b & len & I & Sg & C)]]]|C].
+ apply(Frame bs 80 a);[left;left;auto|exact C].
+ apply(Frame tx 72 a);[left;right;left;auto|exact C].
+ apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+ apply(Frame b len a);[left;do 3 right;exists r;auto|exact C].
+ apply(Frame log journal_bytes a);[right;auto|exact C].
}
destruct(setter_after_read s t bs pl rows n bo arr tx log builder msg fence first kb target stop
prior address lo inner hp old fresh warm After Dom Byte Counters Bs Ts Top Al (proj2 Span)
ltac:(intros h0 P0;unfold heap_ptr_at in P0;rewrite H in P0;injection P0 as <-;exact(proj1 Span))
OK Rows Lay Cells)as(Post & Records & RowsT).
split;[exact Post|split;[exact Records|]].
intros q Live.
assert(LiveNext:live_cache t ws next)by(exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))).
pose proof(proj2(live_cache_unique t ws next ws q LiveNext Live))as ->.
split.
- intros b len Seg;exact(Away log journal_bytes b len (or_intror(conj eq_refl eq_refl)) Seg).
- exists prior,address,lo,inner;split;[exact OK|split;[exact RowsT|]].
intros r I c k b len Seg Part.
assert(Own:X b len).
{ left;do 3 right;exists r;split;[apply in_or_app;now left|exact Part]. }
destruct(Away b len c k Own Seg);[right|left];assumption.
Qed.
End Qz2eb5.

Module Qz2eb6.
Import Qz2ea0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1ef2 Qz1cc4 Qz1f13 Qz1d6f Qz2492 Qz2132 Qz229e Qz2135 Qz2136 Qz1d6e Qz1f0f Qz1f18 Qz3 Qz2a5 Qzf16 Qz1710 Qz1a85 Qze5 Qz1688 Qzd57 Qz12dd Qzf1e Qz17 Qzdfe Qz2ff Qz31f Qz50 Qz2eb5 Qz2e6f Qz5 Qz100d Qz9ec Qz6b7 Qz4b.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem rows_before_original {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache (Gd:row_guard):
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
separated_setter_rows h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->
forall x site args ls,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
separated_setter_rows (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first kb cache Gd.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After (Log & prior & address & lo & items & OK & Rows & Sep) x site args ls Lex Here.
split;[exact Log|exists prior,address,lo,items;split;[exact OK|split;[|exact Sep]]].
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
floored_rows u bs pl rows n bo arr tx prior log kb address builder msg fence first lo items).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z E (Name & R);split.
- rewrite(f_equal (@globals 64 _) E:globals z=globals u);exact Name.
- exact(rows_frame_step u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E R). }
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(Whole:lexical_frame_calls opcode h P original_calls).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
destruct(Move (state_frame u) u eq_refl Pre)as(E & Ru).
apply(Move z (state_frame z) eq_refl).
unfold original_calls in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(prefix_effect h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Prefix En Run E (All q u Visit))as(G & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[now rewrite G|].
destruct Eff as[S|[Early|Key]].
+ refine(operand_rows u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before After (conj G(conj D(conj B _))) Ru).
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);change scratchStart with (w2n heap_limit) in H;lia.
+ exact(evm_buffer_rows u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb
Low ltac:(lia) Before After G D B Early Ru).
+ exact(key_buffer_rows u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
(proj1 Order) Gap After G D B Key Ru).
- apply bool_decide_spec in Warm;subst f.
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) u q argv Visit Call)as(_ & Cu & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls0(dec_clock u))in *.
split;[exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ ProofBatch0096.Qz229e.warm_ev en z _ (proj1 Mu) Run)E)|].
destruct(proj1(readable_storage_warm_trace en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E (All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L Order
(cache_frame_eq u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Run))
as(e & t & top & rv & G & D & B & W & Me & Slot & Tr & H & Q & T & K & V & Body & Exit).
pose proof(key_buffer_rows u e bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
(proj1 Order) Gap After G D B W Ru)as Re.
exact(rows_frame_step t z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After Exit
(warm_query_rows e t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items d top (block_key_address bs) (n2w 1) rv
Me After Re (or_intror Slot) Tr H (or_intror Q) T K V Body)). }
destruct(sstore_before_original h x P site args (proj1 M)(Move h (state_frame h) eq_refl (conj Ev Rows)) Whole Lex Here)as(End & _).
exact(proj2(Move (state_frame x) (set_locals ls(dec_clock x)) eq_refl End)).
Qed.
End Qz2eb6.

Module Qz2eb7.
Import Qz2ea0.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qz1cba Qz1cc4 Qz20f5 Qz1a85 Qz1bf Qzd57 Qzdfe Qz60f Qz13d7 Qz7e Qz12f9 Qz2eb5 Qz2e71 Qz2eb2 Qz5 Qz67b Qz9fd Qz1d.
Import Qz21e4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem setter_after_mark_separated input ctxt s0 fuel sys s t lower ws item kb (target:setter_origin HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_record_gaps bs tx msg item ->reader_ready s ws ->storage_key_order bs tx ->
separated_setter_rows s bs pl rows n bo arr tx log builder msg fence first kb item (snd target) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb target ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb target) /\
call_records s t tx msg /\
(forall next,live_cache t ws next ->
separated_setter_rows t bs pl rows n bo arr tx log builder msg fence first kb next (snd target)).
Proof.
intros D start Sys At U P Work WS Before After (Live & _ & _ & hp & old & fresh & warm & Lay & Sep)
Loc Reader Order (Log & prior & address & lo & inner & OK & Rows & Inner) Run Time.
refine(setter_after_mark input ctxt s0 fuel sys s t lower ws item kb target bs pl rows n bo arr tx log builder msg fence first ret
D Sys At U P Work WS Before After Live Reader _ Run Time).
exists prior,address,lo,inner,hp,old,fresh,warm;split;[exact OK|]. refine(conj Rows(conj Lay _)).
intros b len c k [[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]]|(-> & ->)] Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold segment_apart;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- apply in_app_or in I;destruct I as[In|In].
+ exact(apart_instances item r (Inner r In) b len c k Sg Seg).
+ destruct(Sep r In c k b len (or_intror Seg) Sg);[right|left];assumption.
- exact(Log c k Seg).
Qed.
End Qz2eb7.

Module Qz2eb8.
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
Import Qz1cb5 Qz226f Qz22b1 Qz212c Qz1a59 Qz233e Qz1d6e Qz109f Qz3 Qz436 Qz1a85 Qz1ebf Qzd57 Qz1192 Qz60f Qz31f Qz7e Qz115a Qz2e9e Qz1a3 Qz100d Qz1d.
Import Qzd62 Qz2147 Qz2485 Qz1f13 Qz1d6f Qz1f0f Qzdfe Qza4 Qz2e9f Qz9ec Qz4b.
Import Qz2165 Qz2132 Qz214a Qz2135 Qz2136 Qz352 Qze5 Qz1c2b Qz17 Qz2ea0 Qz5 Qz6b7 Qz50 Qz2ff.
Import Qz1 Qzd6b Qz1f16 Qz1f18 Qz2137 Qzdb Qzd6c Qzf0b Qz9fd Qzefa Qz162 Qz6b0 Qzded Qz18bb Qze1d Qz2eb2.
Import Qz2495 Qz24a0 Qz248f Qz1185.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem setter_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin addr rv:
mapped s ->w2n log+journal_bytes<=w2n tx ->readable_block s bs addr ->
tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb origin ->
has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Ready ((Ix & prior & address & lo & inner & OK & Rows) & Q) Arg Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split.
+ exact(conj(block_mark_keeps_account_index s t bs pl rows n bo arr tx log builder msg fence first rv Tables (proj1 Ix) M Run)
(readable_original_mark_index s t bs pl rows n bo arr tx log builder msg fence first addr rv Tables Ready M Arg Run)).
+ exists prior,address,lo,inner;split;[exact OK|].
exact(proj2(readable_storage_block_rows s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner addr rv
M After Ready Rows Arg Run)).
- refine(setter_mode_keep s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X Tables RX)as Joined.
apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(readable_storage_mark_owned s t bs tx msg fence first addr rv O M Ready Arg Run Joined BsR TxR MsgR)).
Qed.
End Qz2eb8.

Module Qz2eb9.
Import Qz2ea0.
Import Qz2ead Qz2e87.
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
Import Qz1ef2 Qz1cc4 Qz2292 Qz20dd Qz229e Qz2133 Qz213a Qz1f22 Qz109f Qzdb Qz3 Qz1 Qz1bf Qze5 Qz1f25 Qzf1e Qz17 Qzdfe Qz19a2 Qz1aa8 Qz1aaa Qz2ff Qz13d7 Qz19d Qz31f Qz7e Qz12f9 Qz50 Qz2e84 Qz2e85 Qz2e7a Qz5 Qz9fd Qz100d Qz9ec Qz6b7 Qz1175 Qz4b.
Import Qz2eab Qz2e6f Qz1f40 Qz20fd Qz1a3 Qz67b Qz1f39 Qzc60 Qz2eac Qz2eaf Qz9ff Qz22 Qz60f Qz1d.
Import Qz248f Qz2490.
Import Qz2e71.
Import Qz2eb8 Qz2eb7 Qz2495 Qz2e9f Qz2eb2 Qz1d6e Qz1a59 Qz22b1 Qz115a Qzd57.
Import Qz21e4 Qz222d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1f2c Qz1cc2.

Import Qz2eb5 Qzd6c.
Definition resumed_setter_cache {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws (Gd:row_guard):=
cache_placed x ws bs /\exists next,
cache_prefix x ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\
separated_setter_rows x bs pl rows n bo arr tx log builder msg fence first kb next Gd.

Lemma resumed_cache_frame {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws (Gd:row_guard):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->state_frame y=state_frame x ->
resumed_setter_cache x bs pl rows n bo arr tx log builder msg fence first kb ws Gd ->
resumed_setter_cache y bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros B L E (Placed & next & C & Loc & Log & prior & address & low & inner & OK & Rows & Sep).
split;[exact(cache_placed_eq x y ws bs E Placed)|].
exists next;refine(conj(cache_frame_eq x y ws next kb bs pl rows n bo arr tx log builder msg fence first E C)(conj Loc(conj Log _))).
exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]].
exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L E Rows).
Qed.

Theorem setter_read_post input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
separated_setter_rows c bs pl rows n bo arr tx log builder msg fence first kb item (snd origin) ->
(body=function_body guestFn_get_storage_original \/body=read_storage_suffix) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
(I c ->I t) /\call_records c t tx msg /\
(88<=w2n kb ->w2n kb+32<=w2n bs ->
(forall watch,cache_packet_word c msg watch ->cache_packet_word t msg watch) /\
resumed_setter_cache t bs pl rows n bo arr tx log builder msg fence first kb ws (snd origin)).
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,state_frame y=state_frame x ->I x ->I y).
{ intros x y E ((Ix & prior & address & lo & inner & OK & Rows) & Q).
split.
- split;[exact(read_indexes_state_frame x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(setter_mode_keep x y bs tx msg fence first origin (preserve_reservations_frame x y bs tx msg fence first E) Q). }
assert(PathCases:state_frame t=state_frame c \/exists en fin before last rv,
reached frame_dispatch_call sys (function_body guestFn_record_pre_state_read) en /\state_frame en=state_frame c /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\has_word before(strlit "addr")addr /\
reached frame_dispatch_call sys after_storage_mark before /\evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) /\state_frame t=state_frame last).
{ destruct Choice as[->| ->].
- exact(original_read_split _ sys c t addr v At (path_code _ _ (proj1 Ms) _ _ At) Addr Run).
- exact(storage_read_split _ sys c t addr v At (path_code _ _ (proj1 Ms) _ _ At) Addr Run). }
destruct PathCases
as[E|(mark & marked & before & done_ & val & AtMark & Entry & A & Write & Next & _ & Path & Read & Exit)].
- split;[exact(Frame c t E)|split;[exact(call_records_frame c t tx msg E)|]].
intros _ _;split;[exact(cache_word_frame c t msg E)|]. apply(resumed_cache_frame c t bs pl rows n bo arr tx log builder msg fence first kb ws (snd origin) B L E).
split;[exact Placed|exists item;exact(conj Cache(conj Loc Clear))].
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(readable_block_frame c mark bs addr Entry Key)as Rk.
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) Rk Mm A Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(original_mark_forest c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val
Cache Placed Mm Entry A Write Next Cb)as(lo & hi & Minimum & Bound & Forest).
assert(Time:lower<=clock done_).
{ pose proof(reached_return_time _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(dispatch_reader_ready input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
assert(ClearB:separated_setter_rows before bs pl rows n bo arr tx log builder msg fence first kb item (snd origin)).
{
destruct Clear as(Log & prior & address & low & inner & OK & Rows & Sep).
split;[exact Log|exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]]].
apply(rows_frame_step marked before bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Next).
exact(proj2(readable_storage_block_rows mark marked bs pl rows n bo arr tx log builder msg fence first prior kb address low inner addr val
Mm L Rk (rows_frame_step c mark bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Entry Rows) A Write)).
}
destruct(setter_after_mark_separated input ctxt s0 k sys before done_ lower ws item kb origin bs pl rows n bo arr tx log builder msg fence first v
D Sys Path U P Work WS B L Cb Loc Ready Order ClearB Read Time)as(Advance & Records & Sep).
split.
+ intro Init;apply(Frame done_ t Exit);apply Advance;apply(Frame marked before Next).
exact(setter_mark mark marked bs pl rows n bo arr tx log builder msg fence first kb origin addr val Mm L Rk
(Frame c mark Entry Init) A Write).
+ split.
1:{ refine(call_records_trans c mark t tx msg (call_records_frame c mark tx msg Entry) _).
refine(call_records_trans mark marked t tx msg (call_records_block mark marked bs pl rows n bo arr tx log builder msg fence first val _ _ Mm Write) _).
- destruct(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0.
- destruct Ck as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0.
- exact(call_records_trans marked before t tx msg (call_records_frame marked before tx msg Next)
(call_records_trans before done_ t tx msg Records (call_records_frame done_ t tx msg Exit))). }
intros K88 KB.
destruct Cb as(Live & Gap & KB0 & hp & o & f & w & Lay & Apart).
pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & _).
destruct(dispatch_resume_prefix input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
hp o f w v D Sys Path U P Work ltac:(lia) Order Live Gap KB0 Lay Apart Ready Loc WS K88 KB Read Time)
as(Through & next & Gaps & Place & Prefix).
split.
{ intros watch W.
refine(cache_word_frame done_ t msg Exit watch (Through watch (cache_word_frame marked before msg Next watch _))).
exact(cache_word_mark mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val
Mm Rk A Write (cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
Ck watch (cache_word_frame c mark msg Entry watch W)). }
apply(resumed_cache_frame done_ t bs pl rows n bo arr tx log builder msg fence first kb ws (snd origin) B L Exit).
split;[apply Place|exists next;exact(conj Prefix(conj Gaps(Sep next(proj1 Prefix))))].
apply(cache_placed_slab c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0. }
pose proof(original_mark_slab mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge & _);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal (@memory 64 _) Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal (@memory 64 _) Entry:memory mark=memory c).
Qed.

Theorem setter_read_suffix input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
I c ->separated_setter_rows c bs pl rows n bo arr tx log builder msg fence first kb item (snd origin) ->
(body=function_body guestFn_get_storage_original \/body=read_storage_suffix) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Choice Run Cut.
exact(proj1(setter_read_post input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut) Init).
Qed.

Theorem setter_original input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_get_storage_original)c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
I c ->separated_setter_rows c bs pl rows n bo arr tx log builder msg fence first kb item (snd origin) ->
evaluate(function_body guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear.
exact(setter_read_suffix input ctxt s0 k lower sys (function_body guestFn_get_storage_original) c t
bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear (or_introl eq_refl)).
Qed.
End Qz2eb9.

Module Qz2eba.
Import Base Classical.
Import words.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz993 Qz1ef5 Qz1ef6 Qz1a77 Qz1ef7 Qzdb Qz1 Qz17 Qzdfe Qz50 Qzefa Qzf0b Qz5 Qz67b Qz9fd Qz9ec Qz179f Qz6b0 Qz162 Qz1175 Qzd66 Qz1173 Qz889 Qze1d.
Import Qz17c6 Qz1f22 Qz1cc4 Qz1ef2 Qzd6c Qzd6b Qzdf9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma linked_storage_mark {F}(s t:state 64 F)bs tx msg fence first (O:word 64->N->Prop):
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first O ->
O(block_key_address bs)64 ->linked_transaction_field s tx(Build_record_table 24 52 56 32) ->
storage_key_order bs tx ->has_word s(strlit "k")(block_key_address bs) ->
evaluate(mark_read_call 24 "k",s)=(None,t) ->
runtime_tables_owning t bs tx msg fence first O /\
(forall b len a,O b len ->contained_word b len a ->memory t a=memory s a) /\
(forall ws cache kb pl rows n bo arr log builder,
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros BsR TxR MsgR M Tables Buffer (h & q & P & Q & R) Order K Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & warm & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _ & Group & _ & Bounds).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & Slot & Width & _).
set(tab:=table_address item).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx tab key (proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 24=Word tab)by(change(gas_cell(state_frame en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(Mark:mark_slot en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
assert(Query:mark_key en tab key).
{
assert(In:List.In item((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
pose proof(proj2 Slot)as Read;change(gas_cell s tx 24=Word(table_address item))in Read.
change(gas_cell s tx 24=Word(table_address q))in Q;rewrite Q in Read;injection Read as Eq.
pose proof(reusable_address_unique s h hp q item (proj1 R)(proj1(proj1 Group item In))Eq)as Id.
subst q;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
exists hp,item;split;[change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H|].
split;[reflexivity|split;[exact(truncate_row_frame s en hp item Entry R)|]].
right;unfold key.
refine(allocated_region_supplies_resident_query hp item (block_key_address bs) 8 _ _ _ _).
- apply aligned_align.
- rewrite Width;change(record_key_size spec)with 52;lia.
- exact(proj2(proj2(Bounds _ _ Buffer))).
- intros base len ptr width (-> & ->) Seg;exact(proj2(proj1 Group item In) _ _ _ _ Buffer Seg). }
destruct(mark_tables en fin bs tx msg fence first tab key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) Mark (linked_mark_support _ _ _ _ Query) T Key V Body)as(Final & Protected & _).
pose proof(runtime_tables_frame fin t bs tx msg fence first O Exit Final)as Own.
split;[exact Own|].
split.
2:{ intros ws0 cache kb pl rows n bo arr log builder Prefix.
apply(cache_frame_eq fin t ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(cache_read_set en fin ws0 cache kb bs pl rows n bo arr tx log builder msg fence first tab key (n2w 1) ret
(cache_frame_eq s en ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)
Mark (linked_mark_support _ _ _ _ Query) Me T Key V Body). }
intros b len a U C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Protected b len a U C).
Qed.
End Qz2eba.

Module Qz2ebb.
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
Import Qz993 Qzd6b Qz1a80 Qz1a92 Qz1a87 Qz1f21 Qz1 Qz1713 Qz16f4 Qz1a85 Qzd57 Qz17 Qzdfe Qz2eba Qz1a52 Qz5 Qz67b Qz9fd Qz9ec Qz6b0 Qz1ad8 Qz1175 Qz1173 Qz889.
Import Qzdf9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem linked_storage_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kbuf address lo L:
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
linked_transaction_field s tx(Build_record_table 24 52 56 32) ->
R s ->has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
R t.
Proof.
intros R M After Order Links Rows K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
set(key:=block_key_address bs).
destruct(linked_storage_mark s t bs tx msg fence first O BsR TxR MsgR M Tables (or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder))) Links Order K Run)as(Own & Keep & _).
destruct(checked_success_heap_growth (mark_read_call 24 "k") s t hp None ltac:(vm_compute;reflexivity) M H A Lim Run Logic.I)as(stop & Ptr & _ & Grow & _).
pose proof(tx_mark_mutable s t bs tx msg fence first O hp spec "k" key Tables Member M K Run
(or_intror(or_introl eq_refl)) H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+ refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
* exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
* intros b len Own;exact(Bounds b len(or_introl Own)).
+ intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(storage_mark_globals s t _ (proj1 M) Run);cbn;auto.
+ intros a Cell;exact(Keep tx 72 a TxR Cell).
+ intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+ intros q I b len a;exact(Inner q b len a I).
Qed.
End Qz2ebb.

Module Qz2ebc.
Import Qz2ea0.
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
Import Qz993 Qzd6b Qz22b1 Qz1a59 Qz2138 Qz1 Qzd57 Qz17 Qzdfe Qz2eb2 Qz2eba Qz2ebb Qz18bb Qz5 Qz9ec Qz6b0 Qz1175 Qz1173.
Import Qzdf9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem setter_transaction_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin:
mapped s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
linked_transaction_field s tx(Build_record_table 24 52 56 32) ->
tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb origin ->
has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Order Links ((Ix & prior & address & lo & inner & OK & Rows) & Q) Arg Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split.
+ exact(transaction_storage_indexes s t bs pl rows n bo arr tx log builder msg fence first (block_key_address bs)
Tables Ix M Arg Run).
+ exists prior,address,lo,inner;split;[exact OK|].
exact(linked_storage_rows s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner
M After Order Links Rows Arg Run).
- refine(setter_mode_keep s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X Tables RX)as Joined.
apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(linked_storage_mark s t bs tx msg fence first O BsR TxR MsgR M Joined (or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder))) Links Order Arg Run)).
Qed.
End Qz2ebc.

Module Qz2ebd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd6b Qz1f1b Qz1ef2 Qz1cc4 Qz1f40 Qz2293 Qz2294 Qz20fd Qz248f Qz1f0f Qz1cc2 Qz1f42 Qz1cc0 Qzdb Qz3 Qz16f3 Qz1 Qz159 Qz17e Qz16f6 Qz1710 Qz46 Qz1688 Qzd57 Qz17 Qzdfe Qza4 Qz50 Qz2eb7 Qz2eb2 Qz2ea0 Qz2eba Qz2ebb Qz2ebc Qz5 Qz67b Qz100d Qz9ec Qz6b7 Qz170f Qz6b0 Qz1175 Qz889 Qz8c.
Import Qz2eb5.
Import Qzdf9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Theorem setter_current_prefix {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb target:
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb target in
let Clear:=fun x=>separated_setter_rows x bs pl rows n bo arr tx log builder msg fence first kb cache (snd target) in
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
I c ->Clear c ->88<=w2n ws ->cache_placed c ws bs ->
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
remaining_links c tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\
cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
cache_placed mid ws bs /\I mid /\Clear mid.
Proof.
intros I Clear Low Room Gap After Init SepRows WS Place M Addr Sk Order Links Cache Key Run.
pose proof(proj1 Init)as(_ & old & base & lo & inner & _ & (_ & (_ & _ & _ & _ & _ & Rc0 & _) & _)).
pose proof(proj1 M)as C.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
- pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(buffer_readable_block c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(readable_block_frame c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
split;[exact(transaction_readable_block x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
Rx (readable_block_frame z1 x1 bs addr eq_refl Kz) Mx (bind_same _ _ _) Mark)|].
pose proof(key_buffer_records c x1 bs pl rows n bo arr tx log builder msg fence first (proj1 Order)(proj2 Order)
G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
destruct(linked_storage_mark x1 mid bs tx msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto) ltac:(left;right;auto) ltac:(right;auto) Mx Rx
(or_introl(active_key_region bs pl rows n bo arr tx log builder)) (proj1 Lx) Order (bind_same _ _ _) Mark)
as(_ & Hold & Preserve).
split;[exact(Preserve ws cache kb pl rows n bo arr log builder
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz))|].
assert(Buf:unchanged_around_bytes c x1(w2n(block_key_address bs))52)by exact U1.
split.
+ refine(cache_placed_slab c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros a LowA HighA.
transitivity(memory x1 a).
* apply(Hold (n2w 88)(w2n bs+80-88));[left;left;do 5 right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
* apply Buf;left;destruct Order;lia.
+ split.
* refine(setter_transaction_mark x1 mid bs pl rows n bo arr tx log builder msg fence first kb target
Mx After Order (proj1 Lx) _ (bind_same _ _ _) Mark).
exact(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb target c x1
Low Room Order Gap After G1 D1 B1 (or_intror(or_intror Buf)) (proj1 Init)(proj2 Init)).
* destruct SepRows as(Log & prior & address & floor & items & OK & Rows & Sep).
split;[exact Log|exists prior,address,floor,items;split;[exact OK|split;[|exact Sep]]].
exact(linked_storage_rows x1 mid bs pl rows n bo arr tx log builder msg fence first prior kb address floor items
Mx After Order (proj1 Lx)
(key_buffer_rows c x1 bs pl rows n bo arr tx prior log kb address builder msg fence first floor items
(proj1 Order) Gap After G1 D1 B1 Buf Rows) (bind_same _ _ _) Mark).
Qed.
End Qz2ebd.

Module Qz2ebe.
Import Qz2ea0.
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
Import Qz1cc4 Qz22b1 Qz1f40 Qz248f Qz1a59 Qz1d6e Qz1cc2 Qz1f42 Qz1 Qz1bf Qz22 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz12f9 Qz115a Qz50 Qz2e71 Qz2eb7 Qz2eb9 Qz2eb2 Qz2ebd Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1175.
Import Qz2eb5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem setter_current input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
I c ->separated_setter_rows c bs pl rows n bo arr tx log builder msg fence first kb item (snd origin) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->88<=w2n ws ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
remaining_links c tx ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Low Room Gap Min Sk Links Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,state_frame y=state_frame x ->I x ->I y).
{ intros x y E ((Ix & prior & address & lo & inner & OK & Rows) & Q).
split.
- split;[exact(read_indexes_state_frame x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(setter_mode_keep x y bs tx msg fence first origin (preserve_reservations_frame x y bs tx msg fence first E) Q). }
destruct(setter_current_prefix c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb origin
Low Room Gap L Init Clear Min Placed (path_mapped _ _ _ _ Ms At) Addr Sk Order Links Cache Key Run)
as(mid & last & Visit & End & Close & A & Readable & Cm & Pm & Im & Sep).
apply(Frame last t Close).
exact(setter_read_suffix input ctxt s0 k lower sys read_storage_suffix mid last bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys (Qz1a3.reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Visit))
U P Work WS B L Cm Pm Loc Order Readable A Im Sep (or_intror eq_refl) End Cut).
Qed.
End Qz2ebe.

Module Qz2ebf.
Import Qz2ea0.
Import Qz2ead Qz2e87.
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
Import Qz1ace Qz1ef2 Qz1cc4 Qz1f40 Qz20fd Qz248f Qz242d Qz1f39 Qzdb Qz3 Qz2e5e Qz2e62 Qz1bf Qzd8a Qz1baa Qz1192 Qz1f25 Qzf23 Qz19a2 Qz2ea9 Qz19d Qz31f Qz7e Qz12f9 Qz50 Qz2eb0 Qz2e84 Qz1a3 Qz5 Qz100d Qz1d Qz1175.
Import Qz2e71 Qz2e9e Qz22b1 Qz2292 Qz436 Qzd57 Qz17 Qze5 Qz4b Qz2ff.
Import Qz1ebf Qz60f Qz2e9f Qz22a1.
Import Qz2eb1 Qz6b7 Qz9ec Qz2161 Qz1d6e Qz2eb2 Qz2eb3 Qz115a Qz1a85 Qz9ff Qz1ba9.
Import Qz2e6f Qz21e4 Qz1f42.
Open Scope N_scope.
Import Qz1 Qz2ebe Qz1cc2 Qz1f42 Qz1688.
Import Qz2eb9 Qz2eb7 Qz2eb5 Qz2ea0 Qz109f Qz1cb5 Qz226f Qz1ef9 Qzefa Qz9fd Qz2133 Qz213a Qzf1e Qzdfe Qz2292 Qz2132.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma setter_readable {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb dispatchOrigin target (Gd:row_guard):
tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb (dispatchOrigin,target,Gd) ->
readable_block s bs target.
Proof.
intros ((Reads & prior & address & lo & inner & _ & (_ & (_ & _ & _ & _ & _ & Tables & _) & _)) & _ & Key).
destruct Key as[Sep|Created].
+ assert(Q:lookup_key s bs tx target).
{ destruct Sep as[Before|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Reads Before)|now left]. }
pose proof Tables as(hp & _ & _ & _ & H & Al & _).
destruct(block_read_target s bs target hp H Al (proj2(key_facts_of_lookup s bs tx target Reads Q)))
as(tab & Slot & h & r & Ph & Addr & Row & K).
destruct(proj2 Reads)as(h0 & r0 & P0 & Slot0 & Row0 & Size).
assert(r=r0)by(apply(reusable_address_unique s h h0 r r0 (proj1 Row)(proj1 Row0));
pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
+ destruct(proj2(created_key_reads s bs tx msg fence first target Created Reads))
as(h & r & H & Slot & Row & Size & Q).
exists h,r;exact(conj H(conj Slot(conj Row(conj Size(or_intror Q))))).
Qed.

Theorem current_cache_from_original input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys opcode h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_record_gaps bs tx msg cache ->
mapped h ->remaining_links h tx ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed h ws bs ->w2n kb+128<=w2n ws ->
(forall u p ol ort v z,lreach opcode h original_phrase u ->
Qz7e.entry_call u(strlit "get_storage_original")read_args p ol ort ->
evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v),z) ->
separated_setter_rows (set_locals ol(dec_clock u)) bs pl rows n bo arr tx log builder msg fence first kb cache Gd) ->
lreach opcode h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args body ls rt ->
body=read_storage_body /\
has_word(set_locals ls(dec_clock x))(strlit "addr")target /\
remaining_links (set_locals ls(dec_clock x)) tx /\
(forall watch,(forall u ol,lreach opcode h original_phrase u ->
cache_packet_word(set_locals ol(dec_clock u)) msg watch) ->
cache_packet_word(set_locals ls(dec_clock x))msg watch) /\
resumed_setter_cache (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Clear Lex Call En.
destruct(sstore_current_site h x site args Lex Call)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args body ls rt (lreach_code _ _ _ _ (proj1 M)Lex) Tx Call En)as(-> & Ax).
split;[reflexivity|split;[exact Ax|]].
assert(E:state_frame(set_locals ls(dec_clock x))=state_frame z)by(rewrite Resume;reflexivity).
destruct(receipt_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 KB Order All Cache u original_phrase read_args Visit Called)as(_ & _ & _ & _ & Earlier).
destruct(store_original_layout h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target original_phrase read_args op ol ort
M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> & Pc & C & K & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Visit)Called Enter)as Hit.
destruct(proj2(setter_read_post input ctxt s0 k lower sys (function_body guestFn_get_storage_original)
(set_locals ol(dec_clock u)) z bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) target ws cache value
D Sys (Qz1a3.reached_trans _ _ _ _ _ _ At Hit) U P Work WS B L C Pc Loc Order K Addr
(Clear u _ ol ort value z Visit Enter Read) (or_introl eq_refl) Read Cut))as(OriginalRecords & Cached).
split.
- exact(proj2(call_records_frame z (set_locals ls(dec_clock x)) tx msg E)
(proj2 OriginalRecords(proj2(call_records_frame u (set_locals ol(dec_clock u)) tx msg eq_refl)(proj2 Earlier HeadLinks)))).
- destruct(Cached K88 ltac:(lia))as(Move & After).
split;[|exact(resumed_cache_frame z (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first kb ws Gd B L E After)].
intros watch Before;exact(cache_word_frame z _ msg E watch (Move watch (Before u ol Visit))).
Qed.
End Qz2ebf.

Module Qz2ec0.
Import Qz2ea0.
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
Import Qz1ace Qz1ef2 Qz1cc4 Qz1f40 Qz20fd Qz248f Qz242d Qz1f39 Qzdb Qz3 Qz2e5e Qz2e62 Qz1bf Qzd8a Qz1baa Qz1192 Qz1f25 Qzf23 Qz19a2 Qz2ea9 Qz19d Qz31f Qz7e Qz12f9 Qz50 Qz2eb0 Qz2e84 Qz1a3 Qz5 Qz100d Qz1d Qz1175.
Import Qz2e71 Qz2e9e Qz22b1 Qz2292 Qz436 Qzd57 Qz17 Qze5 Qz4b Qz2ff.
Import Qz1ebf Qz60f Qz2e9f Qz22a1.
Import Qz2eb1 Qz6b7 Qz9ec Qz2161 Qz1d6e Qz2eb2 Qz2eb3 Qz115a Qz1a85 Qz9ff Qz1ba9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition store_row_head {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
exists prior old address lo items,Gd address items /\floored_rows s bs pl rows n bo arr tx prior log old address builder msg fence first lo items.

Definition store_row_calls {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
let I:=fun x:state 64 F=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) in
forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->calls_here site f args ->I x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z.

Theorem dispatch_store_rows input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->readable_target bs tx msg fence first s ev ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
store_cache_head s bs pl rows n bo arr tx log builder msg fence first ->
store_row_head s bs pl rows n bo arr tx log builder msg fence first Gd ->
store_row_calls s lower ev bs pl rows n bo arr tx log builder msg fence first Gd ->
store_driver_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target M Journal Time Head (prior & old & address & lo & items & OK & Rows) Calls.
split;[exact Head|].
intros h At E site args x body ls rt v z Lex Here _ _ _ _ kb cm target Kb Ptr Cell.
destruct(dispatch_store_seed input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site At E Ev Warm Core Target Head)as(_ & key & ptr & addr & Fr & Name & Key & Fit & _ & P & C & Query).
rewrite Kb in Key;injection Key as <-;rewrite Ptr in P;injection P as <-;rewrite Cell in C;injection C as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & o & f & w & _ & _ & Max & BT & TF & FM & MF & FH & Bs & Ts & _) & _) & _).
destruct Core as(bs0 & tx0 & B & T & _ & Reads).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
destruct(dispatch_journal_bounds input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg & J & _ & Gap & Before & After).
rewrite Journal in J;injection J as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & buf & Low & _ & BL & Buf & Room).
rewrite Bs in BL;injection BL as <-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord buf))in Buf.
rewrite (f_equal (@globals _ _) E:globals h=globals s)in Kb;rewrite Kb in Buf;injection Buf as <-.
assert(Init:tracked_setter h bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd)).
{ refine(conj(conj(read_indexes_state_frame s h bs tx E Reads) _) (conj (fun X R=>R) Query)).
exists prior,address,lo,items;split;[exact OK|].
exact(rows_frame_step s h bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E
(storage_buffer_rows s bs pl rows n bo arr tx prior log old kb address builder msg fence first lo items ltac:(lia) Rows)). }
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u L.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ L))as Hit.
destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site Hit)as(b & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 M) Hit),Bs in Hb;injection Hb as <-;exact Sk. }
assert(Key:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite (f_equal (@globals _ _) E:globals h=globals s)).
pose proof(reached_return_time _ _ _ _ At)as Cut.
destruct(evaluate(opcode,h))as[r t]eqn:Run.
change(2701131776<=w2n kb)in Low.
destruct(setter_prefix h t ev bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) lower r site x args
(path_mapped _ _ _ _ M At) Name Fr Key ltac:(lia) Room Fit Order Gap After All
(Calls h At E kb cm target Key Ptr Cell) Init Run (N.le_trans _ _ _ Time Cut) Lex Here)as(Ready & Pass & Mode).
split;[|exact(conj Ready Pass)].
intro New;destruct Mode as[Bad|Good];[|exact Good].
exfalso;exact(created_key_in_heap h bs tx msg fence first target New Bad).
Qed.
End Qz2ec0.

Module Qz2ec1.
Import Qz2ea0.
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
Import Qzd6b Qz22b1 Qz1a59 Qz2137 Qz1f18 Qz1f16 Qzdb Qz3 Qz1 Qzd57 Qz17 Qz2eb2 Qz18bb Qz5 Qz9fd Qz162 Qze1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The warm storage table is selected by the message field. The key
   workspace may be below or above the header after table growth. *)
Theorem setter_warm_update {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin r hp key value ret:
mapped s ->w2n log+journal_bytes<=w2n tx ->
tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb origin ->
gas_cell s msg 160=Word(table_address r) ->truncate_row s hp r ->heap_ptr_at s hp ->
warm_query r hp key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After ((Ix & prior & address & lo & items & OK & Rows) & Mode) Slot Tr H Q T K V Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split.
+ exact(storage_set_keeps_read_indexes s t bs pl rows n bo arr tx log builder msg fence first _ _ _ ret
Tables Ix (or_intror Slot) M T K V Run).
+ exists prior,address,lo,items;split;[exact OK|].
exact(warm_query_rows s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items r hp key value ret
M After Rows (or_intror Slot) Tr H Q T K V Run).
- refine(setter_mode_keep s t bs tx msg fence first origin _ Mode).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X Tables RX)as Joined.
apply(runtime_table_restriction t bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(warm_query_owned s t bs tx msg fence first r hp key value ret Ow BsR TxR MsgR M Joined
(or_intror Slot) Tr H Q T K V Run)).
Qed.
End Qz2ec1.

Module Qz2ec2.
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
Import Qz1cb5 Qz226f Qz22b1 Qz212c Qz1a59 Qz233e Qz1d6e Qz109f Qz3 Qz436 Qz1a85 Qz1ebf Qzd57 Qz1192 Qz60f Qz31f Qz7e Qz115a Qz2e9e Qz1a3 Qz100d Qz1d.
Import Qzd62 Qz2147 Qz2485 Qz1f13 Qz1d6f Qz1f0f Qzdfe Qza4 Qz2e9f Qz9ec Qz4b.
Import Qz2165 Qz2132 Qz214a Qz2135 Qz2136 Qz352 Qze5 Qz1c2b Qz17 Qz2ea0 Qz5 Qz6b7 Qz50 Qz2ff.
Import Qz1 Qzd6b Qz1f16 Qz1f18 Qz2137 Qzdb Qzd6c Qzf0b Qz9fd Qzefa Qz162 Qz6b0 Qzded Qz18bb Qze1d Qz2eb2.
Import Qz1cc4 Qz2492 Qzefc Qzf0a Qz2ec1 Qz1ef2 Qzf16 Qzf1e Qz2e6f Qz1710 Qz1688 Qz946.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem setter_warm_call {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb target:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tracked_setter c bs pl rows n bo arr tx log builder msg fence first kb target ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Fit Gap After (Rows & Mode) Run.
destruct(proj1(readable_storage_warm_trace c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb
M Fr Ev Sk Car Links Order Prefix Run))
as(e & u & hp & rv & G & D & B & W & Me & Slot & Tr & H & Q & T & K & V & Body & E).
pose proof(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb target c e
Low Fit Order Gap After G D B (or_intror(or_intror W)) Rows Mode)as Pre.
destruct(setter_warm_update e u bs pl rows n bo arr tx log builder msg fence first kb target b hp
(block_key_address bs) (n2w 1) rv Me After Pre Slot Tr H (or_intror Q) T K V Body)as(Ru & Qu).
refine(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb target u t
Low Fit Order Gap After (f_equal (@globals _ _) E) (f_equal (@memaddrs _ _) E) (f_equal (@be _ _) E) _ Ru Qu).
left;intros ptr _;rewrite (f_equal (@memory _ _) E:memory t=memory u);reflexivity.
Qed.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem setter_warm_site {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
target site args body ls rt v:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb target ->
Qz7e.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
tracked_setter z bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Gap After Lex Here (Rows & Mode) En Run.
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
refine(setter_warm_call e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb target
Mx Fr Name (All site x Lex) (child_access_rows_frame x e fl ev c d eq_refl Car) L Order
(cache_frame_eq x e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)
Low Fit Gap After _ Run).
exact(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb target x e
Low Fit Order Gap After eq_refl eq_refl eq_refl (or_introl(fun _ _=>eq_refl)) Rows Mode).
Qed.
End Qz2ec2.

Module Qz2ec3.
Import Qz1b90 Qz1b0a Qz9fd Qz2e7a.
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
Import Qz1ace Qz1ef2 Qz1cc4 Qz1f40 Qz20fd Qz248f Qz242d Qz1f39 Qzdb Qz3 Qz2e5e Qz2e62 Qz1bf Qzd8a Qz1baa Qz1192 Qz1f25 Qzf23 Qz19a2 Qz2ea9 Qz19d Qz31f Qz7e Qz12f9 Qz50 Qz2eb0 Qz2e84 Qz1a3 Qz5 Qz100d Qz1d Qz1175.
Import Qz2e71 Qz2e9e Qz22b1 Qz2292 Qz436 Qzd57 Qz17 Qze5 Qz4b Qz2ff.
Import Qz1ebf Qz60f Qz2e9f Qz22a1.
Import Qz2eb1 Qz6b7 Qz9ec Qz2161 Qz1d6e Qz2eb2 Qz2eb3 Qz115a Qz1a85 Qz9ff Qz1ba9.
Import Qz2eb5.
Import Qz21e4 Qz189c Qz889.
Import Qz2eb6 Qz21b1 Qz1cba.
Open Scope N_scope.
Import Qz1 Qz2ebe Qz1cc2 Qz1f42 Qz1688.
Import Qz2ebf Qz2132 Qz2133.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Import Qz2ec0 Qz2ec2 Qz2eb9 Qz2eb7 Qz2ea0 Qz109f.
(* This predicate only refers to the source of the dispatch. The
   directory may be re-read with a different heap or cache at the call. *)
Definition write_guard {F}(s:state 64 F)bs tx msg fence first frames:row_guard:=
fun _ items=>reserved_chain s bs tx msg fence first frames ->
forall p r,List.In(p,r)frames ->forall base len,relocated_segment s p base len ->
forall q,List.In q items ->apart_from(watched_region base len)q.

Definition store_source {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
store_cache_head s bs pl rows n bo arr tx log builder msg fence first /\
exists ws item old,live_cache s ws item /\
separated_setter_rows s bs pl rows n bo arr tx log builder msg fence first old item Gd.

Import Qz2e87.
Definition storage_read_steps {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
let I:=fun x:state 64 F=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) in
forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->(I x ->I z) /\
(f=strlit "get_storage" ->forall watch,(forall u ol,lreach opcode h original_phrase u ->
cache_packet_word(set_locals ol(dec_clock u)) msg watch) ->
cache_packet_word(set_locals ls(dec_clock x))msg watch).

Theorem store_row_calls_from_reads input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->caller_table_links s ->readable_target bs tx msg fence first s ev ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
store_source s bs pl rows n bo arr tx log builder msg fence first Gd ->
storage_read_steps s lower ev bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev (child & rec & a & b & Fr & Lo & Gap & Stack & L) Core LinksAt Target U P Cut M Journal (Head & cw & item & old & Live & Log & floor & address & lo & items & OK & Rows & Apart)
h At E kb cm target Kb Ptr Cell I site fn args x body ls rt v z Cases Lex Call En Run Time.
pose proof(proj1 Stack)as Ch;unfold active_child in Ev,Ch;rewrite Ev in Ch;injection Ch as <-.
pose proof(proj1 L)as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(dispatch_journal_bounds input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg & J & _ & KeyGap & Before & After).
rewrite Journal in J;injection J as <-.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & key & Low & _ & BL & Key & Fit).
rewrite Bs in BL;injection BL as <-.
assert(Ks:FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite <-(f_equal (@globals _ _) E:globals h=globals s);exact Kb. }
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Key.
rewrite Ks in Key;injection Key as <-.
change(2701131776<=w2n kb)in Low.
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Ks)
as(Order & ws & cache & WS & Work & PW & Loc & Placed & Cache & _).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St & Lh).
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u Visit.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Visit))as Hit.
destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site Hit)as(b0 & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 M) Hit),Bs in Hb;injection Hb as <-;exact Sk. }
destruct Cases as[Warm|Other].
- subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
refine(setter_warm_site h x z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache (h,target,Gd) site args body ls rt v
(path_mapped _ _ _ _ M At) Lh (proj1 St) Fr Kb ltac:(lia) Fit Order _
(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)
KeyGap After Lex Call Pre En Run).
exact All.
- destruct(live_cache_unique s ws cache cw item (proj1 Cache) Live)as(-> & ->).
assert(Initial:separated_setter_rows h bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ split;[exact Log|exists floor,address,lo,items;split;[exact OK|split;[|exact Apart]]].
exact(rows_frame_step s h bs pl rows n bo arr tx floor log kb address builder msg fence first lo items Before After E
(storage_buffer_rows s bs pl rows n bo arr tx floor log old kb address builder msg fence first lo items ltac:(lia) Rows)). }
pose proof(rows_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd
(path_mapped _ _ _ _ M At) Lh (proj1 St) Fr Kb ltac:(lia) Fit Order All
(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache) Before KeyGap After Initial)as Reads.
destruct Core as(bs0 & tx0 & B & T & Code & Read).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
assert(Ix:lookup_indexes s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Read)).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm0 & target0 & Ptr0 & Cell0 & Safe & Readable).
assert(Mem:memory h=memory s)by exact(f_equal (@memory _ _) E).
unfold gas_cell in Ptr0,Cell0;rewrite <-Mem in Ptr0,Cell0.
unfold gas_cell in Ptr,Cell;rewrite Ptr in Ptr0;injection Ptr0 as <-;rewrite Cell in Cell0;injection Cell0 as <-.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as ChCache.
destruct Other as[Original|Current].
2:{ subst fn.
destruct(LinksAt bs tx Bs Ts)as(_ & Linked & _).
assert(HeadLinks:remaining_links h tx).
{ apply(proj2(call_records_frame s h tx msg E)).
unfold remaining_links;split;apply Linked;cbn[tx_rows List.In];tauto. }
assert(Sep:forall u p ol ort v0 z0,lreach opcode h original_phrase u ->
Qz7e.entry_call u(strlit "get_storage_original")read_args p ol ort ->
evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v0),z0) ->
separated_setter_rows (set_locals ol(dec_clock u)) bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ intros u p ol ort v0 z0 Visit Ent R0.
assert(Here:calls_here original_phrase(strlit "get_storage_original")read_args)by(split;reflexivity).
exact(Reads u original_phrase read_args ol Visit Here). }
destruct(current_cache_from_original input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt Gd D Site At U P Cut Work WS Before After Loc
(path_mapped _ _ _ _ M At) HeadLinks Lh (proj1 St) Fr Kb ltac:(lia) Fit Order All Safe Ptr Cell
(readable_block_frame s h bs target E Readable) ChCache (cache_placed_eq s h ws bs E Placed) PW Sep Lex Call En)
as(-> & Addr & Links & Transfer & Place & fresh & Prefix & Gaps & Clear).
split;[|intros _;exact Transfer]. intro Pre.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Lex)Call En)as Enter.
pose proof(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) x (set_locals ls(dec_clock x))
ltac:(lia) Fit Order KeyGap After eq_refl eq_refl eq_refl (or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre))as Init.
exact(setter_current input ctxt s0 k lower s (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) target ws fresh v
D Site (Qz1a3.reached_trans _ _ _ _ _ _ At Enter) U P Work WS Before After Prefix Place Gaps Order
(setter_readable _ bs pl rows n bo arr tx log builder msg fence first kb h target Gd Init) Addr Init
Clear ltac:(lia) Fit KeyGap ltac:(lia) (All site x Lex) Links Run Cut). }
subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
pose proof(Reads x site args ls Lex Call)as Required.
destruct(store_original_layout h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt
(path_mapped _ _ _ _ M At) Lh (proj1 St) Fr Kb ltac:(lia) Fit Order All Safe Ptr Cell
(readable_block_frame s h bs target E Readable) ChCache (cache_placed_eq s h ws bs E Placed) PW Lex Call En)
as(-> & Pc & C & K & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Lex)Call En)as Enter.
refine(setter_original input ctxt s0 k lower s (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) target ws cache v
D Site (Qz1a3.reached_trans _ _ _ _ _ _ At Enter) U P Work WS Before After C Pc Loc Order K Addr _
Required Run Cut).
exact(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) x (set_locals ls(dec_clock x))
ltac:(lia) Fit Order KeyGap After eq_refl eq_refl eq_refl (or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre)).
Qed.

Theorem store_driver_from_source input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->caller_table_links s ->readable_target bs tx msg fence first s ev ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
store_source s bs pl rows n bo arr tx log builder msg fence first Gd ->
store_driver_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core LinksAt Target U P M Journal Cut Source.
pose proof Source as(Head & ws & item & old & _ & _ & prior & address & lo & items & OK & Rows & _).
refine(dispatch_store_rows input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd
D Site Ev Warm Core Target M Journal Cut Head ltac:(exists prior,old,address,lo,items;exact(conj OK Rows))
_).
intros h At E kb cm target K Ptr Cell I site fn args x body ls rt v z Cases Lex Call Pre En Run Time.
exact(proj1(store_row_calls_from_reads input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site Ev Warm Core LinksAt Target U P Cut M Journal Source h At E kb cm target K Ptr Cell site fn args x body ls rt v z Cases Lex Call En Run Time) Pre).
Qed.
End Qz2ec3.

Module Qz2ec4.
Import Qz2ea0.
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
Import Qz1cba Qz1f40 Qz1a7d Qzd62 Qzdb Qz1cb9 Qz1a88 Qz1a85 Qz50 Qzefa Qz2e71 Qz2ea1 Qz2e9d Qz2ea8 Qz2ec3 Qz1b90 Qz1b0a Qz9fa Qzd6c Qz67b Qz9fd Qzc31.
Open Scope N_scope.
Import ListNotations.

(* A single row list witnesses both storage access and journal replay. *)
Lemma rows_protect_journal {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo inner b len:
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(forall r,List.In r inner ->forall c k,instance_segments r c k ->segment_apart b len c k) ->
journal_separated x tx log b len.
Proof.
intros(prior & (count & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv) & _) Safe cnt i h r E Lt T H R No c k Seg.
rewrite N in E;injection E as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q & I & A).
destruct(Ext hp old fresh warm Lay)as(Group & _).
destruct(proj1 Group q (in_or_app _ _ _ (or_introl I)))as(Rq & _).
assert(q=r)by exact(reusable_address_unique x hp h q r Rq R A).
subst q;exact(Safe r I c k Seg).
Qed.

Lemma rows_parked {F}(x:state 64 F) frames bs pl rows n bo arr tx log buf address msg fence first lo inner:
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo inner ->
(forall r,List.In r inner ->apart_from
(fun b len=>exists p q,List.In(p,q)frames /\relocated_segment x p b len)r) ->
parked_journal x frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Rows Safe;split.
- destruct Rows as(prior & (count & H) & _).
exists address,count,prior,inner;exact H.
- intros p q I b len Seg.
refine(rows_protect_journal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _).
intros r InR c k S;apply(Safe r InR b len c k);[exists p,q;auto|exact S].
Qed.

(* Before cache growth no inner table can intersect a cache segment.
   The same argument applies to old segments after partial relocation. *)
Theorem store_from_low_cache {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item floor kb address lo inner (Gd:row_guard):
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->cache_placed s ws bs ->
w2n bs<=w2n log ->
floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner ->
Gd address inner ->store_source s bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros W Low Place Gap Rows OK.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Rt & _ & Ext & _) & _).
pose proof(receipt_cache_initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)as Head.
split;[exact Head|].
destruct Rt as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & A & Cap & BT & TF & FM & MF & FH & _).
exists ws,item,kb;split.
- exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(cache_regions_frame s s bs hp ws item W ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
- pose proof(cache_regions_fit s bs ws item Low W)as Fit.
split.
+ intros b len Seg;right;exact(N.le_trans _ _ _ (proj2(proj2(Fit b len(or_intror Seg)))) Gap).
+ exists floor,address,lo,inner;split;[exact OK|split;[exact Rows|]].
intros r I b len c k Seg S;left.
destruct(Ext hp old fresh warm Lay)as(Group & _).
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r c k
Group (in_or_app _ _ _ (or_introl I)) S)as Floor.
specialize(Fit b len(or_intror Seg));lia.
Qed.

Lemma load_from_low_cache {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames ws item:
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->cache_placed s ws bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain s bs tx msg fence first frames ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first /\load_packet_gap s frames.
Proof.
intros W Low Place Rt (owns & _ & Above).
split;[exact(receipt_cache_initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)|].
pose proof(cache_regions_fit s bs ws item Low W)as Fit.
destruct Rt as(hp0 & os & fs & ws0 & _ & _ & _ & BT & TF & FM & _).
destruct W as(K & (_ & Sl) & _ & _ & B & V & Str & T).
intros hp w q C.
destruct(cache_transfer (state_frame s) s hp w q eq_refl eq_refl eq_refl C)as(K' & (_ & Sl') & _ & _ & B' & V' & Str' & T').
change(FLOOKUP(globals s)(strlit "ws")=Some(ValWord w))in K'.
rewrite K in K';injection K' as <-.
assert(E:q=item).
{ refine(reusable_address_unique s hp bs q item
(conj B'(conj V'(conj Str'(fresh_contents_reusable _ _ _ _ _ _ T'))))
(conj B(conj V(conj Str(fresh_contents_reusable _ _ _ _ _ _ T)))) _).
change(gas_cell s ws 32=panSem.Word(table_address q))in Sl';congruence. }
subst q;intros b len c k (p & r & I & Rel) Seg;right.
pose proof(proj2(Above p r I b len Rel));specialize(Fit c k(or_intror Seg));lia.
Qed.
End Qz2ec4.

Module Qz2ec5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2e9a Qz2e7a Qzc31 Qz17c4 Qz1f39 Qz183 Qz67b Qz9fd.
Open Scope N_scope.

Lemma cache_gap_of_instance {F}(s:state 64 F) msg hp ws item:
witness_storage_cache s hp ws item ->w2n ws<=w2n msg ->
apart_from(recipient_region msg)item ->recipient_cache_gap s msg.
Proof.
intros(W & (_ & Slot) & _ & _ & R) Low Apart top w i (W1 & (_ & Slot1) & _ & _ & R1).
rewrite W in W1;injection W1 as <-.
rewrite Slot in Slot1;injection Slot1 as Addr.
rewrite <-(read_ready_instance s top i R1),<-Addr,(read_ready_instance s hp item R).
exact(conj Low Apart).
Qed.
End Qz2ec5.

Module Qz2ec6.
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
Import Qz1ef2 Qz2e5e Qz2e6d Qz1bf Qzf1e Qz50 Qz7e Qz2e9a Qz2ec5 Qz2e71 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Theorem receipt_load_from_owner input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
load_cache_head start s ev rec /\recipient_cache_gap (state_frame s)msg.
Proof.
intros D start Site Links Owner.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Kb & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Kb)
as(_ & ws & item & WS & Work & _ & Loc & _ & Prefix & Apart).
pose proof(cache_frame_eq s (state_frame s) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)as Frame.
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,a,b;split;[exact Links|].
intros key Eq;change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Eq.
unfold Qz160b.evm_key_name in Kb;rewrite Kb in Eq;injection Eq as <-.
exists ws,item;exact(conj Work(conj Apart Frame)).
- destruct Frame as((hp & _ & _ & _ & _ & Cache) & _).
pose proof(proj1 Links)as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
apply(cache_gap_of_instance (state_frame s) msg hp ws item Cache ltac:(lia)).
intros c len d size (-> & ->) Seg;exact(proj2(proj2(Loc d size Seg))).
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

Import Qz1be6 Qz1f59 Qz1f5a Qz1d80 Qz1d7f Qz20ab Qzdb Qz3 Qz1 Qz1403 Qz13d6 Qz1b19 Qzfad Qz1bf Qz46 Qze5 Qzd8a Qz113c Qz45b Qz45f Qz1c23 Qz1c26 Qz1c16 Qz17 Qz13a3 Qz90 Qz20ac Qz7e Qz461 Qz50 Qz51 Qz40a Qz1919 Qz1a3 Qz5 Qz1d Qz2d4 Qz1197 Qz5f.
Import Qzd91 Qz843 Qz1f28 Qz1f25 Qz11aa Qz20b0 Qz13ce BBCopy.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate dispatcher.

Theorem light_log_dispatch {F}(start a out:state 64 F) ev rec l op:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state a ev rec ->watched_logs (state_frame a) ev rec l ->placed_frame_buffer a ev ->guest_arenas a ->copy_ready a ->evaluate(frame_dispatch_call,a)=(None,out) ->
qbb a ev rec out.
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(copy_cells a ev Bf Ba (Ready ev (proj1(proj1 St))))as(H32 & G64 & Gas & Align & _).
assert(Al:len_aligned a ev)by(eexists;exact(conj H32 Align)).
set(gas:=load_table(memory a)ev 64)in *.
set(height:=load_table(memory a)ev 16).
assert(H16:gas_cell a ev 16=Word height)by apply load_cell_word.
set(P:=qbb a ev rec).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y)by(intros;apply(qbb_frame a x y ev rec);assumption).
set(en_d:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->P z).
{ intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w op)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(log_dispatch_frame en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:state_frame en=state_frame a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:memory_globals en=memory_globals a)by(unfold memory_globals;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(executing_stack_data a en ev rec MG St)as Sen.
assert(W:watched_logs en ev rec l)by(change(watched_logs (state_frame en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev & _) & _).
assert(Bfen:placed_frame_buffer en ev)by exact(buffer_data_transfer a en ev MG Bf).
assert(Baen:guest_arenas en)by(unfold guest_arenas,arena_pointers in *;rewrite G;exact Ba).
assert(H16e:gas_cell en ev 16=Word height)by(unfold gas_cell in *;rewrite Mem;exact H16).
assert(G64e:gas_cell en ev 64=Word gas)by(unfold gas_cell in *;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:log_meter en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(metered_data a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
pose proof(log_meter_body start en ev rec l _ gas height Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:launch_flow o)by(destruct o;[exact Fl|contradiction Fl]).
destruct(PP en o zz(reached_root _ _)L0 Body Lf)as((Sz & _) & Bz & _ & Oz & _).
refine(conj(conj Sz _)Bz);intros c A;rewrite(Oz c A);exact(f_equal(fun m=>m c)Mem). }
split;[exact(frame_call_banked a out ev rec _ Fetch M Fe Gap (fun z r E G=>proj1(Transfer z r E G))Call)|].
refine(proj2(buffered_handler_frame_call a out ev rec _ Fetch M Fe Gap (conj(proj1 St)Bf) _ Call)).
intros z r E Fz;destruct(Transfer z r E Fz)as((Sz & _) & Bz);exact(conj(proj1 Sz)Bz).
Qed.
End Qz2ec7.

Module Qz2ec8.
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

Import Qz1be6 Qz1f59 Qz1f5a Qz1d80 Qz1d7f Qz20ab Qzdb Qz3 Qz1 Qz1403 Qz13d6 Qz1b19 Qzfad Qz1bf Qz46 Qze5 Qzd8a Qz113c Qz45b Qz45f Qz1c23 Qz1c26 Qz1c16 Qz17 Qz13a3 Qz90 Qz20ac Qz7e Qz461 Qz50 Qz51 Qz40a Qz1919 Qz1a3 Qz5 Qz1d Qz2d4 Qz1197 Qz5f.
Import Qz20ae Qz20af Qz20b0 Qz162 Qz4b.
Import Qz20b1 Qz1b3c Qzef9 Qz2df Qz2da Qzed0 Qz10 Qzc Qz13ce.
Import Qzf0b Qz20ad Qzd91 Qz843 Qz20b3 BBCopy Qz2ec7.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem watched_log_footprint {F}(start a out:state 64 F) ev rec l op (hp:word 64) (Q:word 64->Prop):
frame_log_storage a ev l hp Q ->
mapped start ->reached Qz1d.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state a ev rec ->watched_logs(state_frame a)ev rec l ->
placed_frame_buffer a ev ->guest_arenas a ->copy_ready a ->evaluate(frame_dispatch_call,a)=(None,out) ->
log_footprint a out ev rec hp Q.
Proof.
intros Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(copy_cells a ev Bf Ba (Ready ev (proj1(proj1 St))))as(H32 & G64 & Gas & AlignLen & _).
assert(Al:len_aligned a ev)by(eexists;exact(conj H32 AlignLen)).
set(gas:=load_table(memory a)ev 64)in *.
set(height:=load_table(memory a)ev 16).
assert(H16:gas_cell a ev 16=Word height)by apply load_cell_word.

pose proof Storage as(data & count & cap & H & Hi & _ & _ & _ & _ & _ & _ & Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c A;exact(proj1(Cells c A))).
set(P:=fun z:state 64 F=>log_footprint a (state_frame z) ev rec hp Q).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y)by(unfold P;intros x y E;now rewrite E).
set(en_d:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->P z).
{ intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w op)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(log_dispatch_frame en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:state_frame en=state_frame a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:memory_globals en=memory_globals a)by(unfold memory_globals;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(executing_stack_data a en ev rec MG St)as Sen.
assert(W:watched_logs en ev rec l)by(change(watched_logs (state_frame en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev & _) & _).
assert(Bfen:placed_frame_buffer en ev)by exact(buffer_data_transfer a en ev MG Bf).
assert(Baen:guest_arenas en)by(unfold guest_arenas,arena_pointers in *;rewrite G;exact Ba).
assert(H16e:gas_cell en ev 16=Word height)by(unfold gas_cell in *;rewrite Mem;exact H16).
assert(G64e:gas_cell en ev 64=Word gas)by(unfold gas_cell in *;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:log_meter en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(metered_data a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite G;exact H).
pose proof(log_guard_body start en ev rec l _ gas height hp Q Hen Hi Below Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:launch_flow o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)Q en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply vector_origin_start|]. change(frame_log_storage(state_frame en)ev l hp Q);rewrite SFa;exact Storage. }
destruct(PP en o zz(reached_root _ _)Init Body Lf)as(((Sz & _) & _ & Arena & _) & B & T & Keep & Slots & stop & Le & _ & _ & _ & _ & Hs & Lim & _).
destruct Arena as(h & fp & sp & (Hh & _) & _ & _ & _ & _ & _ & Align & _).
unfold heap_ptr_at in Hs;rewrite Hh in Hs;injection Hs as <-.
rewrite G in B,T;rewrite Mem in Keep;unfold gas_cell in Slots;rewrite Mem in Slots.
exact(conj(proj1 Sz)(conj B(conj T(conj Keep(conj Slots(ex_intro _ h(conj Hh(conj Align(conj Le Lim))))))))). }
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a out _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & HH & _)]).
- exact(Transfer z _ Run Logic.I).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Mz:mapped z)by exact(mapped_preserved _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(caught_handler_body u out exn(proj1 Mz)Er Handler)as(err & ls & v & rv & -> & Arg & Body & End).
set(entry:=set_locals ls(dec_clock u))in *.
assert(Pre:log_footprint a entry ev rec hp Q)by exact(Transfer z _ Run eq_refl).
destruct Pre as((Ev & Cur & Empty & _) & B & T & Keep & Slots & stop & Hs & Align & Bounds).
destruct(exception_frame_keys entry v ev rec err rv(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Body)as(Keys & Words).
pose proof(executing_stack_floor a ev rec St)as Rlo.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(MemO:memory out=memory v)by exact(f_equal (@memory 64 F)End).
assert(GO:globals out=globals v)by exact(f_equal (@globals 64 F)End).
split;[exact(proj1(proj1(proj1(light_log_dispatch start a out ev rec l op Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call))))|].
rewrite GO,(Keys(strlit "bs")ltac:(cbn;tauto)),(Keys(strlit "ts")ltac:(cbn;tauto)).
split;[exact B|split;[exact T|split]].
+ intros c A;rewrite MemO,Words;[exact(Keep c A)|].
specialize(Below c A);split;[intros i I E;subst c;rewrite Off in Below by(cbn in I;intuition lia);lia|intros ->;lia].
+ split.
* intros i I;rewrite<-(Slots i I);unfold gas_cell;rewrite MemO;apply Words;split.
-- intros j' J' E;apply(f_equal w2n)in E;rewrite !Off in E by(cbn in J';intuition lia);cbn in J';intuition lia.
-- intro E;apply(f_equal w2n)in E;rewrite Off,R32 in E by lia;lia.
* exists stop;split;[unfold heap_ptr_at;rewrite GO,Keys by(cbn;tauto);exact Hs|exact(conj Align Bounds)].
Qed.

(* A scratch log vector is already above the message. For a grown vector
   only the lower edge of the allocation matters to these two reads. *)
Definition log_target_floor {F}(a:state 64 F) ev (msg:word 64):=
forall l data,gas_cell a ev 88=panSem.Word l ->gas_cell a l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+40<=w2n data.

Lemma log_target_cells {F}(start a out:state 64 F) ev rec l op bs tx msg fence first owns:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state a ev rec ->watched_logs(state_frame a)ev rec l ->
placed_frame_buffer a ev ->guest_arenas a ->copy_ready a ->evaluate(frame_dispatch_call,a)=(None,out) ->
runtime_tables_owning a bs tx msg fence first owns ->
gas_cell out ev 112=gas_cell a ev 112 /\
(log_target_floor a ev msg ->gas_cell out msg 32=gas_cell a msg 32).
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call
(hp & old & fresh & warm & H & _ & Max & _ & _ & _ & Size & Room & _).
change(w2n heap_limit)with scratchStart in Max.
assert(Storage:frame_log_storage a ev l hp (fun c=>log_target_floor a ev msg /\c=(msg+n2w 32)%w)).
{ change(watched_logs a ev rec l)in Logs.
destruct Logs as((_ & l' & data & n & cap & Slot & Vec & Low & High & Pos & Fit & End & _) & _ & Ptr).
rewrite Ptr in Slot;injection Slot as <-.
exists data,n,cap;refine(conj H(conj Max(conj Vec(conj Pos(conj Fit(conj Low(conj High(conj End _)))))))).
intros c (Floor & ->);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia).
split;[lia|left].
destruct(N.lt_ge_cases (w2n data) scratchStart)as[Heap|Scratch];[|lia].
specialize(Floor l data Ptr (proj1 Vec) Heap);lia. }
destruct(watched_log_footprint start a out ev rec l op hp _ Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call)
as(_ & _ & _ & Keep & Slots & _).
exact(conj (Slots 112 (or_introl eq_refl))(fun Floor=>Keep _ (conj Floor eq_refl))).
Qed.
End Qz2ec8.

Module Qz2ec9.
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
Import Qz1f59 Qzdb Qz1b09 Qz1f52 Qz2ea2 Qz2ec8 Qz1b0a Qz50.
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
End Qz2ec9.

Module Qz2eca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20c9 Qz2010 Qz1c12 Qz437 Qz2da Qz1403 Qz13d6 Qz13ce Qz1bf Qze5 Qzd8a Qz113c Qz1bed Qz2012 Qz1c97 Qz2069 Qz17 Qz2011 Qz1c72 Qz1c68 Qz1bfd Qz1bff Qz1c08 Qz4eb Qz200e Qz1c0b Qz7e Qz5 Qz1d Qz1b14 Qz1414 Qz1c09 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Lemma packet_memory_bank input ctxt s0 k a u v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start frame_dispatch_call a ->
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
mapped start ->reached Qz1d.entry_call start frame_dispatch_call a ->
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
End Qz2eca.

Module Qz2ecb.
Import Qz2ea4.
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
Import Qz1b0f Qz1bae Qz1cd4 Qz1be3 Qz1be6 Qz22dd Qz2247 Qz2095 Qz1bfe Qz1bf6 Qz2f5 Qz2da Qz13d2 Qz13d6 Qz1b19 Qz1bf Qz46 Qz1b09 Qz2e3 Qz22 Qz99a Qz1702 Qz1703 Qz1ba9 Qz1baa Qz1bed Qz17 Qz13a3 Qz90 Qz1b00 Qz1b10 Qz1b03 Qz7e Qz2ea5 Qz2ea3 Qz1b0a Qzf0b Qz5 Qz67b Qz1d Qz1b14 Qz9ec Qz6b7 Qzc6c Qz162 Qz1c56 Qz1c57 Qz4b.
Import Qz1bff Qz1bfd Qz113c Qz5f.
Import Qz2eca Qz20c9 Qz436 Qz1c0b Qz4eb Qz437 Qz2069.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst dispatcher.

(* Memory operations, arithmetic, BLOCKHASH and TLOAD each preserve the words above the root message.
   Share the proof that this covers all relocated packet arrays. *)
Theorem packet_arithmetic_keeps input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l (byte:word 8) bs tx msg fence first owns PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call a ->(((read_arithmetic byte \/w2n byte=64) \/w2n byte=92) \/read_memory_code a (w2n byte)) ->w2n sponge_frontier<=w2n bs ->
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
(* relocated heap words lie above the workspace *)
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
reached Qz1d.entry_call start frame_dispatch_call a ->(((read_arithmetic byte \/w2n byte=64) \/w2n byte=92) \/read_memory_code a (w2n byte)) ->w2n sponge_frontier<=w2n bs ->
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
End Qz2ecb.

Module Qz2ecc.
Import Qz2ea4.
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
Import Qz1cd4 Qz21c2 Qz20c9 Qz437 Qz13d6 Qz13ce Qz436 Qz1bf Qze5 Qz113c Qz22 Qz2069 Qz17 Qz1911 Qz7e Qzf0b Qze5f Qz5 Qz1a3 Qz1d Qz162 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The priced and memory cases share one table frame. The latter can
   touch the sponge workspace, so use only the interval starting at bs. *)
Lemma packet_read_regions input ctxt s0 k a out ev rec (op:word 8) bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call a ->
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

Import Qz2095 Qz2e3 Qz13a3 Qz2ea5 Qz2ea6 Qz2ecb Qz2ea3 Qz1b19.

Lemma packet_nonwriter_owner input ctxt s0 k a out root stack ev rec tail l (op:word 8) bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call a ->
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
End Qz2ecc.

Module Qz2ecd.
Import Qzdb.
Import Qz2ea4.
Import Qz457.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f46 Qz1b68 Qz2095 Qz1a59 Qz437 Qz13d2 Qz13d3 Qz13cd Qz1b19 Qz1f52 Qz1bf Qz46 Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qzd8a Qz22 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz2c4 Qz2ff Qz1c3f Qz1c41 Qz60f Qz62f Qz10 Qz1c40 Qz1911 Qz1ffd Qz1fed Qz1ecd Qz1b2a Qz1be8 Qz7e Qz50 Qz51 Qz2e8e Qz2ecb Qz2ea5 Qz2ea2 Qz2ea3 Qz1a3 Qzf0b Qz5 Qz1fcf Qz1d Qzc Qz2cd Qz1b67.
Import Qz1f55 Qz113c.
Import Qz20c9 Qz436.
Import Qz2094 BBCopy Qz1414.
Import Qz2ea6 Qz2ecc Qz21c2.
Import Qz1be7 BBPc Qz457.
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
state_frame a=state_frame x ->reached Qz1d.entry_call start frame_dispatch_call a ->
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
forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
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
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
Aux x ->banked_buffer_head start x ->packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
(cleanup_step(dec_clock x)y j ->gas_cell y msg 32=gas_cell x msg 32 /\packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~(((read_arithmetic op \/w2n op=64) \/w2n op=92) \/read_memory_code a (w2n op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
reached driver head frame_dispatch_call a ->lower<=clock u ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y).
End Qz2ecd.

Module Qz2ece.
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
Import Qz1d6c Qz2264 Qz2229 Qz222c Qz2261 Qz281c Qz281e Qz281f Qz274e Qz2226 Qz2824 Qz2822 Qz228d Qz221a Qz2260 Qz257f Qz2827 Qz2828 Qz222b Qz20b8 Qz24c5 Qz24c7 Qz242d Qz2222 Qz1f4f Qz24ca Qz109f Qz319 Qzdb Qz3 Qz2a5 Qz1cad Qz436 Qz1bf Qz46 Qz1b09 Qzd8a Qz113c Qz22 Qz31a Qz45b Qz1c9a Qz191 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz50 Qz843 Qz1b0a Qz1a3 Qz5 Qz67b Qz1181 Qz100d Qz1d.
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
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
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
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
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
Qz7e.entry_call x f args body ls rt ->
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
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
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
Qz7e.entry_call x(strlit "emit_transfer_log")args body ls rt ->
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
1-4: exact(Q ltac:(cbn[Qz2822.destruct_queries map In];auto) At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(deletion_site_rj s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X & C & Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.

Theorem indexed_destruct_chain_complete input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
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
End Qz2ece.

Module Qz2ecf.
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
Import Qz1d6c Qz2264 Qz2229 Qz222c Qz2261 Qz281c Qz281e Qz281f Qz274e Qz2226 Qz2824 Qz2822 Qz228d Qz221a Qz2260 Qz257f Qz2827 Qz2828 Qz222b Qz20b8 Qz24c5 Qz24c7 Qz242d Qz2222 Qz1f4f Qz24ca Qz109f Qz319 Qzdb Qz3 Qz2a5 Qz1cad Qz436 Qz1bf Qz46 Qz1b09 Qzd8a Qz113c Qz22 Qz31a Qz45b Qz1c9a Qz191 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz50 Qz843 Qz1b0a Qz1a3 Qz5 Qz67b Qz1181 Qz100d Qz1d.
Import SourceSemantics.
Import Qz2ece Qz1ba9 Qz1c95 Qz1f25 Qz1403 Qz22 Qz1d.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call s ->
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
destruct(indexed_destruct_chain_complete input ctxt s0 k frame_dispatch_call s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms (reached_root _ _) Fetch B0 Loc Order Floor Cut Init Journal Log Pb Apart t Run)as(((X & _) & _ & Obs) & Bt).
exact(conj(conj X Obs)Bt).
Qed.
End Qz2ecf.

Module Qz2ed0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz3 Qzf91 Qz2f4 Qz17 Qz2076 Qz31f Qz7e Qz255 Qz5 Qzf70 Qz2077 Qz2075.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.

Import Qz2ff Qz1 Qzf94 ReachKey Qzf87 Qz971 Qzf6c Qzf89 Qz2074 Qz1f2a Qz51 Qz50 Qze5 Qz4b Qz1a3 Qz19d.
End Qz2ed0.

Module Qz2ed1.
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

Import Qz236f Qz684 Qz2ff Qz1a3 Qz19d Qz971 Qzf89 Qz51 Qz2ed0 Qz1cd9 Qz236e.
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
End Qz2ed1.

Module Qz2ed2.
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
Import Qz9ec Qz3 Qz5 Qz17 Qze5 Qzd6c Qz5f Qz4b Qz43e Qz2f6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz2072 Qz1f25 Qz1f29 Qz1cb1 Qz2a5 Qz484 Qz1198 Qz1d6a Qz440 Qz5ef.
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
End Qz2ed2.

Module Qz2ed3.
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
Import Qz9ec Qz3 Qz5 Qz17 Qze5 Qzd6c Qz5f Qz4b Qz43e Qz2f6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz2072 Qz1f25 Qz1f29 Qz1cb1 Qz2a5 Qz484 Qz1198 Qz1d6a Qz440 Qz5ef.

Import SourceSemantics.
Import Qz2ed2 Qz1f28 Qz1f2a Qz1d Qz60f Qz436 Qz115a Qzdfe Qz1 Qz1192 Qz22 Qz2ff Qz1a3 Qz7e Qz1d6c Qz50 Qzf17 Qz1cb5 Qz946 Qz222e Qz1a2 Qz1d75 Qza12 Qz11b4.


Import Qz2235 Qz1161 Qz118d Qz51.
Lemma lookup_indexes_frame {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
state_frame y=state_frame x ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E H;exact(lookup_indexes_data x y _ _ _ _ _ _ _ _ _ _ _ _ H (f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)).
Qed.

Theorem local_ext_indexes input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia) Sponge Rm Cache Idx Order eq_refl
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
End Qz2ed3.

Module Qz2ed4.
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
Import Qz9ec Qz3 Qz5 Qz17 Qze5 Qzd6c Qz5f Qz4b Qz43e Qz2f6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz2072 Qz1f25 Qz1f29 Qz1cb1 Qz2a5 Qz484 Qz1198 Qz1d6a Qz440 Qz5ef.

Import SourceSemantics.
Import Qz2ed2 Qz1f28 Qz1f2a Qz1d Qz60f Qz436 Qz115a Qzdfe Qz1 Qz1192 Qz22 Qz2ff Qz1a3 Qz7e Qz1d6c Qz50 Qzf17 Qz1cb5 Qz946 Qz222e Qz1a2 Qz1d75 Qza12 Qz11b4.

Import Qzdb Qz46.
Theorem light_ext_code_target input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
D (Qz1a3.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Fe Gap RMen target Kp Kaddr Spen SpLo SpRec Ien)as Iz.
pose proof(proj1(account_records_effect input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(qbb_frame o z u1 ev rec eq_refl Iz)as I1.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
pose proof Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(High:w2n(ev+n2w 112)%w=w2n ev+112)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ptr:gas_cell z ev 112=gas_cell ex ev 112).
{ exact(get_account_high_k input ctxt s0 k en z v1 (ev+n2w 112)%w sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In) RMen target Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia)). }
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

Theorem light_ext_code input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2ed4.

Module Qz2ed5.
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
Import Qz9ec Qz3 Qz5 Qz17 Qze5 Qzd6c Qz5f Qz4b Qz43e Qz2f6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz2072 Qz1f25 Qz1f29 Qz1cb1 Qz2a5 Qz484 Qz1198 Qz1d6a Qz440 Qz5ef.

Import SourceSemantics.
Import Qz2ed2 Qz1f28 Qz1f2a Qz1d Qz60f Qz436 Qz115a Qzdfe Qz1 Qz1192 Qz22 Qz2ff Qz1a3 Qz7e Qz1d6c Qz50 Qzf17 Qz1cb5 Qz946 Qz222e Qz1a2 Qz1d75 Qza12 Qz11b4.


Import Qz2ed4 Qz2255 Qz1f24 Qzde9 Qz162 Qzf8d Qze7e Qz481 Qz45b Qz51.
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

Import Qzdb Qz46.
Theorem light_price_target input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(cost_program)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(light_ext_code_target input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge Fe Gap (qbb_data o ex en ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))
(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(read_indexes_state_frame ex en _ _ eq_refl Idx)Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as((W & Buf) & Slot).
split;[|exact Slot].
exact(conj W(conj Buf(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End Qz2ed5.

Module Qz2ed6.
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
Import Qz9ec Qz3 Qz5 Qz17 Qze5 Qzd6c Qz5f Qz4b Qz43e Qz2f6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz2072 Qz1f25 Qz1f29 Qz1cb1 Qz2a5 Qz484 Qz1198 Qz1d6a Qz440 Qz5ef.

Import SourceSemantics.
Import Qz2ed2 Qz1f28 Qz1f2a Qz1d Qz60f Qz436 Qz115a Qzdfe Qz1 Qz1192 Qz22 Qz2ff Qz1a3 Qz7e Qz1d6c Qz50 Qzf17 Qz1cb5 Qz946 Qz222e Qz1a2 Qz1d75 Qza12 Qz11b4.


Import Qz2ed4 Qz2255 Qz1f24 Qzde9 Qz162 Qzf8d Qze7e Qz481 Qz45b Qz51.

Import Qz2ed5 Qz461 Qz1bf Qz248 Qz31f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Definition code_read_seed(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first /\
read_indexes en bs tx /\has_word en(strlit "addr")target /\lookup_key en bs tx target.

Import Qzdb.
Definition launch_target (o:S) ev rec(x:S):=rjbL o ev rec x /\gas_cell x ev 112=gas_cell o ev 112.
Lemma light_read_anch_target input ctxt s0 k lower(a u e o:S) ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz7e.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->rjbL o ev rec z /\gas_cell z ev 112=gas_cell x ev 112.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Site Rp)as Re.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz7e.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(rjbL o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
exact(proj1(light_read_anch_target input ctxt s0 k lower a u e o ev rec mark body site f args
D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)).
Qed.
End Qz2ed6.

Module Qz2ed7.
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

Import Qz236f Qz684 Qz2ff Qz1a3 Qz19d Qz971 Qzf89 Qz50 Qz51 Qz2ed1 Qz2ed0 Qz1a2 Qzf6c Qzf70 Qz1cd9 Qz236e.


Import Qz22 Qz4b Qz2ed3 Qz60f Qz436 Qzdfe Qz11b7 Qz1d Qz946.
Import SourceSemantics.
Import extra.

Lemma local_price_indexes input ctxt s0 k s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start cost_program s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2ed7.

Module Qz2ed8.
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

Import Qz236f Qz684 Qz2ff Qz1a3 Qz19d Qz971 Qzf89 Qz50 Qz51 Qz2ed1 Qz2ed0 Qz1a2 Qzf6c Qzf70 Qz1cd9 Qz236e.


Import Qz22 Qz4b Qz2ed3 Qz60f Qz436 Qzdfe Qz11b7 Qz1d Qz946.
Import SourceSemantics.
Import extra.


Import Qzd6c Qz2ed6 Qz2ed7.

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
Qz7e.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->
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
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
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
End Qz2ed8.

Module Qz2ed9.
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

Import Qz236f Qz684 Qz2ff Qz1a3 Qz19d Qz971 Qzf89 Qz50 Qz51 Qz2ed1 Qz2ed0 Qz1a2 Qzf6c Qzf70 Qz1cd9 Qz236e.


Import Qz22 Qz4b Qz2ed3 Qz60f Qz436 Qzdfe Qz11b7 Qz1d Qz946.
Import SourceSemantics Parameters.
Import extra.


Import Qzd6c Qz2ed6 Qz2ed7.


Import Qz2ed8 Qz46 Qz1f2a Qz31c.
End Qz2ed9.

Module Qz2eda.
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

Import Qz236f Qz684 Qz2ff Qz1a3 Qz19d Qz971 Qzf89 Qz50 Qz51 Qz2ed1 Qz2ed0 Qz1a2 Qzf6c Qzf70 Qz1cd9 Qz236e.


Import Qz22 Qz4b Qz2ed3 Qz60f Qz436 Qzdfe Qz11b7 Qz1d Qz946.
Import SourceSemantics Parameters.
Import extra.


Import Qzd6c Qz2ed6 Qz2ed7.


Import Qz2ed8 Qz46 Qz1f2a Qz31c.

Import Qz2ed9 Qz2077 Qz255 Qz2078 Qz11d2 Qz1569.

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
Import Qz236d Qz224f Qzf94 Qzd62 Qz3 Qz1 Qzf91 Qzf90 Qzf8d Qz159 Qz2f4 Qze5 Qz11d2 Qz1192 Qz11bf Qz431 Qz4bf Qz11b4 Qz17 Qz11d3 Qzf88 Qzf8f Qzf93 Qz1d36 Qz11bd Qz31f Qz7e Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz236f Qz684 Qz2ff Qz1a3 Qz19d Qz971 Qzf89 Qz50 Qz51 Qz2ed1 Qz2ed0 Qz1a2 Qzf6c Qzf70 Qz1cd9 Qz236e.


Import Qz22 Qz4b Qz2ed3 Qz60f Qz436 Qzdfe Qz11b7 Qz1d Qz946.
Import SourceSemantics Parameters.
Import extra.


Import Qzd6c Qz2ed6 Qz2ed7.


Import Qz2ed8 Qz46 Qz1f2a Qz31c.

Import Qz2ed9 Qz2077 Qz255 Qz2078 Qz11d2 Qz1569.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=masked_operand_name op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(masked_operand_name op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.

Import Qz2eda Qz1f24 Qz461 Qz1bf Qz2080 Qz13ce Qz5f Qzf0a Qz1ad2 Qz2bf Qz946.

Lemma handler_setup_writer f:member_name setup_writers f=true ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->
f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost".
Proof.
intros M A B;apply member_name_in in M;cbn[setup_writers map List.In]in M.
destruct M as[<-|[<-|[<-|[<-|[]]]]];auto;contradiction.
Qed.

Definition handler_lookup_layout (a:S)bs pl rows n bo arr tx log builder msg fence first:=
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\lookup_handles a bs pl rows n bo arr tx log builder msg fence first.
End Qz2edb.

Module Qz2edc.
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
Import Qz1d6c Qz21e4 Qz2264 Qz227d Qz221b Qz221a Qz222b Qz24c6 Qz24c5 Qz24c7 Qz242d Qz1f4f Qzdb Qz3 Qz436 Qz1bf Qz1b09 Qzd8a Qz2ece Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz162.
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
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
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
End Qz2edc.

Module Qz2edd.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzf0a Qzc30 Qz843 Qzd6c Qzf0b Qz9fd Qz6b0 Qz162 Qz15ef.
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
End Qz2edd.

Module Qz2ede.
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
Import Qz242d Qzf0a Qzdb Qz1b19 Qz1bf Qz22 Qz2ecf Qz2edb Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz2edc Qz2edd Qz1b0a Qz5 Qz1d.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call s ->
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
(* This observation concerns the active recipient only. Forget the
    suspended packets before applying the existing dispatch theorem. *)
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
End Qz2ede.

Module Qz2edf.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e65 Qz1e66 Qz1db0 Qz99a Qz99b Qz46b Qz1d Qz19d Qz7e Qz17 Qz3 Qz5 Qz31f Qz9ec Qz437 Qz22 Qzd6c Qz4b Qz1181 Qzdfe Qz1502 Qz17ad Qz1ead Qz320 Qz1179 Qz2ff Qz1a3.
Import Qz17a7 Qz50 Qz51.
Import Qz226b Qz23fe Qz242d Qz1702 Qz1baa Qz1eb6 Qz1 Qz1bf Qz6b7 Qzd59 Qz2f5 Qzd57.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem dispatch_table_bounds input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d body en ->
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
destruct(initialized_tail_journal start st M (Qz437.declaration_base _ _ _ D) Visit)as(buf & actual & stop & (_ & _ & Cap & _) & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ en D Site Later)as(base & BG & K).
rewrite B in BG;injection BG as <-.
pose proof(block_key_above_record bs ltac:(lia)).
split;[split;lia|]. split;[exact K|]. split;[lia|]. split;[exact High|].
rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.

Theorem indexed_commit_high input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->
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
Import Qz2276 Qz22b1 Qz2272 Qz3 Qz2edf Qz1bf Qz17 Qz7e Qz1eb4 Qz5 Qz67b Qz1181 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.

Theorem child_indexed_destroy input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first ca ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->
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
Import Qz1cb5 Qz993 Qz2f9 Qz2a0 Qz3 Qz1 Qze7e Qz1bf Qze5 Qz1cb4 Qz1cb3 Qz1cb1 Qz248 Qz22 Qz1f29 Qz2072 Qz1f25 Qz1f28 Qz1f24 Qz1f2a Qz17 Qz946 Qz90 Qz1195 Qze93 Qz195 Qz2ff Qz60f Qz19d Qz31f Qzeb5 Qz7e Qz461 Qzf17 Qz50 Qz684 Qza12 Qz2041 Qz1a3 Qzd6c Qz5 Qz1d6a Qzae9 Qzf76 Qz1d Qz6b0 Qz1a2 Qz115f Qz1194.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

(* A resident address can sit between an old header and a relocated array.
   Keep the same separation witness through both marks. *)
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
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->readable_phase true en tx target ->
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
(Qz1a3.reached_trans _ _ _ _ _ _ Visit Where) Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite <-H1;change(memory(state_frame result)addr=memory(state_frame after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.

Theorem readable_account_high input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_phase true s tx key ->has_word s(strlit "addr")key ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(readable_optional_high input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.

Theorem readable_account_light input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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

(* get_account invocations keep banks and buffer, given at each actual invocation: the entry reached from start,
   the actual clock cutoff at its end, and the runtime seeds; EvmErr is impossible (dispatch_nonfee). *)
Lemma readable_inv_light input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory) ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
mapped start' ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
(forall x p ls rt r z,reached root start' site x ->Qz7e.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
reached Qz1d.entry_call start(function_body guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z /\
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz7e.entry_call x(strlit "get_account")args p ls rt ->readable_rt(set_locals ls(dec_clock x))) ->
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
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->Qz7e.entry_call x'(strlit "get_account")args p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->
reached Qz1d.entry_call start(function_body guestFn_get_account)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\readable_rt(set_locals ls'(dec_clock x'))).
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
End Qz2ee1.

Module Qz2ee2.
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
Import Qz1cb5 Qz22b1 Qz2400 Qz2222 Qz1a59 Qz233a Qz3 Qz1 Qz436 Qz1176 Qz946 Qz60f Qz7e Qz51 Qz1a3 Qz5 Qz67b Qz1181 Qz1d Qz162.
Import Qz1ebf Qz242d Qz2401 Qz23f2 Qz2345 Qz2ff Qzde9 Qz50 Qz17 Qz2edf Qz2404 Qz1bf Qzd59 Qz2ee1.
Import Qzd63 Qzd6b Qze58 Qzd66 Qzefa Qz116a Qz9fd Qz889 Qz6b5 Qz6b0 Qz183 Qzc30 Qze1d.
Import Qzd6c Qz1170 Qz115a Qzdb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem indexed_getter_separated input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call boot getter s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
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
reached Qz1d.entry_call boot frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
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
End Qz2ee2.

Module Qz2ee3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz464 Qzdb Qz3 Qz1e71 Qz1ea6 Qz1eca Qz1 Qz17e Qzd57 Qz17 Qza4 Qz2ff Qz50 Qz51 Qz19d Qz7e Qz65a Qzd6c Qz1a3 Qz5 Qz9ec Qz6b7 Qz1a2 Qz1ecb Qz4b.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation set_account := (function_body guestFn_set_account).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation journal_set := (function_body guestFn_jset).
Local Abbreviation storage_key := (function_body guestFn_sk_make).

Import SourceSemantics.
Import Qz1ecc Qz1db0 Qzd59 Qz2f5 Qz99a Qz1e65 Qz437 Qz1d Qz22.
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
mapped start ->reached Qz1d.entry_call start commit en ->
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
nonce_layout en R log ->commit_layout_sites en R bs log.
Proof.
intros D start M Visit R (J & Writes & Clear).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Ce.
assert(Binding:forall body u,(body=journal_set \/body=journal_del) ->reached commit en body u ->journal_binding u log).
{ intros body u Kind At.
destruct(reached_journal_entry_layout start u body M (Qz437.declaration_base _ _ _ D)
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
End Qz2ee3.

Module Qz2ee4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e65 Qz1db0 Qzced Qz99a Qz99b Qz9e2 Qz46b Qz9e5 Qz2f5 Qz1d Qz19d Qz7e Qz17 Qz3 Qz5 Qz1a3 Qz31f Qz9ec Qz6b7 Qz5db Qz5d9 Qz1ba7 Qz1ba8 Qzd57 Qzd59 Qz437 Qz22 Qzd6c Qz4b.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz2ee3 Qz1e66 Qz1502 Qz1ecc Qz1e71 Qz1e72 Qz2ff Qz51 Qz50.
Local Opaque guest_table guestAst.
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_set := (function_body guestFn_jset).

Example write_after_init:
before_cut tail_marker ProofBatch0086.Qz1db0.journal_entry_mark
ProofBatch0086.Qz1db0.before_journal_name journal_set=false.
Proof. vm_compute;reflexivity. Qed.

Theorem nonce_writer_bounds input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start commit en ->
(body=journal_set \/body=clear_storage) ->reached commit en body u ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\w2n(block_key_address bs)+64<=w2n tx.
Proof.
intros D start Root Kind Visit J (hp & old & fresh & warm & _ & _ & Limit & Positive & TF & FM & MF & End & B & T & _).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Bad:before_cut tail_marker ProofBatch0086.Qz1db0.journal_entry_mark
ProofBatch0086.Qz1db0.before_journal_name body=false).
{ destruct Kind as[->| ->];[exact write_after_init|exact destroy_requires_initialization]. }
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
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
mapped start ->reached Qz1d.entry_call start commit en ->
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
End Qz2ee4.

Module Qz2ee5.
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
Import Qz17 Qz1d Qz43d Qz5d5 Qz43b Qz31c Qz316 Qz319 Qz1ad Qz5f Qz43c Qz2f4 Qz1a3 Qz7e Qz19d Qz31f Qz43a Qz431 Qz434 Qz437 Qz22 Qz5.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz117c Qz3.
Definition nonce_observer(p:prog 64):=match p with
|DecCall k One f [Var Local addr] _ =>
bool_decide(k=strlit "a") && bool_decide(f=strlit "get_account") && bool_decide(addr=strlit "addr")
|_=>false end.
Example nonce_heap_checks:
forallb(excluded_entry nonce_observer Qz43b.writer_family)(functions guestAst)=true /\
forallb(excluded_entry nonce_observer init_only)(functions guestAst)=true /\
excludes_site nonce_observer init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem initialized_nonce_heap {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start(function_body guestFn_increment_nonce)s ->
heap_in_range s.
Proof.
intros M Base Hit.
destruct nonce_heap_checks as(Writers & Init & First).
exact(source_heap_region start s nonce_observer (function_body guestFn_increment_nonce) M
Base Writers Init eq_refl eq_refl First eq_refl Hit).
Qed.
End Qz2ee5.

Module Qz2ee6.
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
Import Qz72 Qz3 Qz2a5 Qz119d Qz356 Qz17 Qz390 Qz119b Qz5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* is_account_alive keeps ev, cur_cont, evm_empty and frame_mem_ptr. *)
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
Import Qz2ee6 Qz440 Qz464 Qz3 Qz5ef Qz2f6 Qz1 Qze7e Qz1bf Qze5 Qz1cb3 Qz1cb1 Qz43e Qz248 Qz22 Qz1f29 Qz2072 Qz1f25 Qz1f28 Qz1f24 Qz1f2a Qz17 Qz946 Qz90 Qz2ff Qz60f Qz31f Qz7e Qz461 Qz1a3 Qz1161 Qzd6c Qz5 Qz1ab1 Qz1d6a Qz1d Qz1a2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem is_account_alive_light input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
mapped start' ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
(forall x p ls rt r z,reached root start' site x ->Qz7e.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
reached Qz1d.entry_call start(function_body guestFn_is_account_alive)(set_locals ls(dec_clock x)) /\lower<=clock z /\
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz7e.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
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
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->Qz7e.entry_call x'(strlit "is_account_alive")args p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->
reached Qz1d.entry_call start(function_body guestFn_is_account_alive)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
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
End Qz2ee7.

Module Qz2ee8.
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
Import Qz1cb5 Qz993 Qz2f9 Qz2a0 Qz3 Qz1 Qze7e Qze5 Qz1cb4 Qz1cb3 Qz1cb1 Qz248 Qz22 Qz1f29 Qz2072 Qz1f28 Qz1f24 Qz17 Qz946 Qz90 Qz1195 Qze93 Qz195 Qz2ff Qz60f Qz19d Qz31f Qzeb5 Qz7e Qzf17 Qz50 Qz684 Qza12 Qz2041 Qz1a3 Qzd6c Qz5 Qz1d6a Qzae9 Qzf76 Qz1d Qz6b0 Qz1a2 Qz115f Qz1194.

Import Qz2ee7 Qz2ee1 Qz1f2a Qz2e57 Qz1f25 Qz1bf Qz100d Qz1233 Qz45b Qz461.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition direct_seed root (h:S) f (Seed:S->Prop):=
forall site args x p ls rt,calls_here site f args ->lreach root h site x ->
Qz7e.entry_call x f args p ls rt ->Seed(set_locals ls(dec_clock x)).


Lemma direct_get_account input ctxt s0 k lower (a u h o:S) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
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
End Qz2ee8.

Module Qz2ee9.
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
Import Qz3 Qz2a5 Qz1cb4 Qz1cb1 Qz17 Qz944 Qz2c9a Qz390 Qz19d Qz7e Qzc2c Qz119b Qz5 Qz1a2.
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
End Qz2ee9.

Module Qz2eea.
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
Import Qz2ee2 Qz1181 Qz242d Qz1 Qz436 Qz2ee4 Qz2ee3 Qz2ee5 Qz319 Qz3 Qz1ecc Qz2ee8 Qz2ee9 Qz437 Qz1bf Qze5 Qz22 Qz1f29 Qzd57 Qz43d Qz1f25 Qz1f28 Qz1f2a Qz17 Qz946 Qz944 Qz2c9a Qz2ff Qz2ee1 Qz60f Qz31f Qz7e Qzf17 Qz50 Qz1233 Qz1a3 Qzd6c Qz5 Qz1d6a Qz100d Qz1d Qz9ec Qz162 Qz1a2.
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
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d nonce_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
pose proof(Qz437.declaration_base _ _ _ D)as Base.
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
+ exact(heap_run_post Qz1d.entry_call start 0 (proj1 Map)Base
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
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
End Qz2eea.

Module Qz2eeb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23f8 Qz2413 Qz198 Qzdb Qz3 Qz1 Qz1b Qz19d Qz7e Qz50 Qz1a3 Qz5.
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
End Qz2eeb.

Module Qz2eec.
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
Import Qz1002 Qzdf2 Qzdf0 Qzdb Qz3 Qz1569 Qz437 Qz1bf Qz46 Qze5 Qz248 Qz22 Qz1f25 Qz1f24 Qz17 Qz944 Qz63 Qz2ff Qz60f Qz63b Qz31f Qz7e Qz1233 Qz1a3 Qz5 Qz1d6a Qz100d Qz1d Qz1197 Qzdf1.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma direct_child_message input ctxt s0 k lower (a u h o:S) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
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
(Qz437.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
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
End Qz2eec.

Module Qz2eed.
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
Import Qz25b2 Qzdb Qz3 Qz95d Qz1 Qz46 Qze5 Qz4c Qz2bf Qz1ca7 Qz45f Qz1f26 Qz1f25 Qz1f28 Qz17 Qz481 Qz2ff Qz48b Qz31f Qz461 Qz51 Qz484 Qz96b Qz5 Qz1a2 Qz8c Qz64.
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
assert(NR:Qz8c.normal_or_return r).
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
Import Qz2c8 Qzd95 Qz3 Qz1cad Qz2e57 Qz2ee8 Qz2eec Qz2ee9 Qz2eea Qz1f27 Qz1bf Qze5 Qz248 Qz22 Qz1c13 Qz1f25 Qz1f28 Qz1f2a Qz17 Qz944 Qz2ff Qz60f Qz31f Qz7e Qz1233 Qz1a3 Qz5 Qz100d Qz1d Qz1c3a Qz1a2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).
Definition tail_effect f:=create_inc f ||bool_decide(f=strlit "child_message").
Example tail_covered:create_checked tail_effect prefix=true.
Proof. vm_compute;reflexivity. Qed.

Lemma tail_increment_nonce input ctxt s0 k lower (a u h o:S) ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest2 h ->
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

Import Qz13ce.
Definition tail_active (h:S):=exists ev rec,executing_stack_state h ev rec.
Definition tail_sites(o:S) ev rec (h:S):=
direct_seed prefix h(strlit "increment_nonce")nonce_seed /\
forall w last ex,tail_active h ->reached gc_rest2 h sc_call w ->qbb o ev rec w ->
evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.

Lemma tail_throw_light input ctxt s0 k lower (a u h last o:S) ev rec ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest2 h ->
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
End Qz2eee.

Module Qz2eef.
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
Import Qz1cb5 Qz1d6c Qz222e Qzd62 Qz3 Qz1 Qz1d75 Qz436 Qze5 Qz22 Qz1192 Qz1f25 Qz1f28 Qz11b4 Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz7e Qz115a Qzf17 Qz1a3 Qz1198 Qzd6c Qz5 Qz1d6a Qz1d Qz1a2 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Theorem ext_read_above_record input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
(Qz1a3.reached_trans _ _ _ _ _ _ At In) RMen _ Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia))as Kz.
pose proof(proj1(account_records_effect input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Sponge target Kp Kb Kaddr RMen))as RMz.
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

Theorem ext_read_frame input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2eef.

Module Qz2ef0.
Import Qz1d6a.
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
Import Qz25b2 Qz2255 Qzd62 Qzdb Qz3 Qz1 Qzf8d Qz2eef Qz436 Qz46 Qze5 Qz22 Qz1192 Qz2072 Qz1f28 Qz2ed4 Qz2ed5 Qz1f24 Qz11b4 Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz7e Qz115a Qzf17 Qz96b Qz1a3 Qzd6c Qz5 Qz1d.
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
Theorem price_above_record input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(cost_program)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ At In)as Re.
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

Theorem price_room input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(cost_program)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2ef0.

Module Qz2ef1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qze5 Qz46 Qz96b Qzdb Qz2ef0 Qz1f25 Qz1f28 Qz51 Qz2eed.
Import Parameters SourceSemantics.
Open Scope N_scope.

(* The same high-memory frame protects stack capacity and the message slot. *)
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
End Qz2ef1.

Module Qz2ef2.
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
Import Qz1002 Qz319 Qzdf2 Qzdf0 Qz3 Qz1cad Qz2ee4 Qz2ee8 Qz2ee2 Qz2eec Qz2ee9 Qz2ee5 Qz2eea Qz2eed Qz1f27 Qz2eee Qz1569 Qz437 Qz1bf Qze5 Qz248 Qz22 Qz43d Qz1f25 Qz1f28 Qz1f2a Qz17 Qz946 Qz944 Qz63 Qz2c9a Qz2ff Qz2ee1 Qz60f Qz2ef0 Qz63b Qz31f Qz7e Qzf17 Qz50 Qz1233 Qz96b Qz1a3 Qz5 Qz1d6a Qz100d Qz1d Qz162 Qz1a2 Qzdf1.
Import Qz2ef1.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation nonce_body:=(function_body guestFn_increment_nonce).

Theorem nonce_room saved input ctxt s0 k(d s t o:S) ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d nonce_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
pose proof(Qz437.declaration_base _ _ _ D)as Base.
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
+ exact(heap_run_post Qz1d.entry_call start 0 (proj1 Map)Base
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest2 h ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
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
(Qz437.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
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
Import Qz22b1 Qz2404 Qz23fb Qz1a59 Qz2416 Qzd59 Qz198 Qzdb Qz1 Qz2ee0 Qz2eea Qz2eeb Qz436 Qz1bf Qze5 Qz1f29 Qz1f25 Qz1f28 Qz17 Qz946 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1d6a Qz1181 Qz1d Qz4b.
Import Qz2ef2 Qz2ef1.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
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
End Qz2ef3.

Module Qz2ef4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23f7 Qz198 Qz3 Qz1 Qze7a Qz7e Qz50 Qz5 Qzfcd Qz1c3c Qz8c Qz131.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz25b Qz944 Qzef1 Qz1f27 Qz51 Qz17 Qz1a3.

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
End Qz2ef4.

Module Qz2ef5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz22b1 Qz240a Qz198 Qzdb Qz3 Qz1 Qz2ef3 Qz2ef4 Qz1f27 Qz436 Qz1bf Qze5 Qz22 Qz1f25 Qz1f28 Qz17 Qz944 Qz25b Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d.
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
change(extra.OPT_MMAP(eval s)Qz240a.create_args=Some vs)in A.
cbn[Qz240a.create_args extra.OPT_MMAP eval]in A;rewrite Cm in A.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->
indexed_start w ->qbb o ev rec w ->
evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
exact(proj1(indexed_start_throw_parent input ctxt s0 k lower a u w last o ev rec ex
D U P Root Rd DRun Cut Fe Gap Seed I Run)).
Qed.
End Qz2ef5.

Module Qz2ef6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2213 Qz2c6a Qz2c5d Qz2a18 Qzce4 Qzcdb Qz21ed Qz865 Qz3 Qz1 Qz14f7 Qz437 Qz2212 Qz22 Qz1fc9 Qz2aa8 Qz869 Qz17 Qz2ff Qz7e Qz1a3 Qz5 Qz1d Qz2dd9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import panLang.
(* The first call in withdrawal_catalog_history is now a consequence of
   the checked arena invariants alone. *)
Theorem beacon_returned_catalog input ctxt s0 k b t bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start beacon_call_site b ->
evaluate(beacon_call,b)=(None,t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->
has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog b bo arr pl rows n bs cell ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros D start Checked Rb Run Ws Pl Low Cat.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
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
Import Qz464 Qz2221 Qz22b1 Qz1a59 Qz24b8 Qz233a Qz3 Qz1 Qz436 Qz22 Qz1192 Qz2ed3 Qz17 Qz946 Qz90 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz9ec.
Import Qz2ee6.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Import alignment.

Theorem created_alive_post input ctxt s0 k(en z:state 64 HostMemory.HostMemory) ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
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
End Qz2ef7.

Module Qz2ef8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzcec Qz9b7 Qz3 Qz2f5 Qz46b Qz99a Qzd18 Qz99b Qz9e3 Qz942 Qz19d Qz7e Qz890 Qz5 Qz1d Qzc97 Qzaea.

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
Local Definition before_names:=Eval vm_compute in preceding_functions 5000 [](preceding_calls Qz1d.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition witness_read_suffix(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.

Local Example witness_after_initialization:
forallb(cut_entry tail_marker witness_read_suffix before_name)(functions guestAst)=true /\
before_cut tail_marker witness_read_suffix before_name Qz1d.entry_call=true /\
before_cut tail_marker witness_read_suffix before_name (function_body guestFn_ws_storage_root_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example nibble_stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque functions keeps_key Qz2f5.entry_ok forallb.

Theorem create_root_nibble input ctxt initial k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start (function_body guestFn_ws_storage_root_of) s ->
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
End Qz2ef8.

Module Qz2ef9.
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

Import Qz2357 Qz2ef8 Qz235b Qz234c Qz1aa3 Qz1aaf Qzf76 Qzd6c Qz1f29 Qz1cb1 Qz1f28 Qz1f25 Qz1d6a Qz1a3 Qz50 Qze5 Qz1f2a Qz1 Qz946 Qzf17 Qz461 Qzcec.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Theorem deploy_storage_light input ctxt s0 k (s t o:S) ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deploy_checks s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz2ef9.

Module Qz2efa.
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

Import Qz2338 Qzd6c Qzf17 Qz2041 Qz2345 Qz11fa Qz1ccc Qz946.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem resident_account_tables input ctxt s0 k (en z:S) ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qz195.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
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
M0 (Qz437.declaration_base _ _ _ D) Root Post Ptr Align Lim ltac:(lia) eq_refl Tail Frame HighK)as(stop & Out).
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
Import Qz1cb5 Qz993 Qz2f9 Qz2a0 Qz3 Qz1 Qze7e Qze5 Qz1cb4 Qz1cb3 Qz1cb1 Qz248 Qz22 Qz1f29 Qz2072 Qz1f28 Qz1f24 Qz17 Qz946 Qz90 Qz1195 Qze93 Qz195 Qz2ff Qz60f Qz19d Qz31f Qzeb5 Qz7e Qzf17 Qz50 Qz684 Qza12 Qz2041 Qz1a3 Qzd6c Qz5 Qz1d6a Qzae9 Qzf76 Qz1d Qz6b0 Qz1a2 Qz115f Qz1194.

Import Qz2ee7 Qz2ee1 Qz1f2a Qz2e57 Qz1f25 Qz1bf Qz100d Qz1233 Qz45b Qz461.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz2ee8 Qz2ef9 Qz2efa Qz234c Qz944 Qzc2c Qz946 Qzf17 Qz1a3 Qz2041 Qz436 Qzd6c Qz1 Qz1f28.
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
reached Qz1d.entry_call start(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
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
Import Qz2ee6 Qz440 Qz464 Qz3 Qz5ef Qz2f6 Qz1 Qze7e Qz1bf Qze5 Qz1cb3 Qz1cb1 Qz43e Qz248 Qz22 Qz1f29 Qz2072 Qz1f25 Qz1f28 Qz1f24 Qz1f2a Qz17 Qz946 Qz90 Qz2ff Qz60f Qz31f Qz7e Qz461 Qz1a3 Qz1161 Qzd6c Qz5 Qz1ab1 Qz1d6a Qz1d Qz1a2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.


Import Qz2ee7 Qz2ee1 Qz1233 Qz100d Qz2ee8 Qz2efb Qz436 Qz22b0 Qzf0b Qz1192 Qz2041.
Import alignment.
Theorem is_alive_readable input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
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
End Qz2efc.

Module Qz2efd.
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
Import Qzd6b Qz22b1 Qz1a87 Qz1a56 Qz1f16 Qz6b5 Qz18ac Qzf77 Qz6b3 Qzdb Qz3 Qz1 Qz16f4 Qze20 Qz17 Qz17c6 Qzefa Qzf79 Qz15fe Qz1a5a Qzefd Qz15ee Qz1a52 Qzdea Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qzf76 Qz6b0 Qz162 Qzd66 Qz889 Qze1d.
Open Scope N_scope.

Local Abbreviation setter := (function_body guestFn_htab_set).

Local Opaque evaluate guest_table guestAst.

(* The two message tables have different key widths. The record
   binding identifies the owner even after an array relocation. *)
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
End Qz2efd.

Module Qz2efe.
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
Import Qz1156 Qzd6b Qz2a0 Qz2330 Qz22b1 Qz1a59 Qz2640 Qzdb Qz3 Qz1 Qz2efd Qz17c2 Qze5 Qz1192 Qz183 Qz2ed3 Qz17 Qzded Qz1aa7 Qz2e4 Qz50 Qz684 Qzf0b Qz5 Qz9fd Qz9ec Qz6b0 Qz152 Qzda Qz162 Qze1d Qze84 Qz11bb.
Import Qz21c2 Qz242d.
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
cbn[Qz2330.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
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
Import Qz1e5b Qzd6b Qz2f9 Qz2a0 Qzdb Qz3 Qz1 Qz1cad Qzd91 Qze5 Qz248 Qz1f29 Qz1f25 Qz1f28 Qz1f2a Qz17 Qz2e4 Qz1686 Qz31f Qz50 Qz843 Qz1233 Qz684 Qze51 Qz1684 Qzd6c Qz5 Qz1d6a Qz9fd Qz100d Qz6b0 Qz152 Qzda Qz162 Qzd66 Qze84 Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

(* The CREATE prefix never truncates the warm table. Its setter can
   protect the stack using just the ordinary reusable row invariant. *)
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
End Qz2eff.
