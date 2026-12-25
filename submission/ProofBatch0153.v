From Candidate Require Import ProofBatch0053 ProofBatch0094 ProofBatch0006 ProofBatch0000 ProofBatch0071 ProofBatch0002 ProofBatch0054 ProofBatch0056 ProofBatch0039 ProofBatch0051 ProofBatch0075 ProofBatch0040 ProofBatch0010 ProofBatch0044 ProofBatch0100 ProofBatch0057 ProofBatch0012 ProofBatch0064 ProofBatch0072 ProofBatch0106 ProofBatch0096 ProofBatch0014 ProofBatch0095 ProofBatch0055 ProofBatch0083 ProofBatch0021 ProofBatch0052 ProofBatch0004 ProofBatch0093 ProofBatch0089 ProofBatch0034 ProofBatch0001 ProofBatch0038 ProofBatch0007 ProofBatch0091 ProofBatch0065 ProofBatch0036 ProofBatch0111 ProofBatch0152 ProofBatch0124 ProofBatch0104 ProofBatch0080 ProofBatch0041 ProofBatch0022 ProofBatch0081 ProofBatch0082 ProofBatch0035 ProofBatch0073 ProofBatch0024 ProofBatch0123 ProofBatch0121 ProofBatch0068 ProofBatch0059 ProofBatch0069 ProofBatch0011 ProofBatch0013 ProofBatch0023 ProofBatch0060 ProofBatch0098 ProofBatch0101 ProofBatch0097 ProofBatch0120 ProofBatch0030 ProofBatch0119 ProofBatch0122 ProofBatch0084 ProofBatch0062 ProofBatch0099 ProofBatch0085 ProofBatch0066 ProofBatch0063 ProofBatch0074 ProofBatch0078 ProofBatch0045 ProofBatch0048 ProofBatch0049 ProofBatch0029 ProofBatch0028 ProofBatch0025 ProofBatch0043 ProofBatch0003 ProofBatch0042 ProofBatch0027 ProofBatch0050 ProofBatch0037 ProofBatch0032 ProofBatch0058 ProofBatch0076 ProofBatch0125 ProofBatch0088 ProofBatch0087 ProofBatch0108 ProofBatch0116 ProofBatch0141 ProofBatch0128 ProofBatch0109 ProofBatch0110 ProofBatch0129 ProofBatch0103 ProofBatch0031 ProofBatch0145 ProofBatch0077 ProofBatch0149 ProofBatch0090 ProofBatch0126 ProofBatch0132 ProofBatch0131 ProofBatch0070 ProofBatch0107 ProofBatch0144 ProofBatch0005 ProofBatch0067 ProofBatch0015 ProofBatch0117 ProofBatch0118 ProofBatch0016 ProofBatch0092 ProofBatch0130 ProofBatch0138 ProofBatch0139 ProofBatch0061 ProofBatch0115 ProofBatch0133 ProofBatch0137 ProofBatch0008 ProofBatch0026 ProofBatch0127 ProofBatch0114 ProofBatch0134 ProofBatch0086 ProofBatch0135 ProofBatch0142 ProofBatch0143 ProofBatch0009 ProofBatch0019 ProofBatch0020 ProofBatch0033 ProofBatch0046 ProofBatch0136 ProofBatch0112.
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
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Relations ZArith List Lia.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qz3f00.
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
Import Qzd65 Qz21de Qzd4 Qz1665 Qz4a Qzdcd Qze9a Qzefe Qz670 Qzc08 Qz185a Qz159 Qzd60 Qz8c5.

Import Qz8d5.
Import Qzc0c Qz6aa Qzebc Qzeed.
Import Qz24dc Qz12fe Qz184 Qz6f5.
Import Qz1848 Qz16fc.
Import Qz27bb Qz24a5.

Import Qz27bc Qz1282 Qz1299.
Import Qz2224 Qz1297 Qz1281.
Import Qz1c5b Qz217f Qz2223 Qz1f3a Qz129f Qz44f Qz184e Qz23 Qzd52 Qz1c50 Qz186f Qz185f Qz1c4f Qz5d5 Qze3 Qze99 Qz12ad Qz1e.
Import Qz27bd Qz27be Qz27ae Qz24dd Qz1860 Qzed2 Qz22ec.
Import Qz8c3 Qz1c6 Qz8d7 Qz8b7 Qz3 Qz1 Qz18 Qz185e Qze1c Qz2ac Qzcdb Qz81 Qzf19 Qz54 Qz203d Qze97 Qz5 Qz6a5 Qz2296.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz1c5b Qz27bf Qz2244 Qz27ae Qz22eb Qz220e Qz24cc Qz27c3 Qz186f Qze3 Qze99 Qze97.
Import Qz129a.
Import Qz1345 Qz24dc Qz24dd Qz27bc Qz27bb Qz22f3 Qz225e Qz2258 Qz12bf.
Import Qz229a Qz2a49 Qz2a43 Qz22f7 Qz1862 Qz21c0 Qz182f Qz44f Qz23 Qz12bc Qz24f9 Qz5d5 Qz81 Qz1e.
Import Qz3eea.
Import Qz30c9 Qz30cc.
Import Qze71 Qze6b Qz4f5 Qz26ba Qz8b7 Qz1ac0 Qze68 Qz3 Qz712 Qz2b5 Qz1 Qz1c2c Qzde Qz51 Qz50 Qz2c8 Qz1b44 Qzd52 Qz1c19 Qz1bec Qz477 Qz1715 Qz1c29 Qz1bef Qz1c2b Qz1b27 Qz18 Qz48e Qze67 Qz2ac Qz498 Qz31e Qz479 Qz55 Qz300a Qz3012 Qz3014 Qz2f40 Qz308e Qz30b5 Qz30ce Qz491 Qz1483 Qz5 Qz1010 Qz1577 Qz159 Qz173 Qz8f Qz4f.
Import Qz30b9 Qz30b8 Qzc08.
Import SourceSemantics Parameters.
Import SourceAllocation.
Import Qze68 Qz1bec Qz1715 Qz1b27 Qz3013 Qz3014.
Import Qz2e9 Qz10ff Qzd7f Qz1ac0 Qz1b26 Qz477 Qze0 Qz55 Qz2f41 Qz3015 Qz3012 Qz2f40 Qz1b4c.
Import Qz1c5b Qz21be Qz21bf Qz238f Qz252a Qz22eb Qz2351 Qz2500 Qz2e84 Qz2eb9 Qz2ebd Qz3c9 Qz2c2 Qz8b1 Qz1b44 Qz1aff Qz1bef Qzdf7 Qz2e7a Qz2e7e Qz24f9 Qz2f8d Qz173.
Import Qz1c6 Qz3010 Qze0c.
Import Qz1862 Qz2e66 Qz2e6b Qz300a Qz3011 Qz3016.
Import Qz30da Qz30c9 Qz30cb.
Import Qz2ef Qz4f5 Qz23f9 Qz229a Qz2402 Qz1c1f Qz1c2c Qz2e6f Qz2ebb Qz2e6d Qz2e6e Qze05 Qz16fc Qz44f Qz1a9 Qzde Qzfc Qz23 Qzd52 Qz12bc Qz473 Qz24eb Qz1f22 Qz186f Qz2ac Qz5d5 Qz11fd Qz31e Qz81 Qz11c8 Qz3017 Qz300f Qz30d9 Qz30dc Qz30dd Qz30de Qz30cf Qz30ba Qz1483 Qz11fb Qze3 Qz1cf9 Qz1010 Qz1e.
Import Qzd65 Qz1cfc Qz220e Qz182f Qz221d Qz1d0a Qz8b7 Qzd4 Qz3 Qz1 Qzd7b Qz4a Qz18 Qz1374 Qz1c4d Qz54 Qz1659 Qz1cfb Qz5 Qzc08 Qz159 Qzebc Qz4f.
Import Qz24dc Qz27ae Qz27c1 Qze97 Qz1388.


Import Base.
Import words alignment.
Import panSem.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz127f Qz23f9 Qz182f Qz26ec Qz2e6c Qz16fc Qz12bc Qz24eb Qzdf2 Qz1c4d Qz3d2 Qz679 Qz149 Qzd3 Qze0c Qz12e5.
Import Qz21bc Qz22eb.
Import Qz229a Qz184f Qz1837 Qz1d0a Qz1787 Qzf7a Qz1386 Qzed5 Qz19a8 Qzf7c Qz1378 Qz1379 Qzefe Qz11a9 Qz1829 Qzf0d Qzf79.
Import Qz6a8.

Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz7 Qz18.
Import Qze3 Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz4f Qz31e Qz2db.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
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
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz3012 Qz3014 Qz3013 Qz3015 Qz3016 Qz300a Qz3011 Qz3017 Qz27c1 Qz3eea Qz3eed.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Both warm tables of the message keep their place and their undo chain. *)
Definition warm_held (a x:S) msg:Prop:=
(forall off,off=152 \/off=160 ->gas_cell x msg off=gas_cell a msg off) /\
warm_link_at x msg 152 /\warm_link_at x msg 160.
Lemma warm_held_peers (a x z:S) msg:warm_peers x z msg ->warm_held a x msg ->warm_held a z msg.
Proof.
intros P (C & L);split;[|exact(warm_peers_links x z msg P L)].
intros off O;exact(eq_trans(proj1(P off O))(C off O)).
Qed.
Lemma warm_held_start (a:S) msg:warm_link_at a msg 152 ->warm_link_at a msg 160 ->warm_held a a msg.
Proof. intros A B;split;[reflexivity|exact(conj A B)]. Qed.
Lemma held_slot (s:S) bs pl rows n bo arr tx log builder msg fence first off:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
off=152 \/off=160 ->warm_link_at s msg off ->linked_slot s msg off.
Proof.
intros (hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _) O L h Ph.
pose proof(heap_fold s hp h H Ph)as Eh;subst h.
unfold message_access_rows in W.
inversion W as[|a0 a l0 m0 R0 W1];subst;inversion W1 as[|a1 b l1 m1 R1 W2];subst;inversion W2;subst.
destruct O as[-> | ->].
- exists a;split;[exact(proj2(proj1 R0))|].
pose proof(proj1(proj1 Group a ltac:(apply in_or_app;right;cbn;auto)))as Rd.
exact(conj Rd(warm_link_instance s msg 152 hp a L (proj2(proj1 R0)) Rd)).
- exists b;split;[exact(proj2(proj1 R1))|].
pose proof(proj1(proj1 Group b ltac:(apply in_or_app;right;cbn;auto)))as Rd.
exact(conj Rd(warm_link_instance s msg 160 hp b L (proj2(proj1 R1)) Rd)).
Qed.
Lemma slot_held (s:S) msg off hp:heap_ptr_at s hp ->linked_slot s msg off ->warm_link_at s msg off.
Proof. intros H L;exists hp;exact(L hp H). Qed.

(* The entry of the new account in the first warm table. *)
Lemma created_warm_held (a s t:S) ev bs pl rows n bo arr tx log builder msg fence first ca:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=gas_cell s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first ->
evaluate(warm_call,s)=(None,t) ->warm_held a s msg ->warm_held a t msg.
Proof.
intros M Fr Ev Same K Created (RM & Cache & Idx) Ixt Run (Cells & L1 & L2).
pose proof(held_slot s bs pl rows n bo arr tx log builder msg fence first 152 RM (or_introl eq_refl) L1)as S1.
pose proof(held_slot s bs pl rows n bo arr tx log builder msg fence first 160 RM (or_intror eq_refl) L2)as S2.
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Gr & _).
destruct(S1 hp Hp)as(r & Slot & Row).
destruct(creation_setter_view s t ev(load_table(memory s)ev 168)ca M K Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Run)
as(en & fin & rv & Entry & Exit & _ & T & Key & V & Set_).
assert(Tab:load_table(memory s)ev 168=table_address r).
{ pose proof(load_cell_word s ev 168)as C;rewrite Same,Slot in C;now injection C. }
rewrite Tab in T.
pose proof(created_access_key s bs tx msg fence first ca hp r Created Slot Hp (proj1 Row))as Query.
assert(Pin:pinned_reads s s bs tx msg)by exact(conj(conj Cache(conj Idx(conj S1 S2)))(fun _ _=>eq_refl)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry RM)as Re.
pose proof Re as(h & u & v & w & Le).
pose proof Le as(He & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ble & Txe & We & Gre & _).
assert(Ph:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Hp).
pose proof(heap_fold en hp h Ph He)as Eh;subst h.
assert(Se:gas_cell en msg 152=Word(table_address r))by(change(gas_cell(state_frame en)msg 152=Word(table_address r));rewrite Entry;exact Slot).
pose proof(truncate_row_data s en hp r (f_equal (@memory 64 _)Entry)(f_equal (@memaddrs 64 _)Entry)(f_equal (@be 64 _)Entry) Row)as Rowe.
assert(Out:pinned_reads s fin bs tx msg).
{ refine(query_set_reads s en fin bs pl rows n bo arr tx log builder msg fence first hp u v w r ca _ rv Le _ Rowe
(or_intror Query) Me T Key V Set_ (pinned_frame s s en bs tx msg Entry Pin)).
destruct(peer_location en bs tx msg u v w msg 152 hp r hp _ Ble Txe We Gre
(or_intror(or_intror(conj eq_refl(or_introl eq_refl)))) Se Rowe)as[I|[(I & _)|I]];
apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
pose proof(pinned_frame s fin t bs tx msg Exit Out)as((_ & _ & T1 & T2) & Ct).
pose proof(proj1 Ixt)as(top & _ & _ & _ & Ht & _).
split;[intros off O;exact(eq_trans(Ct off O)(Cells off O))|].
exact(conj(slot_held t msg 152 top Ht T1)(slot_held t msg 160 top Ht T2)).
Qed.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Local Abbreviation Base:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Definition creation_linked (x:S):=Base x /\warm_held a x msg.
Local Abbreviation Live:=creation_linked.

Lemma creation_linked_low (x z:S):Live x ->Base z ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,w2n q+8<=scratchStart ->memory z q=memory x q) ->Live z.
Proof.
intros(L & H)Lz D B Low;split;[exact Lz|].
destruct L as(_ & _ & _ & (Rx & _) & _);destruct Lz as(_ & _ & _ & (Rz & _) & _).
pose proof Rx as(hp & old & fresh & warm & Ptr & _ & Lim & _).
change(w2n hp<=scratchStart)in Lim.
refine(warm_held_peers a x z msg (heap_warm_peers bs pl rows n bo arr tx log builder msg fence first x z hp Rx Rz Ptr D B _) H).
intros q _ U;apply Low;lia.
Qed.
Lemma creation_linked_data (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->memory_globals z=memory_globals x ->
memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z.
Proof.
intros Fr Gap E D B L.
exact(creation_linked_low x z L (creation_live_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap E D B (proj1 L)) D B
(fun q _=>f_equal (fun m=>m q)(f_equal fst E:memory z=memory x))).
Qed.
Lemma creation_linked_local (x z:S):
Live x ->Base z ->memaddrs z=memaddrs x ->be z=be x ->frame_record ev ->
(forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->Live z.
Proof.
intros L Lz D B Fr Keep;refine(creation_linked_low x z L Lz D B _).
intros q H;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia].
Qed.
Lemma creation_linked_store (x z:S) dst val r:
frame_record ev ->w2n rec+104<=w2n ev ->slot_write[64;72;184]dst val=true ->
creation_linked x ->evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->creation_linked z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1 L))as Ix.
pose proof(store_light_q x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Body as Body0;pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev ptr w Sp (proj1(proj1(proj1(proj1 Ix)))) A V)as(i & wv & In & -> & ->).
refine(creation_linked_local x z L (creation_live_store a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z _ _ _ Fe Gap Sp (proj1 L) Body0 Fl) D B Fe _).
intros q Free;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In refund_frame_fields]in In|-*;tauto.
Qed.

Lemma creation_linked_clear (x z:S) r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->creation_linked x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->launch_flow r ->creation_linked z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(creation_live_clear a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z r Mx Fe Gap (proj1 L) Run Flow)as Lz.
pose proof(retclear_light_r x z o ev rec r Mx Fe Gap(proj1(proj1 L))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@avoids_evm_error HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qz8f.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(ordinary_call_exit _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
refine(creation_linked_local x _ L Lz D B Fe _).
intros q Free;apply Keep;intros i I;apply Free;cbn[refund_frame_fields List.In]in I|-*;tauto.
Qed.

Lemma creation_linked_gas root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/ f=strlit "credit_state_gas_refund") ->
calls_here site f args ->preserves_invocation root h creation_linked site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(creation_gas_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Kind Here x p ls rt r z At (proj1 L) Enter Run Flow)as Lz.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 L))as Ix.
pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Free:forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->
forall i,List.In i [64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[refund_frame_fields List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(charge_inv_q root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_linked_local x z L Lz D B Fr _).
intros q H;exact(slot3_body_keep c z ev _ state_charge_leaves r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q (Free q H)).
- pose proof(credit_inv_light root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)credit_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_linked_local x z L Lz D B Fr _).
intros q H;exact(slot3_body_keep c z ev _ [strlit "min"] r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q (Free q H)).
Qed.

Lemma creation_linked_stack root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
stack_effect f=true ->calls_here site f args ->preserves_invocation root h creation_linked site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At Lx Enter Run Flow.
pose proof(creation_stack_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Check Here x p ls rt r z At (proj1 Lx) Enter Run Flow)as Lz.
pose proof(proj1 Lx)as L.
pose proof(proj1(proj1(proj1 L)))as Sx.
destruct(stack_call_catalog_observation root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(creation_linked_low x z Lx Lz D B _).
intros q End;apply Low;lia.
Qed.

Lemma creation_checked_linked (s t:S) stmt r writers:
checked_extra_effects reject_special(create_direct writers)stmt=true ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->Live s ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s Live site f args) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->Live t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>creation_linked_data x z Fe Gap)as T.
refine(mapped_lexical_check stmt s Live (fun p=>reject_special p || arithmetic_read_only(arithmetic_reader 5)p)
(writes_or_reads(create_direct writers)) M (fun x z _=>T x z) _ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(T x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold reject_special in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply retclear_shape in Rc;subst q.
exact(creation_linked_clear x z r0 Mx Fe Gap Full Body Fl).
+ destruct q;try discriminate Sp.
exact(creation_linked_store x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s Live f Ar T M site args Here). }
unfold create_direct in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+ apply lexical_invocation_from_reached.
exact(creation_linked_stack stmt s site f args M Fe Gap Stack Here).
+ apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s Live _ Ar T M site args Here).
+ apply bool_decide_spec in Cg;apply lexical_invocation_from_reached.
exact(creation_linked_gas stmt s site f args M Fe Gap (or_introl Cg) Here).
+ apply bool_decide_spec in Credit;apply lexical_invocation_from_reached.
exact(creation_linked_gas stmt s site f args M Fe Gap (or_intror Credit) Here).
+ exact(Writers site f args Wr Here).
Qed.
End LocalWrite.

Lemma creation_sender_linked input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->active_child h ev ->empty_word h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
calls_here site(strlit "get_account")args ->
preserves_lexical_invocation(before_mark gc_m1 gc_body)h
(creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(L0 & Held) Enter Body Fl.
split;[exact(creation_sender_live input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(_ & _ & _ & Index & _).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(creation_sender_path h x site args (proj1 M) At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct(cut_invocation_anchor a u h x z gc_m1 gc_body site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0 & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(readable_key_regions bs tx msg fence first h c addr
(regions_frame h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
refine(warm_held_peers a x z msg (warm_peers_trans x c z msg (warm_peers_frame x c msg eq_refl) _) Held).
exact(getter_warm_peers input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P (proj1 Ic)(proj2(proj2 Ic)) Addr Kc Floor Body Lz).
Qed.

Lemma creation_linked_prefix input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
evaluate(before_mark gc_m1 gc_body,h)=(r,t) ->launch_flow r ->
creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(creation_checked_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first h t _ r create_get
(proj1 creation_pointer_checks)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St & _) & _) & _ & _ & Ix & _).
destruct(proj1 St)as(Ev & _ & Emp & _).
exact(creation_sender_linked input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma creation_linked_stage (en:S) p mark c yes b (s t:S) r arm:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->
prefix_target mark [] p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->launch_flow v ->Live y) ->
checked_extra_effects reject_special(create_direct arm)yes=true ->
(forall u,reached gc_body en yes u ->forall site f args,arm f=true ->calls_here site f args ->
preserves_lexical_invocation yes u Live site f args) ->
reached gc_body en p s ->evaluate(p,s)=(r,t) ->finish_or_error r ->
Live t \/exists m last,reached gc_body en b m /\Live m /\evaluate(b,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s /\
reached gc_body en(Seq(If c yes panLang.Skip)b)u /\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ Root Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- exact(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u & last & Path & Site & Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(mapped_preserved _ _ _ _ Exec Ms)as Mp.
refine(creation_linked_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre u Fr Gap
(eq_sym Data) _ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->launch_flow v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try (injection E as <- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(creation_checked_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first u m _ v arm L (path_mapped _ _ _ _ M Site) Fr Gap Iu (ArmSites u SiteB) E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(creation_linked_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.

Lemma creation_linked_first_cut input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached gc_body h gc_rest1 m /\P m /\evaluate(gc_rest1,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
refine(creation_linked_stage a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ h t r
(fun _=>false) M Fr Gap C1 _ (proj1(proj2 creation_pointer_checks)) _ (reached_root _ _) Run Flow).
- intros y v;exact(creation_linked_prefix input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first y v
D U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.

Lemma creation_linked_to_nonce input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->
forall site f args,create_reads f=true ->calls_here site f args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site f args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(creation_linked_first_cut input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r
D U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct creation_pointer_checks as(_ & _ & K & J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 gc_rest1,m)=(v,y) ->launch_flow v ->
creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first y).
{ intros y v;exact(creation_checked_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first m y _ v create_reads
K (path_mapped _ _ _ _ M Visit) Fr Gap Im (Reads m Visit Im)). }
destruct(creation_linked_stage a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ m last r
create_inc M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold create_inc in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here)) Visit Rest Flow)as[Done|(y & z & Hit & Iy & Body & Final)].
- left;exact(creation_linked_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.

Lemma creation_warm_linked (a e o s:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
calls_here site(strlit "warm_address")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "warm_address")args.
Proof.
intros M Fr Gap Link Tr K Created Here x p ls rt r z Route (L0 & Held) Enter Body Fl.
split;[exact(creation_warm_live a e o s ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
M Fr Gap Link Tr K Created Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix & _ & _ & Idx & _).
assert(E:x=s /\args=Qz23f9.warm_args).
{ change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(u & _ & L)]];[contradiction Here| |].
- destruct(lreach_call_inv _ _ _ _ _ _ L)as[[-> ->]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
exact(warm_address_no_evm(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(creation_warm_run s z p ls rt rv M Enter Body)as(t & Run & Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(creation_warm_lookup s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)
as(_ & _ & It & _).
pose proof(created_warm_held a s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link K Created Idx It Run Held)as Ht.
exact(warm_held_peers a t z msg (warm_peers_frame t z msg (eq_sym Exit)) Ht).
Qed.

Lemma creation_alive_linked input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "is_account_alive")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (L0 & Held) Enter Body Fl.
split;[exact(creation_alive_live input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz23f9.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & _ & _ & _ & _ & Rest)].
2:{ exfalso;exact(no_call_reach _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names & Created & _).
assert(K:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Names;exact K0).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(no_dispatch_nonfee_error(strlit "is_account_alive")ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock w)) z ex (proj1 Mx) Body). }
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz23f9.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(lookup_indexes_frame w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep w en bs tx msg fence first ca (preserve_reservations_frame w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
refine(warm_held_peers a w z msg (warm_peers_trans w en z msg (warm_peers_frame w en msg eq_refl) _) Held).
exact(account_alive_warm_peers input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca
D V U P Lz Floor Index Addr (or_intror Cx) Body).
Qed.

Lemma linked_to_deploy_sites input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_named_reads m ev bs tx msg fence first ca ->
creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->
forall site args,calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _ & _ & _ & Target & Floor & Order & _).
refine(creation_linked_to_nonce input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r
D U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(named_reads_from_sender input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1 & rows1 & n1 & bo1 & arr1 & log1 & b1 & _ & _ & Link & T & Arg & C & _).
exact(creation_warm_linked a e o m ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(creation_alive_linked input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End Qz3f00.

Module Qz3f01.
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
Import Qzd65 Qz21de Qzd4 Qz1665 Qz4a Qzdcd Qze9a Qzefe Qz670 Qzc08 Qz185a Qz159 Qzd60 Qz8c5.

Import Qz8d5.
Import Qzc0c Qz6aa Qzebc Qzeed.
Import Qz24dc Qz12fe Qz184 Qz6f5.
Import Qz1848 Qz16fc.
Import Qz27bb Qz24a5.

Import Qz27bc Qz1282 Qz1299.
Import Qz2224 Qz1297 Qz1281.
Import Qz1c5b Qz217f Qz2223 Qz1f3a Qz129f Qz44f Qz184e Qz23 Qzd52 Qz1c50 Qz186f Qz185f Qz1c4f Qz5d5 Qze3 Qze99 Qz12ad Qz1e.
Import Qz27bd Qz27be Qz27ae Qz24dd Qz1860 Qzed2 Qz22ec.
Import Qz8c3 Qz1c6 Qz8d7 Qz8b7 Qz3 Qz1 Qz18 Qz185e Qze1c Qz2ac Qzcdb Qz81 Qzf19 Qz54 Qz203d Qze97 Qz5 Qz6a5 Qz2296.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz1c5b Qz27bf Qz2244 Qz27ae Qz22eb Qz220e Qz24cc Qz27c3 Qz186f Qze3 Qze99 Qze97.
Import Qz129a.
Import Qz1345 Qz24dc Qz24dd Qz27bc Qz27bb Qz22f3 Qz225e Qz2258 Qz12bf.
Import Qz229a Qz2a49 Qz2a43 Qz22f7 Qz1862 Qz21c0 Qz182f Qz44f Qz23 Qz12bc Qz24f9 Qz5d5 Qz81 Qz1e.
Import Qz3eea.
Import Qz30c9 Qz30cc.
Import Qze71 Qze6b Qz4f5 Qz26ba Qz8b7 Qz1ac0 Qze68 Qz3 Qz712 Qz2b5 Qz1 Qz1c2c Qzde Qz51 Qz50 Qz2c8 Qz1b44 Qzd52 Qz1c19 Qz1bec Qz477 Qz1715 Qz1c29 Qz1bef Qz1c2b Qz1b27 Qz18 Qz48e Qze67 Qz2ac Qz498 Qz31e Qz479 Qz55 Qz300a Qz3012 Qz3014 Qz2f40 Qz308e Qz30b5 Qz30ce Qz491 Qz1483 Qz5 Qz1010 Qz1577 Qz159 Qz173 Qz8f Qz4f.
Import Qz30b9 Qz30b8 Qzc08.
Import SourceSemantics Parameters.
Import SourceAllocation.
Import Qze68 Qz1bec Qz1715 Qz1b27 Qz3013 Qz3014.
Import Qz2e9 Qz10ff Qzd7f Qz1ac0 Qz1b26 Qz477 Qze0 Qz55 Qz2f41 Qz3015 Qz3012 Qz2f40 Qz1b4c.
Import Qz1c5b Qz21be Qz21bf Qz238f Qz252a Qz22eb Qz2351 Qz2500 Qz2e84 Qz2eb9 Qz2ebd Qz3c9 Qz2c2 Qz8b1 Qz1b44 Qz1aff Qz1bef Qzdf7 Qz2e7a Qz2e7e Qz24f9 Qz2f8d Qz173.
Import Qz1c6 Qz3010 Qze0c.
Import Qz1862 Qz2e66 Qz2e6b Qz300a Qz3011 Qz3016.
Import Qz30da Qz30c9 Qz30cb.
Import Qz2ef Qz4f5 Qz23f9 Qz229a Qz2402 Qz1c1f Qz1c2c Qz2e6f Qz2ebb Qz2e6d Qz2e6e Qze05 Qz16fc Qz44f Qz1a9 Qzde Qzfc Qz23 Qzd52 Qz12bc Qz473 Qz24eb Qz1f22 Qz186f Qz2ac Qz5d5 Qz11fd Qz31e Qz81 Qz11c8 Qz3017 Qz300f Qz30d9 Qz30dc Qz30dd Qz30de Qz30cf Qz30ba Qz1483 Qz11fb Qze3 Qz1cf9 Qz1010 Qz1e.
Import Qzd65 Qz1cfc Qz220e Qz182f Qz221d Qz1d0a Qz8b7 Qzd4 Qz3 Qz1 Qzd7b Qz4a Qz18 Qz1374 Qz1c4d Qz54 Qz1659 Qz1cfb Qz5 Qzc08 Qz159 Qzebc Qz4f.
Import Qz24dc Qz27ae Qz27c1 Qze97 Qz1388.


Import Base.
Import words alignment.
Import panSem.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz127f Qz23f9 Qz182f Qz26ec Qz2e6c Qz16fc Qzdf2 Qz1c4d Qz3d2 Qz679 Qz149 Qzd3 Qze0c Qz12e5.

Import Qz229a Qz184f Qz1837 Qz1d0a Qz1787 Qzf7a Qzed5 Qz19a8 Qzf7c Qz1378 Qz1379 Qzefe Qz11a9 Qz1829 Qzf0d Qzf79.
Import Qz6a8.

Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qzaff Qzb00 Qzaea.
Import Qze1 Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz7.
Import Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz2db.
Import Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qze6.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz3012 Qz3014 Qz3013 Qz3015 Qz3016 Qz300a Qz3011 Qz3017 Qz27c1 Qz3eed.
Import Qz23b8 Qz23b0 Qz23b2 Qz23b1 Qz2e87 Qz1386 Qz1322 Qz1c74 Qz1321 Qz3002 Qz159 Qz4f.
Import Qz2a46 Qz165e Qz2e80 Qzf98 Qz1abc Qz1b1e Qz2e79.
Import Qzd4 Qz3 Qz2e81 Qz2e84 Qz2e86 Qze05 Qz4a Qz1f22 Qz24f9 Qz479 Qz2f8d Qz1cf9 Qz173.
Import Qz2246 Qz2a43 Qz1862 Qz2351 Qz21c0 Qz12bc Qz3000.
Import Qz30cc Qz30c9 Qz30d7.
Import Qz21bc Qz21bf Qz2375 Qz235a Qz2389 Qz22eb Qz21c1 Qz8b7 Qz2e8a Qz1197 Qz450 Qz3c9 Qz189f Qz44f Qz1a9 Qzde Qz127b Qz23 Qzd52 Qz473 Qz1aff Qz1be1 Qz41a Qz1c1d Qz477 Qz24eb Qz24f3 Qz1bee Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qz54 Qz55 Qz3170 Qz3179 Qz3178 Qz30ba Qz316e Qz3004 Qz308e Qz30b5 Qze3 Qz5 Qz1e Qz2eb5 Qz63 Qz68.
Import Qz3003 Qz3005 Qz3006 Qz3007 Qz3eea Qz3f00.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma held_low (a x z:S) bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first ->
memaddrs z=memaddrs x ->be z=be x ->(forall q,w2n q+8<=scratchStart ->memory z q=memory x q) ->
warm_held a x msg ->warm_held a z msg.
Proof.
intros Rx Rz D B Low;pose proof Rx as(hp & old & fresh & warm & Ptr & _ & Lim & _).
change(w2n hp<=scratchStart)in Lim.
apply warm_held_peers;refine(heap_warm_peers bs pl rows n bo arr tx log builder msg fence first x z hp Rx Rz Ptr D B _).
intros q _ U;apply Low;lia.
Qed.
Lemma warm_held_shift (a b x:S) msg:state_frame b=state_frame a ->warm_held b x msg ->warm_held a x msg.
Proof.
intros E (C & L);split;[|exact L];intros off O;rewrite(C off O).
change(gas_cell(state_frame b)msg off=gas_cell(state_frame a)msg off);now rewrite E.
Qed.

(* The creation prefix with the two warm tables of the message in the watched layout. *)
Section Watch.
Context (e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64)(sel:word 64->N->Prop)(watch:word 64).
Definition linked_create_watch builder (x:S):=
(((copy_watch e x ev ev ev ev ev ev rec watch /\
((lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations e x bs tx msg fence first sel) /\warm_held e x msg)) /\
placed_frame_buffer x ev /\guest_arenas x) /\record_words e x rec).
Local Abbreviation Plain:=(create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel watch).
Lemma linked_watch_plain builder x:linked_create_watch builder x ->Plain builder x /\warm_held e x msg.
Proof. intros(((C & (I & H)) & B) & W);exact(conj(conj(conj(conj C I)B)W)H). Qed.
Lemma plain_watch_linked builder x:Plain builder x ->warm_held e x msg ->linked_create_watch builder x.
Proof. intros(((C & I) & B) & W) H;exact(conj(conj(conj C(conj I H))B)W). Qed.

Lemma linked_pair_watch builder second early:
w2n rec<=w2n watch ->mapped e ->keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->w2n sponge_frontier<=w2n bs ->frame_record ev ->w2n rec+104<=w2n ev ->
pair_rule(creation_cut early second)e(linked_create_watch builder).
Proof.
intros Level M Layout Floor Fe Gap.
apply pair_from_output;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(heap_next hp size)).
{ destruct(proj1(linked_watch_plain _ _ I))as(((_ & _) & _ & h0 & fp & sp & (Hp & _) & _ & Top & _) & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(heap_next hp size)).
{ destruct(linked_watch_plain _ _ I)as(I1 & Held);clear I;pose proof I1 as I.
destruct I as((((_ & Cell) & Ix & Pack) & Buf & Ga) & Words).
destruct(fresh_stack x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz & Bz & Az & Wz).
destruct(fresh_lookup_packet sel x z hp _ _ _ _ _ _ _ _ _ _ _ _ _ Floor Out Ix)as(Iz & Step).
assert(Empty:Qz21bc.preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
apply plain_watch_linked.
2:{ refine(warm_held_peers e x z msg (heap_warm_peers bs pl rows n bo arr tx log builder msg fence first x z hp (proj1 Ix)(proj1 Iz) P
(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out) _) Held).
intros q Lq U;exact(fresh_low _ _ _ _ Out q ltac:(lia) U). }
refine(conj(conj(conj(conj Empty Cz)(conj Iz(packet_reservations_trans e x z _ _ _ _ _ sel Pack Step)))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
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

End Watch.

Lemma expand_create_links sel (start e x z:S) site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first builder:
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->
linked_create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder x ->
Qz81.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
linked_create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder z.
Proof.
intros Cs Root Here Mx Fr Gap Clear I0 Enter Body Fl.
destruct(linked_watch_plain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I0)as(I & Held).
pose proof(expand_create_watch sel start e x z site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first builder
Cs Root Here Mx Fr Gap Clear I Enter Body Fl)as Iz.
apply plain_watch_linked;[exact Iz|].
destruct I as((((_ & Cell) & Ix & _) & Buf & Ga) & _).
destruct Iz as((((_ & _) & Jx & _) & _) & _).
destruct(expand_cells start x z x site ev rec args p ls rt r Cs Root Here Mx Fr Gap
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)) Enter Body Fl)as((D & B & _ & Writes) & _).
exact(held_low e x z bs pl rows n bo arr tx log builder msg fence first (proj1 Ix)(proj1 Jx) D B (fun a A=>Writes a(or_introl A)) Held).
Qed.

Lemma creation_getter_links sel q input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(function_body guestFn_op_create)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
w2n rec<=w2n q ->calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix false)e(linked_create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here x p ls rt r z At I0 Enter Body Fl.
destruct(linked_watch_plain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I0)as(I1 & Held).
pose proof(creation_getter_watch sel q input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here x p ls rt r z At I1 Enter Body Fl)as Iz1.
apply plain_watch_linked;[exact Iz1|].
destruct Seed as(Ie & (Idx & Target) & _).
destruct I1 as((((_ & Cell) & Index & Pack) & Buf & Ga) & Words).
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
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
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
refine(warm_held_peers e x z msg (warm_peers_trans x c z msg (warm_peers_frame x c msg eq_refl) _) Held).
exact(getter_warm_peers input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P (proj1 Ic)(proj2(proj2 Ic)) Addr Key Floor Body Time).
Qed.


Lemma creation_setup_links sel input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
warm_link_at e msg 152 ->warm_link_at e msg 160 ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
forall q,copy_clear ev rec q ->handler_outside ev rec q ->cellP e ev rec q(memory e q) ->
linked_create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed W1 W2 pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>(lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations e x bs tx msg fence first sel) /\warm_held e x msg).
assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 ((Ix & Lx) & Held);split.
2:{ pose proof(indexes_operand x z _ _ _ _ _ _ _ _ _ _ _ _ (proj1 D0) Ix)as Iz.
destruct D0 as((_ & Dom & Byte & Below) & _).
exact(held_low e x z bs pl rows n bo arr tx log builder msg fence first (proj1 Ix)(proj1 Iz) Dom Byte Below Held). }
split.
- exact(indexes_operand x z _ _ _ _ _ _ _ _ _ _ _ _ (proj1 D0) Ix).
- exact(packet_reservations_trans e x z _ _ _ _ _ sel Lx
(refund_reservations x z _ _ _ _ _ sel (refund_memory x z (proj1 D0)))). }
refine(checked_pair_watch e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _
(linked_pair_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder d false Level M Scratch Floor Fr Gap)
e r pre (reached_root _ _) _ Run Flow).
- intros site f args [->|(-> & ->)] Here.
+ intros x p ls rt rr z At I Enter Body Fl.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Root At Here)as(w & V & Hw).
exact(expand_create_links sel start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first builder
C V Hw (path_mapped _ _ _ _ M At) Fr Gap Clear I Enter Body Fl).
+ exact(creation_getter_links sel q input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_ & Buf & Ga) & (Ix & _) & _).
assert(Empty:preserves_regions e e ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj(conj Ix(packet_reservations_frame e e _ _ _ _ _ sel eq_refl))(warm_held_start e msg W1 W2)))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.


Lemma creation_links_prefix_at root stack tail l input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
state_frame e=state_frame a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
warm_held a pre msg.
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb (Floor & Order & Ix & _) Target W1 W2 pre r Run Flow.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(creation_site e ev rec 112 Fr Gap (proj1(proj1 I)) eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qz68.offset_equal in Alias;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Move:forall i,warm_link_at a msg i ->warm_link_at e msg i).
{ intros i(hp & r0 & C & R);exists hp,r0;split.
- change(gas_cell(state_frame e)msg i=Word(table_address r0));rewrite Ea;exact C.
- exact(truncate_row_data a e hp r0 (f_equal (@memory 64 _)Ea)(f_equal (@memaddrs 64 _)Ea)(f_equal (@be 64 _)Ea) R). }
pose proof(creation_setup_links (fun _ _=>True) input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed (Move 152 W1)(Move 160 W2) pre r Run Flow _ Cls Hand Cell)as I0.
exact(warm_held_shift a e pre msg Ea (proj2(linked_watch_plain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I0))).
Qed.
End Qz3f01.

Module Qz3f02.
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
Import lemmas.
Import Ast.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import Qz229a Qz242a Qz1 Qz1c1f Qz2ee9 Qz1c2a Qz188a Qz16fc Qz1a9 Qz8b1 Qz18 Qz2ac Qz5d5 Qz81 Qz2efe Qz2f51 Qz2efd Qz2f52 Qze3 Qz5 Qz1e.
Import SourceSemantics Parameters.
Import Qz229a Qz2437 Qz2451 Qz1862 Qz22eb Qzd54 Qzd4 Qz2c5 Qz1 Qz24f7 Qz250d Qz1c2a Qz189f Qz16fc Qz1a9 Qz4a Qzde Qz127b Qz23 Qz1c2b Qz24eb Qz24f3 Qz18 Qz1374 Qz2f4a Qz2ac Qz5d5 Qzf5e Qz81 Qz54 Qz300c Qz300b Qz300d Qz300e Qz300a Qz3022 Qz2f45 Qz2f4b Qz2ffe Qz2efd Qz1981 Qze3 Qz5 Qz1cf9 Qz1e Qze8a Qz2eb5 Qz129f Qz129d Qz8c5 Qz63.
Import Qz2efe Qz2f57 Qz3023.
Import Parameters.
Import SourceSemantics.
Import Qzd65 Qz21de Qzd4 Qz1665 Qz4a Qzdcd Qze9a Qzefe Qz670 Qz185a Qzd60 Qz8c5.

Import Qz8d5.
Import Qzc0c Qz6aa Qzebc Qzeed.
Import Qz12fe Qz184 Qz6f5.
Import Qz1848 Qz16fc.
Import Qz24a5.

Import Qz1282 Qz1299.
Import Qz2224 Qz1297 Qz1281.
Import Qz217f Qz2223 Qz1f3a Qz129f Qz184e Qz1c50 Qz185f Qz1c4f Qz12ad.
Import Qz27bd Qz27be Qz1860 Qzed2 Qz22ec.
Import Qz8c3 Qz1c6 Qz8d7 Qz185e Qze1c Qzcdb Qzf19 Qz54 Qz203d Qz6a5 Qz2296.
Import Qz1c5b Qz27bf Qz2244 Qz27ae Qz22eb Qz220e Qz24cc Qz27c3 Qz186f Qze3 Qze99 Qze97.
Import Qz129a.
Import Qz1345 Qz24dc Qz24dd Qz27bc Qz27bb Qz22f3 Qz225e Qz2258 Qz12bf.
Import Qz229a Qz2a49 Qz2a43 Qz22f7 Qz1862 Qz21c0 Qz182f Qz44f Qz23 Qz12bc Qz24f9 Qz5d5 Qz81 Qz1e.
Import Qz3eea.
Import Qz30c9 Qz30cc.
Import Qze71 Qze6b Qz4f5 Qz26ba Qz8b7 Qz1ac0 Qze68 Qz3 Qz712 Qz2b5 Qz1 Qz1c2c Qzde Qz51 Qz50 Qz2c8 Qz1b44 Qzd52 Qz1c19 Qz1bec Qz477 Qz1715 Qz1c29 Qz1bef Qz1c2b Qz1b27 Qz18 Qz48e Qze67 Qz2ac Qz498 Qz31e Qz479 Qz55 Qz300a Qz3012 Qz3014 Qz2f40 Qz308e Qz30b5 Qz30ce Qz491 Qz1483 Qz5 Qz1010 Qz1577 Qz159 Qz173 Qz8f Qz4f.
Import Qz30b9 Qz30b8 Qzc08.
Import SourceAllocation.
Import Qze68 Qz1bec Qz1715 Qz1b27 Qz3013 Qz3014.
Import Qz2e9 Qz10ff Qzd7f Qz1ac0 Qz1b26 Qz477 Qze0 Qz55 Qz2f41 Qz3015 Qz3012 Qz2f40 Qz1b4c.
Import Qz1c5b Qz21be Qz21bf Qz238f Qz252a Qz22eb Qz2351 Qz2500 Qz2e84 Qz2eb9 Qz2ebd Qz3c9 Qz2c2 Qz8b1 Qz1b44 Qz1aff Qz1bef Qzdf7 Qz2e7a Qz2e7e Qz24f9 Qz2f8d Qz173.
Import Qz1c6 Qz3010 Qze0c.
Import Qz1862 Qz2e66 Qz2e6b Qz300a Qz3011 Qz3016.
Import Qz30da Qz30c9 Qz30cb.
Import Qz2ef Qz4f5 Qz23f9 Qz229a Qz2402 Qz1c1f Qz1c2c Qz2e6f Qz2ebb Qz2e6d Qz2e6e Qze05 Qz16fc Qz44f Qz1a9 Qzde Qzfc Qz23 Qzd52 Qz12bc Qz473 Qz24eb Qz1f22 Qz186f Qz2ac Qz5d5 Qz11fd Qz31e Qz81 Qz11c8 Qz3017 Qz300f Qz30d9 Qz30dc Qz30dd Qz30de Qz30cf Qz30ba Qz1483 Qz11fb Qze3 Qz1cf9 Qz1010 Qz1e.
Import Qzd65 Qz1cfc Qz220e Qz182f Qz221d Qz1d0a Qz8b7 Qzd4 Qz3 Qz1 Qzd7b Qz4a Qz18 Qz1374 Qz1c4d Qz54 Qz1659 Qz1cfb Qz5 Qzc08 Qz159 Qzebc Qz4f.
Import Qz24dc Qz27ae Qz27c1 Qze97 Qz1388.


Import Base.
Import words alignment.
Import panSem.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz127f Qz23f9 Qz2e6c Qz16fc Qz3d2 Qz679 Qz149 Qzd3 Qze0c Qz12e5.
Import Qz21bc.
Import Qz1837 Qz1d0a Qz1787 Qzf7a Qzed5 Qz19a8 Qzf7c Qz1378 Qz1379 Qzefe Qz11a9 Qzf0d.
Import Qz6a8.


Import Qz8b8.
Import Qz957.
Import Qzaff Qzb00 Qzaea.
Import Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz628.
Import Qz877 Qz330 Qz88f Qz7.
Import Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz2db.
Import Qz453 Qz8d4 Qz6a4 Qz6a6 Qz64a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qze6.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2.
Import Qzc0b.
Import Qzd59 Qzcca Qzcb7 Qzd5a Qzd4f.
Import Qzc09 Qzd5b Qz5ad.
Import Qzd5c Qzd5e.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzeb2 Qz4a Qz508.
Import Qzed3 Qzeef Qzef5 Qze99.
Import Qzef6 Qzde.
Import Qz1344 Qzf0c Qzf21 Qzf45.
Import Qz3012 Qz3014 Qz3013 Qz3015 Qz3016 Qz300a Qz3011 Qz3017 Qz27c1.
Import Qz220c Qz1f3a Qz1eaa Qz318 Qz16a Qz12a4 Qze78 Qze38 Qz1eab Qzf83 Qzc06.
Import Qz1d04.
Import Qz225a Qz1eb3.
Import Qz225d.
Import Qz1e66 Qz1c4d Qz1c2f Qzdd3 Qz1eae.
Import Qz225c Qzdcd Qzdf2 Qz129e Qz1659 Qz1834 Qz16de Qz129c.
Import Qz2262 Qz24ce Qz2430.
Import Qz4f5 Qz2260 Qz1eaf Qz64f Qz1eb5 Qz152e.
Import Qz2261 Qz1e67 Qz129f Qz129d.
Import Qz220f Qz2258 Qz220a Qz24cd Qz24cf Qz2453 Qz2209 Qz225e Qz150a Qze89 Qz1ec6 Qz123e Qz173 Qz1ec3.
Import Qzdef Qz9d Qzeed.
Import Qz28a1.
Import Qz1e50 Qz1e51 Qz1d56 Qz6ad Qz876 Qz32a Qz31e Qz8f2 Qz450 Qz10d5 Qz16e8 Qz1ead Qz31f Qz12a3.
Import Qz16e2.
Import Qz2254 Qz2431 Qz152b Qz1aad Qz1eb6 Qz6ac.
Import Qz1c5b Qz2433 Qz22f6 Qz12a0.
Import Qz1ebf Qz22eb Qz2434 Qz2424 Qz23b0 Qzddd.
Import Qzd5d Qzef0 Qzed2 Qz1293 Qz6aa Qz184 Qzc0c.
Import Qz1299 Qz129a.
Import Qz240f Qz2412 Qz2417 Qz26ec Qz241b Qz2416 Qz185d Qz1c55 Qz2e67 Qz2ec1 Qzf19.
Import Qz2299 Qz240c Qz2e84 Qz1c5a Qz8b1 Qz23 Qz12bc Qz24eb Qzdf7 Qz24f9 Qze1 Qz3019 Qz2f8d Qzbfc Qz203d.
Import Qz24fa.
Import Qz1e69.
Import Qz1eb8.
Import Qz2edf.
Import Qz2a6a.
Import Qz2cb5.
Import Qz3922.
Import Qz3288.
Import Qz2f31.
Import Qz297b.
Import Qz2e6a.
Import Qz29aa.
Import Qz301a.
Import Qz2ec3.
Import Qz333e.
Import Qz30e0.
Import Qz26cb.
Import Qz3eed.
Import Qz2437 Qz2a61 Qz1862 Qz220e Qz2449 Qzd54 Qzf3 Qz24f8 Qz250d Qz2504 Qz44f Qz186f Qz2ac Qz5d5 Qz300d Qze3.
Import Qz8c3 Qzd65 Qz1c6 Qz1f0a Qz1c09 Qz1f0d Qz1c13 Qz2627 Qz184c Qz184f Qz182f Qz1c32 Qz1839 Qzd4 Qz17c Qz1 Qz1569 Qz1386 Qz184e Qzd52 Qz54 Qz55 Qz1829 Qzc08 Qzf79 Qz889 Qz6a5 Qz159 Qzd60 Qz8c5 Qz8f Qz4f.
Import Qz182c Qz184b Qz1860 Qz1574 Qz1575 Qz8b7 Qzebc.
Import Qz27c8 Qze97.
Import Qz225f Qz229a Qz225b Qz3 Qz24f7 Qz1a9 Qz18 Qz81 Qz1eb4 Qz5 Qz670 Qz12ab Qz1e.
Import Qz24dc Qz27bc Qz3eea Qz3eec Qz3eee Qz3eff Qz3f00.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.



Lemma mark_created_warm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
warm_peers s t msg.
Proof.
intros Map Ready Addr Run;apply(warm_peers_of s t bs tx msg).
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
by(pose proof(proj2 Slot)as Stored;change(gas_cell s tx 56=Word(table_address stored))in Stored;
change(gas_cell s tx 56=Word(table_address row))in Cell;congruence).
rewrite Val in Slot.
destruct(returning_mark_read s mid 56 "addr" tx (table_address row)addr (proj1 Map)Ts Slot Addr Mark)
as(en & fin & value & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Ce:gas_cell en tx 56=Word(table_address row))
by(change(gas_cell(state_frame en)tx 56=Word(table_address row));rewrite Entry;exact Cell).
refine(read_peers_trans s en _ bs tx msg (read_peers_frame s en bs tx msg Entry) _).
refine(read_peers_trans en fin _ bs tx msg _ (read_peers_frame fin (empty_locals mid) bs tx msg Exit)).
refine(nonread_mutation_peers en fin bs pl rows n bo arr tx log builder msg fence first created_row _ value
_ Member ltac:(discriminate) ltac:(discriminate) Ce Me T _).
- exact(proj1(indexed_transfer_tables_same_data s en _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals Entry)(f_equal memaddrs Entry)(f_equal be Entry)Ready)).
- left;exists addr,(n2w 1);auto.
Qed.

Theorem creation_prelude_warm bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower (d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(child_prelude,s)=(None,z) ->
warm_peers s z msg.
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
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re (proj1 journal_globals_fixed))Jd).
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd).
pose proof Ta as(Ga & Ia & Oa & La).
destruct(dispatch_table_bounds input ctxt s0 k d _ a bs pl rows n bo arr tx log builder msg fence first
D Root Ra Ga Ja)as(SK & Kb0 & Before & After & Cap).
refine(warm_peers_trans s a z msg (warm_peers_frame s a msg A) _).
refine(warm_peers_trans a b z msg (clear_storage_warm_peers a b bs pl rows n bo arr tx log builder msg fence first ret
Ma Ga Ia Oa La SK Kb0 Before After Ja Cap Del) _).
refine(warm_peers_trans b c z msg (warm_peers_frame b c msg B) _).
refine(warm_peers_trans c v z msg (mark_created_warm c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Mark) _).
refine(warm_peers_trans v e z msg (warm_peers_frame v e msg E) _).
exact(warm_peers_trans e f z msg (indexed_nonce_warm input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg (or_intror Ke) Je Floor Inc ltac:(lia)) (warm_peers_frame f z msg F)).
Qed.

Lemma creation_open_held input ctxt s0 k lower (a u w mid e:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->minted w ev ->warm_held a w msg ->evaluate(sc_call,w)=(None,mid) ->
exists child z last rv,reached frame_dispatch_call a open_target z /\
start_bindings z ev rec child(n2w 2) /\scalar_locals z(strlit "csnap"::resume_args) /\
guest_arenas z /\creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first z /\
launch_for z msg /\evaluate(open_target,z)=(Some(panSem.Return rv),last) /\state_frame mid=state_frame last /\(minted z ev /\FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord child)) /\warm_held a z msg.
Proof.
intros D start U P Root Rd Body Cut Fr Gap Journal (Bank & Quiet & Words & Ix & Pack) Launch Mint Held Run.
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
pose proof(creation_prelude_packet bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(executing_scratch_ptr s ev rec(proj1(proj1(qbb_frame e w s ev rec Frame Bank))))as(top & H & Bound & Cap).
rewrite Sp in H;injection H as <-.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory w q).
{ intros q L;rewrite Above by lia;now rewrite(f_equal memory Frame:memory s=memory w). }
destruct(creation_above a e e w z ev rec Fr Gap Bank Iz High Quiet Words)as(Q & W).
assert(Time:lower<=clock(snd(evaluate(frame_dispatch_call,a))))by(now rewrite Body).
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj
(creation_open_arenas input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO(conj Exit _)))))))).
{ pose proof(proj1(dispatch_table_bounds input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path (proj1 T) J))as Order.
refine(conj Iz(conj Q(conj W(conj(indexed_transfer_lookup z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(packet_reservations_trans a w z _ _ _ _ _ _ Pack
(packet_reservations_trans w s z _ _ _ _ _ _ (packet_reservations_frame w s _ _ _ _ _ _ Frame) Step)). }
assert(Cells:forall i,i<176 ->gas_cell z m i=gas_cell s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;apply Above;lia. }
1:{
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k a open_target z _ D Root Visit (proj1 journal_globals_fixed))
(eq_trans(eq_sym(dispatch_journal input ctxt s0 k a _ s _ D Root Path (proj1 journal_globals_fixed)))J)).
- unfold has_word;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(created_key_keep s z _ _ _ _ _ _ All Cr)].
- unfold has_word;rewrite Names by (right;left;reflexivity);exact MarkS.
- unfold has_word;rewrite Names by (right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
}
split.
2:{ refine(warm_held_peers a s z msg (creation_prelude_warm bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre) (warm_held_peers a w s msg (warm_peers_frame w s msg Frame) Held)). }
assert(Zs:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
split.
2:{ destruct Bind as(_ & _ & _ & Cz & _).
unfold has_word in Cz;rewrite Names in Cz by auto;unfold has_word in Cm;rewrite Cm in Cz;injection Cz as <-;exact Zs. }
intros q Hq;rewrite Zs in Hq;injection Hq as <-.
assert(Sw:FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite <-(f_equal globals Frame:globals s=globals w);exact Sp).
destruct(Mint m Sw)as(M1 & M2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(EvC:forall o,o<280 ->gas_cell z ev o=gas_cell w ev o).
{ intros o L;unfold gas_cell;rewrite Above;[now rewrite(f_equal memory Frame:memory s=memory w)| |];
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);
[pose proof(proj1 Fr:scratchStart<=w2n ev)|];lia. }
assert(MsC:forall o,gas_cell s m o=gas_cell w m o)by(intro o;unfold gas_cell;now rewrite(f_equal memory Frame:memory s=memory w)).
assert(Cells:forall i,i<176 ->gas_cell z m i=gas_cell s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;apply Above;lia. }
split;[rewrite Cells,MsC,EvC by lia;exact M1|rewrite Cells,MsC,EvC by lia;exact M2].
Qed.
End Qz3f02.

Module Qz3f03.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz220f Qz2258 Qz220a Qz24cd Qz229a Qz24cf Qz2453 Qz2209 Qz225e Qz220e Qz182f Qz225b Qz3 Qz1eb6 Qz1 Qz150a Qz44f Qz23 Qz12a0 Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz1ec6 Qz2ac Qz5d5 Qz123e Qze1 Qz81 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.
Import Parameters.
Import Base Classical.
Import SourceSemantics Parameters.
Import Qz1e50 Qz1e51 Qz1d56 Qz6ad Qz876 Qz32a Qz1e Qze1 Qz81 Qz18 Qz3 Qz5 Qz31e Qz8f2 Qz450 Qz23 Qze97 Qz4f Qz12ab Qzdf7 Qz10d5 Qz16e8 Qz1ead Qz31f Qz12a3 Qz2ac Qze3.
Import Qz16e2 Qz54 Qz55.
Import Qz2254 Qz2431 Qz22eb Qz152b Qz1aad Qz1eb6 Qz1 Qz1a9 Qz6ac Qzd54 Qz17c Qzd52.
Import lemmas.
Import asm.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qz1c5b Qz229a Qz2433 Qz220e Qz182f Qz22f6 Qz3 Qz1 Qz44f Qz12a0 Qz186f Qz5d5 Qz81 Qz55 Qze3 Qz5 Qz670 Qz12ab Qz1e Qz159.
Import Qz1ebf Qz22eb Qz2434 Qz2424 Qz23b0 Qz2ac Qzddd Qz54 Qz18 Qz24f7 Qz2437 Qz1a9 Qzd54 Qz24f9.
Import Qzd5d Qzd65 Qzef0 Qzd60 Qzed2 Qz1293 Qzc08 Qz8c5 Qz6aa Qz6a5 Qz184 Qzc0c Qzebc.
Import Qze97 Qz1299 Qz129a Qzd4.
Import alignment.
Import HostMemory.
Import Qz4f5 Qz229a Qz2a49 Qz2a43 Qz22f7 Qz1862 Qz21c0 Qz182f Qz3 Qz1 Qz44f Qz23 Qz12bc Qz18 Qz2ac Qz24f9 Qz5d5 Qz81 Qz5 Qz1e.
Import option.
Import panSem.
Import alist.
Import panProps.
Import SourceAllocation.
Import Qzd65 Qz240c Qz240f Qz2412 Qz1862 Qz182f Qz2417 Qz26ec Qz241b Qz2416 Qz185d Qz1c55 Qz3 Qz1 Qz2e67 Qz2ec1 Qz44f Qz8b1 Qz23 Qz12bc Qz24eb Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qzf19 Qz54 Qz203d Qze3 Qz5 Qz670 Qzf79 Qz1e Qz159 Qz4f.


Import words alignment.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz2299 Qz240c Qz1862 Qz182f Qz2e84 Qz1c5a Qz8b1 Qz24eb Qzdf7 Qz24f9 Qze1 Qz3019 Qz2f8d Qzbfc.
Import Qzd65 Qz21de Qzd4 Qz1665 Qz4a Qzdcd Qze9a Qzefe Qz670 Qzc08 Qz185a Qz159 Qzd60 Qz8c5.

Import Qz8d5.
Import Qzc0c Qz6aa Qzebc Qzeed.
Import Qz12fe Qz184 Qz6f5.
Import Qz1848 Qz16fc.
Import Qz24a5.

Import Qz1282 Qz1299.
Import Qz2224 Qz1297 Qz1281.
Import Qz217f Qz2223 Qz1f3a Qz129f Qz184e Qz23 Qzd52 Qz1c50 Qz185f Qz1c4f Qz12ad.
Import Qz27bd Qz27be Qz1860 Qzed2 Qz22ec.
Import Qz8c3 Qz1c6 Qz8d7 Qz8b7 Qz18 Qz185e Qze1c Qz2ac Qzcdb Qzf19 Qz54 Qz203d Qz6a5 Qz2296.
Import Qz1c5b Qz229a Qz27bf Qz2244 Qz27ae Qz22eb Qz220e Qz24cc Qz27c3 Qz3 Qz1 Qz44f Qz12bc Qz186f Qz5d5 Qz81 Qze3 Qze99 Qze97 Qz5 Qz1e.
Import Qz129a.
Import Qz1345 Qz24dc Qz24dd Qz27bc Qz27bb Qz22f3 Qz225e Qz2258 Qz12bf.
Import Qz24fa.
Import Qz1e69.
Import Qz1eb8.
Import Qz2edf.
Import Qz2a6a.
Import Qz2cb5.
Import Qz3922.
Import Qz3288.
Import Qz2f31.
Import Qz297b.
Import Qz2e6a.
Import Qz29aa.
Import Qz301a.
Import Qz2ec3.
Import Qz333e.
Import Qz30e0.
Import Qz26cb.
Import Qz3eea Qz3eec Qz3eed.
Import ListNotations.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).
Local Abbreviation nonce := (function_body guestFn_increment_nonce).
Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* An account commit at any reached call of a dispatch. *)

Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem checks_warm_peers input ctxt s0 k (s t:S) ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deploy_checks s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
active_child s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->table_resident_key_at s bs 72 20 key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
warm_peers s t msg.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Ms) Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ exact(warm_peers_frame s t msg Eq). }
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
refine(warm_peers_trans s x t msg (warm_peers_frame s x msg Ex) _).
refine(warm_peers_trans x y t msg (block_warm_peers bs pl rows n bo arr tx log builder msg fence first x y r R Mx Mark) _).
refine(warm_peers_trans y a t msg (warm_peers_frame y a msg Ea) (warm_peers_trans a b t msg _ (warm_peers_frame b t msg Et))).
exact(heap_warm_peers bs pl rows n bo arr tx log builder msg fence first a b hp
(proj1(lookup_indexes_frame y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy)) (proj1 Ib) Ha (window_domain _ _ _ _ _ _ Out) (window_byte _ _ _ _ _ _ Out)
(window_low _ _ _ _ _ _ Out)).
Qed.

Theorem deploy_warm_peers input ctxt s0 k (en z:S) ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
active_child en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
warm_peers en z msg.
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
pose proof(checks_warm_peers input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Post) U P Tail ltac:(lia) Ax Sx Floor Sponge Key
(table_resident_key_frame mid x _ _ _ _ eq_refl Bk) Ixx)as P2.
pose proof(lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
refine(warm_peers_trans en e z msg (warm_peers_frame en e msg eq_refl) (warm_peers_trans e mid z msg _
(warm_peers_trans mid x z msg (warm_peers_frame mid x msg eq_refl)(warm_peers_trans x last z msg P2(warm_peers_frame last z msg Frame))))).
exact(getter_warm_peers input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P (proj1 Ie)(proj2(proj2 Ie)) eq_refl (or_intror CeKey) Sponge Get ltac:(lia)).
Qed.
End Qz3f03.

Module Qz3f04.
(* CREATE and CREATE2: the frame that they open names the table handles of the creating frame. *)
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import alignment.
Import panSem.
Import list.
Import alist.

Import Ast.
Import SourceSemantics Parameters.
Import Parameters SourceSemantics.
Import Ast HostMemory.
Import HostMemory.
Import extra.
Import ffi.
Import Base.
Import SourceSemantics.
Import Parameters.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qz2ee Qz3c9 Qz3c8 Qz2c2 Qz18a1 Qz18ac Qz3db Qze63.

Import Qz23e8 Qz2521 Qz2520.
Import Qz2528 Qz2a59 Qz26bb.
Import Qz2458 Qz24c5 Qz2a57 Qz2a58 Qz1f3a Qz60f Qz3de Qz1ec9.
Import Qzbcc Qzab2 Qzc14 Qz1268 Qz3ab Qz1269.
Import Qz3ae Qz2db Qz7c1 Qz3b7 Qz1b33 Qz1b30 Qz18b4 Qz1011 Qz101e Qz50 Qz8c Qz1b3e Qz40 Qz100d.
Import Qz3b12 Qz3b13 Qz16a Qz3bc Qz1c92 Qz1bc1 Qzff5 Qz17b Qz122a Qz4f5 Qz1b35.

Import Qzfbb.
Import Qz1018.



Import Qz21b8 Qz21b6 Qz12a0 Qz6ad Qz1ebf Qz170f Qz1828.
Import Qz23e4 Qz23e5.
Import Qz21fc Qz21fe Qz2b5 Qz1c51 Qz1350 Qzddd.

Import Qz23ea Qz23eb Qz1956 Qz2f2 Qz319 Qz455 Qz8eb Qzad2 Qz4f.
Import Qz2373 Qz26ad Qz23e6 Qz23e9 Qz2680 Qze68 Qz150a Qz172f Qz123e Qz60d Qz479.
Import Qz26ba Qz2617 Qz2618.
Import Qz23e7 Qz23ec.
Import Qz21b1 Qz17c Qz1218 Qz172e Qz1376 Qz1971 Qz197b Qz197a Qze89 Qz136c Qz616 Qz18bd Qz195e Qz3dc Qz197f Qz1b5b Qz8b3.
Import Qz2c8 Qze1 Qz318 Qz1adb Qz61c Qz1010.
Import Qz1adc Qz1f07 Qz1f04.
Import Qz3039 Qz1955 Qz134e Qz2a56 Qz1f47 Qz12a1 Qz3b16 Qz3b15.
Import Qz3e4.
Import Qz3b07 Qz3d12 Qz3d16.
Import Qz1fe6 Qz18b3 Qz159.
Import Qz2437 Qz2451 Qzd54 Qz2c5 Qz24f7 Qz250d Qz250f Qz1c2a Qz4a Qzde Qz2f4a Qzf5e Qz11c8 Qz300c Qz300d Qz30d9 Qz3182 Qz2f4b Qz30ba Qz2efd Qz308e Qz30b5 Qze8a.
Import Qz32d6 Qz182f.
Import Qz2376 Qz229a Qz242a Qz2351 Qz269e Qz21c0 Qz1 Qz1c1f Qz2eb6 Qz2ee9 Qz2eb4 Qz1c20 Qz1b4b Qz1aff Qz1bed Qz477 Qz1c2b Qz2f57 Qz3008 Qz300a Qz3481 Qz3483 Qz3000.
Import Qz22eb Qz8b7 Qzd4 Qz3 Qz450 Qz189f Qz16fc Qz44f Qz1a9 Qz480 Qz127b Qz23 Qzd52 Qz473 Qz1be1 Qz41a Qz24eb Qz24f3 Qz1bee Qz18 Qz1374 Qz1c4d Qz5d5 Qze93 Qz81 Qz54 Qz2f47 Qz2f45 Qz2f56 Qz3337 Qz3470 Qz1981 Qzf0d Qz5 Qz670 Qz1cf9 Qz1e Qz8f2 Qz2eb5 Qz129f Qz129d Qz8c5 Qz63.
Import Qz300e Qz3026 Qz3023 Qz301f Qz3480 Qz3484 Qz220e.
Import Qze50 Qz2ac Qz186f.
Import Qz8b1 Qz86c Qz2a5a Qz2527 Qz2517 Qz12ab Qz2ef7 Qz3162 Qze3 Qz8b8 Qz55 Qz1862 Qz31e.


Import Qz3161.
Import Qz2517 Qz1623 Qz3159 Qz315a Qz3164 Qz1061 Qz2fff Qz2f69.
Import Qz2f7d Qz347a Qz347d.

Import Qz220e Qz3024 Qz670.


Import Qz1c1a Qz2f67.


Import Qz318b Qz318c Qz318d.

Import Qz21bc Qz2377 Qz1197 Qz12fd Qz24f0 Qz2e77 Qz2e99 Qz2ea6 Qz3170 Qz316f Qz3186 Qz3167 Qz207b.
Import Qz15af Qz3173 Qz3187.

Import Qzf64 Qz2374 Qz2240 Qz21c1 Qzfc Qz316e.
Import Qz30cc.
Import Qz2373 Qz2450 Qz298a Qz2458 Qz2452 Qz24c5 Qz2a58 Qz23e6 Qz182f Qz1f3a Qz1218 Qz150a Qz44f Qzd52 Qz1ec9 Qz3025 Qz30ba Qz317c Qz317d Qz317e Qz317f Qz308e Qz30b5 Qz12ab Qz1c7.

Import Qz3189.

Import Qz308b.


Import Qz1c6 Qz223b Qz1f3c Qz2e9 Qz1b56 Qzd7f Qz1b26 Qz1c1b Qz1bec Qz1c29 Qz1bef Qze89 Qz2f2c Qz1b4c Qzf0.

Import Qz1b4d.
Import Qz2370 Qz2a03 Qz2a04 Qz236e Qz251e Qz2521 Qz2520 Qz2c0 Qz1893 Qz188f Qz172f Qze50 Qz18a0 Qz4e7 Qzdbc Qz4eb Qze91 Qz3d2 Qzf57 Qze87.
Import Qz21b6 Qz2a05 Qz463.
Import Qz2a0c Qz49e.
Import Qz132e Qz2a31 Qz2a2b Qz284d Qze93 Qze86.
Import Qz2ef5.
Import Qz2ef6.
Import Qz2a5a.
Import Qz27e2 Qz28e7 Qz188c Qz10 Qz248c Qz474 Qz1377 Qz165f Qz1c5c Qzc.
Import Qz1576.
Import Qz1372 Qz21b0 Qz21b1 Qz2b5 Qz2ee Qz3c9 Qz3c8 Qz1376 Qz197b Qz197a Qz136c Qz616 Qz1be9 Qz197f Qz4ac Qz1894 Qz60c Qz18a1 Qz3db Qze63 Qz173.

Import Qz2da.
Import Qz42.
Import Qz197 Qz2f0.
Import Qz2f1 Qz2f2 Qz17b.
Import Qz31b Qz3ac Qz333 Qz31c Qz332.
Import Qz2ef.
Import Qz1210 Qz1212 Qz318 Qz3ad Qz319 Qz3ae Qz2db Qz5be Qz7c1 Qze1.
Import Qzf4d Qz148 Qz1b3.
Import Qz1273 Qz135f Qz6c0 Qz8c.
Import Qz172e.
Import Qz86c Qz2f7c Qz21b2 Qz1973 Qz1240 Qz18ac.
Import Qz12d2 Qz2f40 Qz1d07 Qz1895.
Import Qzf0c Qzf6f Qz2e96 Qz2e76 Qz2c8 Qz206d Qz24ee Qz1f22 Qz872 Qz31e Qz479 Qz1cc Qze97 Qzf73 Qz2072 Qz1345 Qz2f26.
Import Qz3ab Qz4f.
Import Qz1899 Qz3470 Qz3475 Qz32cb Qz2f84 Qz1c58 Qz159.
Import Qz1bee Qz2f3b Qz1ef4 Qzf0d Qz2f85 Qz2f86 Qz2f7b Qz2ef7 Qz2e97 Qz186f Qz2c Qz12c1.
Import Qz3b07 Qz3d12 Qz3d16 Qz3d2b Qz3d2c.
Import Qz30b8 Qz30b9 Qz30ce Qz30d9 Qz3184 Qz317b Qz3183 Qz317a Qz3177 Qz8b7 Qzc08 Qz11c8 Qz8f2 Qz3d13 Qz3d2a.
Import Qz318e Qz318a Qz26bb Qz2353 Qz3d1 Qz318f.
Import Qz3ca.
Import Qz1044.
Import Qz30c9.
Import Qz21bf Qz2a43 Qz235a Qz21c0 Qz1c20 Qz1b4b Qz1aff Qz1bed Qz477 Qz2ffd Qz3001 Qz68.
Import Qz28e9 Qz2228 Qz28f2 Qz1b44.
Import Qz2375 Qz2376 Qz1862 Qz22eb Qz2351 Qz1c1f Qz188a Qz189f Qz1a9 Qz480 Qz127b Qz12bc Qz473 Qz1c1d Qz24f3 Qze0 Qz1374 Qz55 Qz3008 Qz2f47 Qz2f45 Qz2ffe Qz1981 Qz2eb5 Qz229a Qz2437 Qz2451 Qzd54 Qz24f7 Qz250d Qz1c2a Qz16fc Qz4a Qz1c2b Qz24eb Qz2f4a Qz300c Qz300b Qz300d Qz300e Qz300a Qz3022 Qz2f4b Qz2efd Qz1cf9 Qze8a Qz129f Qz129d Qz8c5 Qz188e Qz222a Qz3023 Qz3026 Qz3020 Qz3009 Qz2f56 Qz242a Qz2eb6 Qz2ee9 Qz2f57 Qz301f Qz3afc Qz3afa.
Import Qz3 Qz5 Qz1 Qz18 Qz81 Qz54 Qzde Qz3de Qz1e Qz2ac Qz23 Qzf2 Qzd4 Qza1 Qz63 Qz2c2 Qze75 Qzf3 Qz7 Qze43 Qzf5e Qz2c5 Qze3 Qz3e4.
Import Qzf56 Qze5f Qz1b62 Qz2c4 Qz3ef4 Qz6f5 Qz5d5 Qz1ecd Qz3dc Qz6b4 Qz60f Qz8b1 Qz1f53 Qz17c.
Import Qz3d17 Qz3d2d Qzd7b Qz3000 Qz3035 Qz3af6 Qz3ef3 Qz3ef5 Qz3eff Qz3ef6 Qzd81.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_open_carried input ctxt s0 k lower (a u e z last:S) ev rec bs pl rows n bo arr tx log builder msg fence first m v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
reached frame_dispatch_call a open_target z ->
start_bindings z ev rec m(n2w 2) ->scalar_locals z(strlit "csnap"::resume_args) ->
guest_arenas z ->creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->
launch_for z msg ->evaluate(open_target,z)=(Some(panSem.Return v),last) ->
minted z ev ->(forall i,i=168 \/i=176 ->exists h,gas_cell z ev i=panSem.Word h /\w2n h+32<=scratchStart) ->
carried z last ev.
Proof.
intros D boot U P Site DRun Time Fr Sep J0 Reach (_ & Ez & Cz & Cm & Kind) Sc Arena (Bank & _ & _ & Ix & _) Launch Eval Mint HandlesLow.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Reach))as Mz.
destruct(launch_tables_at_live z bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(Tbl & Floor & cm & ca & sender & sp & fp & Cm0 & Target & K & From & Sender & _ & _ & Room & Ptr & _).
unfold has_word in Cm0;rewrite Cm in Cm0;injection Cm0 as <-.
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
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
assert(Mode:readable_start_mode entry child cr m).
{ refine(conj _(conj Order Fresh)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
assert(TimeS:lower<=clock entry)by(pose proof(evaluate_clock _ _ _ _ Call);lia).
destruct(HandlesLow 168(or_introl eq_refl))as(hA & HA & BA).
destruct(HandlesLow 176(or_intror eq_refl))as(hK & HK & BK).
destruct(Mint m Ptr)as(M1 & M2).
assert(Oa:gas_cell op m 152=panSem.Word hA)by(unfold gas_cell;rewrite Me;exact(eq_trans M1 HA)).
assert(Ok:gas_cell op m 160=panSem.Word hK)by(unfold gas_cell;rewrite Me;exact(eq_trans M2 HK)).
assert(LA:load_table(memory op)m 152=hA)by(pose proof(load_cell_word op m 152)as L;rewrite Oa in L;injection L as L;exact(eq_sym L)).
assert(LK:load_table(memory op)m 160=hK)by(pose proof(load_cell_word op m 160)as L;rewrite Ok in L;injection L as L;exact(eq_sym L)).
destruct Arena as(hp1 & fp1 & sp1 & (Hh & Fh & Sh) & Ord);rewrite Ptr in Sh;injection Sh as <-.
assert(Ap:arena_pointers op hp1 fp1 m)by(unfold arena_pointers;rewrite Ge;auto).
assert(Eo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ez).
pose proof(returning_open_code_length op opened m ev fp1 m _ Mop Msg Eo (proj1(proj2 Ap)) (proj2(proj2 Ap))
ltac:(destruct Ord as(_ & _ & _ & O4 & _);exact O4) (or_intror(N.le_refl _)) Bound Open)as CodeSize.
destruct(older_opened_snapshots input ctxt s0 k op opened m (n2w 2) _ hp1 fp1 m D
(reached_trans _ _ _ _ _ _ Site Path) Tag Msg Ap Ord (N.le_refl _) Bound CodeSize
ltac:(intros i[-> | ->];[rewrite LA;exact BA|rewrite LK;exact BK]) Open)
as(c4 & R4 & _ & (A4 & K4) & _);injection R4 as <-.
destruct(paid_start_handles input ctxt s0 k lower entry final child cr m out D U P TimeE
Entry Act C Fc Bottom Gap Link Mode Call)as(Af & Keep).
assert(Room280:w2n child+280<=2965299200)by exact(proj1(proj2 Fc)).
assert(Far:forall i,i<280 ->gas_cell entry child i=gas_cell opened child i).
{ intros i Hi;apply Other;intros(off & Off & E0);apply(f_equal(@w2n 64))in E0.
rewrite !frame_slot_offset in E0 by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists child;unfold active_child,gas_cell;rewrite(f_equal snd End:globals last=globals final),(f_equal fst End:memory last=memory final).
split;[exact Af|split].
+ refine(eq_trans(Keep 168(or_introl eq_refl))_);rewrite Far by lia;rewrite load_cell_word,A4,LA;symmetry;exact HA.
+ refine(eq_trans(Keep 176(or_intror eq_refl))_);rewrite Far by lia;rewrite load_cell_word,K4,LK;symmetry;exact HK.
Qed.
End Qz3f04.

Module Qz3f05.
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
Import Qzd65 Qz21de Qzd4 Qz1665 Qz4a Qzdcd Qze9a Qzefe Qz670 Qzc08 Qz185a Qz159 Qzd60 Qz8c5.

Import Qz8d5.
Import Qzc0c Qz6aa Qzebc Qzeed.
Import Qz24dc Qz12fe Qz184 Qz6f5.
Import Qz1848 Qz16fc.
Import Qz27bb Qz24a5.

Import Qz27bc Qz1282 Qz1299.
Import Qz2224 Qz1297 Qz1281.
Import Qz1c5b Qz217f Qz2223 Qz1f3a Qz129f Qz44f Qz184e Qz23 Qzd52 Qz1c50 Qz186f Qz185f Qz1c4f Qz5d5 Qze3 Qze99 Qz12ad Qz1e.
Import Qz27bd Qz27be Qz27ae Qz24dd Qz1860 Qzed2 Qz22ec.
Import Qz8c3 Qz1c6 Qz8d7 Qz8b7 Qz3 Qz1 Qz18 Qz185e Qze1c Qz2ac Qzcdb Qz81 Qzf19 Qz54 Qz203d Qze97 Qz5 Qz6a5 Qz2296.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz1c5b Qz27bf Qz2244 Qz27ae Qz22eb Qz220e Qz24cc Qz27c3 Qz186f Qze3 Qze99 Qze97.
Import Qz129a.
Import Qz1345 Qz24dc Qz24dd Qz27bc Qz27bb Qz22f3 Qz225e Qz2258 Qz12bf.
Import Qz229a Qz2a49 Qz2a43 Qz22f7 Qz1862 Qz21c0 Qz182f Qz44f Qz23 Qz12bc Qz24f9 Qz5d5 Qz81 Qz1e.
Import Qz3eea.
Import Qz30c9 Qz30cc.
Import Qze71 Qze6b Qz4f5 Qz26ba Qz8b7 Qz1ac0 Qze68 Qz3 Qz712 Qz2b5 Qz1 Qz1c2c Qzde Qz51 Qz50 Qz2c8 Qz1b44 Qzd52 Qz1c19 Qz1bec Qz477 Qz1715 Qz1c29 Qz1bef Qz1c2b Qz1b27 Qz18 Qz48e Qze67 Qz2ac Qz498 Qz31e Qz479 Qz55 Qz300a Qz3012 Qz3014 Qz2f40 Qz308e Qz30b5 Qz30ce Qz491 Qz1483 Qz5 Qz1010 Qz1577 Qz159 Qz173 Qz8f Qz4f.
Import Qz30b9 Qz30b8 Qzc08.
Import SourceSemantics Parameters.
Import SourceAllocation.
Import Qze68 Qz1bec Qz1715 Qz1b27 Qz3013 Qz3014.
Import Qz2e9 Qz10ff Qzd7f Qz1ac0 Qz1b26 Qz477 Qze0 Qz55 Qz2f41 Qz3015 Qz3012 Qz2f40 Qz1b4c.
Import Qz1c5b Qz21be Qz21bf Qz238f Qz252a Qz22eb Qz2351 Qz2500 Qz2e84 Qz2eb9 Qz2ebd Qz3c9 Qz2c2 Qz8b1 Qz1b44 Qz1aff Qz1bef Qzdf7 Qz2e7a Qz2e7e Qz24f9 Qz2f8d Qz173.
Import Qz1c6 Qz3010 Qze0c.
Import Qz1862 Qz2e66 Qz2e6b Qz300a Qz3011 Qz3016.
Import Qz30da Qz30c9 Qz30cb.
Import Qz2ef Qz4f5 Qz23f9 Qz229a Qz2402 Qz1c1f Qz1c2c Qz2e6f Qz2ebb Qz2e6d Qz2e6e Qze05 Qz16fc Qz44f Qz1a9 Qzde Qzfc Qz23 Qzd52 Qz12bc Qz473 Qz24eb Qz1f22 Qz186f Qz2ac Qz5d5 Qz11fd Qz31e Qz81 Qz11c8 Qz3017 Qz300f Qz30d9 Qz30dc Qz30dd Qz30de Qz30cf Qz30ba Qz1483 Qz11fb Qze3 Qz1cf9 Qz1010 Qz1e.
Import Qzd65 Qz1cfc Qz220e Qz182f Qz221d Qz1d0a Qz8b7 Qzd4 Qz3 Qz1 Qzd7b Qz4a Qz18 Qz1374 Qz1c4d Qz54 Qz1659 Qz1cfb Qz5 Qzc08 Qz159 Qzebc Qz4f.
Import Qz24dc Qz27ae Qz27c1 Qze97 Qz1388.


Import Base.
Import words alignment.
Import panSem.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz127f Qz2e6c Qzdf2 Qz1c4d Qz679 Qz149 Qzd3 Qze0c Qz12e5.
Import Qz21bc.
Import Qz184f Qz1837 Qz1d0a Qz1787 Qzf7a Qz1386 Qzed5 Qz19a8 Qzf7c Qz1378 Qz1379 Qzefe Qz11a9 Qz1829 Qzf0d.
Import Qz6a8.


Import Qz8b8.
Import Qz957.
Import Qzaff Qzb00 Qzaea.
Import Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz628 Qz318.
Import Qz877 Qz330 Qz88f Qz7.
Import Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz2db.
Import Qz453 Qz8d4 Qz6a4 Qz6a6 Qz64a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qze6.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz4fa Qz4ff Qzc49 Qz63.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2.
Import Qzc0b.
Import Qzd59 Qzcca Qzcb7 Qzd5a Qzd4f.
Import Qzc09 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qzeb3 Qzeb2 Qz4a Qz508.
Import Qzed3 Qzeef Qzef5 Qze99.
Import Qzef6.
Import Qz1344 Qzf0c Qzf21 Qzf45.
Import Qz3014 Qz3013 Qz3016 Qz3011 Qz27c1.
Import Qz220f Qz2258 Qz220a Qz24cd Qz24cf Qz2453 Qz2209 Qz225e Qz225b Qz150a Qz1ec6 Qz123e Qz173 Qz1ec3.
Import Qz1e50 Qz1e51 Qz1d56 Qz6ad Qz876 Qz32a Qz8f2 Qz10d5 Qz16e8 Qz1ead Qz31f Qz12a3.
Import Qz16e2.
Import Qz2254 Qz2431 Qz152b Qz1aad Qz1eb6 Qz6ac Qz17c.
Import Qz1c5b Qz2433 Qz220e Qz22f6 Qz12a0.
Import Qz1ebf Qz2434 Qz2424 Qz23b0 Qzddd.
Import Qzd5d Qzef0 Qzd60 Qzed2 Qz1293 Qzc08 Qz8c5 Qz6aa Qz6a5 Qz184 Qzc0c Qzebc.
Import Qze97 Qz1299 Qz129a Qzd4.
Import Qzd65 Qz240f Qz2412 Qz2417 Qz26ec Qz241b Qz2416 Qz185d Qz1c55 Qz2e67 Qz2ec1 Qzf19 Qz670 Qzf79 Qz4f.
Import Qz24f9 Qz3019.

Import Qz1e69.
Import Qz1eb8.
Import Qz2edf.
Import Qz2a6a.
Import Qz2cb5.
Import Qz3922.
Import Qz3288.
Import Qz2f31.
Import Qz297b.

Import Qz29aa.


Import Qz333e.
Import Qz30e0.
Import Qz26cb.
Import Qz3eec Qz3eed.
Import Qz2e6a Qz2ec3 Qz2e7d Qz3017 Qz301a.
Import Qz30d7 Qz30cc Qz30c9 Qz30d6.
Import Qz23fa Qz2299 Qz23f9 Qz240c Qz8b7 Qz2e7c Qz2e84 Qz2e6f Qz2e6d Qz2e6e Qzd7b Qz1c5a Qz8b1 Qzd52 Qz24eb Qzdf7 Qz3d2 Qz11fd Qze1 Qz11c8 Qz30d8 Qz3018 Qz30d9 Qz30df Qz30d0 Qz2f8d Qz30ba Qz308e Qz6f5 Qzbfc Qz203d Qz11fb.
Import Qz927 Qz8e9 Qz1eed.
Import Qz2ef Qz238f Qz2437 Qz22eb Qz182f Qzd54 Qz24f7 Qz24fa Qz2502 Qz2503 Qz2ec4 Qz44f Qz12bc Qz1bef Qz1c2b Qz1f22 Qz186f Qz300d Qz12ab Qz159.
Import Qz1862 Qz1005 Qze4b Qze49 Qz3 Qz2505 Qz1197 Qz450 Qzde Qz23 Qze89 Qz2e79 Qz630 Qz170f Qz1828 Qz1cf9 Qz1010 Qzdde Qze4a.
Import Qz2ebb Qz31e Qz2efe Qz301b Qz301c Qz2f51 Qz2f52 Qz1483.
Import Qz229a Qz2e9 Qz10ff Qzd7f Qz1623 Qz1 Qz1c1f Qz1c2c Qz2ee9 Qz1c2a Qz2508 Qz16fc Qz1a9 Qzfc Qz473 Qz1b26 Qz477 Qze0 Qz18 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qz301d Qz301e Qz300a Qz2f44 Qz3015 Qz3012 Qze3 Qz5 Qz1e Qz1b4c.
Import Qz3eea Qz3eee Qz3f03 Qz3f00.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma creation_deploy_linked input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (L0 & Held) Enter Body Fl.
split;[exact(creation_deploy_live input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz23f9.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite warm_shape,alive_shape in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw & CreatedW & Iw & _).
assert(Kw:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Nw;exact K0).
assert(Aw:active_child w ev).
{ destruct(creation_setter_view s w ev (load_table(memory s)ev 168) ca M K0 Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Warm)
as(en & endw & rv & Entry & Exit & _ & _ & _ & _ & RunW).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
unfold active_child;rewrite(f_equal globals Exit:globals w=globals endw),
(htab_set_frame_keys en endw _ (proj1 Me) RunW _ (or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(creation_key_after_alive input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P (reached_trans _ _ _ _ _ _ Site Hit)(mapped_preserved _ _ _ _ Warm M) Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active & Iq & Cq & Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in *.
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Call (mapped_preserved _ _ _ _ Warm M)).
destruct(deploy_after_alive ev q x site args Mq Active Rest Here)as(G & Names & ->).
destruct(creation_gas_key q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created & K).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz23f9.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in *.
pose proof(lookup_indexes_frame x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep x en bs tx msg fence first ca (preserve_reservations_frame x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
refine(warm_held_peers a x z msg (warm_peers_trans x en z msg (warm_peers_frame x en msg eq_refl) _) Held).
exact(deploy_warm_peers input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index).
Qed.

Lemma linked_to_nonce_sites input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _).
refine(linked_to_deploy_sites input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r
D U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(creation_deploy_linked input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low (path_mapped _ _ _ _ M At) Fr Gap Seed Here).
Qed.

Lemma creation_nonce_linked input ctxt s0 k lower (a u en o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col /\root=gc_col \/branch=gc_rest2 /\root=before_mark sc_mark gc_rest2) ->
reached gc_body en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,contract_for h child msg) ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation root h(creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At Journal (child & Packet)
site args Here x p ls rt r z Route (L0 & Held) Enter Body Fl.
split;[exact(creation_nonce_live input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R DRun Low M Fr Gap branch h root Kind At Journal (ex_intro _ child Packet)
site args Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Bank & Quiet & Words & Ix & Pack).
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
destruct(contract_at_live x child bs pl rows n bo arr tx log builder msg fence first
(contract_gas_for h x child msg Packet Gas Names) Ix)as(Tables & Floor & sender & Sender & Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs & Args & Lookup & _);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->);
cbn[Qz238f.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qz22eb.readable_key bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(created_key_keep x c _ _ _ _ _ _ (Qz182f.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created)).
refine(warm_held_peers a x z msg (warm_peers_trans x c z msg (warm_peers_frame x c msg eq_refl) _) Held).
exact(indexed_nonce_warm input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time).
Qed.

Theorem linked_body_to_start input ctxt s0 k lower (a u en o e t:S) ev rec r bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->
evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
let Q:=creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
Q t \/exists m last,reached gc_body en gc_rest2 m /\Q m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last /\
(exists child,contract_for m child msg) /\
(forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation(before_mark sc_mark gc_rest2)m Q site(strlit "increment_nonce")args).
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & Lo & Hi & Aa & _).
assert(Sender:named_sender en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10 (split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached gc_body en gc_rest1 w ->receipt_entry msg a w ev).
{ intros w At;exact(proj2(receipt_from_sender input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached gc_body en branch h ->(branch=gc_col \/branch=gc_rest2) ->
exists child,contract_for h child msg).
{ intros branch h At Kind;refine(receipt_nonce_path msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(receipt_warmed_index msg a w s ev (path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(creation_nonce_linked input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R Body Low M Fr Gap)as Nonce.
destruct(linked_to_nonce_sites input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r
D U P Site R Body Low M Gap Sender Arg Key Link Init
(fun h At=>Nonce gc_col h gc_col (or_introl(conj eq_refl eq_refl)) At Journal (Contract _ _ At (or_introl eq_refl)))
Run Flow)as[Done|(m & last & Visit & Live & Tail & End)].
- now left.
- pose proof(Contract _ _ Visit (or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce gc_rest2 m _ (or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.

Lemma creation_child_linked input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "child_message")args ->
preserves_lexical_invocation(before_mark mark body)h(creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route (L0 & Held) Enter Body Fl.
pose proof(creation_child_live input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args
D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route L0 Enter Body Fl)as Lz.
pose proof L0 as(Ix & _).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(reached_exit_clock _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(cm_call_arenas start a frame_dispatch_call lower site' x args Map
(Qz450.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(child_entry_arguments(dec_clock x)vs p ls rt Look)as(-> & gas & bank & Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct(constructed_child_message_footprint(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(q & Q & _ & Cap).
rewrite Sp in Q;injection Q as <-.
destruct(child_message_globals(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m & _ & _ & _ & Gm).
change(globals z=globals x |+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
exact(creation_linked_low a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z (conj L0 Held) Lz Dom Byte Keep).
Qed.

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).
Theorem creation_launch_linked input ctxt s0 k lower (a u en o e t:S) ev rec r bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->
evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
let Q:=creation_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
Q t \/exists h z w last v,reached gc_body en gc_rest2 h /\Q h /\state_frame t=state_frame z /\
evaluate(gc_rest2,h)=(r,z) /\reached gc_rest2 h sc_call w /\Q w /\
evaluate(sc_call,w)=(v,last) /\state_frame t=state_frame last /\
((v=None /\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_ & _ & _ & _ & _ & _ & _ & _ & Fr & _).
destruct(linked_body_to_start input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca
D U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)
as[Done|(h & z & At & Bank & Rest & Exit & Info & Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->launch_flow v ->Q pre).
{ intros pre v Prefix Good.
refine(creation_checked_linked a e o ev rec bs pl rows n bo arr tx log builder msg fence first h pre _ v tail_effect
tail_pointer_check Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold tail_effect,create_inc in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(creation_child_linked input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first sc_mark gc_rest2 site args
D U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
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
exact(creation_linked_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first z t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z' & Back & Final);rewrite Rest in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(creation_linked_data a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre w Fr Gap
(eq_sym Data) _ _ (Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ (cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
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
End Qz3f05.

Module Qz3f06.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import alignment.
Import panSem.
Import list.
Import alist.

Import Ast.
Import SourceSemantics Parameters.
Import Parameters SourceSemantics.
Import Ast HostMemory.
Import HostMemory.
Import extra.
Import ffi.
Import Base.
Import SourceSemantics.
Import Parameters.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qz2ee Qz3c9 Qz3c8 Qz2c2 Qz18a1 Qz18ac Qz3db Qze63.

Import Qz23e8 Qz2521 Qz2520.
Import Qz2528 Qz2a59 Qz26bb.
Import Qz2458 Qz24c5 Qz2a57 Qz2a58 Qz1f3a Qz60f Qz3de Qz1ec9.
Import Qzbcc Qzab2 Qzc14 Qz1268 Qz3ab Qz1269.
Import Qz3ae Qz2db Qz7c1 Qz3b7 Qz1b33 Qz1b30 Qz18b4 Qz1011 Qz101e Qz50 Qz8c Qz1b3e Qz40 Qz100d.
Import Qz3b12 Qz3b13 Qz16a Qz3bc Qz1c92 Qz1bc1 Qzff5 Qz17b Qz122a Qz4f5 Qz1b35.

Import Qzfbb.
Import Qz1018.



Import Qz21b8 Qz21b6 Qz12a0 Qz6ad Qz1ebf Qz170f Qz1828.
Import Qz23e4 Qz23e5.
Import Qz21fc Qz21fe Qz2b5 Qz1c51 Qz1350 Qzddd.

Import Qz23ea Qz23eb Qz1956 Qz2f2 Qz319 Qz455 Qz8eb Qzad2 Qz4f.
Import Qz2373 Qz26ad Qz23e6 Qz23e9 Qz2680 Qze68 Qz150a Qz172f Qz123e Qz60d Qz479.
Import Qz26ba Qz2617 Qz2618.
Import Qz23e7 Qz23ec.
Import Qz21b1 Qz17c Qz1218 Qz172e Qz1376 Qz1971 Qz197b Qz197a Qze89 Qz136c Qz616 Qz18bd Qz195e Qz3dc Qz197f Qz1b5b Qz8b3.
Import Qz2c8 Qze1 Qz318 Qz1adb Qz61c Qz1010.
Import Qz1adc Qz1f07 Qz1f04.
Import Qz3039 Qz1955 Qz134e Qz2a56 Qz1f47 Qz12a1 Qz3b16 Qz3b15.
Import Qz3e4.
Import Qz3b07 Qz3d12 Qz3d16.
Import Qz1fe6 Qz18b3 Qz159.
Import Qz2437 Qz2451 Qzd54 Qz2c5 Qz24f7 Qz250d Qz250f Qz1c2a Qz4a Qzde Qz2f4a Qzf5e Qz11c8 Qz300c Qz300d Qz30d9 Qz3182 Qz2f4b Qz30ba Qz2efd Qz308e Qz30b5 Qze8a.
Import Qz32d6 Qz182f.
Import Qz2376 Qz229a Qz242a Qz2351 Qz269e Qz21c0 Qz1 Qz1c1f Qz2eb6 Qz2ee9 Qz2eb4 Qz1c20 Qz1b4b Qz1aff Qz1bed Qz477 Qz1c2b Qz2f57 Qz3008 Qz300a Qz3481 Qz3483 Qz3000.
Import Qz22eb Qz8b7 Qzd4 Qz3 Qz450 Qz189f Qz16fc Qz44f Qz1a9 Qz480 Qz127b Qz23 Qzd52 Qz473 Qz1be1 Qz41a Qz24eb Qz24f3 Qz1bee Qz18 Qz1374 Qz1c4d Qz5d5 Qze93 Qz81 Qz54 Qz2f47 Qz2f45 Qz2f56 Qz3337 Qz3470 Qz1981 Qzf0d Qz5 Qz670 Qz1cf9 Qz1e Qz8f2 Qz2eb5 Qz129f Qz129d Qz8c5 Qz63.
Import Qz300e Qz3026 Qz3023 Qz301f Qz3480 Qz3484 Qz220e.
Import Qze50 Qz2ac Qz186f.
Import Qz8b1 Qz86c Qz2a5a Qz2527 Qz2517 Qz12ab Qz2ef7 Qz3162 Qze3 Qz8b8 Qz55 Qz1862 Qz31e.


Import Qz3161.
Import Qz2517 Qz1623 Qz3159 Qz315a Qz3164 Qz1061 Qz2fff Qz2f69.
Import Qz2f7d Qz347a Qz347d.

Import Qz220e Qz3024 Qz670.


Import Qz1c1a Qz2f67.


Import Qz318b Qz318c Qz318d.

Import Qz21bc Qz2377 Qz1197 Qz12fd Qz24f0 Qz2e77 Qz2e99 Qz2ea6 Qz3170 Qz316f Qz3186 Qz3167 Qz207b.
Import Qz15af Qz3173 Qz3187.

Import Qzf64 Qz2374 Qz2240 Qz21c1 Qzfc Qz316e.
Import Qz30cc.
Import Qz2373 Qz2450 Qz298a Qz2458 Qz2452 Qz24c5 Qz2a58 Qz23e6 Qz182f Qz1f3a Qz1218 Qz150a Qz44f Qzd52 Qz1ec9 Qz3025 Qz30ba Qz317c Qz317d Qz317e Qz317f Qz308e Qz30b5 Qz12ab Qz1c7.

Import Qz3189.

Import Qz308b.


Import Qz1c6 Qz223b Qz1f3c Qz2e9 Qz1b56 Qzd7f Qz1b26 Qz1c1b Qz1bec Qz1c29 Qz1bef Qze89 Qz2f2c Qz1b4c Qzf0.

Import Qz1b4d.
Import Qz2370 Qz2a03 Qz2a04 Qz236e Qz251e Qz2521 Qz2520 Qz2c0 Qz1893 Qz188f Qz172f Qze50 Qz18a0 Qz4e7 Qzdbc Qz4eb Qze91 Qz3d2 Qzf57 Qze87.
Import Qz21b6 Qz2a05 Qz463.
Import Qz2a0c Qz49e.
Import Qz132e Qz2a31 Qz2a2b Qz284d Qze93 Qze86.
Import Qz2ef5.
Import Qz2ef6.
Import Qz2a5a.
Import Qz27e2 Qz28e7 Qz188c Qz10 Qz248c Qz474 Qz1377 Qz165f Qz1c5c Qzc.
Import Qz1576.
Import Qz1372 Qz21b0 Qz21b1 Qz2b5 Qz2ee Qz3c9 Qz3c8 Qz1376 Qz197b Qz197a Qz136c Qz616 Qz1be9 Qz197f Qz4ac Qz1894 Qz60c Qz18a1 Qz3db Qze63 Qz173.

Import Qz2da.
Import Qz42.
Import Qz197 Qz2f0.
Import Qz2f1 Qz2f2 Qz17b.
Import Qz31b Qz3ac Qz333 Qz31c Qz332.
Import Qz2ef.
Import Qz1210 Qz1212 Qz318 Qz3ad Qz319 Qz3ae Qz2db Qz5be Qz7c1 Qze1.
Import Qzf4d Qz148 Qz1b3.
Import Qz1273 Qz135f Qz6c0 Qz8c.
Import Qz172e.
Import Qz86c Qz2f7c Qz21b2 Qz1973 Qz1240 Qz18ac.
Import Qz12d2 Qz2f40 Qz1d07 Qz1895.
Import Qzf0c Qzf6f Qz2e96 Qz2e76 Qz2c8 Qz206d Qz24ee Qz1f22 Qz872 Qz31e Qz479 Qz1cc Qze97 Qzf73 Qz2072 Qz1345 Qz2f26.
Import Qz3ab Qz4f.
Import Qz1899 Qz3470 Qz3475 Qz32cb Qz2f84 Qz1c58 Qz159.
Import Qz1bee Qz2f3b Qz1ef4 Qzf0d Qz2f85 Qz2f86 Qz2f7b Qz2ef7 Qz2e97 Qz186f Qz2c Qz12c1.
Import Qz3b07 Qz3d12 Qz3d16 Qz3d2b Qz3d2c.
Import Qz30b8 Qz30b9 Qz30ce Qz30d9 Qz3184 Qz317b Qz3183 Qz317a Qz3177 Qz8b7 Qzc08 Qz11c8 Qz8f2 Qz3d13 Qz3d2a.
Import Qz318e Qz318a Qz26bb Qz2353 Qz3d1 Qz318f.
Import Qz3ca.
Import Qz1044.
Import Qz30c9.
Import Qz21bf Qz2a43 Qz235a Qz21c0 Qz1c20 Qz1b4b Qz1aff Qz1bed Qz477 Qz2ffd Qz3001 Qz68.
Import Qz28e9 Qz2228 Qz28f2 Qz1b44.
Import Qz2375 Qz2376 Qz1862 Qz22eb Qz2351 Qz1c1f Qz188a Qz189f Qz1a9 Qz480 Qz127b Qz12bc Qz473 Qz1c1d Qz24f3 Qze0 Qz1374 Qz55 Qz3008 Qz2f47 Qz2f45 Qz2ffe Qz1981 Qz2eb5 Qz229a Qz2437 Qz2451 Qzd54 Qz24f7 Qz250d Qz1c2a Qz16fc Qz4a Qz1c2b Qz24eb Qz2f4a Qz300c Qz300b Qz300d Qz300e Qz300a Qz3022 Qz2f4b Qz2efd Qz1cf9 Qze8a Qz129f Qz129d Qz8c5 Qz188e Qz222a Qz3023 Qz3026 Qz3020 Qz3009 Qz2f56 Qz242a Qz2eb6 Qz2ee9 Qz2f57 Qz301f Qz3afc Qz3afa.
Import Qz3 Qz5 Qz1 Qz18 Qz81 Qz54 Qzde Qz3de Qz1e Qz2ac Qz23 Qzf2 Qzd4 Qza1 Qz63 Qz2c2 Qze75 Qzf3 Qz7 Qze43 Qzf5e Qz2c5 Qze3 Qz3e4.
Import Qzf56 Qze5f Qz1b62 Qz2c4 Qz3ef4 Qz6f5 Qz5d5 Qz1ecd Qz3dc Qz6b4 Qz60f Qz8b1 Qz1f53 Qz17c.
Import Qz3d17 Qz3d2d Qzd7b Qz3000 Qz3035 Qz3af6 Qz3ef3 Qz3ef5 Qz3eff Qz3ef6 Qzd81.
Import Parameters SourceSemantics SourceAllocation.
Import Qz2406 Qz242e Qz243b Qz243f Qz2407 Qz2421 Qz2ed9 Qz2502 Qz2eda Qz2ed8.
Import Qz242a Qz2ee9 Qz2f51 Qz2f52.
Import Qz300b Qz3022 Qz2f45 Qz2ffe Qz1981.
Import Qz2efe Qz2f57 Qz3023.
Import Qz21de Qz1665 Qze9a Qz185a.

Import Qz8d5.

Import Qz12fe.
Import Qz1848.
Import Qz24a5.

Import Qz1282.
Import Qz2224 Qz1297 Qz1281.
Import Qz217f Qz2223 Qz1c50 Qz185f Qz1c4f Qz12ad.
Import Qz27bd Qz27be Qz22ec.
Import Qz185e Qze1c Qzcdb Qz2296.
Import Qz27bf Qz2244 Qz24cc Qz27c3.

Import Qz24dd Qz27bb Qz22f3 Qz12bf.
Import Qz2a49 Qz22f7.

Import Qze71 Qze6b Qz712 Qz51 Qz50 Qz1c19 Qz1c29 Qz48e Qze67 Qz498 Qz491 Qz1577.
Import Qze68 Qz1bec Qz1715 Qz1b27.
Import Qz10ff Qzd7f Qz1ac0 Qz1b26 Qz2f41 Qz2f40 Qz1b4c.
Import Qz21be Qz238f Qz252a Qz2500 Qz2eb9 Qz2ebd Qz1b44 Qz2e7a Qz2e7e.
Import Qz3010.
Import Qz2e66 Qz2e6b.
Import Qz30da Qz30cb.
Import Qz2ef Qz2402 Qz1c1f Qz1c2c Qz2e6f Qz2ebb Qz2e6d Qz2e6e Qz11fd Qz300f Qz30dc Qz30dd Qz30de Qz30cf Qz1483 Qz11fb Qz1010.
Import Qz1cfc Qz221d Qz1cfb.
Import Qz27ae Qz1388.
Import Qz127f Qz23f9 Qz2e6c Qz16fc Qz3d2 Qz679 Qz149 Qzd3 Qze0c Qz12e5.

Import Qz1837 Qz1d0a Qz1787 Qzf7a Qzed5 Qz19a8 Qzf7c Qz1378 Qz1379 Qzefe Qz11a9.
Import Qz6a8.



Import Qz957.
Import Qzaff Qzb00 Qzaea.
Import Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz628.
Import Qz877 Qz330 Qz88f Qz7.
Import Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7.
Import Qz8d4 Qz6a4 Qz6a6 Qz64a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz2e9 Qz4fa Qz4ff Qzc49.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2.
Import Qzc0b.
Import Qzd59 Qzcca Qzcb7 Qzd5a Qzd4f.
Import Qzc09 Qzd5b Qz5ad.
Import Qzd5c Qzd5e.
Import Qzd61 Qzd64.
Import Qze96.
Import Qzeb3 Qzeb2 Qz508.
Import Qzed3 Qzeef Qzef5 Qze99.
Import Qzef6.
Import Qz1344 Qzf21 Qzf45.
Import Qz3012 Qz3014 Qz3013 Qz3015 Qz3016 Qz3011 Qz3017 Qz27c1.
Import Qz220c Qz1eaa Qz16a Qz12a4 Qze38 Qz1eab Qzf83 Qzc06.
Import Qz1d04.
Import Qz225a Qz1eb3.
Import Qz225d.
Import Qz1e66 Qz1c4d Qz1c2f Qzdd3 Qz1eae.
Import Qz225c Qzdcd Qzdf2 Qz129e Qz1834 Qz16de Qz129c.
Import Qz2262 Qz24ce Qz2430.
Import Qz4f5 Qz2260 Qz1eaf Qz64f Qz1eb5 Qz152e.
Import Qz2261 Qz1e67 Qz129f Qz129d.
Import Qz220f Qz2258 Qz220a Qz24cd Qz24cf Qz2453 Qz2209 Qz225e Qze89 Qz1ec6 Qz123e Qz1ec3.
Import Qzdef Qz9d Qzeed.
Import Qz28a1.
Import Qz1e50 Qz1e51 Qz1d56 Qz6ad Qz876 Qz32a Qz10d5 Qz16e8 Qz1ead Qz31f Qz12a3.
Import Qz16e2.
Import Qz2254 Qz2431 Qz152b Qz1aad Qz1eb6 Qz6ac.
Import Qz1c5b Qz2433 Qz22f6.
Import Qz1ebf Qz2434 Qz2424.
Import Qzd5d Qzef0 Qzed2 Qz1293 Qz6aa Qz184 Qzc0c.
Import Qz1299 Qz129a.
Import Qz240f Qz2412 Qz2417 Qz26ec Qz241b Qz2416 Qz185d Qz1c55 Qz2e67 Qz2ec1 Qzf19.
Import Qz2299 Qz240c Qz1c5a Qz3019 Qzbfc Qz203d.
Import Qz24fa.
Import Qz1e69.
Import Qz1eb8.
Import Qz2edf.
Import Qz2a6a.
Import Qz2cb5.
Import Qz3922.
Import Qz3288.
Import Qz2f31.
Import Qz297b.
Import Qz2e6a.
Import Qz29aa.
Import Qz301a.
Import Qz2ec3.
Import Qz333e.
Import Qz30e0.
Import Qz26cb.
Import Qz3eed.
Import Qz2a61 Qz2449 Qzf3 Qz24f8.
Import Qz8c3 Qz1c6 Qz1f0a Qz1c09 Qz1f0d Qz1c13 Qz2627 Qz184c Qz184f Qz1c32 Qz1839 Qz1569 Qz184e Qz1829 Qzc08 Qzf79 Qz889 Qz6a5 Qzd60 Qz8f.
Import Qz182c Qz184b Qz1860 Qz1574 Qz1575 Qzebc.
Import Qz27c8.
Import Qz225f Qz225b Qz1eb4 Qz670.
Import Qz24dc Qz27bc Qz3eec Qz3eee.
Import Qz23b8 Qz23b0 Qz23b2 Qz23b1 Qz2e87 Qz1386 Qz1322 Qz1c74 Qz1321 Qz3002.
Import Qz2a46 Qz165e Qz2e80 Qzf98 Qz1abc Qz1b1e Qz2e79.
Import Qz2e81 Qz2e84 Qz2e86 Qze05 Qz1f22 Qz24f9 Qz479 Qz2f8d.
Import Qz2246 Qz2a43 Qz2351 Qz21c0 Qz12bc Qz3000.
Import Qz30cc Qz30c9 Qz30d7.
Import Qz21bf Qz2375 Qz235a Qz2389 Qz21c1 Qz2e8a Qz1197 Qz3c9 Qz1aff Qz1be1 Qz41a Qz1c1d Qzdf7 Qz3170 Qz3179 Qz3178 Qz3004 Qz2eb5 Qz68.
Import Qz3003 Qz3005 Qz3006 Qz3007.
Import Qz284b Qz1fe8.
Import Qz236f Qz21b6 Qz236e Qz236c Qz220e Qz236d Qz2352 Qz236b Qz2b5 Qz172f Qz378 Qz12a0 Qz4e7 Qz2c4 Qz4eb Qz1b65 Qz170f Qz49e Qze43 Qz3b9 Qz1b62 Qz1349 Qzddd.

Import Qz171a.
Import Qz458 Qz8d7 Qz2f2 Qz318 Qz459 Qz2db Qz332 Qz44a Qz45c Qz453 Qze78 Qz67 Qz454 Qz3dc Qze82 Qz12a6 Qz44d.

Import Qz142d Qz5f7 Qz1c70 Qze6f Qz8b3 Qz3e3 Qz1da Qz450.
Import Qz18ac Qz1c71 Qz1bea Qz1240 Qze5f Qz6f5 Qz173.
Import Qzd7b Qz18a4 Qze91 Qze86 Qzf2.
Import Qze93.
Import Qz32db.

Import Qz1bef Qz2504.


Import Qz32da Qz3076 Qz32b7 Qz1659 Qzf0d.
Import Qz2451 Qz1862 Qz24f7 Qz250f Qz1c2a Qz1c2b Qz24eb Qz2f4a Qz300d Qz300e Qz300a Qz3182 Qz2f4b.
Import Qz2437 Qz2450 Qz298a Qz2458 Qz2452 Qz2a58 Qz1f3a Qzd54 Qz2c5 Qz17c Qz60f Qz1 Qz250d Qz1218 Qz150a Qz2c2 Qz1ec9 Qze1 Qzf5e Qz300c Qz30d9 Qz3025 Qz317f Qz2efd Qz1cf9 Qze8a Qz8c5.
Import Qz32dc Qz32e0 Qz32e3 Qz32a6 Qz2151 Qz2358 Qz251e Qz24c5 Qz26ba.
Import Qz2373 Qz23e6 Qz2528 Qz2521 Qz172e Qz8b8 Qz30ba Qz317c Qz3190 Qz317d Qz317e Qz30b5 Qz30ce.
Import Qz1cfe.
Import Qz32f3 Qz32f4 Qz32f5 Qzfc Qz1b56.
Import Qz229a Qz223b Qz26bb Qz2527 Qz22eb Qz1623 Qze50 Qz8b1 Qz318e Qz1061 Qz2f69 Qz1828 Qz12ab Qz86c Qz1c7.
Import Qz2353.
Import Qz32f6 Qz32f8 Qz32f9 Qz188f Qz3ca.
Import Qz32d3 Qz32eb Qz32d1 Qz32ec Qz304c Qz1e6f Qz1631 Qzd62 Qzd65.
Import Qz23 Qz3173 Qz11c8 Qz8f2.
Import Qz32e6 Qz32ba Qz32e9 Qz3172 Qz477.
Import Qz21bc Qz235c Qz235d Qz182f Qz2238 Qz2237 Qzf97 Qz8b7 Qz2073 Qzf0c Qzd4 Qz3 Qzf6f Qz2e74 Qzf94 Qz2e96 Qz2e76 Qz2e75 Qz188a Qz189f Qz44f Qz1a9 Qz4a Qzde Qz2c8 Qz12fd Qz3d1 Qz480 Qz127b Qzd52 Qz2e97 Qz473 Qz24f3 Qz24f0 Qz1bee Qz18 Qz186f Qz872 Qz1374 Qzf8b Qz2071 Qz2ac Qz5d5 Qz15af Qz1c63 Qz31e Qz81 Qz54 Qz55 Qz316f Qz3171 Qz316e Qz302d Qz3032 Qz308e Qz1cc Qze3 Qze97 Qz5 Qz1e Qz159 Qzf73 Qz2072 Qz207b Qz2070 Qz63 Qz4f.
Import Qz1576 Qzdbc Qz2520.
Import Qz32a7 Qz3de Qz1345 Qz3ef5 Qz3eea Qz3eff Qz3f00 Qz3f01 Qz3f02 Qz3efa.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_open_linked input ctxt s0 k lower (a u e z last:S) ev rec bs pl rows n bo arr tx log builder msg fence first m v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
reached frame_dispatch_call a open_target z ->
start_bindings z ev rec m(n2w 2) ->scalar_locals z(strlit "csnap"::resume_args) ->
guest_arenas z ->creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->
launch_for z msg ->evaluate(open_target,z)=(Some(panSem.Return v),last) ->
minted z ev ->child_message_links z ev msg ->warm_held a z msg ->transfers_keep_links start lower ->
exists child,active_child last child /\child_message_links last child msg /\warm_held a last msg /\
runtime_message_tables last bs pl rows n bo arr tx log builder msg fence first /\
gas_cell last child 168=gas_cell z ev 168 /\gas_cell last child 176=gas_cell z ev 176.
Proof.
intros D boot U P Site DRun Time Fr Sep J0 Reach (_ & Ez & Cz & Cm & Kind) Sc Arena (Bank & _ & _ & Ix & _) Launch Eval Mint Links Held Transfers.
assert(HandlesLow:forall i,i=168 \/i=176 ->exists h,gas_cell z ev i=panSem.Word h /\w2n h+32<=scratchStart).
{ intros i[-> | ->].
- destruct(runtime_low_handles z bs pl rows n bo arr tx log builder msg fence first (proj1 Ix) 152 (or_introl eq_refl))as(h & H & B).
exists h;split;[|exact B];rewrite <-H,!load_cell_word;exact(f_equal panSem.Word(proj1 Links)).
- destruct(runtime_low_handles z bs pl rows n bo arr tx log builder msg fence first (proj1 Ix) 160 (or_intror eq_refl))as(h & H & B).
exists h;split;[|exact B];rewrite <-H,!load_cell_word;exact(f_equal panSem.Word(proj2 Links)). }
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Reach))as Mz.
destruct(launch_tables_at_live z bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(Tbl & Floor & cm & ca & sender & sp & fp & Cm0 & Target & K & From & Sender & _ & _ & Room & Ptr & _).
unfold has_word in Cm0;rewrite Cm in Cm0;injection Cm0 as <-.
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
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
assert(Mode:readable_start_mode entry child cr m).
{ refine(conj _(conj Order Fresh)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
assert(TimeS:lower<=clock entry)by(pose proof(evaluate_clock _ _ _ _ Call);lia).
destruct(HandlesLow 168(or_introl eq_refl))as(hA & HA & BA).
destruct(HandlesLow 176(or_intror eq_refl))as(hK & HK & BK).
destruct(Mint m Ptr)as(M1 & M2).
assert(Oa:gas_cell op m 152=panSem.Word hA)by(unfold gas_cell;rewrite Me;exact(eq_trans M1 HA)).
assert(Ok:gas_cell op m 160=panSem.Word hK)by(unfold gas_cell;rewrite Me;exact(eq_trans M2 HK)).
assert(LA:load_table(memory op)m 152=hA)by(pose proof(load_cell_word op m 152)as L;rewrite Oa in L;injection L as L;exact(eq_sym L)).
assert(LK:load_table(memory op)m 160=hK)by(pose proof(load_cell_word op m 160)as L;rewrite Ok in L;injection L as L;exact(eq_sym L)).
destruct Arena as(hp1 & fp1 & sp1 & (Hh & Fh & Sh) & Ord);rewrite Ptr in Sh;injection Sh as <-.
assert(Ap:arena_pointers op hp1 fp1 m)by(unfold arena_pointers;rewrite Ge;auto).
assert(Eo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ez).
pose proof(returning_open_code_length op opened m ev fp1 m _ Mop Msg Eo (proj1(proj2 Ap)) (proj2(proj2 Ap))
ltac:(destruct Ord as(_ & _ & _ & O4 & _);exact O4) (or_intror(N.le_refl _)) Bound Open)as CodeSize.
destruct(older_opened_snapshots input ctxt s0 k op opened m (n2w 2) _ hp1 fp1 m D
(reached_trans _ _ _ _ _ _ Site Path) Tag Msg Ap Ord (N.le_refl _) Bound CodeSize
ltac:(intros i[-> | ->];[rewrite LA;exact BA|rewrite LK;exact BK]) Open)
as(c4 & R4 & _ & (A4 & K4) & _);injection R4 as <-.
destruct(paid_start_handles input ctxt s0 k lower entry final child cr m out D U P TimeE
Entry Act C Fc Bottom Gap Link Mode Call)as(Af & Keep).
assert(Room280:w2n child+280<=2965299200)by exact(proj1(proj2 Fc)).
assert(Far:forall i,i<280 ->gas_cell entry child i=gas_cell opened child i).
{ intros i Hi;apply Other;intros(off & Off & E0);apply(f_equal(@w2n 64))in E0.
rewrite !frame_slot_offset in E0 by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(HeldE:warm_held a entry msg).
{ refine(held_low a z entry bs pl rows n bo arr tx log builder msg fence first (proj1 Ix) (proj1 Te) _ _ _ Held).
- exact(eq_trans(reached_domain _ _ _ _ At)(eq_sym(eq_trans(eq_sym(f_equal memaddrs E))(reached_domain _ _ _ _ Path)))).
- exact(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(eq_trans(eq_sym(f_equal be E))(reached_byte_order _ _ _ _ Path)))).
- intros q L;exact(Lower q ltac:(lia)). }
assert(Cells:forall i,i=152 \/i=160 ->gas_cell entry msg i=gas_cell z msg i)
by(intros i O;exact(eq_trans(proj1 HeldE i O)(eq_sym(proj1 Held i O)))).
assert(New168:gas_cell entry child 168=gas_cell z ev 168)
by(rewrite Far by lia;rewrite load_cell_word,A4,LA;symmetry;exact HA).
assert(New176:gas_cell entry child 176=gas_cell z ev 176)
by(rewrite Far by lia;rewrite load_cell_word,K4,LK;symmetry;exact HK).
assert(LinksE:child_message_links entry child msg).
{ assert(L1:gas_cell z ev 168=gas_cell z msg 152)by(rewrite !load_cell_word;exact(f_equal panSem.Word(proj1 Links))).
assert(L2:gas_cell z ev 176=gas_cell z msg 160)by(rewrite !load_cell_word;exact(f_equal panSem.Word(proj2 Links))).
pose proof(eq_trans New168(eq_trans L1(eq_sym(Cells 152(or_introl eq_refl)))))as Q1.
pose proof(eq_trans New176(eq_trans L2(eq_sym(Cells 160(or_intror eq_refl)))))as Q2.
rewrite !load_cell_word in Q1,Q2;injection Q1 as Q1;injection Q2 as Q2;exact(conj Q1 Q2). }
assert(St:startup_stack entry child cr).
{ refine(creation_stack_at_start op opened entry ev rec m child cr Mop
ltac:(unfold guest_arenas,arena_pointers;rewrite Ge;exists hp1,fp1,m;exact(conj(conj Hh(conj Fh Ptr))Ord))
ltac:(unfold empty_word;rewrite Ge;exact Empty) _ _ _ Bound Msg Tag Open G Act C Other Fc
(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Entry (or_introl eq_refl))).
- unfold active_child;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge. }
destruct(warm_links_root_memory entry child bs pl rows n bo arr tx log builder msg fence first (proj1 Te) Fc LinksE
(proj1(proj2 HeldE)) (proj2(proj2 HeldE)))as(ra & rb & Memory).
destruct(frame_start_links input ctxt s0 k lower entry final child cr m out bs pl rows n bo arr tx log builder msg fence first ra rb
D U P Transfers Entry Call TimeE Fc Bottom Gap Fresh Link
(or_intror(conj Order(conj Te(conj Journal(ex_intro _ sender(ex_intro _ ca(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))))))) (conj St Memory))
as((StF & (Rf & _ & LinksF)) & CellsF & WarmF).
assert(HeldF:warm_held a final msg).
{ split;[|exact WarmF];intros i O;exact(eq_trans(CellsF i O)(proj1 HeldE i O)). }
destruct(evaluate_invariants _ _ _ _ Eval)as(De & _ & Be & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(Dl:memaddrs last=memaddrs final).
{ rewrite De,Df,(reached_domain _ _ _ _ At),(reached_domain _ _ _ _ Reach);reflexivity. }
assert(Bl:be last=be final).
{ rewrite Be,Bf,(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Reach);reflexivity. }
exists child;refine(conj _(conj _(conj _(conj _(conj _ _))))).
- unfold active_child;rewrite(f_equal snd End:globals last=globals final);exact Af.
- exact(child_message_links_frame final last child msg (f_equal fst End) LinksF).
- exact(warm_held_peers a final last msg (warm_peers_same final last msg (f_equal fst End) Dl Bl) HeldF).
- exact(runtime_message_tables_same_data final last _ _ _ _ _ _ _ _ _ _ _ _ End Dl Bl Rf).
- unfold gas_cell;rewrite(f_equal fst End:memory last=memory final);exact(eq_trans(Keep 168(or_introl eq_refl))New168).
- unfold gas_cell;rewrite(f_equal fst End:memory last=memory final);exact(eq_trans(Keep 176(or_intror eq_refl))New176).
Qed.
End Qz3f06.

Module Qz3f07.
(* The facts at the start of a creation handler, with the warm head one cut later: the iteration that ends at the cut
   starts at least one clock above it. *)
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
Import ListNotations.
Import Qz2ee8 Qz2eea Qz2ee9 Qz2ee7 Qz129f Qz129d Qz8c5 Qzf3 Qz5f7 Qz8b1.
Import Qz2eed Qz12ab.
Import Qz2ee1 Qz23f9 Qz2eee Qz2eef Qz2ec0 Qz1c1f.
Import Qz3 Qzfc Qz480 Qz2ed6 Qz2500 Qz2503 Qz1c2a Qz1bef Qz206b Qz2075 Qz2078 Qz2ed7 Qz2ef2 Qz2ef3 Qz2f2e.
Import Qz2edc Qz2421 Qz2f37 Qz2f3a Qz2eb6 Qz2507 Qz71b Qz1c2b.
Import Qz2eff.
Import Qz2efd Qz2efe.
Import Qz2f3e Qz2f45 Qzd4.
Import Qz207e Qz182f Qzd7b Qz3027 Qz1cfb.
Import Qz3034 Qzf19 Qz1862.
Import Qz302a Qz3035.
Import Qz3000.
Import BBCopy Qz31b Qz1310 Qz189a Qz2fff.
Import Qz3029.
Import Qz133c Qz207c Qz208f Qz22eb Qz1f4d Qz189f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz127b Qz23 Qzf46 Qzf Qz18 Qz1da Qz1374 Qz46f Qz2ac Qz248f Qz5d5 Qz10 Qz15af Qz81 Qz54 Qz2ffe Qz234c Qz2f7a Qz3165 Qz3168 Qz2fa5 Qz2fb9 Qz2faa Qz2fac Qz1981 Qze3 Qzf0d Qz5 Qz2f7e Qz1e Qzc Qz12c1 Qz2e95 Qz63.
Import Qz3036 Qz3169 Qz3af6 Qz3afe Qz3afd Qz3aff.
Import Qz2ef1 Qz2f46 Qz3028 Qz3b02.
Import ListNotations.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Lemma dispatch_spends (a u:RunState):evaluate(frame_dispatch_call,a)=(None,u) ->1<=clock a.
Proof.
intros Run;destruct(N.eq_dec(clock a)0)as[Z|N0];[|lia].
exfalso;unfold frame_dispatch_call in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate].
destruct(lookup_code _ _ _)as[(body & ls & sh)|];[|discriminate].
rewrite Z in Run;cbn in Run;discriminate.
Qed.

Lemma selected_from_later_head input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start (lower+1) ->all_creation103 start lower ->all_creation100 start lower.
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
assert(Tx:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;pose proof(dispatch_spends _ _ Body:1<=clock x-1);lia).
assert(Th:lower+1<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head (lower+1) Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(creation_active_slot a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
pose proof(consumer_arenas start x frame_loop lower M Base U P eq_refl
(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))ltac:(lia))as Arena.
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

Theorem creation_facts_later input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start (lower+1) ->all_creation103 start lower ->
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->guest_arenas a ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer a ev ->
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->
reached Qz1e.entry_call start(creation_handler d)e ->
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz23.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(selected_from_later_head input ctxt s0 k lower D M U P AWH Src)as H100.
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
assert(Tx:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;pose proof(dispatch_spends _ _ Body:1<=clock x-1);lia).
assert(Th:lower+1<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head (lower+1) Mh RootWarm Fin Oth x Past On Tx)as AW.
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

Local Opaque evaluate.
Lemma create_handler_later input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->bb_aw_head start (lower+1) ->all_creation103 start lower ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a,state_frame a=state_frame x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns /\receipt_root_query head msg owns) ->
packet_create_handler start head lower bs tx msg fence first Live (fun x=>payment_key_stack bs tx msg fence first x /\target_stack head bs msg x).
Proof.
intros D start U P At AWH Src RootAt Heap x y j Past On Run Next Cut Lx (Keys & Targets) Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
pose proof(buffer_data_transfer x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx a eq_refl)as(Tables & FloorR & LeftJ & RightJ & ActWarm & IxLive & CallerLinks & Jname & Jcap).
destruct(Heap x Lx)as(owns & RuntimeAtX & RootQuery).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail C Keys Saved).
- refine(receipt_origin_readable head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(target_from_stack head bs msg x ev rec tail Targets C Missing). }
pose proof(readable_target_frame bs tx msg fence first x a ev eq_refl Target)as Targ.
pose proof(active_warm_frame bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)
as(_ & Links & W1 & W2).
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site (handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
destruct Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(CallerLinks bs tx Bs Ts)as(Fields & Rows & _).
refine(creation_packet_complete root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder (w2n op)
D U P Site Lop Body Low Nest X Arena Pb Lay Targ Chain _ _ _ Jname Fields Rows).
- pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
pose proof(creation_facts_later input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bank W pc u op
AS NC N1 N2 (fun B=>Skip (proj1 B)) NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
intros d e Kind Hit Eq;exact(proj1(proj2(Ready d e Kind Hit (reached_trans _ _ _ _ _ _ Site Hit) Eq))).
- rewrite !load_cell_word;exact(f_equal panSem.Word (proj1 Links)).
- pose proof RuntimeAtX as R.
destruct ActWarm as(c & cr & r & t & _ & _ & _ & _ & _ & (floor & Access) & L & H).
intros h Ptr.
destruct(rebase_child_rows_to_runtime a bs tx h msg fence first owns c floor r t (preserve_reservations_frame x a bs tx msg fence first eq_refl owns R) Ptr Access L H)
as(A & _ & _ & _ & Ra & _).
exists r;split;[rewrite A,L;apply load_cell_word|exact Ra].
Qed.

Lemma create_cells_later input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->bb_aw_head start (lower+1) ->all_creation103 start lower ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a,state_frame a=state_frame x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns /\receipt_root_query head msg owns) ->
packet_create_cells start head lower bs tx msg fence first Live (fun x=>payment_key_stack bs tx msg fence first x /\target_stack head bs msg x).
Proof.
intros D start U P At AWH Src RootAt Heap x y j Past On Run Next Cut Lx (Keys & Targets) Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain q Cell.
pose proof(create_handler_later input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Live D U P At AWH Src RootAt Heap x y j Past On Run Next Cut Lx (conj Keys Targets) Bank W pc u op Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain)as Sites.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
pose proof(buffer_data_transfer x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx a eq_refl)as(Tables & FloorR & LeftJ & RightJ & ActWarm & IxLive & CallerLinks & Jname & Jcap).
destruct(Heap x Lx)as(owns & RuntimeAtX & RootQuery).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail C Keys Saved).
- refine(receipt_origin_readable head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(target_from_stack head bs msg x ev rec tail Targets C Missing). }
pose proof(readable_target_frame bs tx msg fence first x a ev eq_refl Target)as Targ.
pose proof(active_warm_frame bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)
as(_ & Links & W1 & W2).
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site (handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
destruct Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(CallerLinks bs tx Bs Ts)as(Fields & Rows & _).
refine(creation_launch_cell root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder (w2n op) q
D U P Site Lop Body Low Nest X Arena Pb Lay Targ Chain _ _ _ Jname Fields Rows ltac:(rewrite Fetch;reflexivity) Sites Cell).
- pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
pose proof(creation_facts_later input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bank W pc u op
AS NC N1 N2 (fun B=>Skip (proj1 B)) NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
intros d e Kind Hit Eq;exact(proj1(proj2(Ready d e Kind Hit (reached_trans _ _ _ _ _ _ Site Hit) Eq))).
- rewrite !load_cell_word;exact(f_equal panSem.Word (proj1 Links)).
- pose proof RuntimeAtX as R.
destruct ActWarm as(c & cr & r & t & _ & _ & _ & _ & _ & (floor & Access) & L & H).
intros h Ptr.
destruct(rebase_child_rows_to_runtime a bs tx h msg fence first owns c floor r t (preserve_reservations_frame x a bs tx msg fence first eq_refl owns R) Ptr Access L H)
as(A & _ & _ & _ & Ra & _).
exists r;split;[rewrite A,L;apply load_cell_word|exact Ra].
Qed.
End Qz3f07.

Module Qz3f08.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import alignment.
Import panSem.
Import list.
Import alist.

Import Ast.
Import SourceSemantics Parameters.
Import Parameters SourceSemantics.
Import Ast HostMemory.
Import HostMemory.
Import extra.
Import ffi.
Import Base.
Import SourceSemantics.
Import Parameters.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qz2ee Qz3c9 Qz3c8 Qz2c2 Qz18a1 Qz18ac Qz3db Qze63.

Import Qz23e8 Qz2521 Qz2520.
Import Qz2528 Qz2a59 Qz26bb.
Import Qz2458 Qz24c5 Qz2a57 Qz2a58 Qz1f3a Qz60f Qz3de Qz1ec9.
Import Qzbcc Qzab2 Qzc14 Qz1268 Qz3ab Qz1269.
Import Qz3ae Qz2db Qz7c1 Qz3b7 Qz1b33 Qz1b30 Qz18b4 Qz1011 Qz101e Qz50 Qz8c Qz1b3e Qz40 Qz100d.
Import Qz3b12 Qz3b13 Qz16a Qz3bc Qz1c92 Qz1bc1 Qzff5 Qz17b Qz122a Qz4f5 Qz1b35.

Import Qzfbb.
Import Qz1018.



Import Qz21b8 Qz21b6 Qz12a0 Qz6ad Qz1ebf Qz170f Qz1828.
Import Qz23e4 Qz23e5.
Import Qz21fc Qz21fe Qz2b5 Qz1c51 Qz1350 Qzddd.

Import Qz23ea Qz23eb Qz1956 Qz2f2 Qz319 Qz455 Qz8eb Qzad2 Qz4f.
Import Qz2373 Qz26ad Qz23e6 Qz23e9 Qz2680 Qze68 Qz150a Qz172f Qz123e Qz60d Qz479.
Import Qz26ba Qz2617 Qz2618.
Import Qz23e7 Qz23ec.
Import Qz21b1 Qz17c Qz1218 Qz172e Qz1376 Qz1971 Qz197b Qz197a Qze89 Qz136c Qz616 Qz18bd Qz195e Qz3dc Qz197f Qz1b5b Qz8b3.
Import Qz2c8 Qze1 Qz318 Qz1adb Qz61c Qz1010.
Import Qz1adc Qz1f07 Qz1f04.
Import Qz3039 Qz1955 Qz134e Qz2a56 Qz1f47 Qz12a1 Qz3b16 Qz3b15.
Import Qz3e4.
Import Qz3b07 Qz3d12 Qz3d16.
Import Qz1fe6 Qz18b3 Qz159.
Import Qz2437 Qz2451 Qzd54 Qz2c5 Qz24f7 Qz250d Qz250f Qz1c2a Qz4a Qzde Qz2f4a Qzf5e Qz11c8 Qz300c Qz300d Qz30d9 Qz3182 Qz2f4b Qz30ba Qz2efd Qz308e Qz30b5 Qze8a.
Import Qz32d6 Qz182f.
Import Qz2376 Qz229a Qz242a Qz2351 Qz269e Qz21c0 Qz1 Qz1c1f Qz2eb6 Qz2ee9 Qz2eb4 Qz1c20 Qz1b4b Qz1aff Qz1bed Qz477 Qz1c2b Qz2f57 Qz3008 Qz300a Qz3481 Qz3483 Qz3000.
Import Qz22eb Qz8b7 Qzd4 Qz3 Qz450 Qz189f Qz16fc Qz44f Qz1a9 Qz480 Qz127b Qz23 Qzd52 Qz473 Qz1be1 Qz41a Qz24eb Qz24f3 Qz1bee Qz18 Qz1374 Qz1c4d Qz5d5 Qze93 Qz81 Qz54 Qz2f47 Qz2f45 Qz2f56 Qz3337 Qz3470 Qz1981 Qzf0d Qz5 Qz670 Qz1cf9 Qz1e Qz8f2 Qz2eb5 Qz129f Qz129d Qz8c5 Qz63.
Import Qz300e Qz3026 Qz3023 Qz301f Qz3480 Qz3484 Qz220e.
Import Qze50 Qz2ac Qz186f.
Import Qz8b1 Qz86c Qz2a5a Qz2527 Qz2517 Qz12ab Qz2ef7 Qz3162 Qze3 Qz8b8 Qz55 Qz1862 Qz31e.


Import Qz3161.
Import Qz2517 Qz1623 Qz3159 Qz315a Qz3164 Qz1061 Qz2fff Qz2f69.
Import Qz2f7d Qz347a Qz347d.

Import Qz220e Qz3024 Qz670.


Import Qz1c1a Qz2f67.


Import Qz318b Qz318c Qz318d.

Import Qz21bc Qz2377 Qz1197 Qz12fd Qz24f0 Qz2e77 Qz2e99 Qz2ea6 Qz3170 Qz316f Qz3186 Qz3167 Qz207b.
Import Qz15af Qz3173 Qz3187.

Import Qzf64 Qz2374 Qz2240 Qz21c1 Qzfc Qz316e.
Import Qz30cc.
Import Qz2373 Qz2450 Qz298a Qz2458 Qz2452 Qz24c5 Qz2a58 Qz23e6 Qz182f Qz1f3a Qz1218 Qz150a Qz44f Qzd52 Qz1ec9 Qz3025 Qz30ba Qz317c Qz317d Qz317e Qz317f Qz308e Qz30b5 Qz12ab Qz1c7.

Import Qz3189.

Import Qz308b.


Import Qz1c6 Qz223b Qz1f3c Qz2e9 Qz1b56 Qzd7f Qz1b26 Qz1c1b Qz1bec Qz1c29 Qz1bef Qze89 Qz2f2c Qz1b4c Qzf0.

Import Qz1b4d.
Import Qz2370 Qz2a03 Qz2a04 Qz236e Qz251e Qz2521 Qz2520 Qz2c0 Qz1893 Qz188f Qz172f Qze50 Qz18a0 Qz4e7 Qzdbc Qz4eb Qze91 Qz3d2 Qzf57 Qze87.
Import Qz21b6 Qz2a05 Qz463.
Import Qz2a0c Qz49e.
Import Qz132e Qz2a31 Qz2a2b Qz284d Qze93 Qze86.
Import Qz2ef5.
Import Qz2ef6.
Import Qz2a5a.
Import Qz27e2 Qz28e7 Qz188c Qz10 Qz248c Qz474 Qz1377 Qz165f Qz1c5c Qzc.
Import Qz1576.
Import Qz1372 Qz21b0 Qz21b1 Qz2b5 Qz2ee Qz3c9 Qz3c8 Qz1376 Qz197b Qz197a Qz136c Qz616 Qz1be9 Qz197f Qz4ac Qz1894 Qz60c Qz18a1 Qz3db Qze63 Qz173.

Import Qz2da.
Import Qz42.
Import Qz197 Qz2f0.
Import Qz2f1 Qz2f2 Qz17b.
Import Qz31b Qz3ac Qz333 Qz31c Qz332.
Import Qz2ef.
Import Qz1210 Qz1212 Qz318 Qz3ad Qz319 Qz3ae Qz2db Qz5be Qz7c1 Qze1.
Import Qzf4d Qz148 Qz1b3.
Import Qz1273 Qz135f Qz6c0 Qz8c.
Import Qz172e.
Import Qz86c Qz2f7c Qz21b2 Qz1973 Qz1240 Qz18ac.
Import Qz12d2 Qz2f40 Qz1d07 Qz1895.
Import Qzf0c Qzf6f Qz2e96 Qz2e76 Qz2c8 Qz206d Qz24ee Qz1f22 Qz872 Qz31e Qz479 Qz1cc Qze97 Qzf73 Qz2072 Qz1345 Qz2f26.
Import Qz3ab Qz4f.
Import Qz1899 Qz3470 Qz3475 Qz32cb Qz2f84 Qz1c58 Qz159.
Import Qz1bee Qz2f3b Qz1ef4 Qzf0d Qz2f85 Qz2f86 Qz2f7b Qz2ef7 Qz2e97 Qz186f Qz2c Qz12c1.
Import Qz3b07 Qz3d12 Qz3d16 Qz3d2b Qz3d2c.
Import Qz30b8 Qz30b9 Qz30ce Qz30d9 Qz3184 Qz317b Qz3183 Qz317a Qz3177 Qz8b7 Qzc08 Qz11c8 Qz8f2 Qz3d13 Qz3d2a.
Import Qz318e Qz318a Qz26bb Qz2353 Qz3d1 Qz318f.
Import Qz3ca.
Import Qz1044.
Import Qz30c9.
Import Qz21bf Qz2a43 Qz235a Qz21c0 Qz1c20 Qz1b4b Qz1aff Qz1bed Qz477 Qz2ffd Qz3001 Qz68.
Import Qz28e9 Qz2228 Qz28f2 Qz1b44.
Import Qz2375 Qz2376 Qz1862 Qz22eb Qz2351 Qz1c1f Qz188a Qz189f Qz1a9 Qz480 Qz127b Qz12bc Qz473 Qz1c1d Qz24f3 Qze0 Qz1374 Qz55 Qz3008 Qz2f47 Qz2f45 Qz2ffe Qz1981 Qz2eb5 Qz229a Qz2437 Qz2451 Qzd54 Qz24f7 Qz250d Qz1c2a Qz16fc Qz4a Qz1c2b Qz24eb Qz2f4a Qz300c Qz300b Qz300d Qz300e Qz300a Qz3022 Qz2f4b Qz2efd Qz1cf9 Qze8a Qz129f Qz129d Qz8c5 Qz188e Qz222a Qz3023 Qz3026 Qz3020 Qz3009 Qz2f56 Qz242a Qz2eb6 Qz2ee9 Qz2f57 Qz301f Qz3afc Qz3afa.
Import Qz3 Qz5 Qz1 Qz18 Qz81 Qz54 Qzde Qz3de Qz1e Qz2ac Qz23 Qzf2 Qzd4 Qza1 Qz63 Qz2c2 Qze75 Qzf3 Qz7 Qze43 Qzf5e Qz2c5 Qze3 Qz3e4.
Import Qzf56 Qze5f Qz1b62 Qz2c4 Qz3ef4 Qz6f5 Qz5d5 Qz1ecd Qz3dc Qz6b4 Qz60f Qz8b1 Qz1f53 Qz17c.
Import Qz3d17 Qz3d2d Qzd7b Qz3000 Qz3035 Qz3af6 Qz3ef3 Qz3ef5 Qz3eff Qz3ef6 Qzd81.
Import Parameters SourceSemantics SourceAllocation.
Import Qz2406 Qz242e Qz243b Qz243f Qz2407 Qz2421 Qz2ed9 Qz2eda Qz2ed8.
Import Qz242a.
Import Qz2451 Qz2c5 Qz2f4a Qzf5e Qz300c Qz300b Qz300e Qz3022 Qz2f45 Qz2f4b Qz2ffe Qz2efd Qz1981 Qze8a.
Import Qz2f57 Qz3023.




Import Qz12fe.

Import Qz24a5.

Import Qz1282.
Import Qz2224 Qz1297 Qz1281.
Import Qz217f Qz2223 Qz1c4f.
Import Qz27bd Qz27be Qz22ec.
Import Qze1c Qzcdb Qz2296.
Import Qz27bf Qz2244 Qz24cc Qz27c3.

Import Qz24dd Qz27bb Qz12bf.
Import Qz2a49 Qz22f7.

Import Qze71 Qze6b Qz712 Qz51 Qz50 Qz1c19 Qz1c29 Qz48e Qze67 Qz498 Qz491 Qz1577.
Import Qze68 Qz1bec Qz1715 Qz1b27.
Import Qz1ac0 Qz2f41 Qz2f40.
Import Qz21be Qz252a Qz2500 Qz2eb9 Qz2ebd Qz1b44 Qz2e7a Qz2e7e.
Import Qz3010.
Import Qz2e66 Qz2e6b.

Import Qz2402 Qz300f Qz30dc Qz30dd Qz30de Qz30cf.
Import Qz1cfc Qz221d Qz1cfb.
Import Qz27ae.
Import Qz127f Qz2e6c Qz679 Qz149 Qzd3 Qze0c Qz12e5.

Import Qz1837 Qz1d0a Qz1787 Qzf7a Qzed5 Qz19a8 Qzf7c Qz1378 Qz1379 Qz11a9.
Import Qz6a8.



Import Qz957.
Import Qzaff Qzb00 Qzaea.




Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz8ec Qz8eb.


Import Qzae4 Qzae5.
Import Qzb01 Qzae6.

Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz4fa.
Import Qzcad Qz1c2.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2.
Import Qzc0b.
Import Qzd59 Qzcca Qzcb7 Qzd5a Qzd4f.
Import Qzc09 Qzd5b Qz5ad.
Import Qzd5c Qzd5e.
Import Qzd61 Qzd64.
Import Qze96.

Import Qzed3 Qzeef Qzef5.

Import Qz1344 Qzf21 Qzf45.
Import Qz3014 Qz3013 Qz3016 Qz3011 Qz27c1.
Import Qz220c Qz1f3a Qz1eaa Qz12a4 Qze38 Qz1eab Qzf83.
Import Qz1d04.
Import Qz225a Qz1eb3.
Import Qz225d.
Import Qz1e66 Qz1c4d Qz1c2f Qzdd3 Qz1eae.
Import Qz225c Qz129e Qz1834 Qz16de Qz129c.
Import Qz2262 Qz24ce Qz2430.
Import Qz2260 Qz1eaf Qz64f Qz1eb5 Qz152e.
Import Qz2261 Qz1e67 Qz129f Qz129d.
Import Qz220f Qz2258 Qz220a Qz24cd Qz24cf Qz2453 Qz2209 Qz225e Qz150a Qz1ec6 Qz123e Qz1ec3.
Import Qz9d.

Import Qz1e50 Qz1e51 Qz1d56 Qz10d5 Qz16e8 Qz1ead Qz31f Qz12a3.
Import Qz16e2.
Import Qz2254 Qz2431 Qz152b Qz1eb6.
Import Qz1c5b Qz2433 Qz22f6.
Import Qz1ebf Qz2434 Qz2424.
Import Qzef0 Qz1293.
Import Qz1299.
Import Qz240f Qz2412 Qz2417 Qz26ec Qz241b Qz2416 Qz185d Qz1c55 Qz2e67 Qz2ec1.
Import Qz3019.

Import Qz1e69.
Import Qz1eb8.
Import Qz2edf.
Import Qz2a6a.
Import Qz2cb5.
Import Qz3922.
Import Qz3288.
Import Qz2f31.
Import Qz297b.

Import Qz29aa.


Import Qz333e.
Import Qz30e0.
Import Qz26cb.
Import Qz3eed.
Import Qz2a61 Qz2449 Qzf3 Qz24f8 Qz250d.
Import Qz1c6 Qz1f0a Qz1c09 Qz1f0d Qz1c13 Qz2627 Qz184c Qz184f Qz1c32 Qz1839 Qz1569 Qz184e Qz1829 Qz889.
Import Qz182c Qz184b Qz1860 Qz1574 Qz1575.
Import Qz27c8.
Import Qz225f Qz225b Qz1eb4.
Import Qz3eec.
Import Qz23b8 Qz23b0 Qz23b2 Qz23b1 Qz2e87 Qz1322 Qz1c74 Qz3002.
Import Qz2a46 Qz165e Qz2e80 Qzf98 Qz1abc Qz1b1e.
Import Qz2e81 Qz2e86 Qze05 Qz24f9 Qz479.
Import Qz2246 Qz2a43 Qz2351 Qz21c0 Qz3000.

Import Qz21bf Qz2375 Qz235a Qz2389 Qz21c1 Qz2e8a Qz3c9 Qz1aff Qz1be1 Qz41a Qz1c1d Qz3170 Qz3179 Qz3178 Qz3004 Qz2eb5 Qz68.
Import Qz3003 Qz3005 Qz3006 Qz3007.
Import Qz284b Qz1fe8.
Import Qz236f Qz21b6 Qz236e Qz236c Qz220e Qz236d Qz2352 Qz236b Qz2b5 Qz172f Qz378 Qz12a0 Qz4e7 Qz2c4 Qz4eb Qz1b65 Qz49e Qze43 Qz3b9 Qz1b62 Qz1349 Qzddd.

Import Qz171a.
Import Qz458 Qz60f Qz459 Qz332 Qz45c Qze78 Qz454 Qz3dc Qze82 Qz12a6 Qz44d.

Import Qz142d Qz5f7 Qz1c70 Qze6f Qz2c2 Qz8b3 Qz3e3.
Import Qz18ac Qz1c71 Qz1bea Qz1240 Qze5f.
Import Qz18a4 Qze91 Qze86 Qzf2.

Import Qz32db.

Import Qz2504.


Import Qz32da Qz3076 Qz32b7 Qz1659.
Import Qz32dc Qz32e0 Qz32e3 Qz32a6 Qz2151 Qz2358 Qz251e Qz24c5 Qz26ba.
Import Qz2373 Qz23e6 Qz2528 Qz2521 Qz172e Qz8b8 Qz317c Qz3190 Qz317d Qz317e Qz30b5 Qz30ce.
Import Qz1cfe.
Import Qz32f3 Qz32f4 Qz32f5 Qz1b56.
Import Qz223b Qz26bb Qz2527 Qze50 Qz318e Qz1061 Qz2f69 Qz86c Qz1c7.
Import Qz2353.
Import Qz32f6 Qz32f8 Qz32f9 Qz188f Qz3ca.
Import Qz32d3 Qz32eb Qz32d1 Qz32ec Qz304c Qz1e6f Qz1631 Qzd62.
Import Qz3173.
Import Qz32e6 Qz32ba Qz32e9 Qz3172.
Import Qz21bc Qz235c Qz235d Qz2238 Qz2237 Qzf97 Qz2073 Qzf6f Qz2e74 Qzf94 Qz2e96 Qz2e76 Qz2e75 Qz188a Qz189f Qz2c8 Qz12fd Qz3d1 Qz480 Qz127b Qz2e97 Qz24f3 Qz24f0 Qz1bee Qz872 Qz1374 Qzf8b Qz2071 Qz1c63 Qz316f Qz3171 Qz316e Qz302d Qz3032 Qz1cc Qzf73 Qz2072 Qz207b Qz2070 Qz63.
Import Qzdbc Qz2520.
Import Qz32a7 Qz3de Qz3ef5 Qz3eff Qz3f01 Qz3f02 Qz3efa.
Import Qz2e6a Qz2ec3 Qz2e7d Qz3017 Qz301a.
Import Qz30d7 Qz30cc.
Import Qz23fa Qz2299 Qz23f9 Qz240c Qz2e7c Qz2e84 Qz2e6f Qz2e6d Qz2e6e Qzd7b Qz1c5a Qz8b1 Qz24eb Qz3d2 Qz11c8 Qz30d8 Qz3018 Qz30d9 Qz30df Qz30d0 Qz2f8d Qz30ba Qz308e Qzbfc.
Import Qz927 Qz8e9 Qz1eed.
Import Qz2ef Qz238f Qz2437 Qz22eb Qzd54 Qz24f7 Qz24fa Qz2502 Qz2503 Qz2ec4 Qz12bc Qz1bef Qz1c2b Qz1f22 Qz300d Qz12ab.
Import Qz1862 Qz1005 Qze4b Qze49 Qz2505 Qz1197 Qz450 Qze89 Qz2e79 Qz630 Qz170f Qz1828 Qz1cf9 Qzdde Qze4a.
Import Qz2ebb Qz2efe Qz301b Qz301c Qz2f51 Qz2f52 Qz1483.
Import Qz229a Qz2e9 Qz10ff Qzd7f Qz1623 Qz1c1f Qz1c2c Qz2ee9 Qz1c2a Qz2508 Qz16fc Qzfc Qz1b26 Qz477 Qz301d Qz301e Qz300a Qz2f44 Qz3015 Qz3012 Qz1b4c.
Import Qz3eea Qz3eee Qz3f03 Qz3f00.
Import Qz2210 Qz2f2 Qz2ee Qz319 Qz473 Qz2c Qze93 Qz1576 Qz165f Qz1c5c.
Import Qz8d7 Qz1c50 Qz186f Qz185f Qz185e Qz5d5 Qz30cb Qz30d6 Qz30d4 Qz203d Qz12ad.
Import Qz21de Qz1665 Qzdcd Qze9a Qz185a.
Import Qz137b.
Import Qz8c3 Qz2131 Qzef6 Qzf0c Qzf18 Qz16a Qz138a Qzf20 Qz67 Qz40 Qz12b1 Qz129a Qzf19 Qz1530.
Import Qz27ad Qz1848.
Import Qz22ea Qzc06 Qzde Qz8c5 Qzdf2.
Import Qz4f5 Qz1c11 Qz1385 Qzfbb Qz1388 Qz1c03 Qz1383 Qz1531 Qz11ff Qzdf7 Qz11fd Qz1024 Qze98 Qzeff Qzefe Qz11fb Qzf79 Qz1238 Qz1010 Qzc3 Qzd60.
Import Qz182f.
Import Qz3 Qze1 Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz8f Qz7 Qz8c.
Import Qz4ff Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz4f Qz31e Qz2db.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz874.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qz6f5 Qzeb3 Qzeb2 Qzc0c Qz508.
Import Qz1b9 Qz10 Qzc.
Import Qz1ab1 Qz2171 Qz2172 Qz2176 Qz1682 Qz2170 Qz1736 Qz2090 Qz8b7 Qz46c Qz46d Qz17c Qz1 Qz1386 Qz1a9 Qz1b3 Qz1b4 Qz1b0 Qz152c Qz1aac Qz1aad Qzd52 Qzf46 Qzf Qz18 Qz1da Qz2ac Qz15af Qz81 Qz54 Qz30bc Qz234d Qz30bd Qz1726 Qze3 Qz5 Qzd2a Qz1e Qz8f2 Qz6ac Qzc49 Qz159 Qz1b71.
Import Qz30ca Qz30c9 Qzf0d Qze97 Qz4a Qzd4 Qzc08 Qz670 Qzd65 Qzd5d.
Import Qz24dc Qz27bc Qz28a1 Qz28ad Qz22ff Qz1345 Qz1857 Qz1850 Qzeed Qzebc Qz1321 Qzed2 Qze99 Qz30da Qz22f3 Qz8d5 Qzdef.

Import Qz22a8 Qz3ee2 Qzeed Qze99 Qz1c5c.
Import Qz2376 Qz12d2 Qz1c20 Qz1b4b Qz1bed Qz1bee Qz2c Qz2f45 Qz1d07.
Import Qz2375 Qz1c1f Qz2eb6 Qz2508 Qz473 Qz477 Qz24ee Qz2f44 Qz2f40 Qz2eb5 Qz2ed2.

Import Qz229a Qz243d Qzf3 Qzd4 Qz3 Qz1 Qz250d Qz250e Qz1c2a Qz44f Qz1a9 Qzde Qz23 Qz1bef Qz1c2b Qz18 Qze89 Qz1d3 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e.
Import Qz1ef4 Qz1895 Qz250f Qz1345 Qz3ef5 Qz3eea Qz3f04 Qz3eff Qz3f00 Qz3f05 Qz3f01 Qz3f02 Qz3f06 Qz3efa Qz3ee3.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The two table words of the message record stay, and both warm tables keep their insertion links. *)
Definition kept_links (a x:S) msg:Prop:=
(forall off,off=152 \/off=160 ->gas_cell x msg off=gas_cell a msg off) /\strong_links x msg.
Lemma kept_from_held (a x:S) bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->warm_held a x msg ->kept_links a x msg.
Proof. intros T (C & L);exact(conj C(linked_strong x bs pl rows n bo arr tx log builder msg fence first T L)). Qed.
Lemma kept_low (a x z:S) msg:memaddrs z=memaddrs x ->be z=be x ->
(forall q,w2n q+8<=scratchStart ->memory z q=memory x q) ->kept_links a x msg ->kept_links a z msg.
Proof.
intros D B W (C & L);split;[|exact(strong_low x z msg D B W L)].
intros off O;rewrite <-(C off O);unfold gas_cell;rewrite W;[reflexivity|].
pose proof(proj1 L)as Fit;change scratchStart with 2952790016 in Fit|-*.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;destruct O as[->| ->];lia).
destruct O as[->| ->];lia.
Qed.
Lemma kept_same (a x z:S) msg:state_frame z=state_frame x ->kept_links a x msg ->kept_links a z msg.
Proof.
intro E;apply kept_low;[exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)|].
intros q _;exact(f_equal(fun s:S=>memory s q)E).
Qed.
Lemma after_started_low (post w:S) ev rec r:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state post ev rec ->
evaluate(Qz1b4b.after_started,post)=(r,w) ->launch_flow r ->
forall q,w2n q+8<=scratchStart ->memory w q=memory post q.
Proof.
intros M Fr Gap X Run Go q Low.
destruct(below_slot post ev rec q Fr Gap X Low)as(Cls & _ & Words & Apart & _).
exact(stack_phrase_kept _ post w ev rec 1 _ _ started_tail_checked M Fr Gap Words Apart Cls Run Go).
Qed.

(* An exception of start_child comes after the first half of it. *)
Lemma creation_throw_held input ctxt s0 k lower (a u w last e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
launch_for w msg ->warm_held a w msg ->evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
qbb e ev rec last /\kept_links a last msg.
Proof.
intros D start U P Root Rd Body Cut Fr Gap Journal (Bank & Quiet & Words & Ix & Pack) Launch Held Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(launch_tables_at_live w bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:indexed_start_for w msg)
by(exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;exact(conj T(conj J(conj Floor(conj Cm(conj Cell K)))))).
assert(Seed0:indexed_start w)
by(exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca;exact(conj T(conj J(conj Floor(conj Cm(conj Cell K)))))).
pose proof(proj1(indexed_start_throw_parent input ctxt s0 k lower a u w last e ev rec ex D U P Root Rd Body Cut Fr Gap Seed0 Bank Run))as Bl.
split;[exact Bl|].
destruct(indexed_exception_for msg w last ex(proj1 Mw)Seed Run)as(s & z & (_ & Kind & Same) & R & Frame & Pre & Data).
pose proof(reached_trans _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
destruct(prelude_frame_tables w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts & Ks).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Cs:has_word s(strlit "cm")m)by exact(eq_trans Same Cm).
assert(Cells:gas_cell s m 32=panSem.Word ca)by(unfold gas_cell;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Ss:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(creation_prelude_warm bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms Ts Js Floor Cs Cells Ks Kind Ss Pre)as Step.
destruct(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms Ts Js Floor Cs Cells Ks Kind Ss Pre)as(_ & Tz & _).
pose proof(kept_from_held a z bs pl rows n bo arr tx log builder msg fence first (proj1 Tz)
(warm_held_peers a s z msg Step(warm_held_peers a w s msg(warm_peers_frame w s msg Frame)Held)))as Kz.
destruct(evaluate_invariants _ _ _ _ Run)as(Dl & _ & Bo & _).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz & _ & Bz & _).
refine(kept_low a z last msg _ _ _ Kz).
- rewrite Dl,Dz;exact(eq_sym(f_equal(@memaddrs _ _)Frame)).
- rewrite Bo,Bz;exact(eq_sym(f_equal(@be _ _)Frame)).
- intros q _;rewrite(f_equal fst Data:memory last=memory z);reflexivity.
Qed.

(* The frame that a dispatch has opened names the two warm tables of the message. *)
Definition opened_links msg (t:S):Prop:=exists child,active_child t child /\child_message_links t child msg.
Lemma opened_links_frame msg (x y:S):state_frame y=state_frame x ->opened_links msg x ->opened_links msg y.
Proof.
intros E(c & A & L);exists c;split.
- unfold active_child in *;now rewrite(f_equal globals E:globals y=globals x).
- exact(child_message_links_frame x y c msg(f_equal memory E)L).
Qed.
Theorem creation_links_handler root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first builder d (e t:S) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
gas_cell a ev 168=gas_cell a msg 152 ->linked_slot a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
launch_cell a ev rec(ev+n2w 168)%w ->launch_cell a ev rec(ev+n2w 176)%w ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->transfers_keep_links start lower ->
reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->creation_pointer_context d e ev rec ->
evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
kept_links a t msg /\(startup_stack t ev rec \/((exists v,r=Some(panSem.Return v)) /\opened_links msg t)).
Proof.
intros D start U P Site Body Low Nest Xa Arena Pb Layout Target Chain Init Link Journal Fields Links RM Child C1 C2 W1 W2 Transfers
Handler Ea Ctx Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
pose proof(proj2(receipt_handler_sender input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low (proj1 Xa) Fr Gap Pb Arena (proj1(proj2(proj2 Layout))) Target Init Link Journal Fields Links d e Handler Ea))as Sender.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
pose proof(creation_packet_prefix_at root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest Xa Arena Pb Layout Target Chain)as Prefix.
pose proof(creation_links_prefix_at root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest Xa Arena Pb Layout Target W1 W2)as Links_at.
destruct Ctx as(_ & _ & Setup).
destruct(creation_run e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
{ destruct(Setup t _ Early eq_refl)as((B & _) & _);split;[|left;exact(proj1(proj1 B))].
destruct(Prefix t _ Early eq_refl)as(_ & _ & _ & Ix & _).
exact(kept_from_held a t bs pl rows n bo arr tx log builder msg fence first (proj1 Ix)(Links_at t _ Early eq_refl)). }
destruct(Prefix pre None Pre Logic.I)as(FieldsP & Cells & Words & Ix & Pass).
set(en:=set_locals ls(dec_clock caller))in *.
destruct(generic_entry_prefix d e en (proj1 Me) At)as(z & Exec & Eq).
rewrite Pre in Exec;injection Exec as <-.
assert(C:quiet_cells a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _ (f_equal (@memory_globals HostMemory.HostMemory) Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold gas_cell;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(lookup_indexes_frame pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(packet_reservations_trans a pre en _ _ _ _ _ _ Pass (packet_reservations_frame pre en _ _ _ _ _ _ Eq))as Pn.

destruct(Setup pre None Pre Logic.I)as((Banks & Buffer & _) & Entry).
assert(Start:creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(qbb_frame e pre en ev rec Eq(conj Banks Buffer))(conj _ (conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
assert(StartL:creation_linked a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ exact(conj Start(warm_held_peers a pre en msg(warm_peers_frame pre en msg Eq)(Links_at pre None Pre Logic.I))). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
(* The run of generic_create. *)
assert(Generic:forall v0 mid0,evaluate(gc_body,en)=(v0,mid0) ->create_flow v0 ->
(qbb e ev rec mid0 /\kept_links a mid0 msg) \/
(v0=Some(panSem.Return(ValWord(n2w 1))) /\kept_links a mid0 msg /\opened_links msg mid0)).
{ intros v0 mid0 Call Cf.
assert(Fv:finish_or_error v0)by(destruct Cf as[(v & ->)|(ex & ->)];[exact Logic.I|reflexivity]).
destruct(creation_launch_linked input ctxt s0 k lower a u en e e mid0 ev rec _ bs pl rows n bo arr tx log builder msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal StartL Call Fv)
as[(Fin & HeldM)|(h & z & w0 & last & v & V & LiveL & Zframe & Rest & Sc & (Iw & HeldW) & Test & Exit & Cases)].
{ left;split;[exact(proj1 Fin)|].
destruct Fin as(_ & _ & _ & Ix0 & _).
exact(kept_from_held a mid0 bs pl rows n bo arr tx log builder msg fence first (proj1 Ix0) HeldM). }
pose proof(proj1 LiveL)as Live.
pose proof(receipt_child_launch input ctxt s0 k lower a u en h w0 z ev rec _ bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Slot V (proj1(proj1(proj1 Live))) Sc Rest Cf)as Launch.
pose proof(receipt_child_minted input ctxt s0 k lower a u en h w0 z ev rec _ bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Slot V (proj1(proj1(proj1 Live))) Sc Rest Cf)as Mint.
pose proof(reached_trans _ _ _ _ _ _ Rh (reached_trans _ _ _ _ _ _ V Sc))as Rw.
destruct Cases as[(-> & One)|(-> & (ex & Bad))].
2:{ left;rewrite Bad in Test.
destruct(creation_throw_held input ctxt s0 k lower a u w0 last e ev rec bs pl rows n bo arr tx log builder msg fence first ex
D U P Site Rw Body Low Fr Gap Journal Iw Launch HeldW Test)as(Ql & Kl).
exact(conj(qbb_frame e last mid0 ev rec Exit Ql)(kept_same a last mid0 msg Exit Kl)). }
right;split;[exact One|].
destruct(creation_open_held input ctxt s0 k lower a u w0 last e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rw Body Low Fr Gap Journal Iw Launch Mint HeldW Test)
as(child & z0 & last0 & rv & Vis & Bind & Keys & Ga & Lz & SeedZ & CallZ & ExitZ & (MintZ & _) & HeldZ).
pose proof(proj1(proj2 Lz))as Qz.
assert(Zc:forall q,launch_cell a ev rec q ->memory z0 q=memory a q).
{ intros q(Cl & Hand & Away & Cell);exact(proj2(proj2(Qz rec q Fr Gap Cl Hand Away Cell))). }
assert(LinksZ:child_message_links z0 ev msg).
{ assert(E1:gas_cell z0 ev 168=gas_cell z0 msg 152)
by(rewrite(proj1 HeldZ 152(or_introl eq_refl));unfold gas_cell at 1;rewrite(Zc _ C1);
change(gas_cell a ev 168=gas_cell a msg 152);rewrite !load_cell_word;exact(f_equal panSem.Word(proj1 Child))).
assert(E2:gas_cell z0 ev 176=gas_cell z0 msg 160)
by(rewrite(proj1 HeldZ 160(or_intror eq_refl));unfold gas_cell at 1;rewrite(Zc _ C2);
change(gas_cell a ev 176=gas_cell a msg 160);rewrite !load_cell_word;exact(f_equal panSem.Word(proj2 Child))).
rewrite !load_cell_word in E1,E2;injection E1 as E1;injection E2 as E2;exact(conj E1 E2). }
destruct(creation_open_linked input ctxt s0 k lower a u e z0 last0 ev rec bs pl rows n bo arr tx log builder msg fence first child rv
D U P Site Body Low Fr Gap Journal Vis Bind Keys Ga Lz SeedZ CallZ MintZ LinksZ HeldZ Transfers)
as(c0 & Ac & Lc & Hc & Rc & _).
pose proof(eq_trans Exit ExitZ:state_frame mid0=state_frame last0)as Fin.
split;[exact(kept_same a last0 mid0 msg Fin(kept_from_held a last0 bs pl rows n bo arr tx log builder msg fence first Rc Hc))|].
exact(opened_links_frame msg last0 mid0 Fin(ex_intro _ c0(conj Ac Lc))). }
destruct Outcome as[(err & Er & Throw & Back)|(val & w & Call & Tail & Back)].
{ rewrite Er in Throw;destruct(Generic _ mid Throw (or_intror(ex_intro _ err eq_refl)))as[(Qm & Km)|(Bad & _)];[|discriminate Bad].
split;[exact(kept_same a mid t msg Back Km)|left].
exact(startup_stack_data mid t ev rec(f_equal (@memory_globals HostMemory.HostMemory)Back)(proj1(proj1(proj1 Qm)))). }
set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:state_frame post=state_frame mid)by exact(Qz1c20.frame_set_var mid _ val _).
assert(Mp:mapped post)by exact(mapped_preserved _ _ _ _ Call Men).
destruct(Generic _ mid Call (or_introl(ex_intro _ val eq_refl)))as[(Qm & Km)|(One & Km & Om)].
{ assert(Sp:executing_stack_state post ev rec)
by exact(executing_stack_data mid post ev rec(f_equal (@memory_globals HostMemory.HostMemory)F)(proj1(proj1 Qm))).
split.
- refine(kept_same a w t msg Back _).
destruct(evaluate_invariants _ _ _ _ Tail)as(Dw & _ & Bw & _).
exact(kept_low a post w msg Dw Bw(after_started_low post w ev rec r Mp Fr Gap Sp Tail Go)(kept_same a mid post msg F Km)).
- left;apply(startup_stack_data w t ev rec(f_equal (@memory_globals HostMemory.HostMemory)Back)).
exact(proj1(proj1(light_checked_stack_keep post w post ev rec _ 1 _ started_tail_checked Mp Fr Gap (conj Sp(fun _ _=>eq_refl)) Tail Go))). }
injection One as Hv;subst val.
assert(Hs:has_word post(strlit "started")(n2w 1))
by(unfold has_word,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return post w _ Hs Tail)as(ret' & Er).
rewrite Er in Tail.
pose proof(Qz1b4b.started_skip post w ret' Hs Tail)as Skip.
assert(Final:state_frame t=state_frame mid)by(rewrite Back,Skip;exact F).
split;[exact(kept_same a mid t msg Final Km)|right;split;[exists ret';exact Er|exact(opened_links_frame msg mid t Final Om)]].
Qed.
End Qz3f08.

Module Qz3f09.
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
Import Qz2508.
Import Qz207d Qz1f3e Qz206a Qz2008 Qz1959 Qz2e65 Qzcb8 Qz1fbc Qz2e7d Qz2ebe Qz2e82 Qz2ec8 Qz2ec5 Qz2ec9 Qz2ecb Qz2ecd Qz2ebd Qz2e6f Qz2ebb Qz2e6e Qz1f0 Qz1aac Qz12bc Qz2d79 Qz2d0f Qz1be2 Qz1454 Qz8ad Qz19fb Qz1f1 Qz1ecd Qz1fcd Qz1f7 Qz60b Qz2d78 Qz2d05 Qz2dfe Qz1fc3 Qz1ff3 Qz208 Qz2e92 Qz2e93 Qz2e98 Qz2e9a Qz2eb3 Qz2ed2 Qz2ed4 Qz2ed5 Qz207f.
Import Qzfc Qz2ed6 Qz2500 Qz2503 Qz2ef3 Qz2f2e.
Import Qz2421 Qz2f37 Qz2f3a Qz2507.


Import Qz2f3e.
Import Qz236e Qz2a31 Qz2f4e Qz1893 Qz188f Qzf2 Qz132e Qzdbc Qz2c4 Qz4eb Qze91 Qz49e Qze43 Qz1b62.
Import Qz2f4f Qz2a0c.
Import Qz2eff Qz2efb Qz2efc Qz2efe.
Import BBCall Qz2075 Qz2078 Qz2a12 Qz28f0 Qz2f9e Qz2f50 Qz206b Qz188a Qz1bef Qz2ef2 Qz71b Qz2f4d Qz2f4c Qz1fc6.
Import Qz2edc Qz2ee3 Qz2ee0 Qz2ef0 Qz2ed7 Qz2ee4 Qz2ee5.
Import Qz2ee8 Qz2eea Qz2ee7 Qzf3 Qz5f7.
Import Qz2eed.
Import Qz2ee1 Qz23f9 Qz2eee Qz2eef Qz2ec0.
Import Qz207e Qzd7b Qz3027 Qz1cfb.
Import Qz3034 Qzf19.
Import Qz302a Qz3035.

Import BBCopy Qz31b Qz1310 Qz189a Qz2fff.
Import Qz3029.
Import Qz133c Qz207c Qz208f Qz1f4d Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz3d1 Qzf46 Qzf Qz1da Qz46f Qz248f Qz10 Qz15af Qz2ffe Qz234c Qz2f7a Qz3165 Qz3168 Qz2fa5 Qz2fb9 Qz2faa Qz2fac Qz2f7e Qzc Qz12c1 Qz2e95.
Import Qz3036 Qz3169 Qz3af6 Qz3afe Qz3afd Qz3aff.
Import Qz2ef1 Qz2f46 Qz3028 Qz3b02.
Import Qz2ee Qz3c9 Qz3c8 Qz2c2 Qz18a1 Qz18ac Qz3db Qze63.

Import Qz23e8 Qz2521 Qz2520.
Import Qz2528 Qz2a59 Qz26bb.
Import Qz2458 Qz24c5 Qz2a57 Qz2a58 Qz1f3a Qz60f Qz3de Qz1ec9.
Import Qzbcc Qzab2 Qzc14 Qz1268 Qz3ab Qz1269.
Import Qz3ae Qz2db Qz7c1 Qz3b7 Qz1b33 Qz1b30 Qz18b4 Qz1011 Qz101e Qz50 Qz8c Qz1b3e Qz40 Qz100d.
Import Qz3b12 Qz3b13 Qz16a Qz3bc Qz1c92 Qz1bc1 Qzff5 Qz17b Qz122a Qz4f5 Qz1b35.

Import Qzfbb.
Import Qz1018.



Import Qz21b8 Qz21b6 Qz12a0 Qz6ad Qz1ebf Qz170f Qz1828.
Import Qz23e4 Qz23e5.
Import Qz21fc Qz21fe Qz2b5 Qz1c51 Qz1350 Qzddd.

Import Qz23ea Qz23eb Qz1956 Qz2f2 Qz319 Qz455 Qz8eb Qzad2 Qz4f.
Import Qz2373 Qz26ad Qz23e6 Qz23e9 Qz2680 Qze68 Qz150a Qz172f Qz123e Qz60d Qz479.
Import Qz26ba Qz2617 Qz2618.
Import Qz23e7 Qz23ec.
Import Qz21b1 Qz17c Qz1218 Qz172e Qz1376 Qz1971 Qz197b Qz197a Qze89 Qz136c Qz616 Qz18bd Qz195e Qz3dc Qz197f Qz1b5b Qz8b3.
Import Qz2c8 Qze1 Qz318 Qz1adb Qz61c Qz1010.
Import Qz1adc Qz1f07 Qz1f04.
Import Qz3039 Qz1955 Qz134e Qz2a56 Qz1f47 Qz12a1 Qz3b16 Qz3b15.
Import Qz3e4.
Import Qz3b07 Qz3d12 Qz3d16.
Import Qz1fe6 Qz18b3 Qz159.
Import Qz2437 Qz2451 Qzd54 Qz2c5 Qz24f7 Qz250d Qz250f Qz1c2a Qz4a Qzde Qz2f4a Qzf5e Qz11c8 Qz300c Qz300d Qz30d9 Qz3182 Qz2f4b Qz30ba Qz2efd Qz308e Qz30b5 Qze8a.
Import Qz32d6 Qz182f.
Import Qz2376 Qz229a Qz242a Qz2351 Qz269e Qz21c0 Qz1 Qz1c1f Qz2eb6 Qz2ee9 Qz2eb4 Qz1c20 Qz1b4b Qz1aff Qz1bed Qz477 Qz1c2b Qz2f57 Qz3008 Qz300a Qz3481 Qz3483 Qz3000.
Import Qz22eb Qz8b7 Qzd4 Qz3 Qz450 Qz189f Qz16fc Qz44f Qz1a9 Qz480 Qz127b Qz23 Qzd52 Qz473 Qz1be1 Qz41a Qz24eb Qz24f3 Qz1bee Qz18 Qz1374 Qz1c4d Qz5d5 Qze93 Qz81 Qz54 Qz2f47 Qz2f45 Qz2f56 Qz3337 Qz3470 Qz1981 Qzf0d Qz5 Qz670 Qz1cf9 Qz1e Qz8f2 Qz2eb5 Qz129f Qz129d Qz8c5 Qz63.
Import Qz300e Qz3026 Qz3023 Qz301f Qz3480 Qz3484 Qz220e.
Import Qze50 Qz2ac Qz186f.
Import Qz8b1 Qz86c Qz2a5a Qz2527 Qz2517 Qz12ab Qz2ef7 Qz3162 Qze3 Qz8b8 Qz55 Qz1862 Qz31e.


Import Qz3161.
Import Qz2517 Qz1623 Qz3159 Qz315a Qz3164 Qz1061 Qz2fff Qz2f69.
Import Qz2f7d Qz347a Qz347d.

Import Qz220e Qz3024 Qz670.


Import Qz1c1a Qz2f67.


Import Qz318b Qz318c Qz318d.

Import Qz21bc Qz2377 Qz1197 Qz12fd Qz24f0 Qz2e77 Qz2e99 Qz2ea6 Qz3170 Qz316f Qz3186 Qz3167 Qz207b.
Import Qz15af Qz3173 Qz3187.

Import Qzf64 Qz2374 Qz2240 Qz21c1 Qzfc Qz316e.
Import Qz30cc.
Import Qz2373 Qz2450 Qz298a Qz2458 Qz2452 Qz24c5 Qz2a58 Qz23e6 Qz182f Qz1f3a Qz1218 Qz150a Qz44f Qzd52 Qz1ec9 Qz3025 Qz30ba Qz317c Qz317d Qz317e Qz317f Qz308e Qz30b5 Qz12ab Qz1c7.

Import Qz3189.

Import Qz308b.


Import Qz1c6 Qz223b Qz1f3c Qz2e9 Qz1b56 Qzd7f Qz1b26 Qz1c1b Qz1bec Qz1c29 Qz1bef Qze89 Qz2f2c Qz1b4c Qzf0.

Import Qz1b4d.
Import Qz2370 Qz2a03 Qz2a04 Qz236e Qz251e Qz2521 Qz2520 Qz2c0 Qz1893 Qz188f Qz172f Qze50 Qz18a0 Qz4e7 Qzdbc Qz4eb Qze91 Qz3d2 Qzf57 Qze87.
Import Qz21b6 Qz2a05 Qz463.
Import Qz2a0c Qz49e.
Import Qz132e Qz2a31 Qz2a2b Qz284d Qze93 Qze86.
Import Qz2ef5.
Import Qz2ef6.
Import Qz2a5a.
Import Qz27e2 Qz28e7 Qz188c Qz10 Qz248c Qz474 Qz1377 Qz165f Qz1c5c Qzc.
Import Qz1576.
Import Qz1372 Qz21b0 Qz21b1 Qz2b5 Qz2ee Qz3c9 Qz3c8 Qz1376 Qz197b Qz197a Qz136c Qz616 Qz1be9 Qz197f Qz4ac Qz1894 Qz60c Qz18a1 Qz3db Qze63 Qz173.

Import Qz2da.
Import Qz42.
Import Qz197 Qz2f0.
Import Qz2f1 Qz2f2 Qz17b.
Import Qz31b Qz3ac Qz333 Qz31c Qz332.
Import Qz2ef.
Import Qz1210 Qz1212 Qz318 Qz3ad Qz319 Qz3ae Qz2db Qz5be Qz7c1 Qze1.
Import Qzf4d Qz148 Qz1b3.
Import Qz1273 Qz135f Qz6c0 Qz8c.
Import Qz172e.
Import Qz86c Qz2f7c Qz21b2 Qz1973 Qz1240 Qz18ac.
Import Qz12d2 Qz2f40 Qz1d07 Qz1895.
Import Qzf0c Qzf6f Qz2e96 Qz2e76 Qz2c8 Qz206d Qz24ee Qz1f22 Qz872 Qz31e Qz479 Qz1cc Qze97 Qzf73 Qz2072 Qz1345 Qz2f26.
Import Qz3ab Qz4f.
Import Qz1899 Qz3470 Qz3475 Qz32cb Qz2f84 Qz1c58 Qz159.
Import Qz1bee Qz2f3b Qz1ef4 Qzf0d Qz2f85 Qz2f86 Qz2f7b Qz2ef7 Qz2e97 Qz186f Qz2c Qz12c1.
Import Qz3b07 Qz3d12 Qz3d16 Qz3d2b Qz3d2c.
Import Qz30b8 Qz30b9 Qz30ce Qz30d9 Qz3184 Qz317b Qz3183 Qz317a Qz3177 Qz8b7 Qzc08 Qz11c8 Qz8f2 Qz3d13 Qz3d2a.
Import Qz318e Qz318a Qz26bb Qz2353 Qz3d1 Qz318f.
Import Qz3ca.
Import Qz1044.
Import Qz30c9.
Import Qz21bf Qz2a43 Qz235a Qz21c0 Qz1c20 Qz1b4b Qz1aff Qz1bed Qz477 Qz2ffd Qz3001 Qz68.
Import Qz28e9 Qz2228 Qz28f2 Qz1b44.
Import Qz2375 Qz2376 Qz1862 Qz22eb Qz2351 Qz1c1f Qz188a Qz189f Qz1a9 Qz480 Qz127b Qz12bc Qz473 Qz1c1d Qz24f3 Qze0 Qz1374 Qz55 Qz3008 Qz2f47 Qz2f45 Qz2ffe Qz1981 Qz2eb5 Qz229a Qz2437 Qz2451 Qzd54 Qz24f7 Qz250d Qz1c2a Qz16fc Qz4a Qz1c2b Qz24eb Qz2f4a Qz300c Qz300b Qz300d Qz300e Qz300a Qz3022 Qz2f4b Qz2efd Qz1cf9 Qze8a Qz129f Qz129d Qz8c5 Qz188e Qz222a Qz3023 Qz3026 Qz3020 Qz3009 Qz2f56 Qz242a Qz2eb6 Qz2ee9 Qz2f57 Qz301f Qz3afc Qz3afa.
Import Qz3 Qz5 Qz1 Qz18 Qz81 Qz54 Qzde Qz3de Qz1e Qz2ac Qz23 Qzf2 Qzd4 Qza1 Qz63 Qz2c2 Qze75 Qzf3 Qz7 Qze43 Qzf5e Qz2c5 Qze3 Qz3e4.
Import Qzf56 Qze5f Qz1b62 Qz2c4 Qz3ef4 Qz6f5 Qz5d5 Qz1ecd Qz3dc Qz6b4 Qz60f Qz8b1 Qz1f53 Qz17c.
Import Qz3d17 Qz3d2d Qzd7b Qz3000 Qz3035 Qz3af6 Qz3ef3 Qz3ef5 Qz3eff Qz3ef6 Qzd81.
Import Parameters SourceSemantics SourceAllocation.
Import Qz2406 Qz242e Qz243b Qz243f Qz2407 Qz2421 Qz2ed9 Qz2eda Qz2ed8.
Import Qz242a.
Import Qz2451 Qz2c5 Qz2f4a Qzf5e Qz300c Qz300b Qz300e Qz3022 Qz2f45 Qz2f4b Qz2ffe Qz2efd Qz1981 Qze8a.
Import Qz2f57 Qz3023.
Import Qz1665 Qze9a Qz185a.



Import Qz12fe.

Import Qz24a5.

Import Qz1282.
Import Qz2224 Qz1297 Qz1281.
Import Qz217f Qz2223 Qz1c4f.
Import Qz27bd Qz27be Qz22ec.
Import Qze1c Qzcdb Qz2296.
Import Qz27bf Qz2244 Qz24cc Qz27c3.

Import Qz24dd Qz27bb Qz12bf.
Import Qz2a49 Qz22f7.

Import Qze71 Qze6b Qz712 Qz51 Qz50 Qz1c19 Qz1c29 Qz48e Qze67 Qz498 Qz491 Qz1577.
Import Qze68 Qz1bec Qz1715 Qz1b27.
Import Qz1ac0 Qz2f41 Qz2f40.
Import Qz21be Qz252a Qz2500 Qz2eb9 Qz2ebd Qz1b44 Qz2e7a Qz2e7e.
Import Qz3010.
Import Qz2e66 Qz2e6b.

Import Qz2402 Qz300f Qz30dc Qz30dd Qz30de Qz30cf.
Import Qz1cfc Qz221d Qz1cfb.
Import Qz27ae.
Import Qz127f Qz2e6c Qz679 Qz149 Qzd3 Qze0c Qz12e5.

Import Qz1837 Qz1d0a Qz1787 Qzf7a Qzed5 Qz19a8 Qzf7c Qz1378 Qz1379 Qz11a9.
Import Qz6a8.



Import Qz957.
Import Qzaff Qzb00 Qzaea.
Import Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz628.
Import Qz877 Qz330 Qz88f Qz7.
Import Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7.
Import Qz8d4 Qz6a4 Qz6a6 Qz64a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz4fa Qz4ff.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2.
Import Qzc0b.
Import Qzd59 Qzcca Qzcb7 Qzd5a Qzd4f.
Import Qzc09 Qzd5b Qz5ad.
Import Qzd5c Qzd5e.
Import Qzd61 Qzd64.
Import Qze96.
Import Qzeb3 Qzeb2 Qz508.
Import Qzed3 Qzeef Qzef5.

Import Qz1344 Qzf21 Qzf45.
Import Qz3014 Qz3013 Qz3016 Qz3011 Qz27c1.
Import Qz220c Qz1f3a Qz1eaa Qz12a4 Qze38 Qz1eab Qzf83.
Import Qz1d04.
Import Qz225a Qz1eb3.
Import Qz225d.
Import Qz1e66 Qz1c4d Qz1c2f Qzdd3 Qz1eae.
Import Qz225c Qzdcd Qz129e Qz1834 Qz16de Qz129c.
Import Qz2262 Qz24ce Qz2430.
Import Qz2260 Qz1eaf Qz64f Qz1eb5 Qz152e.
Import Qz2261 Qz1e67 Qz129f Qz129d.
Import Qz220f Qz2258 Qz220a Qz24cd Qz24cf Qz2453 Qz2209 Qz225e Qz150a Qz1ec6 Qz123e Qz1ec3.
Import Qz9d.

Import Qz1e50 Qz1e51 Qz1d56 Qz6ad Qz876 Qz32a Qz10d5 Qz16e8 Qz1ead Qz31f Qz12a3.
Import Qz16e2.
Import Qz2254 Qz2431 Qz152b Qz1eb6.
Import Qz1c5b Qz2433 Qz22f6.
Import Qz1ebf Qz2434 Qz2424.
Import Qzef0 Qz1293 Qz184 Qzc0c.
Import Qz1299.
Import Qz240f Qz2412 Qz2417 Qz26ec Qz241b Qz2416 Qz185d Qz1c55 Qz2e67 Qz2ec1.
Import Qz3019.

Import Qz1e69.
Import Qz1eb8.
Import Qz2edf.
Import Qz2a6a.
Import Qz2cb5.
Import Qz3922.
Import Qz3288.
Import Qz2f31.
Import Qz297b.

Import Qz29aa.


Import Qz333e.
Import Qz30e0.
Import Qz26cb.
Import Qz3eed.
Import Qz2a61 Qz2449 Qzf3 Qz24f8 Qz250d.
Import Qz1c6 Qz1f0a Qz1c09 Qz1f0d Qz1c13 Qz2627 Qz184c Qz184f Qz1c32 Qz1839 Qz1569 Qz184e Qz1829 Qz889.
Import Qz182c Qz184b Qz1860 Qz1574 Qz1575.
Import Qz27c8.
Import Qz225f Qz225b Qz1eb4.
Import Qz3eec.
Import Qz23b8 Qz23b0 Qz23b2 Qz23b1 Qz2e87 Qz1322 Qz1c74 Qz3002.
Import Qz2a46 Qz165e Qz2e80 Qzf98 Qz1abc Qz1b1e.
Import Qz2e81 Qz2e86 Qze05 Qz24f9 Qz479.
Import Qz2246 Qz2a43 Qz2351 Qz21c0 Qz3000.

Import Qz21bf Qz2375 Qz235a Qz2389 Qz21c1 Qz2e8a Qz3c9 Qz1aff Qz1be1 Qz41a Qz1c1d Qz3170 Qz3179 Qz3178 Qz3004 Qz2eb5 Qz68.
Import Qz3003 Qz3005 Qz3006 Qz3007.
Import Qz284b Qz1fe8.
Import Qz236f Qz21b6 Qz236e Qz236c Qz220e Qz236d Qz2352 Qz236b Qz2b5 Qz172f Qz378 Qz12a0 Qz4e7 Qz2c4 Qz4eb Qz1b65 Qz49e Qze43 Qz3b9 Qz1b62 Qz1349 Qzddd.

Import Qz171a.
Import Qz458 Qz60f Qz318 Qz459 Qz2db Qz332 Qz44a Qz45c Qz453 Qze78 Qz454 Qz3dc Qze82 Qz12a6 Qz44d.

Import Qz142d Qz5f7 Qz1c70 Qze6f Qz2c2 Qz8b3 Qz3e3.
Import Qz18ac Qz1c71 Qz1bea Qz1240 Qze5f Qz173.
Import Qz18a4 Qze91 Qze86 Qzf2.

Import Qz32db.

Import Qz2504.


Import Qz32da Qz3076 Qz32b7 Qz1659.
Import Qz32dc Qz32e0 Qz32e3 Qz32a6 Qz2151 Qz2358 Qz251e Qz24c5 Qz26ba.
Import Qz2373 Qz23e6 Qz2528 Qz2521 Qz172e Qz8b8 Qz317c Qz3190 Qz317d Qz317e Qz30b5 Qz30ce.
Import Qz1cfe.
Import Qz32f3 Qz32f4 Qz32f5 Qz1b56.
Import Qz223b Qz26bb Qz2527 Qze50 Qz318e Qz1061 Qz2f69 Qz86c Qz1c7.
Import Qz2353.
Import Qz32f6 Qz32f8 Qz32f9 Qz188f Qz3ca.
Import Qz32d3 Qz32eb Qz32d1 Qz32ec Qz304c Qz1e6f Qz1631 Qzd62.
Import Qz3173.
Import Qz32e6 Qz32ba Qz32e9 Qz3172.
Import Qz21bc Qz235c Qz235d Qz2238 Qz2237 Qzf97 Qz2073 Qzf6f Qz2e74 Qzf94 Qz2e96 Qz2e76 Qz2e75 Qz188a Qz189f Qz2c8 Qz12fd Qz3d1 Qz480 Qz127b Qz2e97 Qz24f3 Qz24f0 Qz1bee Qz872 Qz1374 Qzf8b Qz2071 Qz1c63 Qz316f Qz3171 Qz316e Qz302d Qz3032 Qz1cc Qzf73 Qz2072 Qz207b Qz2070 Qz63.
Import Qzdbc Qz2520.
Import Qz32a7 Qz3de Qz3ef5 Qz3eff Qz3f01 Qz3f02 Qz3efa.
Import Qz2e6a Qz2ec3 Qz2e7d Qz3017 Qz301a.
Import Qz30d7 Qz30cc.
Import Qz23fa Qz2299 Qz23f9 Qz240c Qz2e7c Qz2e84 Qz2e6f Qz2e6d Qz2e6e Qzd7b Qz1c5a Qz8b1 Qz24eb Qz3d2 Qze1 Qz11c8 Qz30d8 Qz3018 Qz30d9 Qz30df Qz30d0 Qz2f8d Qz30ba Qz308e Qzbfc.
Import Qz927 Qz8e9 Qz1eed.
Import Qz2ef Qz238f Qz2437 Qz22eb Qzd54 Qz24f7 Qz24fa Qz2502 Qz2503 Qz2ec4 Qz12bc Qz1bef Qz1c2b Qz1f22 Qz300d Qz12ab.
Import Qz1862 Qz1005 Qze4b Qze49 Qz2505 Qz1197 Qz450 Qze89 Qz2e79 Qz630 Qz170f Qz1828 Qz1cf9 Qzdde Qze4a.
Import Qz2ebb Qz2efe Qz301b Qz301c Qz2f51 Qz2f52 Qz1483.
Import Qz229a Qz2e9 Qz10ff Qzd7f Qz1623 Qz1c1f Qz1c2c Qz2ee9 Qz1c2a Qz2508 Qz16fc Qzfc Qz1b26 Qz477 Qze0 Qz301d Qz301e Qz300a Qz2f44 Qz3015 Qz3012 Qz1b4c.
Import Qz3eea Qz3eee Qz3f03 Qz3f00.
Import Qz21de Qz2210 Qz2f2 Qz2ee Qz319 Qz473 Qz2c Qze93 Qz1576 Qz165f Qz1c5c.
Import Qz8d7 Qz44f Qz23 Qz1c50 Qz186f Qz185f Qz185e Qz5d5 Qz30cb Qz30d6 Qz30d4 Qz203d Qz12ad.
Import Qz137b.
Import Qz8c3 Qz2131 Qzef6 Qzf0c Qzf18 Qz16a Qz138a Qzf20 Qz67 Qz40 Qz12b1 Qz129a Qzf19 Qz6f5 Qz1530 Qz8f.
Import Qz27ad Qz1848.
Import Qz22ea Qzc06 Qzde Qz8c5 Qzdf2.
Import Qz4f5 Qz1c11 Qz6aa Qz3 Qz1385 Qzfbb Qz1388 Qz1c03 Qz1383 Qz1531 Qz11ff Qzdf7 Qz11fd Qz1024 Qz31e Qz55 Qze98 Qzeff Qzefe Qz11fb Qzf79 Qz1238 Qz1010 Qz6a5 Qzc3 Qzd60 Qz4f.
Import Qz182f.
Import Qz1b9 Qz10 Qzc.
Import Qz1ab1 Qz2171 Qz2172 Qz2176 Qz1682 Qz2170 Qz1736 Qz2090 Qz8b7 Qz46c Qz46d Qz17c Qz1 Qz1386 Qz1a9 Qz1b3 Qz1b4 Qz1b0 Qz152c Qz1aac Qz1aad Qzd52 Qzf46 Qzf Qz18 Qz1da Qz2ac Qz15af Qz81 Qz54 Qz30bc Qz234d Qz30bd Qz1726 Qze3 Qz5 Qzd2a Qz1e Qz8f2 Qz6ac Qzc49 Qz159 Qz1b71.
Import Qz30ca Qz30c9 Qzf0d Qze97 Qz4a Qzd4 Qzc08 Qz670 Qzd65 Qzd5d.
Import Qz24dc Qz27bc Qz28a1 Qz28ad Qz22ff Qz1345 Qz1857 Qz1850 Qzeed Qzebc Qz1321 Qzed2 Qze99 Qz30da Qz22f3 Qz8d5 Qzdef.

Import Qz22a8 Qz3ee2 Qzeed.
Import Qz2375 Qz1c1f Qz2eb6 Qz2508 Qz477 Qz24ee Qz2f44 Qz2f40 Qz2eb5 Qz2ed2.

Import Qz229a Qz243d Qzf3 Qz250d Qz250e Qz1c2a Qz1c2b Qze89 Qz1d3 Qz12ab.
Import Qz1895 Qz250f Qz1345 Qz3ef5 Qz3eea Qz3f04 Qz3eff Qz3f00 Qz3f05 Qz3f01 Qz3f02 Qz3f06 Qz3efa.
Import Qz2210 Qz2f2 Qz2ee Qz473 Qz2c Qze93 Qz1576 Qz165f Qz1c5c.
Import Qz22f3 Qz8d7 Qz1c50 Qz186f Qz185f Qz185e Qz30cb Qz30d6 Qz30d4 Qz203d Qz12ad.
Import Qz21de Qz1665 Qzdcd Qzed2 Qze9a Qz185a.
Import Qz8c3 Qz2131 Qzef6 Qzf0c Qzf18 Qz16a Qz138a Qzf20 Qzdf2 Qz12b1 Qz129a Qzf19 Qz1530 Qz8c5.
Import Qz4f5 Qz1c11 Qz1385 Qzfbb Qz1388 Qz1c03 Qz1383 Qz1531 Qz11ff Qzdf7 Qz11fd Qz1024 Qze98 Qzeff Qzefe Qz11fb Qzf79 Qz1238 Qz1010 Qzc3 Qzd60.
Import Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz3ac ProtectedGlobal Qz628.
Import Qz6ad Qz877 Qz330 Qz88f Qz7.
Import Qz4ff Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7.
Import Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz874.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz173 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908.
Import Qzeb3 Qzebc Qzeb2 Qzc0c Qz508.
Import Qz1ab1 Qz2171 Qz2172 Qz2176 Qz1682 Qz2170 Qz1736 Qz1386 Qz152c Qz1aac Qz1aad Qz1321 Qz30bc Qz1726 Qzd2a Qz6ac Qzc49 Qz1b71.
Import Qz30ca Qze99 Qzc08 Qzdef Qzd5d.
Import Qz3c9 Qze63 Qz3c8 Qz3ee3.
Import Qz30f1 Qz30c9.

Import BBPc Qz1b42 Qz3100 Qz3061 Qz3114 Qz3116 Qz3119 Qz306b Qz311a Qz30e9 Qz313c Qz313d Qz313f.
Import Qz3156 Qz2489 Qz20b3 Qz24f3 Qz2fb9.
Import Qz3158 Qz316a Qz2ffe Qz308e Qz304b.
Import Qz3174.
Import Qz2f46 Qz3185 Qz3192 Qz12c1.

Import Qz30b8 Qz30b7.
Import Qz21bc Qz8b7 Qz189f Qz127b Qz2488 Qz3068 Qz313b Qz30bd.
Import Qz3394 Qz32cb Qz339a Qz1c58 Qz22fe Qz3045 Qz26ec Qzd65 Qzf21 Qzf26 Qz306a Qz303c Qz31db Qz3b08 Qz3b09 Qz3b0b Qz311f.
Import Qz2337.
Import Qz248c Qz2478 Qz24b5 Qz1377 Qz1981.
Import Qz2487 Qz24b8 Qz24bc Qz234d.
Import Qz22e7.
Import Qz24f6 Qz2f62.
Import Qz2f81.
Import Qz2f83.
Import Qz2f89.

Import Qz2f8c Qz2f8b Qz2f88 Qz2f87 Qz2e95 Qz207c.
Import Qz21e2 Qz2499.
Import Qz24b7 Qz182f Qz2ac.
Import Qz1f3b Qzf0d Qz55 Qz86c.
Import Qz2f01 Qz207e Qz206a BBCopy Qz1f4d Qz2f90 Qz450 Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1ff7 Qz1b0 Qz3d1 Qz8b1 Qz23 Qz189a Qz1bef Qzf46 Qzf Qz1da Qz1374 Qz1b65 Qz5d5 Qz5f7 Qz10 Qze1 Qz31e Qz81 Qz54 Qz2f9c Qz2f9d Qz234c Qz2460 Qz2f79 Qz2467 Qz2fa4 Qz2f7a Qz2fa3 Qz2fa5 Qz2fb0 Qz2fab Qz2fae Qz2faa Qz2fac Qz2fad Qz2fb2 Qz2fb5 Qze3 Qz1e Qzc Qz2f20 Qz63.
Import Qz2fb6 Qz2f80 Qz2f7e Qz2fb7 Qz2ef1 Qz1ef4 Qz2f8f Qz1e6f Qze97 Qzd52.
Import Qz24b1 Qz249b Qz22eb Qz2498 Qz2334 Qz2fb8 Qz2332 Qz246a Qz2f15 Qz2f0c Qz133c Qz248f.
Import Qz2faf Qz2fa8 Qz2fb3 Qz2fb4 Qz208f Qz2090 Qz44f Qz2461 Qz8f2 Qz1afa Qz2e5 Qz1af9 Qz46f Qz2ef3 Qz3b9 Qz3ca Qz188f Qz1893 Qz189e Qz60b Qz46c Qz464 Qzf3d Qz46e Qz2e4 Qz46d.
Import Qz2c9 Qzc14 Qz1727 Qz2c7 Qzec Qz1c Qzf2 Qzf50 Qzf42 Qz1b6d.
Import Qz15af.
Import Qz2464.
Import Qz20c4.
Import Qz1af.

Import Qz46b.

Import Qz17c.
Import Qz895.
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Import Qz95a Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f.
Import Qz67 Qz40.
Import Qz1042 Qz568.
Import Qz103f Qz1c6.
Import Qz3b06 Qz1350 Qz134e Qz134f Qz1044 Qz1043 Qz710 Qz1373 Qz378 Qz37f8 Qz333.
Import Qz3b07 Qz3aca Qz248b Qz1f4a Qz670 Qz3b0e Qz3b0f Qz3d2 Qzde Qz3802 Qz6f5.
Import Qz2db.
Import Qz319.
Import Qz318.
Import Qz7c1.
Import Qz5be.

Import Qze99 Qzc06 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qz6a5 Qz184 Qzc09 Qz107e.
Import Qz3b06 Qz3b07 Qz3b10 Qz3b11 Qz1376 Qz188c Qz1375 Qz134e Qz6ba Qz188f.
Import Qz156b Qzed2 Qz1432.
Import Qz1828.
Import Qz1f4a.
Import Qzf0d.
Import Qz2489.
Import Qz20ab Qz241d Qz182f Qz1f47 Qzd7b Qz1b67 Qz2488 Qz1981 Qz1377.
Import Qz1c09 Qz1f38 Qz21ab Qz1d10 Qz44f Qz184e Qzd52 Qz3115 Qz303a Qz20b4 Qz1682 Qz20b0 Qz20f8 Qz1c13 Qz1321 Qz20ad.

Import Qz3039 Qz30b6 Qzd62 Qzd5e Qzd5d Qz1f0a.
Import Qz3b15 Qz3b14 Qz3b16 Qz3b0a.

Import Qz1b29.
Import Qz3b17 Qz311f Qz136c Qz30b7 Qz1893.
Import Qz3b18 Qz3b19 Qz3b0b Qz311a Qz3116 Qz21bc Qz306a.
Import Qz3b1a Qz3b1b Qz24bb Qz24ba Qz248b Qz1b08 Qz2228 Qz30e8 Qz11ce Qz1aff Qz208f.
Import Qz1369 Qz136f.
Import Qz1899.
Import Qz1ef9.
Import Qzf19.


Import Qz3b1c Qz3b1d Qz2fa3 Qz2f9c Qz2f9d Qz1303 Qz1b1e Qz1ac2 Qz1b1c Qz1bb6 Qz2f9a BBPc.
Import Qz133c Qz207d Qz207e BBCopy Qz1f4d Qz2499 Qz21e5 Qz21e4 Qz189e Qz1a9 Qz1b9 Qz1b3 Qzde Qz1b0 Qz8c Qz23 Qz31b Qz189a Qz2f07 Qz2f15 Qz24e7 Qz24b6 Qz2f09 Qz21e3 Qz232f Qz1ef3 Qzf46 Qz18 Qz46f Qz2ac Qz10 Qz2f7a Qz2f02 Qz1fc6 Qzc Qz2332 Qz2f0a Qz2f0b Qz63.
Import Qz2f01 Qz2fa1 Qz21e2 Qz2f8f Qz2fa2 Qzd4 Qz1bef.
Import Qzd65 Qz22e9 Qz20b3 Qz26ec Qz8b7 Qz1e6f Qz114a Qz188a Qz189f Qz1b4 Qz3d1 Qz8b1 Qz127b Qzf Qz1da Qz1374 Qz1b65 Qz5d5 Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz31db Qz2c04 Qz346d Qz346e Qz3076 Qz234e Qz3061 Qz234d Qz24bc Qz248c Qz306b Qz3068 Qz2faa Qz2fac Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz159 Qz2e95 Qz22e7 Qz4f.
Import Qz3574 Qz22f1 Qz24b7 Qz1f51 Qz20ae Qz18c6 Qz2487 Qz2faf Qz2fb3 Qz2fa8 Qze97 Qz3ed6 Qz3ed7 Qz3ed8 Qz3ed9.
Import Qz2f92.
Import Qz24b3 Qz2ff9 Qz2f76 Qz308b Qz30ae Qz30b1 Qz30b3 Qz30eb Qz30a9.
Import Qz3ec7 Qz3aca Qz3eda Qz3edb.
Import Qzf0c Qz1345 Qz27ae Qz22eb Qz2090 Qz20c4 Qz3067 Qz248f Qz1aac Qz2fa5 Qz2fb5.

Import Qz3edc Qz3edd Qz3ede Qz3edf Qz3ee0.
Import Qzdf7.
Import Qz1cf9.
Import Qz3394 Qz32cb Qz339a Qz1c58 Qz24b5 Qz22fe Qz3045 Qzf21 Qzf26 Qz303c Qz3b08 Qz3b09.
Import Qz3b17 Qz3b0c.
Import Qz3b18 Qz311a Qz31db Qz3116 Qz26ec.
Import Qz3b0d.
Import Qz133c Qz22eb Qzd7b Qz3184 Qz2f45 Qz1cfb Qz2eb5.
Import Qz207c Qz21ab Qz1a9 Qz1b3 Qz1b0 Qz127b Qz1310 Qz248f Qzf19 Qz3173 Qz22f1 Qz30ba Qz2fb9 Qz30bd Qz12c1 Qz2e95 Qz63.
Import Qzbcc Qzab2 Qzc14 Qz1268 Qz3ab Qz1269 Qz1010.
Import Qz21b8 Qz21b6 Qzd54 Qz12a0 Qz6ad Qz1ebf Qz170f Qz1828 Qz86c Qz8c5.
Import Qz23e4 Qz23e5 Qz182f Qz5d5 Qze50.
Import Qz2b5 Qz1c51 Qz1350 Qzddd.

Import Qz23ea Qz23eb Qz8eb Qzad2.
Import Qz26ad Qz2680.
Import Qz21b1 Qzd4 Qz1376 Qz1971 Qz197b Qz197a Qze89 Qz195e.
Import Qz3039 Qz1955 Qz134e Qz2a56 Qz220e Qz1f47 Qz1981 Qz12a1 Qz3b16.
Import Qz123d.
Import Qz3d11.
Import Qz1954.
Import Qz23ec Qz26ab Qz2f2 Qz450 Qz44f Qz319 Qz455 Qz616 Qz1956.
Import Qz2373 Qz21fc Qz21fe Qz26ba Qz23e7 Qz23e6 Qz23e9 Qze68 Qz3 Qz17c Qz1218 Qz150a Qz172e Qz172f Qz23 Qz473 Qz18 Qz2ac Qz123e Qz18bd Qz60d Qz3dc Qz197f Qze1 Qz31e Qz81 Qz479 Qz55 Qz30b5 Qz1b5b Qze3 Qz12ab Qz1e Qz8b3.
Import Qzd65 Qz1c09 Qz262a Qz20f7 Qz2151 Qz8b7 Qz1386 Qzd52 Qz1ba Qz1c74 Qz1321 Qz1390 Qz1432 Qze99 Qzf0d Qz670 Qz159 Qz4f.
Import Qz3b07 Qz30ce Qz30b9.
Import Qz306b Qz3068 Qz306a.
Import Qzf64 Qz21bc Qz2233 Qz21b0 Qz205d Qz1893 Qz188f Qz189f Qz1f4a Qz4a Qzde Qz3d1 Qz8b1 Qz1bef Qz1374 Qz136c Qz1b65 Qz188c Qz54 Qz248b Qz24bc Qz248c Qz2488 Qz5 Qz3b9 Qz3ca Qz1375.
Import Qz3b1a Qz3aca Qz3d12 Qz3d13 Qz3157 Qz3038 Qz2ef3 Qz2489 Qz30b7.
Import Qz3476 Qz3b15 Qz3b19 Qz3d14 Qz3d15 Qz3193 Qz3158 Qz316a Qz30b8 Qz308e Qz2ffd Qz2ffe Qz1fe6 Qz18b3.

Import Qz3b1d Qz3b0c Qz3b15 Qz375d Qz3b03 Qz3d01 Qz3d0d Qz3d18 Qz3d05 Qz3d19.
Import Qz22e9 Qz207c Qz223b Qz208f Qz22eb Qz1f4d Qz8b7 Qz3 Qz1e6f Qz1cea Qz114a Qz450 Qz188a Qz1a9 Qz1b3 Qz1b4 Qzde Qz3d1 Qz8b1 Qz480 Qz127b Qz23 Qz15aa Qzf Qz18 Qz1da Qz1374 Qz46f Qz248f Qz5d5 Qz10 Qz15af Qze93 Qz81 Qz54 Qz55 Qz2c04 Qz3395 Qz347e Qz3477 Qz3076 Qz234e Qz3061 Qz234d Qz2f7a Qz2fa5 Qz31b3 Qz2faa Qz2fac Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qz2f7e Qz12ab Qz1e Qzc Qz3b9 Qz8f2 Qz159 Qz2e95 Qz22e7 Qz63 Qz4f.
Import Qz347f Qz3485 Qz2ef1 Qz207e Qz2f45 Qz1cfb Qzd4 Qz16fc Qz2eb5 Qzd7b.
Import Qz3476 Qz32cb Qz1c58 Qz3574 Qz24f3 Qzf0c Qz1345 Qz1981 Qz2489 Qz189f Qz1aff Qz3b00 Qz4a Qz3000 Qz2234 Qz1893 Qz188f Qz1890 Qz3d2 Qzd52 Qz44f Qzc08 Qzf0d Qz12c1 Qz2f01 Qz3ed6 Qz3ed7.
Import Qze97.
Import Qz129f.
Import Qz8c5.
Import Qz129d.
Import Qz2f4c Qz2f4d Qz2f50 Qz2f46 Qz3ec7 Qz3aca Qz3b18 Qz3f00 Qz3f07 Qz3f04 Qz3f08 Qz3efb Qz3ee3 Qz3ef2 Qz3eda Qz3edc Qz3ee1 Qz3af6.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The two link cells of the running frame stay over a launch. *)
Lemma link_launch_cell (a:S) ev rec tail l off:
frame_record ev ->w2n rec+104<=w2n ev ->xinv ev rec tail l a ->off=168 \/off=176 ->
Qz3af6.launch_cell a ev rec(ev+n2w off)%w.
Proof.
intros Fe Gap X O;pose proof X as(Ex & _).
refine(Qz3eda.frame_launch_cell a ev rec tail l _ Fe Gap X _).
pose proof Ex as((_ & _ & _ & St) & _).
pose proof St as(base & sp & cap & fp & top & B & Sp & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)
by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;destruct O as[->| ->];lia).
split;[lia|split].
- intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;lia.
- right;exists off;split;[destruct O as[->| ->];cbn;tauto|reflexivity].
Qed.

(* After a creation byte either the running frame goes on, or a new record is linked to it. *)
Lemma creation_started input ctxt s0 k lower (a u:S) (op:word 8) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->(w2n op=240 \/w2n op=245) ->guest_arenas a ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer a ev ->
(forall d e,w2n op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->
reached Qz1e.entry_call start(creation_handler d)e ->
state_frame e=state_frame a ->(pair_ready d e ev rec /\
forall h,reached(creation_handler d)e gc_rest2 h ->
direct_seed (before_mark sc_mark gc_rest2) h (strlit "increment_nonce") nonce_seed /\
(forall w,reached gc_rest2 h sc_call w ->parent_push_fits w ev)) /\
creation_pointer_context d e ev rec /\
(forall h,reached(creation_handler d)e gc_rest2 h ->tail_active h ->
forall w last v,reached gc_rest2 h sc_call w ->evaluate(gc_rest2,h)=(Some(panSem.Return v),last) ->marked_launch h w)) ->
bank_words a u ev rec \/
(observed_equal a u ev rec /\exists child cr m,active_child u child /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord cr) /\
w2n child+280<=w2n rec /\frame_link u cr ev rec(n2w 2)m).
Proof.
intros D start U P Site Body Low Fetch Eop Arena Ex Fr Gap Pb Ready.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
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
assert(Finish:returned_start a u ev rec ->
observed_equal a u ev rec /\exists child cr m,active_child u child /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord cr) /\
w2n child+280<=w2n rec /\frame_link u cr ev rec(n2w 2)m).
{ intro Go.
pose proof(returned_open_at false None input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Go)as Open.
pose proof(resume_creation_at false None a u ev rec Ma Fr Gap Open)as Resume.
destruct(creation_publication_layout false None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)
as(_ & _ & _ & Obs & _ & _ & child & cr & msg & Act & C & _ & _ & L & Link & _).
split;[exact Obs|exists child,cr,msg;exact(conj Act(conj C(conj L Link)))]. }
destruct Eop as[E|E].
- assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(reached_pair_240 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>proj1(proj1(Ready false e E Rl Re Fe))) Body)as[(Ok & _)|(z & Hit & Exit)];[left;exact Ok|right;exact(Finish(Start false E z Hit Exit))].
- assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(reached_pair_245 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>proj1(proj1(Ready true e E Rl Re Fe))) Body)as[(Ok & _)|(z & Hit & Exit)];[left;exact Ok|right;exact(Finish(Start true E z Hit Exit))].
Qed.

(* The end form for CREATE and CREATE2. *)
Theorem creation_launch_steps input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
payment_light_sites start(lower+1) ->bb_aw_head start(lower+1+1) ->all_creation103 start(lower+1) ->
linked_launch_steps(fun v=>v=240 \/v=245)start lower.
Proof.
intros D start U P _ AWH Src.
intros head x y j bs pl rows n bo arr tx log buf msg fence first floor owns Live At Past On Run Next Cut W NC0 Head Lx _ _
Bound Geo Front Query _ Rx Old _ pc u op ev rec tail a NC Pc Here Fetch Body End Chain Kind No.
cbn beta in Kind.
set(builder:=BuilderKeyBuffer buf)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase)
by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(reached_trans _ _ _ _ _ _ At Here)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Low:lower+1<=clock u)by(rewrite End in Cut;exact Cut).
assert(Tx:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Frame:state_frame y=state_frame u)by(rewrite End;reflexivity).
assert(Writer:List.In(w2n op)packet_writers)by(destruct Kind as[E|E];rewrite E;vm_compute;tauto).
pose proof Head as((Bank & Keys) & (Full & Floor & Own & Order) & (Targets & _) & Jr).
destruct(Jr Past Lx a eq_refl)as(RM & _ & Before & After & Warm & Core & Links & Names).
pose proof(proj1 Names)as Jname.
pose proof Bank as(ev0 & rec0 & tail0 & root & stack & Exec & Nest & Spill & _ & _ & Bufx & _).
pose proof(proj1 Exec)as(E0 & C0 & _).
pose proof(chain_unique _ _ _ _ _ _ _ (conj E0(conj C0 Spill))Chain)as Eq;injection Eq as -> -> ->.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(proj2 Full ev rec tail Chain)as((l & X) & _).
assert(Xa:xinv ev rec tail l a)by exact(xinv_data x a root stack ev rec tail l Nest eq_refl eq_refl X).
pose proof(chain_move a x ev rec tail eq_refl Chain)as Ca.
assert(ChainA:reserved_chain a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own))ev rec tail Chain)as(sel & Rt & Ch).
exists sel;exact(conj(preserve_reservations_frame x a bs tx msg fence first eq_refl sel Rt)Ch). }
pose proof(consumer_arenas start x frame_loop(lower+1)M Base U P eq_refl
(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))Tx:guest_arenas a)as Arena.
assert(Buffer:placed_frame_buffer a ev)by exact(buffer_data_transfer x a ev eq_refl Bufx).
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ RM Core))as Layout.
pose proof(active_warm_frame bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl Warm)as Ax.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax(proj1 Xa))as(_ & Child & W1 & W2).
assert(RecLow:scratchStart<=w2n rec).
{ pose proof Warm as(c & r & ra & rb & _ & Lo & _ & ((E1 & R1 & _) & _)).
pose proof(proj1(proj1 Xa))as(E2 & R2 & _).
unfold active_child in E1,E2;rewrite R2 in R1;injection R1 as <-;exact Lo. }
pose proof RM as(hp & old & fresh & wtab & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rx
(target_from_stack head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(readable_target_frame bs tx msg fence first x a ev eq_refl Target)as Ta.
pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
pose proof(creation_facts_later input ctxt s0 k(lower+1)D U P AWH Src head x y j At Past On Run Next Cut
Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Body End Fetch Kind Arena ev rec
(proj1 Xa)Fr Gap Buffer)as Ready.
pose proof(creation_started input ctxt s0 k(lower+1)a u op ev rec D U P Site Body Low Fetch Kind Arena(proj1 Xa)Fr Gap Buffer Ready)as Route.
destruct(Links bs tx Bs Ts)as(FieldsR & RowsR & _).
assert(Init:gas_cell a ev 168=gas_cell a msg 152)by(rewrite !load_cell_word;exact(f_equal panSem.Word(proj1 Child))).
pose proof(held_slot a bs pl rows n bo arr tx log builder msg fence first 152 RM(or_introl eq_refl)W1)as Link.
(* The cells of the running frame. *)
set(Now:=fun z:S=>Live z /\payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live z /\
runtime_tables_owning z bs tx msg fence first owns).
pose proof(create_cells_later input ctxt s0 k head(lower+1)bs pl rows n bo arr tx log builder msg fence first Now D U P At AWH Src
(fun z Pz _ _ (H:Now z)=>proj2(proj2(proj2(proj1(proj2 H))))Pz(proj1 H))
(fun z (H:Now z)=>ex_intro _ owns(conj(proj2(proj2 H))Query))
x y j Past On Run Next Cut(conj Lx(conj Head Rx))(conj Keys Targets)Bank W pc u op Pc Site Fetch Body NC End No Writer Kind
Arena ev rec tail root stack l Chain Xa Nest Bufx ChainA)as Cells.
assert(Act:forall off,off=168 \/off=176 ->memory y(ev+n2w off)%w=memory x(ev+n2w off)%w).
{ intros off O;rewrite(f_equal(@memory _ _)Frame:memory y=memory u).
exact(Cells _(link_launch_cell a ev rec tail l off Fr Gap Xa O)). }
(* The dispatch. *)
assert(In6:List.In(w2n op)[240;241;242;244;245;250])by(destruct Kind as[E|E];rewrite E;cbn;tauto).
assert(Valid:activation_opcode(w2n op)=true)by(destruct Kind as[E|E];rewrite E;reflexivity).
assert(FetchN:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by exact Fetch.
assert(Hbody:forall h z r,reached frame_dispatch_call a(function_body(opcode_decl(w2n op)))h ->state_frame h=state_frame a ->
evaluate(function_body(opcode_decl(w2n op)),h)=(r,z) ->finish_or_error r ->
kept_links a z msg /\(startup_stack z ev rec \/((exists v,r=Some(panSem.Return v)) /\opened_links msg z))).
{ intros h z r Hit Eh Ev Fl.
assert(One:forall d,w2n op=(if d:bool then 245 else 240) ->
kept_links a z msg /\(startup_stack z ev rec \/((exists v,r=Some(panSem.Return v)) /\opened_links msg z))).
{ intros d E.
assert(Hd:function_body(opcode_decl(w2n op))=creation_handler d)by(rewrite E;destruct d;reflexivity).
rewrite Hd in Hit,Ev.
exact(creation_links_handler root stack tail l input ctxt s0 k(lower+1)a u ev rec bs pl rows n bo arr tx log msg fence first builder d h z r
D U P Site Body Low Nest Xa Arena Buffer Layout Ta ChainA Init Link Jname FieldsR RowsR RM Child
(link_launch_cell a ev rec tail l 168 Fr Gap Xa(or_introl eq_refl))(link_launch_cell a ev rec tail l 176 Fr Gap Xa(or_intror eq_refl))
W1 W2(transfers_keep_links_holds input ctxt s0 k(lower+1)D U P)Hit Eh
(proj1(proj2(Ready d h E Hit(reached_trans _ _ _ _ _ _ Site Hit)Eh)))Ev Fl). }
destruct Kind as[E|E];[exact(One false E)|exact(One true E)]. }
destruct(opened_dispatch frame_dispatch_call a a u ev rec(w2n op)_ _(fun z=>kept_links a z msg)(opened_links msg)
(activation_route _ In6)(proj2(opcode_installed _ Valid))
(fun z z' Dm Bo Wd=>kept_low a z z' msg Dm Bo(fun q Lq=>Wd q(low_handler_outside ev rec q Fr Gap RecLow Lq)))
(opened_links_frame msg)(reached_root _ _)FetchN Ma Fr Gap Hbody Body)as(Kept & Cases).
assert(Hm:forall off,off=152 \/off=160 ->memory y(msg+n2w off)%w=memory x(msg+n2w off)%w).
{ intros off O;rewrite(f_equal(@memory _ _)Frame:memory y=memory u);exact(proj1 Kept off O). }
split;[split;[|exact Hm]|exact(strong_linked y msg(strong_same u y msg Frame(proj2 Kept)))].
assert(Obs:observed_equal x y ev rec).
{ destruct Route as[(_ & O)|(O & _)];intros q Q;rewrite(f_equal(@memory _ _)Frame:memory y=memory u);exact(O q Q). }
assert(Older:forall p s,List.In(p,s)((ev,rec)::tail) ->child_message_links y p msg)
by(intros p s I;exact(child_links_cells x y p msg Hm(chain_link_cells x y root stack ev rec tail Nest Obs Act p s I)(Old ev rec tail Chain p s I))).
intros e r t Cy p s I.
destruct Route as[Same|(ObsA & child & cr & m & ActU & Cur & Below & Lk)].
- pose proof(chain_unique y _ _ _ _ _ _ Cy(proj1(observed_chain x a u y ev rec tail root stack Chain Nest eq_refl Frame Same)))as Eq.
rewrite Eq in I;exact(Older p s I).
- pose proof(transport_spill_links a u ev rec _ _(proj2(proj2 Ca))(proj1(nested_link_cells _ _ _ _ _ Nest))ObsA)as Sp.
assert(NZ:(n2w 2:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
assert(Cu:current_chain u child cr((ev,rec)::tail))
by exact(conj ActU(conj Cur(spill_child u child cr ev rec(n2w 2)m _ NZ Lk Sp))).
pose proof(chain_unique y _ _ _ _ _ _ Cy(chain_move y u child cr _ Frame Cu))as Eq.
rewrite Eq in I;destruct I as[I|I];[|exact(Older p s I)].
injection I as <- _.
destruct Cases as[(Same & _)|(c & Ac & Lc)].
+ exfalso;unfold active_child in Same,ActU;rewrite ActU in Same;injection Same as ->;lia.
+ unfold active_child in Ac,ActU;rewrite ActU in Ac;injection Ac as <-.
exact(child_message_links_frame u y child msg(f_equal(@memory _ _)Frame)Lc).
Qed.
End Qz3f09.

Module Qz3f0a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qz1e Qz5d5 Qz5f7 Qz207e Qz2f7e Qz2ef1 Qz2f7a Qz3ed0 Qz3ee1 Qz3ef1 Qz3efe Qz3f09.
Open Scope N_scope.

(* The dispatch step of the linked frames, for every byte. *)
Theorem linked_dispatch_holds input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
Qz2f7a.payment_light_sites start(lower+1) ->
Qz2f7e.selected_transfer_targets start(lower+1) ->
Qz207e.bb_aw_head start(lower+1+1) ->Qz2ef1.all_creation103 start(lower+1) ->
linked_dispatch start lower.
Proof.
intros D start U P Sites Targets Warm Creations.
exact(linked_dispatch_open input ctxt s0 k lower D U P Sites
(creation_launch_steps input ctxt s0 k lower D U P Sites Warm Creations)
(call_launch_steps input ctxt s0 k lower D U P Sites Targets)).
Qed.
End Qz3f0a.

Module Qz3f0b.
(* The next head of a frame loop still has a chain of frames, at the earliest clock of the induction. *)
Import ffi.
Import Base.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz2508.
Import Qz207d Qz1f3e Qz206a Qz2008 Qz1959 Qz2e65 Qzcb8 Qz1fbc Qz2e7d Qz2ebe Qz2e82 Qz2ec8 Qz2ec5 Qz2ec9 Qz2ecb Qz2ecd Qz2ebd Qz2e6f Qz2ebb Qz2e6e Qz1f0 Qz1aac Qz12bc Qz2d79 Qz2d0f Qz1be2 Qz1454 Qz8ad Qz19fb Qz1f1 Qz1ecd Qz1fcd Qz1f7 Qz60b Qz2d78 Qz2d05 Qz2dfe Qz1fc3 Qz1ff3 Qz208 Qz2e92 Qz2e93 Qz2e98 Qz2e9a Qz2eb3 Qz2ed2 Qz2ed4 Qz2ed5 Qz207f.
Import Qzfc Qz2ed6 Qz2500 Qz2503 Qz2ef3 Qz2f2e.
Import Qz2421 Qz2f37 Qz2f3a Qz2507.


Import Qz2f3e.
Import Qz236e Qz2a31 Qz2f4e Qz1893 Qz188f Qzf2 Qz132e Qzdbc Qz2c4 Qz4eb Qze91 Qz49e Qze43 Qz1b62.
Import Qz2f4f Qz2a0c.
Import Qz2eff Qz2efb Qz2efc Qz2efe.
Import BBCall Qz2075 Qz2078 Qz2a12 Qz28f0 Qz2f9e Qz2f50 Qz206b Qz188a Qz1bef Qz2ef2 Qz71b Qz2f4d Qz2f4c Qz1fc6.
Import Qz2edc Qz2ee3 Qz2ee0 Qz2ef0 Qz2ed7 Qz2ee4 Qz2ee5.
Import Qz2ee8 Qz2eea Qz2ee7 Qzf3 Qz5f7.
Import Qz2eed.
Import Qz2ee1 Qz23f9 Qz2eee Qz2eef Qz2ec0.
Import Qz207e Qzd7b Qz3027 Qz1cfb.
Import Qz3034 Qzf19.
Import Qz302a Qz3035.

Import BBCopy Qz31b Qz1310 Qz189a Qz2fff.
Import Qz3029.
Import Qz133c Qz207c Qz208f Qz1f4d Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz3d1 Qzf46 Qzf Qz1da Qz46f Qz248f Qz10 Qz15af Qz2ffe Qz234c Qz2f7a Qz3165 Qz3168 Qz2fa5 Qz2fb9 Qz2faa Qz2fac Qz2f7e Qzc Qz12c1 Qz2e95.
Import Qz3036 Qz3169 Qz3af6 Qz3afe Qz3afd Qz3aff.
Import Qz2ef1 Qz2f46 Qz3028 Qz3b02.
Import Qz2ee Qz3c9 Qz3c8 Qz2c2 Qz18a1 Qz18ac Qz3db Qze63.

Import Qz23e8 Qz2521 Qz2520.
Import Qz2528 Qz2a59 Qz26bb.
Import Qz2458 Qz24c5 Qz2a57 Qz2a58 Qz1f3a Qz60f Qz3de Qz1ec9.
Import Qzbcc Qzab2 Qzc14 Qz1268 Qz3ab Qz1269.
Import Qz3ae Qz2db Qz7c1 Qz3b7 Qz1b33 Qz1b30 Qz18b4 Qz1011 Qz101e Qz50 Qz8c Qz1b3e Qz40 Qz100d.
Import Qz3b12 Qz3b13 Qz16a Qz3bc Qz1c92 Qz1bc1 Qzff5 Qz17b Qz122a Qz4f5 Qz1b35.

Import Qzfbb.
Import Qz1018.



Import Qz21b8 Qz21b6 Qz12a0 Qz6ad Qz1ebf Qz170f Qz1828.
Import Qz23e4 Qz23e5.
Import Qz21fc Qz21fe Qz2b5 Qz1c51 Qz1350 Qzddd.

Import Qz23ea Qz23eb Qz1956 Qz2f2 Qz319 Qz455 Qz8eb Qzad2 Qz4f.
Import Qz2373 Qz26ad Qz23e6 Qz23e9 Qz2680 Qze68 Qz150a Qz172f Qz123e Qz60d Qz479.
Import Qz26ba Qz2617 Qz2618.
Import Qz23e7 Qz23ec.
Import Qz21b1 Qz17c Qz1218 Qz172e Qz1376 Qz1971 Qz197b Qz197a Qze89 Qz136c Qz616 Qz18bd Qz195e Qz3dc Qz197f Qz1b5b Qz8b3.
Import Qz2c8 Qze1 Qz318 Qz1adb Qz61c Qz1010.
Import Qz1adc Qz1f07 Qz1f04.
Import Qz3039 Qz1955 Qz134e Qz2a56 Qz1f47 Qz12a1 Qz3b16 Qz3b15.
Import Qz3e4.
Import Qz3b07 Qz3d12 Qz3d16.
Import Qz1fe6 Qz18b3 Qz159.
Import Qz2437 Qz2451 Qzd54 Qz2c5 Qz24f7 Qz250d Qz250f Qz1c2a Qz4a Qzde Qz2f4a Qzf5e Qz11c8 Qz300c Qz300d Qz30d9 Qz3182 Qz2f4b Qz30ba Qz2efd Qz308e Qz30b5 Qze8a.
Import Qz32d6 Qz182f.
Import Qz2376 Qz229a Qz242a Qz2351 Qz269e Qz21c0 Qz1 Qz1c1f Qz2eb6 Qz2ee9 Qz2eb4 Qz1c20 Qz1b4b Qz1aff Qz1bed Qz477 Qz1c2b Qz2f57 Qz3008 Qz300a Qz3481 Qz3483 Qz3000.
Import Qz22eb Qz8b7 Qzd4 Qz3 Qz450 Qz189f Qz16fc Qz44f Qz1a9 Qz480 Qz127b Qz23 Qzd52 Qz473 Qz1be1 Qz41a Qz24eb Qz24f3 Qz1bee Qz18 Qz1374 Qz1c4d Qz5d5 Qze93 Qz81 Qz54 Qz2f47 Qz2f45 Qz2f56 Qz3337 Qz3470 Qz1981 Qzf0d Qz5 Qz670 Qz1cf9 Qz1e Qz8f2 Qz2eb5 Qz129f Qz129d Qz8c5 Qz63.
Import Qz300e Qz3026 Qz3023 Qz301f Qz3480 Qz3484 Qz220e.
Import Qze50 Qz2ac Qz186f.
Import Qz8b1 Qz86c Qz2a5a Qz2527 Qz2517 Qz12ab Qz2ef7 Qz3162 Qze3 Qz8b8 Qz55 Qz1862 Qz31e.


Import Qz3161.
Import Qz2517 Qz1623 Qz3159 Qz315a Qz3164 Qz1061 Qz2fff Qz2f69.
Import Qz2f7d Qz347a Qz347d.

Import Qz220e Qz3024 Qz670.


Import Qz1c1a Qz2f67.


Import Qz318b Qz318c Qz318d.

Import Qz21bc Qz2377 Qz1197 Qz12fd Qz24f0 Qz2e77 Qz2e99 Qz2ea6 Qz3170 Qz316f Qz3186 Qz3167 Qz207b.
Import Qz15af Qz3173 Qz3187.

Import Qzf64 Qz2374 Qz2240 Qz21c1 Qzfc Qz316e.
Import Qz30cc.
Import Qz2373 Qz2450 Qz298a Qz2458 Qz2452 Qz24c5 Qz2a58 Qz23e6 Qz182f Qz1f3a Qz1218 Qz150a Qz44f Qzd52 Qz1ec9 Qz3025 Qz30ba Qz317c Qz317d Qz317e Qz317f Qz308e Qz30b5 Qz12ab Qz1c7.

Import Qz3189.

Import Qz308b.


Import Qz1c6 Qz223b Qz1f3c Qz2e9 Qz1b56 Qzd7f Qz1b26 Qz1c1b Qz1bec Qz1c29 Qz1bef Qze89 Qz2f2c Qz1b4c Qzf0.

Import Qz1b4d.
Import Qz2370 Qz2a03 Qz2a04 Qz236e Qz251e Qz2521 Qz2520 Qz2c0 Qz1893 Qz188f Qz172f Qze50 Qz18a0 Qz4e7 Qzdbc Qz4eb Qze91 Qz3d2 Qzf57 Qze87.
Import Qz21b6 Qz2a05 Qz463.
Import Qz2a0c Qz49e.
Import Qz132e Qz2a31 Qz2a2b Qz284d Qze93 Qze86.
Import Qz2ef5.
Import Qz2ef6.
Import Qz2a5a.
Import Qz27e2 Qz28e7 Qz188c Qz10 Qz248c Qz474 Qz1377 Qz165f Qz1c5c Qzc.
Import Qz1576.
Import Qz1372 Qz21b0 Qz21b1 Qz2b5 Qz2ee Qz3c9 Qz3c8 Qz1376 Qz197b Qz197a Qz136c Qz616 Qz1be9 Qz197f Qz4ac Qz1894 Qz60c Qz18a1 Qz3db Qze63 Qz173.

Import Qz2da.
Import Qz42.
Import Qz197 Qz2f0.
Import Qz2f1 Qz2f2 Qz17b.
Import Qz31b Qz3ac Qz333 Qz31c Qz332.
Import Qz2ef.
Import Qz1210 Qz1212 Qz318 Qz3ad Qz319 Qz3ae Qz2db Qz5be Qz7c1 Qze1.
Import Qzf4d Qz148 Qz1b3.
Import Qz1273 Qz135f Qz6c0 Qz8c.
Import Qz172e.
Import Qz86c Qz2f7c Qz21b2 Qz1973 Qz1240 Qz18ac.
Import Qz12d2 Qz2f40 Qz1d07 Qz1895.
Import Qzf0c Qzf6f Qz2e96 Qz2e76 Qz2c8 Qz206d Qz24ee Qz1f22 Qz872 Qz31e Qz479 Qz1cc Qze97 Qzf73 Qz2072 Qz1345 Qz2f26.
Import Qz3ab Qz4f.
Import Qz1899 Qz3470 Qz3475 Qz32cb Qz2f84 Qz1c58 Qz159.
Import Qz1bee Qz2f3b Qz1ef4 Qzf0d Qz2f85 Qz2f86 Qz2f7b Qz2ef7 Qz2e97 Qz186f Qz2c Qz12c1.
Import Qz3b07 Qz3d12 Qz3d16 Qz3d2b Qz3d2c.
Import Qz30b8 Qz30b9 Qz30ce Qz30d9 Qz3184 Qz317b Qz3183 Qz317a Qz3177 Qz8b7 Qzc08 Qz11c8 Qz8f2 Qz3d13 Qz3d2a.
Import Qz318e Qz318a Qz26bb Qz2353 Qz3d1 Qz318f.
Import Qz3ca.
Import Qz1044.
Import Qz30c9.
Import Qz21bf Qz2a43 Qz235a Qz21c0 Qz1c20 Qz1b4b Qz1aff Qz1bed Qz477 Qz2ffd Qz3001 Qz68.
Import Qz28e9 Qz2228 Qz28f2 Qz1b44.
Import Qz2375 Qz2376 Qz1862 Qz22eb Qz2351 Qz1c1f Qz188a Qz189f Qz1a9 Qz480 Qz127b Qz12bc Qz473 Qz1c1d Qz24f3 Qze0 Qz1374 Qz55 Qz3008 Qz2f47 Qz2f45 Qz2ffe Qz1981 Qz2eb5 Qz229a Qz2437 Qz2451 Qzd54 Qz24f7 Qz250d Qz1c2a Qz16fc Qz4a Qz1c2b Qz24eb Qz2f4a Qz300c Qz300b Qz300d Qz300e Qz300a Qz3022 Qz2f4b Qz2efd Qz1cf9 Qze8a Qz129f Qz129d Qz8c5 Qz188e Qz222a Qz3023 Qz3026 Qz3020 Qz3009 Qz2f56 Qz242a Qz2eb6 Qz2ee9 Qz2f57 Qz301f Qz3afc Qz3afa.
Import Qz3 Qz5 Qz1 Qz18 Qz81 Qz54 Qzde Qz3de Qz1e Qz2ac Qz23 Qzf2 Qzd4 Qza1 Qz63 Qz2c2 Qze75 Qzf3 Qz7 Qze43 Qzf5e Qz2c5 Qze3 Qz3e4.
Import Qzf56 Qze5f Qz1b62 Qz2c4 Qz3ef4 Qz6f5 Qz5d5 Qz1ecd Qz3dc Qz6b4 Qz60f Qz8b1 Qz1f53 Qz17c.
Import Qz3d17 Qz3d2d Qzd7b Qz3000 Qz3035 Qz3af6 Qz3ef3 Qz3ef5 Qz3eff Qz3ef6 Qzd81.
Import Parameters SourceSemantics SourceAllocation.
Import Qz2406 Qz242e Qz243b Qz243f Qz2407 Qz2421 Qz2ed9 Qz2eda Qz2ed8.
Import Qz242a.
Import Qz2451 Qz2c5 Qz2f4a Qzf5e Qz300c Qz300b Qz300e Qz3022 Qz2f45 Qz2f4b Qz2ffe Qz2efd Qz1981 Qze8a.
Import Qz2f57 Qz3023.
Import Qz1665 Qze9a Qz185a.



Import Qz12fe.

Import Qz24a5.

Import Qz1282.
Import Qz2224 Qz1297 Qz1281.
Import Qz217f Qz2223 Qz1c4f.
Import Qz27bd Qz27be Qz22ec.
Import Qze1c Qzcdb Qz2296.
Import Qz27bf Qz2244 Qz24cc Qz27c3.

Import Qz24dd Qz27bb Qz12bf.
Import Qz2a49 Qz22f7.

Import Qze71 Qze6b Qz712 Qz51 Qz50 Qz1c19 Qz1c29 Qz48e Qze67 Qz498 Qz491 Qz1577.
Import Qze68 Qz1bec Qz1715 Qz1b27.
Import Qz1ac0 Qz2f41 Qz2f40.
Import Qz21be Qz252a Qz2500 Qz2eb9 Qz2ebd Qz1b44 Qz2e7a Qz2e7e.
Import Qz3010.
Import Qz2e66 Qz2e6b.

Import Qz2402 Qz300f Qz30dc Qz30dd Qz30de Qz30cf.
Import Qz1cfc Qz221d Qz1cfb.
Import Qz27ae.
Import Qz127f Qz2e6c Qz679 Qz149 Qzd3 Qze0c Qz12e5.

Import Qz1837 Qz1d0a Qz1787 Qzf7a Qzed5 Qz19a8 Qzf7c Qz1378 Qz1379 Qz11a9.
Import Qz6a8.



Import Qz957.
Import Qzaff Qzb00 Qzaea.
Import Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz628.
Import Qz877 Qz330 Qz88f Qz7.
Import Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7.
Import Qz8d4 Qz6a4 Qz6a6 Qz64a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz4fa Qz4ff.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2.
Import Qzc0b.
Import Qzd59 Qzcca Qzcb7 Qzd5a Qzd4f.
Import Qzc09 Qzd5b Qz5ad.
Import Qzd5c Qzd5e.
Import Qzd61 Qzd64.
Import Qze96.
Import Qzeb3 Qzeb2 Qz508.
Import Qzed3 Qzeef Qzef5.

Import Qz1344 Qzf21 Qzf45.
Import Qz3014 Qz3013 Qz3016 Qz3011 Qz27c1.
Import Qz220c Qz1f3a Qz1eaa Qz12a4 Qze38 Qz1eab Qzf83.
Import Qz1d04.
Import Qz225a Qz1eb3.
Import Qz225d.
Import Qz1e66 Qz1c4d Qz1c2f Qzdd3 Qz1eae.
Import Qz225c Qzdcd Qz129e Qz1834 Qz16de Qz129c.
Import Qz2262 Qz24ce Qz2430.
Import Qz2260 Qz1eaf Qz64f Qz1eb5 Qz152e.
Import Qz2261 Qz1e67 Qz129f Qz129d.
Import Qz220f Qz2258 Qz220a Qz24cd Qz24cf Qz2453 Qz2209 Qz225e Qz150a Qz1ec6 Qz123e Qz1ec3.
Import Qz9d.

Import Qz1e50 Qz1e51 Qz1d56 Qz6ad Qz876 Qz32a Qz10d5 Qz16e8 Qz1ead Qz31f Qz12a3.
Import Qz16e2.
Import Qz2254 Qz2431 Qz152b Qz1eb6.
Import Qz1c5b Qz2433 Qz22f6.
Import Qz1ebf Qz2434 Qz2424.
Import Qzef0 Qz1293 Qz184 Qzc0c.
Import Qz1299.
Import Qz240f Qz2412 Qz2417 Qz26ec Qz241b Qz2416 Qz185d Qz1c55 Qz2e67 Qz2ec1.
Import Qz3019.

Import Qz1e69.
Import Qz1eb8.
Import Qz2edf.
Import Qz2a6a.
Import Qz2cb5.
Import Qz3922.
Import Qz3288.
Import Qz2f31.
Import Qz297b.

Import Qz29aa.


Import Qz333e.
Import Qz30e0.
Import Qz26cb.
Import Qz3eed.
Import Qz2a61 Qz2449 Qzf3 Qz24f8 Qz250d.
Import Qz1c6 Qz1f0a Qz1c09 Qz1f0d Qz1c13 Qz2627 Qz184c Qz184f Qz1c32 Qz1839 Qz1569 Qz184e Qz1829 Qz889.
Import Qz182c Qz184b Qz1860 Qz1574 Qz1575.
Import Qz27c8.
Import Qz225f Qz225b Qz1eb4.
Import Qz3eec.
Import Qz23b8 Qz23b0 Qz23b2 Qz23b1 Qz2e87 Qz1322 Qz1c74 Qz3002.
Import Qz2a46 Qz165e Qz2e80 Qzf98 Qz1abc Qz1b1e.
Import Qz2e81 Qz2e86 Qze05 Qz24f9 Qz479.
Import Qz2246 Qz2a43 Qz2351 Qz21c0 Qz3000.

Import Qz21bf Qz2375 Qz235a Qz2389 Qz21c1 Qz2e8a Qz3c9 Qz1aff Qz1be1 Qz41a Qz1c1d Qz3170 Qz3179 Qz3178 Qz3004 Qz2eb5 Qz68.
Import Qz3003 Qz3005 Qz3006 Qz3007.
Import Qz284b Qz1fe8.
Import Qz236f Qz21b6 Qz236e Qz236c Qz220e Qz236d Qz2352 Qz236b Qz2b5 Qz172f Qz378 Qz12a0 Qz4e7 Qz2c4 Qz4eb Qz1b65 Qz49e Qze43 Qz3b9 Qz1b62 Qz1349 Qzddd.

Import Qz171a.
Import Qz458 Qz60f Qz318 Qz459 Qz2db Qz332 Qz44a Qz45c Qz453 Qze78 Qz454 Qz3dc Qze82 Qz12a6 Qz44d.

Import Qz142d Qz5f7 Qz1c70 Qze6f Qz2c2 Qz8b3 Qz3e3.
Import Qz18ac Qz1c71 Qz1bea Qz1240 Qze5f Qz173.
Import Qz18a4 Qze91 Qze86 Qzf2.

Import Qz32db.

Import Qz2504.


Import Qz32da Qz3076 Qz32b7 Qz1659.
Import Qz32dc Qz32e0 Qz32e3 Qz32a6 Qz2151 Qz2358 Qz251e Qz24c5 Qz26ba.
Import Qz2373 Qz23e6 Qz2528 Qz2521 Qz172e Qz8b8 Qz317c Qz3190 Qz317d Qz317e Qz30b5 Qz30ce.
Import Qz1cfe.
Import Qz32f3 Qz32f4 Qz32f5 Qz1b56.
Import Qz223b Qz26bb Qz2527 Qze50 Qz318e Qz1061 Qz2f69 Qz86c Qz1c7.
Import Qz2353.
Import Qz32f6 Qz32f8 Qz32f9 Qz188f Qz3ca.
Import Qz32d3 Qz32eb Qz32d1 Qz32ec Qz304c Qz1e6f Qz1631 Qzd62.
Import Qz3173.
Import Qz32e6 Qz32ba Qz32e9 Qz3172.
Import Qz21bc Qz235c Qz235d Qz2238 Qz2237 Qzf97 Qz2073 Qzf6f Qz2e74 Qzf94 Qz2e96 Qz2e76 Qz2e75 Qz188a Qz189f Qz2c8 Qz12fd Qz3d1 Qz480 Qz127b Qz2e97 Qz24f3 Qz24f0 Qz1bee Qz872 Qz1374 Qzf8b Qz2071 Qz1c63 Qz316f Qz3171 Qz316e Qz302d Qz3032 Qz1cc Qzf73 Qz2072 Qz207b Qz2070 Qz63.
Import Qzdbc Qz2520.
Import Qz32a7 Qz3de Qz3ef5 Qz3eff Qz3f01 Qz3f02 Qz3efa.
Import Qz2e6a Qz2ec3 Qz2e7d Qz3017 Qz301a.
Import Qz30d7 Qz30cc.
Import Qz23fa Qz2299 Qz23f9 Qz240c Qz2e7c Qz2e84 Qz2e6f Qz2e6d Qz2e6e Qzd7b Qz1c5a Qz8b1 Qz24eb Qz3d2 Qze1 Qz11c8 Qz30d8 Qz3018 Qz30d9 Qz30df Qz30d0 Qz2f8d Qz30ba Qz308e Qzbfc.
Import Qz927 Qz8e9 Qz1eed.
Import Qz2ef Qz238f Qz2437 Qz22eb Qzd54 Qz24f7 Qz24fa Qz2502 Qz2503 Qz2ec4 Qz12bc Qz1bef Qz1c2b Qz1f22 Qz300d Qz12ab.
Import Qz1862 Qz1005 Qze4b Qze49 Qz2505 Qz1197 Qz450 Qze89 Qz2e79 Qz630 Qz170f Qz1828 Qz1cf9 Qzdde Qze4a.
Import Qz2ebb Qz2efe Qz301b Qz301c Qz2f51 Qz2f52 Qz1483.
Import Qz229a Qz2e9 Qz10ff Qzd7f Qz1623 Qz1c1f Qz1c2c Qz2ee9 Qz1c2a Qz2508 Qz16fc Qzfc Qz1b26 Qz477 Qze0 Qz301d Qz301e Qz300a Qz2f44 Qz3015 Qz3012 Qz1b4c.
Import Qz3eea Qz3eee Qz3f03 Qz3f00.
Import Qz21de Qz2210 Qz2f2 Qz2ee Qz319 Qz473 Qz2c Qze93 Qz1576 Qz165f Qz1c5c.
Import Qz8d7 Qz44f Qz23 Qz1c50 Qz186f Qz185f Qz185e Qz5d5 Qz30cb Qz30d6 Qz30d4 Qz203d Qz12ad.
Import Qz137b.
Import Qz8c3 Qz2131 Qzef6 Qzf0c Qzf18 Qz16a Qz138a Qzf20 Qz67 Qz40 Qz12b1 Qz129a Qzf19 Qz6f5 Qz1530 Qz8f.
Import Qz27ad Qz1848.
Import Qz22ea Qzc06 Qzde Qz8c5 Qzdf2.
Import Qz4f5 Qz1c11 Qz6aa Qz3 Qz1385 Qzfbb Qz1388 Qz1c03 Qz1383 Qz1531 Qz11ff Qzdf7 Qz11fd Qz1024 Qz31e Qz55 Qze98 Qzeff Qzefe Qz11fb Qzf79 Qz1238 Qz1010 Qz6a5 Qzc3 Qzd60 Qz4f.
Import Qz182f.
Import Qz1b9 Qz10 Qzc.
Import Qz1ab1 Qz2171 Qz2172 Qz2176 Qz1682 Qz2170 Qz1736 Qz2090 Qz8b7 Qz46c Qz46d Qz17c Qz1 Qz1386 Qz1a9 Qz1b3 Qz1b4 Qz1b0 Qz152c Qz1aac Qz1aad Qzd52 Qzf46 Qzf Qz18 Qz1da Qz2ac Qz15af Qz81 Qz54 Qz30bc Qz234d Qz30bd Qz1726 Qze3 Qz5 Qzd2a Qz1e Qz8f2 Qz6ac Qzc49 Qz159 Qz1b71.
Import Qz30ca Qz30c9 Qzf0d Qze97 Qz4a Qzd4 Qzc08 Qz670 Qzd65 Qzd5d.
Import Qz24dc Qz27bc Qz28a1 Qz28ad Qz22ff Qz1345 Qz1857 Qz1850 Qzeed Qzebc Qz1321 Qzed2 Qze99 Qz30da Qz22f3 Qz8d5 Qzdef.

Import Qz22a8 Qz3ee2 Qzeed Qze99 Qz1c5c.
Import Qz2375 Qz1c1f Qz2eb6 Qz2508 Qz473 Qz477 Qz24ee Qz2f44 Qz2f40 Qz2eb5 Qz2ed2.

Import Qz229a Qz243d Qzf3 Qz250d Qz250e Qz1c2a Qz1c2b Qze89 Qz1d3 Qz12ab.
Import Qz1895 Qz250f Qz1345 Qz3ef5 Qz3eea Qz3f04 Qz3eff Qz3f00 Qz3f05 Qz3f01 Qz3f02 Qz3f06 Qz3efa.
Import Qz3c9 Qze63 Qz3c8 Qz3ee3.
Import Qz30f1 Qz30c9.

Import BBPc Qz1b42 Qz3100 Qz3061 Qz3114 Qz3116 Qz3119 Qz306b Qz311a Qz30e9 Qz313c Qz313d Qz313f.
Import Qz3156 Qz2489 Qz20b3 Qz24f3 Qz2fb9.
Import Qz3158 Qz316a Qz2ffe Qz308e Qz304b.
Import Qz3174.
Import Qz2f46 Qz3185 Qz3192 Qz12c1.

Import Qz30b8 Qz30b7.
Import Qz21bc Qz8b7 Qz189f Qz127b Qz2488 Qz3068 Qz313b Qz30bd.
Import Qz3394 Qz32cb Qz339a Qz1c58 Qz22fe Qz3045 Qz26ec Qzd65 Qzf21 Qzf26 Qz306a Qz303c Qz31db Qz3b08 Qz3b09 Qz3b0b Qz311f.
Import Qz2337.
Import Qz248c Qz2478 Qz24b5 Qz1377 Qz1981.
Import Qz2487 Qz24b8 Qz24bc Qz234d.
Import Qz22e7.
Import Qz24f6 Qz2f62.
Import Qz2f81.
Import Qz2f83.
Import Qz2f89.

Import Qz2f8c Qz2f8b Qz2f88 Qz2f87 Qz2e95 Qz207c.
Import Qz21e2 Qz2499.
Import Qz24b7 Qz182f Qz2ac.
Import Qz1f3b Qzf0d Qz55 Qz86c.
Import Qz2f01 Qz207e Qz206a BBCopy Qz1f4d Qz2f90 Qz450 Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1ff7 Qz1b0 Qz3d1 Qz8b1 Qz23 Qz189a Qz1bef Qzf46 Qzf Qz1da Qz1374 Qz1b65 Qz5d5 Qz5f7 Qz10 Qze1 Qz31e Qz81 Qz54 Qz2f9c Qz2f9d Qz234c Qz2460 Qz2f79 Qz2467 Qz2fa4 Qz2f7a Qz2fa3 Qz2fa5 Qz2fb0 Qz2fab Qz2fae Qz2faa Qz2fac Qz2fad Qz2fb2 Qz2fb5 Qze3 Qz1e Qzc Qz2f20 Qz63.
Import Qz2fb6 Qz2f80 Qz2f7e Qz2fb7 Qz2ef1 Qz1ef4 Qz2f8f Qz1e6f Qze97 Qzd52.
Import Qz24b1 Qz249b Qz22eb Qz2498 Qz2334 Qz2fb8 Qz2332 Qz246a Qz2f15 Qz2f0c Qz133c Qz248f.
Import Qz2faf Qz2fa8 Qz2fb3 Qz2fb4 Qz208f Qz2090 Qz44f Qz2461 Qz8f2 Qz1afa Qz2e5 Qz1af9 Qz46f Qz2ef3 Qz3b9 Qz3ca Qz188f Qz1893 Qz189e Qz60b Qz46c Qz464 Qzf3d Qz46e Qz2e4 Qz46d.
Import Qz2c9 Qzc14 Qz1727 Qz2c7 Qzec Qz1c Qzf2 Qzf50 Qzf42 Qz1b6d.
Import Qz15af.
Import Qz2464.
Import Qz20c4.
Import Qz1af.

Import Qz46b.

Import Qz17c.
Import Qz895.
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Import Qz95a Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f.
Import Qz67 Qz40.
Import Qz1042 Qz568.
Import Qz103f Qz1c6.
Import Qz3b06 Qz1350 Qz134e Qz134f Qz1044 Qz1043 Qz710 Qz1373 Qz378 Qz37f8 Qz333.
Import Qz3b07 Qz3aca Qz248b Qz1f4a Qz670 Qz3b0e Qz3b0f Qz3d2 Qzde Qz3802 Qz6f5.
Import Qz2db.
Import Qz319.
Import Qz318.
Import Qz7c1.
Import Qz5be.

Import Qze99 Qzc06 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qz6a5 Qz184 Qzc09 Qz107e.
Import Qz3b06 Qz3b07 Qz3b10 Qz3b11 Qz1376 Qz188c Qz1375 Qz134e Qz6ba Qz188f.
Import Qz156b Qzed2 Qz1432.
Import Qz1828.
Import Qz1f4a.
Import Qzf0d.
Import Qz2489.
Import Qz20ab Qz241d Qz182f Qz1f47 Qzd7b Qz1b67 Qz2488 Qz1981 Qz1377.
Import Qz1c09 Qz1f38 Qz21ab Qz1d10 Qz44f Qz184e Qzd52 Qz3115 Qz303a Qz20b4 Qz1682 Qz20b0 Qz20f8 Qz1c13 Qz1321 Qz20ad.

Import Qz3039 Qz30b6 Qzd62 Qzd5e Qzd5d Qz1f0a.
Import Qz3b15 Qz3b14 Qz3b16 Qz3b0a.

Import Qz1b29.
Import Qz3b17 Qz311f Qz136c Qz30b7 Qz1893.
Import Qz3b18 Qz3b19 Qz3b0b Qz311a Qz3116 Qz21bc Qz306a.
Import Qz3b1a Qz3b1b Qz24bb Qz24ba Qz248b Qz1b08 Qz2228 Qz30e8 Qz11ce Qz1aff Qz208f.
Import Qz1369 Qz136f.
Import Qz1899.
Import Qz1ef9.
Import Qzf19.


Import Qz3b1c Qz3b1d Qz2fa3 Qz2f9c Qz2f9d Qz1303 Qz1b1e Qz1ac2 Qz1b1c Qz1bb6 Qz2f9a BBPc.
Import Qz133c Qz207d Qz207e BBCopy Qz1f4d Qz2499 Qz21e5 Qz21e4 Qz189e Qz1a9 Qz1b9 Qz1b3 Qzde Qz1b0 Qz8c Qz23 Qz31b Qz189a Qz2f07 Qz2f15 Qz24e7 Qz24b6 Qz2f09 Qz21e3 Qz232f Qz1ef3 Qzf46 Qz18 Qz46f Qz2ac Qz10 Qz2f7a Qz2f02 Qz1fc6 Qzc Qz2332 Qz2f0a Qz2f0b Qz63.
Import Qz2f01 Qz2fa1 Qz21e2 Qz2f8f Qz2fa2 Qzd4 Qz1bef.
Import Qzd65 Qz22e9 Qz20b3 Qz26ec Qz8b7 Qz1e6f Qz114a Qz188a Qz189f Qz1b4 Qz3d1 Qz8b1 Qz127b Qzf Qz1da Qz1374 Qz1b65 Qz5d5 Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz31db Qz2c04 Qz346d Qz346e Qz3076 Qz234e Qz3061 Qz234d Qz24bc Qz248c Qz306b Qz3068 Qz2faa Qz2fac Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz159 Qz2e95 Qz22e7 Qz4f.
Import Qz3574 Qz22f1 Qz24b7 Qz1f51 Qz20ae Qz18c6 Qz2487 Qz2faf Qz2fb3 Qz2fa8 Qze97 Qz3ed6 Qz3ed7 Qz3ed8 Qz3ed9.
Import Qz2f92.
Import Qz24b3 Qz2ff9 Qz2f76 Qz308b Qz30ae Qz30b1 Qz30b3 Qz30eb Qz30a9.
Import Qz3ec7 Qz3aca Qz3eda Qz3edb.
Import Qzf0c Qz1345 Qz27ae Qz22eb Qz2090 Qz20c4 Qz3067 Qz248f Qz1aac Qz2fa5 Qz2fb5.

Import Qz3edc Qz3edd Qz3ede Qz3edf Qz3ee0.
Import Qzdf7.
Import Qz1cf9.
Import Qz3394 Qz32cb Qz339a Qz1c58 Qz24b5 Qz22fe Qz3045 Qzf21 Qzf26 Qz303c Qz3b08 Qz3b09.
Import Qz3b17 Qz3b0c.
Import Qz3b18 Qz311a Qz31db Qz3116 Qz26ec.
Import Qz3b0d.
Import Qz133c Qz22eb Qz182f Qzd7b Qz3184 Qz2f45 Qz1981 Qz1cfb Qz2eb5.
Import Qz207c Qz21ab Qz1a9 Qz1b3 Qz1b0 Qz127b Qz1310 Qz248f Qz5d5 Qzf19 Qz3173 Qz22f1 Qz30ba Qz2fb9 Qz30bd Qz12c1 Qz2e95 Qz63.
Import Qz123d.
Import Qz3d11.
Import Qz1954.
Import Qz23ec Qz26ab Qz2f2 Qz450 Qz44f Qz319 Qz455 Qz616 Qz1956.
Import Qz2373 Qz21fc Qz21fe Qz26ba Qz23e7 Qz23e6 Qz23e9 Qze68 Qz3 Qz17c Qz1218 Qz150a Qz172e Qz172f Qz23 Qz473 Qz18 Qz2ac Qz123e Qz18bd Qz60d Qz3dc Qz197f Qze1 Qz31e Qz81 Qz479 Qz55 Qz30b5 Qz1b5b Qze3 Qz12ab Qz1e Qz8b3.
Import Qzd65 Qz1c09 Qz262a Qz20f7 Qz2151 Qz8b7 Qz1386 Qzd52 Qz1ba Qz1c74 Qz1321 Qz1390 Qz1432 Qze99 Qzf0d Qz670 Qz159 Qz4f.
Import Qz3b07 Qz30ce Qz30b9.
Import Qz306b Qz3068 Qz306a.
Import Qzf64 Qz21bc Qz2233 Qz21b0 Qz205d Qz1893 Qz188f Qz189f Qz1f4a Qz4a Qzde Qz3d1 Qz8b1 Qz1bef Qz1374 Qz136c Qz1b65 Qz188c Qz54 Qz248b Qz24bc Qz248c Qz2488 Qz5 Qz3b9 Qz3ca Qz1375.
Import Qz3b1a Qz3aca Qz3d12 Qz3d13 Qz3157 Qz3038 Qz2ef3 Qz2489 Qz30b7.
Import Qz3476 Qz3b15 Qz3b19 Qz3d14 Qz3d15 Qz3193 Qz3158 Qz316a Qz30b8 Qz308e Qz2ffd Qz2ffe Qz1fe6 Qz18b3.

Import Qz3b1d Qz3b0c Qz3b15 Qz375d Qz3b03 Qz3d01 Qz3d0d Qz3d18 Qz3d05 Qz3d19.
Import Qz22e9 Qz207c Qz223b Qz208f Qz22eb Qz1f4d Qz8b7 Qz3 Qz1e6f Qz1cea Qz114a Qz450 Qz188a Qz1a9 Qz1b3 Qz1b4 Qzde Qz3d1 Qz8b1 Qz480 Qz127b Qz23 Qz15aa Qzf Qz18 Qz1da Qz1374 Qz46f Qz248f Qz5d5 Qz10 Qz15af Qze93 Qz81 Qz54 Qz55 Qz2c04 Qz3395 Qz347e Qz3477 Qz3076 Qz234e Qz3061 Qz234d Qz2f7a Qz2fa5 Qz31b3 Qz2faa Qz2fac Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qz2f7e Qz12ab Qz1e Qzc Qz3b9 Qz8f2 Qz159 Qz2e95 Qz22e7 Qz63 Qz4f.
Import Qz347f Qz3485 Qz2ef1 Qz207e Qz2f45 Qz1cfb Qzd4 Qz16fc Qz2eb5 Qzd7b.
Import Qz3476 Qz32cb Qz1c58 Qz3574 Qz24f3 Qz1981 Qz2489 Qz189f Qz1aff Qz3b00 Qz4a Qz3000 Qz2234 Qz1893 Qz188f Qz1890 Qz3d2 Qzd52 Qz44f Qzc08 Qzf0d Qz12c1 Qz2f01 Qz3ed6 Qz3ed7.
Import Qze97.
Import Qz129f.
Import Qz8c5.
Import Qz129d.
Import Qz2f4c Qz2f4d Qz2f50 Qz2f46 Qz3ec7 Qz3aca Qz3b18 Qz3f00 Qz3f07 Qz3f04 Qz3f08 Qz3efb Qz3ee3 Qz3ef2 Qz3eda Qz3edc Qz3ee1 Qz3af6.
Import Qzf0c.
Import Qz1345.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import alignment.
Import list.
Import words alignment.
Import panSem.
Import pan_commonProps.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Qz473 Qze93 Qz474 Qz47f Qz188f Qz2b5 Qzf2 Qz480 Qz27e2 Qz3ee3 Qz3aca Qz3ca Qz3eda Qz3ee1 Qz3ef2 Qz3efd.
Import Qz3edc Qz3f09 Qz3efe Qz3ed2.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A frame linked to the running one extends the chain, when the dispatch keeps the observed links. *)
Lemma opened_chain (x a u y:S) root stack ev rec tail child cr kind m:
current_chain x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
state_frame a=state_frame x ->state_frame y=state_frame u ->observed_equal a u ev rec ->
active_child u child ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord cr) ->kind<>n2w 0 ->frame_link u cr ev rec kind m ->
current_chain y child cr((ev,rec)::tail).
Proof.
intros C N Fa Fy Obs Act Cur NZ Link.
pose proof(f_equal(@memory _ _)Fa:memory a=memory x)as Ma.
pose proof(f_equal(@memory _ _)Fy:memory y=memory u)as My.
pose proof(f_equal(@globals _ _)Fy:globals y=globals u)as Gy.
assert(O:observed_equal x y ev rec)by(intros p W;rewrite My,(Obs p W);exact(f_equal(fun m=>m p)Ma)).
pose proof(transport_spill_links x y ev rec _ _ (proj2(proj2 C)) (proj1(nested_link_cells _ _ _ _ _ N)) O)as Sp.
split;[rewrite Gy;exact Act|split;[rewrite Gy;exact Cur|]].
refine(spill_child y child cr ev rec kind m _ NZ _ Sp).
unfold frame_link,gas_cell in Link|-*;rewrite My;exact Link.
Qed.

(* The active frame of the next head ends a chain of frames: the old chain, or the old chain below a new child. *)
Theorem chained_dispatch_holds input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
payment_light_sites start(lower+1) ->selected_transfer_targets start(lower+1) ->
bb_aw_head start(lower+1+1) ->all_creation103 start(lower+1) ->
chained_dispatch start lower.
Proof.
intros D start U P Sites Paid AWH Src head x y j bs pl rows n bo arr tx log buf msg fence first floor owns Live
At Past On Run Next Cut W Clean Head Lx Store Meter Frames Bound Geo Front Query Region Rx Ry.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof Head as((Bank & KeyStack) & (Full & Old & Owned & Order) & (TargetStack & _) & Journal).
pose proof Bank as(ev & rec & tail & root & stack & L & Nest & Spill & _ & _ & Buf & _).
pose proof(proj1 L)as(E & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(Qz2e5.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w Guard NZ Cl))as LocalBody.
destruct(frame_iteration_split _ _ _ (proj1 Mi) Run W)as[Finish|(pc & u & op & cost & Pc & Fetch & Body & _ & Frame & _)];[contradiction|].
pose proof(reached_iteration_dispatch _ head(dec_clock x)y j pc(proj1 Mi)LocalBody Run W Clean Pc)as Here.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(End:y=leave_dispatch(dec_clock x)u pc).
{ destruct(normal_iteration_output (dec_clock x)y(proj1 Mi) Run)as[(mid & fin & Sel & Done & Fm & FinRun & ->)|(q & v & Q & Ev & Y)].
- exfalso;apply Clean.
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';exact(conj Sel(conj Done(conj Fm(conj FinRun(conj J'(conj eq_refl(or_introl eq_refl))))))).
- rewrite Pc in Q;injection Q as <-;fold a in Ev;rewrite Body in Ev;injection Ev as <-;exact Y. }
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Tx:lower+1<=clock x)by lia.
assert(Entry:state_frame a=state_frame x)by reflexivity.
pose proof(f_equal(@state_frame _)End:state_frame y=state_frame u)as Fy.
destruct(classic(List.In(w2n op)launch_bytes /\~priced_stack_at a op))as[(I & No)|Quiet].
2:{ assert(Priced:List.In(w2n op)launch_bytes ->priced_stack_at a op)
by(intro I;destruct(classic(priced_stack_at a op))as[Yes|No];[exact Yes|exfalso;exact(Quiet(conj I No))]).
assert(Tu:w2n op=85 ->runtime_message_tables u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(intros _;exact(runtime_msg_state_frame y u _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Fy)Ry)).
destruct(quiet_dispatch_links input ctxt s0 k head(lower+1)bs pl rows n bo arr tx log buf msg fence first floor owns Live D At U P Bound Geo Front Query Sites
x y j Past On Run Next Cut ltac:(lia) W Meter Lx Rx Head Store pc u op ev rec tail Clean Pc Here Fetch Body End Tu Chain Priced)as(Q & _).
exists ev,rec,tail;exact(proj1(observed_chain x a u y ev rec tail root stack Chain Nest eq_refl Fy Q)). }
pose proof(reached_trans _ _ _ _ _ _ At Here)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(Journal Past Lx a eq_refl)as(Runtime & _ & Before & After & ActWarm & Core & Ct & (Jname & Jcap)).
destruct(proj2 Full ev rec tail Chain)as((l & X) & _).
pose proof(xinv_data x a root stack ev rec tail l Nest (f_equal(@memory_globals _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
assert(Ba:placed_frame_buffer a ev)by exact Buf.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Arena:guest_arenas a)by exact(consumer_arenas start x frame_loop (lower+1) M(declaration_base _ _ _ D)U P eq_refl Visit Tx).
pose proof(proj1 Xa)as Ex.
assert(Cu:lower+1<=clock u)by(rewrite End in Cut;exact Cut).
assert(Kinds:(w2n op=240 \/w2n op=245) \/(w2n op=241 \/w2n op=242) \/(w2n op=244 \/w2n op=250))
by(unfold launch_bytes in I;cbn [List.In] in I;clear -I;intuition).
destruct Kinds as[Kind|Two].
- assert(Writer:List.In(w2n op)packet_writers)by(destruct Kind as[K|K];rewrite K;vm_compute;tauto).
pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
pose proof(creation_facts_later input ctxt s0 k(lower+1)D U P AWH Src head x y j At Past On Run Next Cut
Bank W pc u op AS Clean N1 N2(fun B=>Skip(proj1 B))NK Pc Site Body End Fetch Kind Arena ev rec Ex Fr Gap Ba)as Ready.
destruct(creation_started input ctxt s0 k(lower+1)a u op ev rec D U P Site Body Cu Fetch Kind Arena Ex Fr Gap Ba Ready)
as[Same|(Obs & child & cr & m & Act & Cc & _ & Lk)].
+ exists ev,rec,tail;exact(proj1(observed_chain x a u y ev rec tail root stack Chain Nest eq_refl Fy Same)).
+ exists child,cr,((ev,rec)::tail).
refine(opened_chain x a u y root stack ev rec tail child cr(n2w 2)m Chain Nest eq_refl Fy Obs Act Cc _ Lk).
intro Bad;discriminate Bad.
- pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core)as Handles.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first D Site Handles)as Lay.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a(dec_clock x)eq_refl ActWarm) Ex)as(_ & Links & W1 & W2).
assert(Lo:scratchStart<=w2n rec)by(destruct(executing_scratch_ptr a ev rec Ex)as(sp & _ & A1 & A2);lia).
assert(Fn:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by exact Fetch.
assert(Bodies:forall h t r,reached frame_dispatch_call a(function_body(opcode_decl(w2n op)))h ->state_frame h=state_frame a ->
evaluate(function_body(opcode_decl(w2n op)),h)=(r,t) ->finish_or_error r ->call_result a t ev rec msg r).
{ destruct Two as[Op|Op].
- assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain KeyStack Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rx
(target_from_stack head bs msg x ev rec tail TargetStack Chain Missing)). }
refine(paid_call_result root stack tail l input ctxt s0 k (lower+1) a u (w2n op) ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Site Body Cu Op Nest Xa Ba Arena Runtime Lay Links W1 W2 (readable_target_frame bs tx msg fence first x a ev Entry Target) Jname _).
intros h AtH En pre Prefix Time.
assert(Writer:List.In(w2n op)packet_writers)by(destruct Op as[-> | ->];cbn;tauto).
pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u op AS Clean N1 N2
(fun B=>Skip (proj1 B)) NK Pc Site Body End Fetch Op ev rec Ex Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & _ & _ & _ & Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Ba Arena h pre AtH En Prefix Time))).
- exact(quiet_call_result root stack tail l input ctxt s0 k (lower+1) a u (w2n op) ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Site Body Cu Op Fn Nest Xa Ba Arena Runtime Lay Links W1 W2). }
assert(Act:activation_opcode(w2n op)=true)by(destruct Two as[[-> | ->]|[-> | ->]];reflexivity).
destruct(opened_dispatch frame_dispatch_call a a u ev rec(w2n op)(activation_name(w2n op))(function_body(opcode_decl(w2n op)))
(fun z=>call_kept a z ev rec msg)(fun z=>child_opened z ev rec msg)
(activation_route(w2n op)I)(proj2(opcode_installed(w2n op)Act))
(fun s t Dm Bm Keep=>kept_caught a s t ev rec msg Fr Gap Lo Dm Bm Keep)
(fun s t F=>child_opened_frame s t ev rec msg F)
(reached_root _ _)Fn Ma Fr Gap Bodies Body)as((_ & Obs & _) & [(Ac & Cc)|(child & cr & kind & m & Ac & Cc & Kz & Lk & _)]).
+ exists ev,rec,tail.
pose proof(f_equal(@globals _ _)Fy:globals y=globals u)as Gy.
assert(O:observed_equal x y ev rec)by(intros p Wp;rewrite(f_equal(@memory _ _)Fy:memory y=memory u);exact(Obs p Wp)).
split;[rewrite Gy;exact Ac|split;[rewrite Gy;exact Cc|]].
exact(transport_spill_links x y ev rec _ _ (proj2(proj2 Chain)) (proj1(nested_link_cells _ _ _ _ _ Nest)) O).
+ exists child,cr,((ev,rec)::tail).
exact(opened_chain x a u y root stack ev rec tail child cr kind m Chain Nest eq_refl Fy Obs Ac Cc Kz Lk).
Qed.
End Qz3f0b.

Module Qz3f0c.
(* The message of a launch when its preparation begins: on the ordinary route of a transaction its recipient lies
   below the block record and its authorizations can be scanned; on the creation route its address is a key of its own. *)
Import Qz5 Qz3 Qz81 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173.
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import Qz3b5 Qze6 Qzf7.
Import Qz3b7 Qz32b Qz3b6 Qz31b.
Import Lia.
Import Qz771.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qz1c2.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qz3b7.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qzd75 Qz3b1.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze17 Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz8b1.
Import Qze59.
Import Qz1988 Qz198b Qz12c1 Qz127b.
Import Qz13c1 Qz1987 Qz18a3 Qze6f Qzd0b Qz60f.
Import Qz198a.
Import Qz13cd.
Import Qze5a.
Import Qz198c.
Import Qz18a2 Qze93.
Import Qz198d Qz12d2.
Import Qz198e.
Import Qzde Qz301.
Import Qzdff.

Import Qzdc9 Qze06.

Import Qze5c Qze5d Qze5b Qz321 Qzd7f Qzabc Qzd78 Qze64.
Import Qzf0b.
Import Qzf43 Qz198f Qzf02 Qz2c2 Qz3de.
Import Qz1990 Qz12d5.
Import Qz1991 Qzfb0.
Import Qz172d.
Import extra.
Import option.
Import Qzc Qz10 Qz11 Qz1d2 Qze7.
Import Qz378 Qz17a Qz17b.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qz8b7 Qz4a2 Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1 Qzd61 Qz158.
Import Qz19a2.
Import Qz1010 Qz51 Qz328 Qz8b0 Qz150f Qz50.
Import asm.
Import list.
Import alist.
Import Qzc0d Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qzf69 Qz1d3.
Import Qz19a5 Qze96.
Import Qzebc Qzeed Qzef0 Qz11ab Qz16fc Qz19a6.
Import Qz1857 Qz19a7 Qz19ab.

Import Qz19ac.
Import Qz1764.
Import Qz776 Qz8ae.
Import Qz19ad.
Import Qz1426.
Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz2ea.
Import Qz3b6.
Import Qz42 Qz3b9 Qz68 Qz3ba Qz9f Qz3bc Qz4a0 Qz9d Qz2e8.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz74 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Import Qzacc.
Import Qzacd Qz677 Qz631.
Import Qzace.

Import Qz1732 Qz8ad Qz6f8.
Import Qz1733.

Import Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e.
Import Qz380.
Import Qz381 Qz2e0.
Import Qzdf Qz3af.
Import Qz3b0 Qz56.
Import Qz320 Qzc3.
Import Qz3b2 Qzf0.
Import Qz894.
Import Qz771 Qz89b Qz897 Qz3da Qz49e Qz896 Qz3dc.
Import Qz2c4.
Import Qz6f5 Qzdbc Qzd7b.
Import Qze13.
Import Qz14a.
Import Qz1c7 Qz2c9.
Import Qzf54 Qze14.

Import Qzf6.
Import Qz19ae.
Import Qzd76.
Import Qz5c Qz2b.
Import Qz194 Qz80 Qzc7.
Import Qz4a7.
Import Qz8da Qz8bc.
Import Qz8cf Qz8e0 Qz770.
Import Qzdfd Qz8dc Qzdc4 Qzdc5.
Import Qzac9 Qz8e5.
Import Qzdc3.
Import Qzf0c Qz89a.

Import Qzcc4.
Import Qzbfd Qzcbc.
Import Qzaa1 Qzccb.
Import Qz895.
Import Qzccf Qzccc.
Import Qz19af Qzce5 Qzcec Qz19b0 Qz19b1 Qz19b2 Qzcdf.
Import Qzc84 Qz625.
Import Qzcc7 Qzcc6 Qz5bd Qzc74.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzce7.
Import Qz19b3.
Import Qz19b4.
Import Qze15.
Import Qz4fd Qz1c Qz9a.
Import Qz891 Qz893 Qz892.
Import Qz62d Qz602 Qz630.
Import Qz5f9.
Import ffi.
Import Qz323.
Import Qzd77 Qzdf9.
Import Qzdfa.
Import Qz8c6 Qz8c7 Qz8c9 Qz8ca.
Import Qz66f.
Import Qza9d.
Import Qza9e.
Import Qzaa0.
Import Qz8d8 Qz8d6.
Import Qzab8 Qz8ce.
Import Qzaca Qzacb Qz785.
Import Qz4f8 Qz7ce Qz170 Qzab7.
Import Qz61c Qz5ba.
Import Qzad1.
Import Qzccd Qzcbb.
Import Qzdea.
Import Qz97b.
Import Qz87 Qz4e Qz2ef Qz334 Qz76.

Import Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f.
Import Qz365 Qz175.
Import Qz393.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz26 Qz398 Qz38b Qz30a.
Import Qz399 Qz79.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz41a Qz44d Qz44b.
Import Qz2f0 Qz2f1.
Import Qz332 Qz2f2 Qz319.
Import Qz455 Qz454.
Import Qz31a Qz31c Qz31d.
Import Qz601 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608.
Import Qz609 Qz623.

Import Qz4f6 Qz197 Qz389.
Import Qz4f7 Qz19b Qz75 Qz90.
Import Qz199 Qz19d Qz37f.
Import Qz4fb Qz4fc Qz415.
Import Qz4fe.

Import Qzce0.
Import Qzcbf.
Import Qzce1.
Import Qz154 Qz629.
Import Qz62f.

Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz50e.
Import Qz5af Qz54b.
Import Qz64b Qz64c.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672.
Import Qz673 Qz153.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693.


Import Qz8c2.
Import Qzd5c.
Import Qzd63.
Import Qzdda Qzcee Qzd14 Qzd13.
Import Qzcba Qzcbd.
Import Qzcbe.

Import Qz31b Qz19b7 Qz176d.
Import words alignment.
Import Qzd65 Qz1c13 Qz20d6 Qz1f38 Qz8b7 Qzd4 Qz1edc Qzde9 Qz1393 Qz4ff Qz318 Qze50 Qzd52 Qz11ce Qz15c8 Qz11c8 Qz22f1 Qz3251 Qz3220 Qz3254 Qzde8 Qz670 Qzc08 Qz889 Qz8f2 Qzdeb Qzdec Qzddd Qz10e4 Qzd61 Qzc0d.
Import Qz1c09.
Import Qz5d5.
Import Qz5 Qz3 Qz81 Qz17c Qz1.
Import Qz1e Qz18.
Import Qze3 Qz4f9 Qz3b8 Qz159.
Import Qz2ac Qz23 Qz6a5.
Import Qz450 Qz44f Qz8eb.
Import Qz54.
Import Qzcca.
Import Qz8c5.
Import Qzd5d.
Import Qzd64.
Import Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7.
Import Qzddb Qzde6.
Import Qzdf1 Qz3b7.
Import finite_map alist.
Import panSem.
Import Qz5 Qz3 Qz81.
Import panProps.

Import Qzef.


Import Qz4f9.
Import Qzce0.

Import Qz8cc Qz8c7.
Import Qzd64 Qzcca Qzcbf Qza9f.
Import Qz8d7.
Import Qzddb.
Import Qzde4.
Import Qz679.
Import Qz8c4.
Import Qzde3 Qzcdb.
Import Qz19b7 Qz3253 Qz3255.
Import Qz19ba Qz1f0c Qz3242 Qz19b8 Qz3732.
Import Qz2c39 Qz2bf9 Qz3234 Qzd66 Qz1003 Qz1397.
Import Qz16b3 Qz1993 Qz26ba Qz3325.
Import Qz2fd0 Qz2fce Qze40.
Import Qz3733 Qz3ba Qz3b7 Qz3b8 Qzf7.
Import Qz35bd Qz35bf Qz1e2c Qz1d6e Qz1d1c Qz1d4f Qz1d4c Qzab0 Qz6a4 Qz19d2 Qz477 Qz149.
Import Qz1631 Qz44f.
Import Qz35be.
Import Qz1e1b Qzaa3.
Import Qz332b.
Import Qz1d30 Qz1e24.
Import Qz3316 Qz1e09.
Import Qz1e15 Qz3318 Qz873 Qz673.
Import Qz3319.
Import Qz331a.
Import Qz3311.
Import Qz331b Qze44 Qzd0e Qz4a.
Import Qz150a.
Import Qz3317 Qzaa2 Qzaaf Qzdc0 Qz3e4 Qz173 Qz17c.
Import Qz31e.
Import Qz3310 Qz618 Qz479.
Import Qze17 Qz621.
Import Qz331c Qz165b.
Import Qz330e.
Import Qz3305.
Import Qz330d.
Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qz1 Qze48 Qz450 Qzd62 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1dc1 Qz3b4 Qze3 Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Import Qz330b Qz3328 Qz3302 Qz3218.
Import Qz3304 Qz3329 Qz473 Qz3dc Qz332a Qz670 Qzde.
Import Qz3949 Qz1620 Qzf0d Qz31b Qz5d5 Qz1d2a Qz1e17.
Import Qz3627.
Import Qz1e20 Qze11 Qz1e18 Qz3938 Qze50.
Import Qz3936 Qz1d2f.
Import Qz3937 Qzd65 Qz8b7 Qz8f2.
Import Qz362a Qz1e6f.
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
Import Qz394c Qz394b Qz3938 Qz3627 Qz393a Qz35f3 Qz36d.

Import Qzd76 Qz3ba Qz3b7 Qz3b8 Qz89a Qz32b Qz2ea Qz8aa Qz19ae Qz896 Qz3733 Qz4a6.
Import Qz3aee Qz3aed Qz39f0 Qz39cd Qz39cf Qz3a39 Qz3a77 Qz1dc1 Qzdc6 Qze1 Qz44a Qz3b23.
Import Qz321 Qz328 Qz30a6 Qz2d78 Qz2d09 Qz1d30 Qz16af Qz2e04 Qz229a Qz2fa9 Qze97 Qzf0d Qz3d44 Qz3ec1.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The snapshot between the frame and its launch takes one tick. *)
Lemma child_snapshot_tick {F}(p x:state 64 F):code p=guest_table ->
reached process_child_tail p process_launch_tail x ->clock x+1<=clock p.
Proof.
intros Code X;destruct snapshot_origins as((D & P) & (D1 & P1) & _).
destruct(reached_incoming _ _ _ D P process_child_tail p x process_launch_tail Code eq_refl eq_refl X eq_refl)
as(q & z & At & Edge & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Edge)as T1.
apply before_start_exact in Mark;subst q.
destruct(reached_incoming _ _ _ D1 P1 process_child_tail p z snapshot_before_start Code eq_refl eq_refl At eq_refl)
as(q & v & R & Step & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
apply snapshot_bind_exact in Mark;subst q;pose proof(snapshot_tick _ _ Step)as Tick.
pose proof(path_clock_bound _ _ _ _ R);lia.
Qed.

(* The two bounds of the message area enter the table facts only through their inequalities. *)
Lemma runtime_same_bounds {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first bs' tx' fence' first' owns:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning s bs' tx' msg fence' first' owns ->
bs'=bs /\tx'=tx /\runtime_tables_owning s bs tx msg fence first owns.
Proof.
intros(h & _ & _ & _ & Ph & _ & _ & BT & TF & FM & MF & FH & Bs & Ts & _)
(h' & old & fresh & warm & Ph' & Al & Lim & BT' & _ & _ & _ & _ & Bs' & Ts' & Rest).
rewrite Bs in Bs';injection Bs' as <-;rewrite Ts in Ts';injection Ts' as <-.
split;[reflexivity|split;[reflexivity|]].
assert(h'=h)by(unfold heap_ptr_at in Ph,Ph';rewrite Ph in Ph';injection Ph' as E;exact(eq_sym E));subst h'.
exists h,old,fresh,warm.
exact(conj Ph(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts Rest)))))))))).
Qed.

Lemma same_child {F}(p:state 64 F) child child':opened_child_layout p child ->opened_child_layout p child' ->child'=child.
Proof. intros(_ & A & _)(_ & B & _);rewrite A in B;injection B as E;exact(eq_sym E). Qed.

Lemma ordinary_prepared (start p:S) c c0 child bs pl rows n bo arr tx log builder msg fence first:
(exists bo arr pl rows n bs ws key tx log buf dir floor fence first packet stop,
Qz393a.ordinary_open_state start c0 bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child) ->
c<=c0+1 ->runtime_message_tables p bs pl rows n bo arr tx log builder msg fence first ->
prepared_message start c p child bs tx msg fence first.
Proof.
intros(bo' & arr' & pl' & rows' & n' & bs' & ws & key & tx' & log' & buf & dir & floor & fence' & first' & packet & stop & OpenS) Le RM.
pose proof OpenS as(Orders & _ & Names & _ & Live & _ & (Scan & Index) & (Recipient & _) & Rows & (Storage & _) & _).
destruct Orders as(_ & _ & SpPl & PlBs & _ & KeyArr & _ & _ & Geo & BsKey & _ & Room & _).
pose proof Geo as(_ & LogBo & BoArr & _ & FloorBound).
destruct(runtime_same_bounds p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RM(proj1 Scan))as(-> & -> & _).
left;split;[exact Recipient|left;split;[|split]].
- exists bs,pl',rows',n',bo',arr',tx,log',buf,ws,dir,floor,packet,stop,fence',first'.
exists(Qz393a.ordinary_owns bo' arr' pl' rows' n' bs key tx log' buf fence' first' packet stop).
assert(Front:88<=w2n sponge_frontier)by(vm_compute;discriminate).
split;[exact Scan|split;[exact Index|split;[lia|split;[lia|split;[intros b len I;left;left;left;exact I|split;[right;split;reflexivity|]]]]]].
split;[lia|split;[exact FloorBound|split;[exact(proj1(Names _ _(reached_root _ p)))|split;[exact Storage|split;[exact Rows|lia]]]]].
- intros b1 pl1 rows1 n1 bo1 arr1 tx1 log1 buf1 ws1 dir1 floor1 packet1 bytes fence1 first1 owns1 (R1 & _).
destruct(runtime_same_bounds p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RM R1)as(-> & _);exact Recipient.
- exists c0,bo',arr',pl',rows',n',bs,ws,key,tx,log',buf,dir,floor,fence',first',packet,stop;exact(conj Le OpenS).
Qed.

Lemma created_prepared (start p:S) c low child bs pl rows n bo arr tx log builder msg fence first bo' arr' pl' rows' n' bs' ws tx' log' buf dir floor fence' first' packet stop wide:
Qz39cd.created_open_state start low bo' arr' pl' rows' n' bs' ws msg tx' log' buf dir floor fence' first' packet stop wide p child ->
runtime_message_tables p bs pl rows n bo arr tx log builder msg fence first ->
prepared_message start c p child bs tx msg fence first.
Proof.
intros(_ & _ & _ & ((Live & _) & _) & (_ & _ & _ & (ca & Dst & Query)) & (Env & Zero & Empty & Place) & _) RM.
destruct(runtime_same_bounds p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RM Live)as(-> & -> & Own).
destruct(Place ca Dst)as(Al & Room).
right;exists fence',ca;split;[exact Env|split;[exact Zero|split;[exact Empty|split;[exact Dst|]]]].
exact(owned_created_key p bs tx msg fence first wide ca Own Al Room Query).
Qed.

(* At any cut where the earlier system calls and transactions have returned. *)
Theorem prepared_message_from_returns input ctxt s0 k c0 c (x p:S) child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(c0+1) ->saved_pair_words Qz1e.entry_call start(c0+1) ->
transfer_returns start(c0+1) ->
Qz3734.created_launch start x p msg \/Qz3734.ordinary_launch start x p msg ->
c0+1<=clock x ->c<=c0+1 ->
opened_child_layout p child ->
runtime_message_tables p bs pl rows n bo arr tx log builder msg fence first ->
prepared_message start c p child bs tx msg fence first.
Proof.
intros D start U P Returns Route Time Le Layout RM.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct Route as[Created|Ordinary].
- destruct Created as(s & z & o & ls & rt & child' & t & w & lw & Rp & _ & _ & _ & _ & _ & Ro & Ent & Open & Ep & Mo & Mw & Men & Gen & WP & EP & PX & Rw).
pose proof(child_snapshot_tick p x(path_code _ _(proj1 M)_ _ Rp)PX)as Tick.
destruct Returns as(Systems & Txs & Rest & _).
destruct(created_message_opened input ctxt s0 k c0 w o t p lw ls rt child' msg D U P Systems Txs Rest
ltac:(lia) Ro Ent Open Ep Mo Mw Men Gen WP EP Rw)
as(sc & c1 & bo' & arr' & pl' & rows' & n' & bs' & ws & tx' & log' & buf & dir & floor & fence' & first' & packet & stop & base & wide &
_ & _ & _ & _ & _ & _ & _ & OpenS & _).
pose proof(same_child p child child' Layout(proj1(proj1(proj2(proj2 OpenS)))))as ->.
exact(created_prepared start p c _ child bs pl rows n bo arr tx log builder msg fence first _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OpenS RM).
- destruct Ordinary as(s & z & o & ls & rt & child' & t & w & lw & sc & els & Rp & _ & _ & _ & _ & _ & Ro & Ent & Open & Ep & Mo & Mw & Men & Gen & WP & EP & PX & Rc & _ & Enter & Follow).
pose proof(child_snapshot_tick p x(path_code _ _(proj1 M)_ _ Rp)PX)as Tick.
assert(RouteP:ordinary_open_route start p msg child').
{ exists o,ls,rt,t,w,lw,sc,els.
exact(conj Ro(conj Ent(conj Open(conj Ep(conj Mo(conj Mw(conj Men(conj Gen(conj WP(conj EP(conj Rc(conj Enter Follow)))))))))))). }
pose proof(ordinary_route_facts input ctxt s0 k c0 p msg child' D U P Returns ltac:(lia)RouteP)as Facts.
assert(E:child'=child).
{ destruct Facts as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & OpenS).
exact(same_child p child child' Layout(proj1(proj1(proj2(proj2(proj2 OpenS)))))). }
subst child';exact(ordinary_prepared start p c c0 child bs pl rows n bo arr tx log builder msg fence first Facts Le RM).
Qed.

Theorem prepared_message_holds input ctxt s0 k lower (x p s:S) child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
later_history start(lower+1) ->
Qz3734.created_launch start x p msg \/Qz3734.ordinary_launch start x p msg ->
lower+1+1+1<=clock x ->evaluate(preparation,p)=(None,s) ->
opened_child_layout p child ->gas_cell p child 112=Word msg ->
runtime_message_tables p bs pl rows n bo arr tx log builder msg fence first ->
prepared_message start(lower+1+1) p child bs tx msg fence first.
Proof.
intros D start U P Later Route Time _ Layout _ RM.
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(raised_transaction_cut _ _ _ U1 P1)as(U2 & P2).
assert(At:reached Qz1e.entry_call start process_child_tail p /\reached process_child_tail p process_launch_tail x).
{ destruct Route as[(s1 & z & o & ls & rt & c1 & t & w & lw & Rp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PX & _)
|(s1 & z & o & ls & rt & c1 & t & w & lw & sc & els & Rp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PX & _)];exact(conj Rp PX). }
pose proof(path_clock_bound _ _ _ _(reached_trans _ _ _ _ _ _(proj1 At)(proj2 At)))as Bound.
pose proof(proj2 Later(lower+1)(N.le_refl _)U1 P1)as((_ & Facts) & _).
destruct(Facts ltac:(lia))as((_ & Returns & _) & _).
exact(prepared_message_from_returns input ctxt s0 k(lower+1+1)(lower+1+1)x p child bs pl rows n bo arr tx log builder msg fence first
D U2 P2 Returns Route Time ltac:(lia) Layout RM).
Qed.
End Qz3f0c.

Module Qz3f0d.
Import Qzd4.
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
Import Qze5c Qz1870 Qz2e5 Qz3de Qz450 Qz326 Qz1da Qz1b4 Qz1b3.
Import Qz1881 Qz1874 Qzf Qzf46 Qz740.
Import Qz1898 Qz18a2 Qz171a Qz18a4 Qz1597 Qze93 Qz5f7 Qz63 Qz1880 Qz6b4 Qz189a Qz771 Qz36e Qz328 Qze6f Qz3d2 Qze34 Qz32b Qz51.
Import Qz18a5 Qzc Qz10 Qz8b4 Qze63 Qz3df Qz55 Qzd78 Qz8f Qz49f.
Import Qz60d Qz60c Qz477 Qz4f5 Qz56 Qz31b Qz479 Qz165f.
Import Qz1f53.
Import Qz1.
Import Qz1b61 Qz2c5 Qze86 Qz50 Qz4a Qz473 Qz2c2 Qz8b1 Qz1010 Qz186f Qze3 Qz718 Qze76 Qzf2.
Import Qz1b62 Qz1971 Qz1240 Qz616 Qz17c Qz3e4 Qz17a Qz1218.
Import Qz18ac Qz329 Qz173 Qz1b60 Qz1ec8.
Import Qz3c9.
Import Qzf56.
Import Qzd4 Qz3 Qz2ec Qzde Qz8c Qz197a Qz5d5 Qz3dc Qz1b5f Qz1ecd Qze1 Qz81 Qz54 Qz321 Qz3e2 Qz5 Qz1e Qz1732 Qz1872 Qz60e Qz1ece.
Import Qz18b1 Qz18b0 Qz60b Qz618 Qz36d Qz4e8 Qz172e Qz172f Qzd0e Qz18b3 Qz308c Qzf1b Qz621 Qz18 Qz23 Qz2ac Qz31e Qz1ba3.
Import Qz8b3 Qze5f Qz1bea.
Import Qz18bd Qz60f.
Import Base.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.
Import Qz185e Qz1ec7 Qzd4 Qzde Qz3d2 Qz8b1 Qz3dc Qz1ec8 Qz18bd Qz1af Qz150a Qz60f Qz1ec9 Qz8d7 Qz55.
Import Parameters.
Import extra.
Import Qz14f9 Qz12a1 Qze50.
Import Qz1ecd Qz18b3 Qz308c Qz1ba3.
Import Qz1bd8 Qz1ecf Qzd04 Qzcf9 Qzcf8 Qz150a Qz17a Qzab0 Qzaaf Qzcf7 Qzaae Qz68 Qz450.

Import Qz1ed0.
Import Qz1fe6 Qz1872 Qz1871.
Import Qz123e Qz1b5e Qz18c0 Qz18bc Qz124a Qz2ec Qz60e Qz1232 Qze89 Qzfcf Qze78 Qz318 Qz1732 Qz18bf Qz5d5 Qz6f8 Qz321 Qz3e2 Qz60f Qz60b.
Import Qz54 Qz186f.
Import Qz172e Qz1010.
Import Qz195d Qz1b60 Qz1b5b Qz60d Qz172f Qz4a Qz18bd Qz8b1 Qz18.
Import Qz18ac Qz3c9 Qz2c2 Qzc14 Qz50 Qz8b8 Qzc.
Import Qz60c Qz479 Qz55 Qz3dc Qz4ac Qz1e Qz81 Qze1 Qz5 Qz3 Qz31e Qze3 Qz473 Qz477 Qz616 Qz1971 Qz197a Qzde Qz17c Qz3e4.
Import Qz8c Qze5f Qzd4 Qz1be9.
Import Qz1fe8 Qz1fef.
Import Qz1240.
Import list.
Import Qz195f Qz616 Qz1212 Qz122c Qz122d Qz1960 Qz1961 Qz1962 Qz1963 Qz1965 Qz196a Qz1970 Qz124a Qz1232 Qz1210 Qz1024 Qz1218 Qzfcf SiteEm.
Import Qz1971 Qz1fe8 Qz1fe9 Qz1fea Qz1feb Qz1fec Qz1fed.
Import Qz197a.
Import Qz1b5f Qz1b61 Qz1ff0 Qz1fee Qz18bd Qz1ed0 Qz1732 Qz172f.
Import Qz18a5.
Import Qz3e3 Qz195d Qz12c1 Qze5c Qz12d3.

Import Qz8af Qz8b2 Qz321 Qz895 Qz703 Qz1c6 Qz8f.

Import Qz472 Qz46f Qz40 Qzf03.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf42 Qzf2e Qze97.
Import Qzf45.
Import Qz12d4 Qz12d2 Qze70.
Import Qz12d5 Qz12d7.
Import Qz12d9.
Import Qz12da.

Import Qz18ae Qz186f Qz1874.
Import Qz1bb1 Qz1bb2.
Import Qz1bb7.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz8b1 Qz8b5 Qz1da Qz1b3 Qz81 Qz54.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63.
Import Qz157c Qz157e.
Import Qz86b Qz86d Qz1958 Qz466 Qz740 Qz1b4 Qz60b Qz1959 Qz1ba3 Qz1b9b Qz5f7 Qz3d1 Qz1bd Qz759 Qz749 Qz741 Qz89d Qz6f6 Qz3d0 Qz1af Qz3c3 Qz2e2 Qz8ad Qz6f8 Qz74a.
Import Qz1ba4 Qz3be Qz4b6 Qz1957 Qz3ca.
Import Qz1ba5 Qz1ba6 Qz1af9 Qz3de Qz1ba7 Qz1ba9 Qz1baa Qz1af0 Qz1bab Qz1bae.
Import Qz1b72 Qz1aea Qz1582 Qz189e.
Import Qz1bb0 Qz1b07 Qz127b.
Import Qzf47 Qz31b.
Import Qz1fc4 Qz15aa Qz1ff1 Qz1fce Qz1bb4.
Import Qz15a3.
Import Qz1ff2.
Import Qz1ff3 Qz1fd9 Qz1fda Qz1f3e Qz1ff4.
Import Qz18b3 Qz308c Qz5d5 Qz18ad Qz1bb3 Qz1b73.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fc3 Qz1fbc Qz1882 Qz1881 Qz6f8 Qz1874 Qz89d Qz1ed0 Qz1ecd Qz1ecf Qz1fcf Qz1fd0 Qz60b Qz1fd1 Qz1fcd Qz1898 Qz1959 Qz1fcc Qz1f7 Qz1f0 Qz1f1 Qz208 Qz19fb Qz19fe Qz1454 Qzcb8 Qz8ad.
Import Qz1ff5.
Import Qz1fe6 Qz1ff6 Qz1fe5.

Import Qz1bd8 Qz8af Qz18b1 Qz18ae Qzd04 Qz150a Qz18b3 Qz308c Qz1e Qz18 Qz3 Qz5 Qz81 Qz4a Qz450 Qz23 Qz1 Qzd4 Qze3 Qz54 Qz3dc Qz618 Qz621 Qzaae Qzcf7 Qzab1 Qzab0 Qzaac Qz1bd7 Qz1bd3 Qzaa5 Qz870 Qzaa4 Qz31e Qzaa6 Qz610 Qz18ad Qz1bb4 Qz1ba3 Qz1bb7 Qz5d5 Qz36d Qz17a Qze1 Qzaaf Qzcf8 Qzcf9 Qz17c Qz3e4 Qz1bb3 Qz1b73.
Import Qz8b1 Qz55 Qz1fc5 Qz15aa Qz15ac Qz8c Qz1b3 Qz1b0 Qz1bd Qz1a9 Qz1b9 Qz189e Qz1893 Qz188a Qz1da Qzc Qz10 Qzde Qz2ec Qz63 Qz2c.
Import Qz1fc7 Qz1fc6 Qz1f3e.

Import Relations.
Import Qzfb4 Qz1b13 Qzf46 Qz1fc6 Qz5d5 Qz6f8 Qz31b Qz189a Qzf47 Qz1b4 Qz1b3 Qz1 Qz8b1 Qz4a Qz6f5 Qz2e2 Qz1bd Qz3b9 Qze3 Qz2ac Qz1fce Qzd4 Qzf Qz2e5 Qz3de Qz1fc7 Qz3cf Qz2eb Qz1da.
Import Qz1ff3.
Import Qz1957 Qz1958 Qz60b Qz1874 Qz1882 Qz71b Qz86b Qz3d1.
Import panSem.
Import Qz6ed Qz6f5 Qz86b Qz71b Qz1374 Qz63 Qz6b4 Qz60f Qze6f Qz1597 Qzde Qz4a Qzd4 Qz3b9 Qz50 Qz54.
Import Qz1890 Qze93.
Import lemmas.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.


Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f.
Import Qz325.

Import Qz487 Qz1310 Qze6f Qz1303 Qz12fe Qz8b1 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314.
Import Qz713 Qz492 Qz494 Qz48c Qz1316 Qz2dd.
Import Qz496 Qz17b Qz2b2 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz133b.
Import Qz133e Qz1347 Qz1348 Qze67 Qz133f.

Import Qz48a.
Import Qz12d2 Qz5d5.
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qzfa2.
Import Qz1958 Qz127b.
Import Qz1f4d Qz1bb4 Qzf46.
Import Qz189e.
Import Qz1959 Qz1957 Qz188f.
Import finite_map alist.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz2ac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qz208 Qz1e Qz63 Qz218 Qz278 Qz281 Qz285 Qz283.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz1b4 Qz1b3 Qz2c9 Qz2c7 Qzd4 Qz80 Qzf Qz73.
Import Qz2ca.
Import Qz2e2 Qz3b9.
Import Qz2ea Qz3c2 Qz3cf Qz3cb.
Import Qz3d1 Qzcb Qz107 Qz147 Qzb5.
Import Qz60a Qz469 Qz3e0.
Import Qz60b Qz1893.
Import Qz1bb3.
Import Qz1f4e.
Import Qz31e Qze1 Qz319 Qz458 Qz456 Qzd09 Qz61c Qz36d Qz2df ProtectedGlobal Qz31c Qz60f Qz45c Qz45f Qz3e3 Qz318.
Import Qz17b Qze3 Qz31b Qzd0a Qz332 Qz459 Qze78 Qze81.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import alist.
Import panProps.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz7b Qz26 Qz38b Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz44d Qz44b.
Import Qz2f0 Qz2f1.

Import Qz313 Qz2f4 Qz2dc Qz2e0.
Import Qz45b Qz45f Qz454.
Import Qz1b4.
Import Qz5d7 Qz32d.
Import Qz5d8 Qz5f6 Qz460.



Import Qzd1 Qzf4 Qz5c Qzf5.
Import Qzf6 Qz122.
Import MessageFields Qz4e.
Import Qz1cf Qz1d0.
Import Qz2b7.


Import Qz2e1.


Import Qz13d0.
Import Qz13d1.
Import Qz13d2.
Import Qz36d.
Import Qz13d3 Qz327.
Import Qz9c Qz40 Qz50 Qz51.
Import Qz185 Qz191 Qz1a7 Qz18f.
Import Qz167 Qz18d Qz11.
Import Qz12f2 Qz142d.
Import Qz1ae.
Import Qz1af.
Import Qz1b0 Qz1b2.
Import Qz469.



Import Qz1f4e Qz1ff7 Qz46f.
Import Qz12d5.
Import Qz1959 Qz1ae9.
Import Qz1b70 Qz1afc Qz1af5 Qz1af8 Qz1afa.
Import Qz1b0f Qz1b07 Qz127b.
Import Qz1b16.
Import Qz1b13 Qzfb0.
Import Qz189b Qz1591 Qz491 Qz48e Qz1593.
Import Qz1ff8 Qz1aea Qz1b72 Qz1bb4 Qz1bb3.

Import Qz1ff9 Qz472 Qz1af9.
Import Qz1578 Qz157b.
Import Qz1580 Qz1585.
Import Qze70 Qz157d Qz1595 Qz159f Qz15a0.

Import Qz15af Qz1981 Qz15b0.
Import Qz1afd Qz1982 Qz189f Qz1893 Qz1376 Qz1375 Qz1374 Qz188c Qz1899 Qz188a Qz1377.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qzf05 Qz4f6.
Import Qz74d Qz74e Qz757.
Import Qzf08 Qzf09.
Import Qz1afe Qzf0a Qzf2e Qz189e.
Import Qz1bb2 Qz1b73 Qz5f7 Qz189a.
Import Qz1ffb Qz1ffc Qz1582.
Import BBJump Qz1ffe Qz1594.
Import BBSwap Qz2000.
Import Qz2001 Qz2002 Qz1fc6 Qz15ac.
Import Qz2003 Qz2004.
Import Qz2005 BBPc.
Import Qz2006 Qz2007 Qz1ac2.
Import Qz2008 Qz2009 Qz200a Qz200b Qz1be3 Qz1bb6 Qz1bb7 Qz1b1b Qz1b24.
Import BBCopy Qz2065.
Import Qz1454 Qz64f Qz1238.

Import Qzea0 Qz16f2 Qz60c.
Import Qz1715.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz1681 Qz1576 Qz1ba.
Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz14a Qzd87 Qzdb0 Qz1717 Qz1722 Qz1723.
Import Qz1b39 Qz1218.
Import Qz1b3c Qz1b3a Qz1b3b Qz1263.



Import Qz46e Qz46d Qzf42 Qzf3d Qz46c Qz1bc Qz1c Qz464 Qz46b Qz2e4 Qzf43.
Import Qz15c0 Qzf44.
Import Qz320 Qz325 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d.
Import Qz171e Qz201a Qz1713 Qz150a Qz15c4 Qz1712 Qz1710 Qz170f Qz171a.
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

Import Qzdca Qz11fd.

Import Qz41a Qz41b.
Import Qz1386.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz382 Qz1384 Qzdf7 Qz6ac Qzd52.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzf83 Qzf13 Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz1540 Qz1524.
Import Qz1382.
Import Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz143c Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzeed Qzef0.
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
Import Qz1668 Qze9f Qzeb3.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1568 Qz1ba.
Import Qz167d Qz16f1 Qz1680 Qz167f Qz16f4.
Import Qze68 Qzea0.
Import Qzddd.
Import Qze67 Qz4c0.
Import Qz100c.
Import Qze66 Qz16f5.



Import Qz1d0.
Import Qz11 Qz131c Qz712 Qz2b.
Import Qz131d Qz18f Qz1325 Qz18d.
Import Qz5d9.

Import Qz1bca.
Import Qz1326 Qz1bcf Qz202c Qz165e.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz4f9 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qze77 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz101d Qzfbf Qz1017 Qz17d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz1c6 Qz100d Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211 Qz11f1 Qz120d Qz1212.
Import Qz122d Qz122e Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz389 Qzc8d Qz122f.
Import Qz202b Qz1230.
Import Qz1714 Qz2013.


Import Qz202f Qz2030 Qz2031 Qz2032.
Import Qz2018 Qz2033 Qz2034 Qz1b3d.
Import Qz2035 Qz2036 Qz48b.
Import Qz2ef Qz2037 Qz2039 Qz135a.
Import Qz203a Qz202a.
Import Qz31f Qz32a.
Import Qzf47.
Import Qzf48.
Import Qzf4b Qzef5.

Import Qz64f Qz64e Qz629.

Import Qz45a.



Import Qz203b Qz1884 Qze50 Qz1e84.
Import Qz1e85 Qz1e87 Qz1e89 Qz1ecb Qz1e26 Qz203c.
Import Qz203f.
Import Qz2040 Qz2042 Qz2017.
Import Qz187e Qzf49 Qz187f.
Import Qz3cb Qz86a.


Import Qzf3c.
Import Qz64 Qz46f Qz1b9 Qz472 Qz489.

Import Qz471 Qz1bc Qz46e.
Import Qz48d Qz49.
Import Qz48e.
Import Qz48f Qz491 Qz499.
Import Qz715.
Import Qz2043 Qz1e83 Qz716 Qz1a.
Import Qz1218 Qz1383 Qz2044 Qz6ff Qz1262 Qz7.
Import Qz2046.
Import Qz8b8.

Import Qz458 Qz45c Qze82 Qze78 Qz44f Qz740.
Import Qz60c Qz1068 Qz477 Qz150a.
Import Qz1875 Qze76 Qz46c.
Import Qz1876 Qzf4d Qzf4c Qz1238.
Import Qz46b Qz46a.
Import Qzf51.


Import Qz4eb Qz4e9 Qz4b7.
Import Qz4c4 Qz4be Qz4b9 Qze6d Qze6e Qz4bf Qz4bd Qz4bc.
Import Qz39 Qz3a.

Import Qz1e9e Qz1b6b Qz1e9f Qz1ea0 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz2b4 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd2 Qze6b Qz2dd Qz1c5 Qz12c1.
Import Qzef6 Qz1336 Qz131a Qzf4e Qz1338 Qz486 Qzebc Qzc08 Qze9a.
Import Qz10ff Qzf34.
Import Qz1349 Qz127b.
Import Qz12a6 Qz2f2 Qz332 Qz318 Qz44d Qz454 Qz453 Qz44a.
Import Qz1ea2 Qz1ea1 Qz2014 Qz2066.
Import Qz204a Qz2067.
Import Qz8ad.
Import Qz5d5 Qz1873 Qz89d Qz1874 Qz6f8 Qze3 Qzf46 Qzf4a Qzf4f Qz46d Qzf50 Qzf42 Qzf3d Qz3b7 Qz4ff Qz330 Qz316 Qz3b8 Qz31b Qz463 Qz8b1 Qz3e7.
Import Qz6e0 Qz2e0 Qz1877 Qz187d Qz630 Qz1880 Qze5c Qz1870 Qz323 Qz6f9 Qz1732 Qz8b4.
Import Qz1b6d Qz1959.
Import Qze6f.
Import Qz2c3 Qz2c0 Qz1bf Qz2b7.
Import Qz2c4.

Import Qz6b3 Qz6b4.

Import Qz6bd.
Import Qz2bd Qz6af Qz6b0.
Import Qz2be Qz1274 Qzd7a Qz76 Qz6b2 Qz6ae.


Import Qz2e3 Qz2c8 Qz2c7.
Import Qzec Qzeb Qz1b0 Qz2c.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qz2c9 Qz149.
Import Qz3bf.
Import Qz3c0.
Import Qz2ed Qz3c1 Qz3c2 Qz2ca Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9.
Import Qz3d1 Qz3cd.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55.
Import Qz3df Qz3e1.
Import Qz1da Qz321 Qz326 Qz1c7 Qze1 Qz1e.
Import Qz23.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qzd3 Qz4e8 Qz2c2 Qz3de Qz706.
Import Qz6c4 Qz2bf Qz2b6.
Import Qz1276 Qz63.
Import Qz1275 Qz1278 Qz1279 Qz1273 Qz1277 Qz6f5.
Import Qz127a Qz136b Qz1352 Qz718 Qz6b1 Qz1369 Qz1350 Qz134e Qz378 Qz1044.
Import Qz136c Qz136e Qz136f.

Import Qzf21 Qzf22 Qzf25.
Import Qzf64 Qzf26.
Import Qz1596 Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1882 Qz1885.
Import Qz1889 Qz3ca Qz3be Qz4b6 Qz2ec.
Import Qz704 Qz1b4.
Import Qz1375 Qz1893 Qz188b.
Import Qz202d Qz60f Qz86b Qz71b.
Import Qz324 Qzef Qz173.
Import Qz325.
Import Qz464.
Import Qz2049 Qz202e Qz2045 Qz465 Qz189a Qz2e5 Qzd7b.
Import Qz1881 Qz3d2.
Import Qz1f4d Qz195a Qz1b6e Qz1958 Qz188f Qz3b9 Qz466 Qz1374 Qz1597 Qze93 Qz188a.
Import Qz2068 Qz2006 Qz450 Qz2028.
Import Qz2069.
Import Qzd0 Qza1 Qz67 Qz20 Qz14a Qz42.
Import Qz19 Qzf0.
Import Qz14c Qzf4 Qzd1.
Import Qz14d Qz41.


Import Qz160.
Import Qz14f Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.

Import Qzf2.
Import Qz562 Qz561 Qz51e.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz6c8 Qz151 Qz14e.
Import Qz169 Qz155 Qz639 Qz17e Qz1c Qz6cc.
Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.
Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.
Import Qz135e.
Import Qz1362.
Import Qz1363 Qz1272 Qz1866.
Import Qz64c.



Import Qz4bd.
Import Qz1576 Qze6c.

Import Qzf64.
Import Qzfb1 Qz1886 Qz1882.
Import Qz1887 Qze66 Qze6e Qzf23 Qze6d Qz4c4 Qz4c0 Qzf24.
Import Qz190 Qz4c6.


Import Qz1784.
Import Qz1321.
Import Qz1982.

Import Qz1b28.
Import Qz75.
Import Qz1b34 Qz1b2b Qz1577 Qz2ef Qz19d2 Qz1b33 Qz1b2a Qz18b4 Qzfbb Qz123d Qz1b16 Qz49.
Import Qz4b5 Qz1b1d.
Import Qz1b38 Qz15b0.
Import Qz1b43 Qz1b48.

Import Qze68 Qz1b47 Qz1ca Qz1984.


Import Qz1b27 Qzfcc Qz1a8 Qz1197 Qz1abc Qze6a Qz17d Qz165e Qzf98.
Import Qz1b4b.
Import Qz1b4e.


Import Qz1b4f Qze01 Qz1b50.

Import Qz1af7.
Import Qz1b54.
Import Qz1ae8 Qz1582 Qzf33.

Import Qzf27.
Import Qz12d3 Qze70.
Import Qz12d4.
Import Qz470 Qz899.
Import Qz1d11.
Import Qz206a Qz206b Qz2008 Qz2069.
Import Qz1ac0.
Import Qze89.
Import Qz1011 Qz978 Qz1b58 Qz370.

Import Qz4bc Qzd1 Qzdd Qz4b9 Qz51.
Import Qzf21 Qzf06.
Import Qz1305 Qz1303.
Import Qz1b44 Qz48b Qz3c6 Qz4e8 Qzd0e.
Import Qz1b59 Qz132e.
Import Qzf61 Qzf26.
Import Qz12fe Qz15a6 Qzdde.
Import Qz1b3f Qz1b5c Qzdbc.
Import Qzf59.
Import Qzf57 Qzf5c.
Import Qzf5d.
Import Qz1369 Qz1279 Qz170f.

Import Qz18a4 Qz195a Qz463.

Import Qz18a5 Qz18ad Qz60f Qze82 Qz458 Qz45c Qz12a6 Qz321.
Import Qz195c.
Import Qz195b Qz461 Qz2c5.

Import Qz18ac.
Import Qze91 Qz49e Qz2c4 Qze43 Qz4b6 Qz378 Qz68 Qz2c2 Qz704 Qze72 Qzd7b.

Import Qzd78 Qzf5e Qze75 Qza1 Qzf3 Qz4d.

Import Qzf56.
Import Qz88c.

Import Qz1d1 Qz1d2 Qz3e6 Qz3e7 Qz3e5 MessageFields.


Import Qz1b5d Qz1b62 Qz172f Qze86 Qz136c Qz197f Qz172e.
Import Qz1b63 Qz18bd Qz3dc Qz1980 Qz10ff.
Import Qzf6b Qz86c Qz2c0.
Import Qz8b1.

Import Qz6c0 Qz135f Qz6ba Qz1273 Qz1271 Qz6b7.
Import Qz1895 Qz1897 Qz189b Qz157c Qz1894 Qz1372 Qze6f Qz4b7.
Import Qz189c Qz189d Qz1587 Qz1594 Qz2ee Qz3c8 Qze63 Qz3c9.
Import Qz159b Qz159a Qz1596 Qz1597.
Import Qz1889 Qz1881 Qz6f5.

Import Qz1867.
Import Qz18a0 Qz1899.
Import Qz1b65 Qz1376 Qz188c Qz136f Qz1377 Qz188e.
Import Qz1374.
Import Qz1b64 Qz1be8.
Import Qz1bea Qz1240 Qze5f Qz171a.




Import Qz1b4c Qz491 Qz48e Qz48f Qz490 Qz1cd Qz101f Qzd7f.
Import Qz1b4a Qz1bee Qz1b49 Qz712 Qz1c.
Import Qz188b Qzf46.
Import Qz1981 Qz1b42.
Import Qz1be7 Qz1be6 Qz186f Qz1b67.

Import Qz1c18 Qz1c17 Qz165f.
Import Qz872 Qz479 Qz71b.
Import Qz2e5.
Import Qz1b6c Qzf2 Qz1b9 Qz133e Qzf0c Qz1349 Qz1364.
Import Qz1959 Qz1b6e Qz1311 Qz188a Qz1375.
Import Qz1afe Qz188f Qz1957 Qz189f Qz189e.
Import Qz1aff Qz1aea Qz1ae9.
Import Qz1958 Qz1b66 Qz1893 Qz1b68.
Import Qz1b08 Qz1afc Qz1afa Qz1b4.
Import Qz1b6f Qz1aa2 Qz1af8 Qzf0d Qz1828 Qz1af5.
Import Qz1b10 Qz1ab1.
Import Qz1b71 Qz1b70.
Import Qz1b11 Qz1b0f Qz1b73 Qz5f7.
Import Qz1b1c Qz1b1b Qz1bb7.
Import Qz1b1e Qz1ac2.
Import Qz1b25.
Import Qz1b24.
Import Qz1bbe.
Import Qz1be5 Qz1be4 Qz1be3.
Import Qz1b36 Qz1b35 Qz1b29 Qz1983 Qz1010.
Import Qz1b56.

Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz40.

Import Qz473.
Import Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde.
Import Qz486 Qzd3.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz3d1 Qz2e3.


Import Qz1beb Qz1b51 Qz1b4d Qzf0 Qz3de Qze50.
Import Qz498.
Import Qz12c1 Qze93.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzc Qz10 Qz11 Qzc7 Qz80 Qzcf Qz106.
Import Qz1cc Qz1c7.

Import Qz1bec Qz1b26.
Import Qz67d.

Import Qz1c29 Qz1bef Qz12d2 Qz1c2a Qz1bed.
Import Qz1c1a Qz1c19 Qz1c1b.
Import Qz1c1c Qz1c1f Qz1c20 Qz1c1e Qz1c1d.
Import Qz1c21.
Import Qz1c2b Qz1c22.
Import Qz8c3 Qz515.
Import Qz5ae Qz50e Qz5b7 Qz640 Qz63e.
Import Qz16b Qz873 Qz50 Qz5b2 Qz5b6 Qz189 Qz54b.
Import Qz679 Qz384 Qz15a Qz5b0.
Import Qz8d5 Qz672 Qz662 Qz8d6.
Import Qz3ba Qz8cc Qz8d8 Qz3b7.
Import Qz66f.
Import Qz150 Qzcde Qzaa1 Qz4f5 Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0.
Import Qzdf1.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzeff.

Import Qzf83 Qzebc.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qz12ae.
Import Qz8b7.
Import Qzd65 Qze99.
Import Qz2f2 Qz197 Qz12ac Qz455 Qz129b Qz12ab Qzd6f Qzdda Qzcee Qzd14.

Import Qzcc9 Qz8d7 Qzd13 Qz8e9 Qze78 Qz8e8 Qzc74 Qzab6.
Import Qz1c4a.
Import Qz6a8.
Import Qzd5d.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz7 Qz18.
Import Qze3 Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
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
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Ast HostMemory.
Import Qz1c49 Qz12a0 Qzbfc Qz12ab.
Import Qzf6e Qz2c8 Qzf6f Qzf71.
Import Qzebd Qzec2 Qzf76 Qzeed Qzd62 Qz4e8.
Import Qzf7a Qzed2 Qze9c Qze96.
Import Qzed5 Qzf7c.
Import Qzef0 Qzf7d Qzf7b Qzf14 Qzf13 Qzf15.
Import Qzf83.




Import Qz185e.
Import Qz8d5.
Import Qz663 Qzc07.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd64 Qzd6f.
Import Qzd71.
Import Qzdf2 Qzd60.

Import Qzdf4.
Import Qzf0f.

Import Qzefe.
Import Qze19.
Import Qzdda Qz197 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.

Import Qze31 Qze32 Qze3f.
Import Qze41 Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qz8f2 Qz1287.
Import Qze1c.

Import Qz1296.
Import Qz12b4 Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be.
Import Qzeb2.
Import Qze98 Qz1710 Qz170f Qzc0c Qzd65 Qz8c5 Qz1270 Qzc08 Qzc06 Qz11ab.
Import Qz128b Qz128d Qz128c Qz1291 Qzebc.
Import Qz1299 Qz1298 Qz127c Qz12bf Qz1293 Qz1292 Qz1828 Qz1c4b Qz1c4c.
Import Qzf84.

Import Qz56 Qz42 Qz378 Qz154 Qz384 Qz629 Qz74.
Import Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330.
Import Qz631 Qz630 Qz628.
Import Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz64a Qz50e.
Import Qz5af Qz5ae Qz54b.
Import Qz64b.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320.
Import Qz8df Qz8eb Qz6ad Qz4a6.
Import Qz8ec Qzbe7.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Import Qzcc7 Qz8e8 Qz8e9 Qzcc8 Qzab6.


Import Qzcc9 Qz129b.
Import Qz12ca Qz1c52 Qz1c53 Qz1c51 Qz1c4f Qz1c4d Qz185f Qz1c4e Qze99 Qz1297 Qz1295.

Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qz12ad Qze97 Qz1281 Qz1280 Qz127e Qzf19.
Import Qz1282 Qz129a Qz12af Qz12b2.
Import Qz1c54 Qz185d Qz1c55 Qzf79.
Import Qz187b.
Import Qz150 Qz708 Qz5bb Qz389.
Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6.
Import Qzbfd Qzcbb Qzcbc Qzc49.
Import Qzad2.
Import Qz1e Qze3d.
Import Qze0 Qz54.
Import Qz1c57 Qz1c56 Qze3e Qz906 Qzab5 Qz1c50 Qz186f.

Import Qz2b5 Qz36d Qz1da Qz55 Qzc Qz10.
Import Qz76 Qzbce Qz12c6 Qz334 Qz12c5.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz17a.
Import Qz2f2.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qz159 Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.
Import Qz8f6 Qz362 Qz170.
Import Qz3ad Qz333 Qz332 Qz8fe.
Import Qz1982 Qz189c Qz189f Qz1984.
Import Qz15b0 Qz1981 Qz1375 Qz1279 Qzf0d Qzddd.
Import Qz4f Qz2ef Qz19d2 Qz1b26.
Import Qz1011 Qz1b25.
Import Qz1b1d Qzf98 Qz1abc Qz1b1e Qze3 Qz49.

Import Qz17c Qz159b Qz159a Qz159d Qzf07 Qzf0a Qz1b9.
Import Qz1c21 Qz1c22 Qz1c1f.
Import Qz1b27 Qz1899 Qz188c Qz1b51.
Import Qz36e Qz12c7 Qzc54 Qz1c23.

Import Qzf34 Qzf36.
Import Qz11c7 Qz1ae7 Qz450 Qz23 Qz624 Qz625 Qz121d.
Import Qz1aef Qz4f5 Qz4bb Qz1c Qz1d2 Qz185 Qz1af2 Qz1af1.
Import Qz1892 Qze6a Qze68 Qz1af6.
Import Qz1af8 Qz1afb Qz1595 Qz476.
Import Qz479.
Import Qz1afc Qz1aeb.
Import Qze6e Qz4c4 Qz17b ProtectedGlobal.
Import Qz1aec Qz1aed Qz4c6 Qz491.
Import Qz8c Qzed Qz744 Qzeb Qz1b3 Qz1b0 Qz1bd Qza1.
Import Qz1af0 Qz67 Qz4b5 Qzf09 Qzec.
Import Qz40.
Import Qz6e3.
Import Qz429 Qz1aee Qz190.
Import Qz1ae6 Qzf35 Qz1b07 Qz1ae8 Qz1af7 Qz60c.
Import Qz1b08 Qz1b09 Qz1b0a Qz1b06 Qz1b03 Qz1b05 Qz1895 Qz1aff Qz1889 Qz1577 Qz1576 Qz1580 Qz1582 Qze92.
Import Qz1b11 Qz1b16 Qz1b1a Qz1b1b Qz1ac0.
Import Qz5 Qz3 Qz1 Qzb Qzf99 Qz4a Qzd4 Qzde Qz18 Qze9 Qzea Qz127b Qze6f Qz6f5 Qz3c3 Qz63 Qze93 Qz2c2 Qz4d Qz68 Qz18e Qz50 Qz8b1.
Import Qz189e Qz1893 Qz188f Qz188b Qz1881 Qz188a Qz1597 Qz2ec.
Import Qz12c1 Qz9d Qz3b9.
Import Qz1b12 Qzfc1 Qz1ada Qzfc0 Qz81 Qze1 Qz2ac Qzd7b Qz51 Qz3d2 Qzd3 Qz149.
Import Qz1b13 Qz1b14.
Import Qz1b15 Qz165e Qz14f9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qz1f0 Qz1f1 Qz1f7 Qz3e1 Qz14ef Qz19d6 Qz19ea Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Import Qz1a95 Qz19fb Qz19fe Qz1454.
Import Qz1a97.




Import Qz1ab1.

Import Qz1ab9.
Import Qz1abb Qz1abe Qzf98 Qzfa2 Qz1abd.
Import Qz1abf Qz1ac2.
Import Qz1ac3 Qz1ac7.
Import Qz1ab4 Qz1ac9.
Import Qz4f6 Qze6c Qze71 Qze73.
Import Qz17d.
Import Qz1aca Qz1acb Qz1ac1 Qz1ac0 Qz12d4 Qz12d2.
Import Qz1acc Qz1017 Qz120 Qzdb Qz1acd Qz1ad9 Qzfbb Qz1595 Qz47f Qz1593 Qzfc1 Qz1ada Qzf9a Qzfb0.
Import Qz1011.
Import Qz1b1c Qz1b1f Qz1ade Qz1adc.
Import Qz1abc Qz1b1d Qz1b16 Qz49 Qz1ae2.

Import Qzc01.
Import Qz165b.
Import Qz1aaf Qz1b11 Qz1b10.
Import Qz1b1e.
Import Qz1b20 Qz4f2 Qz1b21 Qz1b22 Qz1b23 Qz1b24.

Import Qz1afe Qz15af.


Import Qz1368 Qz1352 Qz1350.
Import Qz335.
Import Qz1370 Qz1363 Qz6c0 Qz1270.
Import Qzd1.
Import Qz710 Qz1371.
Import Qz1128.
Import Qz134f Qz1d0 Qz1373 Qz136e.

Import Qzdcd Qzdd3.


Import Qz1395 Qz1321.
Import Qz1896 Qz1323 Qz1273 Qz135f.
Import Qz148.
Import Qz1279 Qz1369.

Import Qz1828 Qz170f.


Import Qze86 Qz10ff.
Import Qz18a1 Qz18ac Qz8b3.
Import Qz15b0.
Import Qz18ba Qz18b9.
Import Qz1866.
Import Qz1432.
Import Qz167 Qz12f.
Import Qz154 Qz156 Qz152 Qz86.
Import Qz155 Qz169 Qz16c.

Import Qz17e Qz183.
Import Qz14e.
Import Qz186.
Import Qz187 Qz188.

Import Qz500.
Import Qz501 Qz166.

Import Qz50f Qz5b1.
Import Qz153 Qz6b8 Qz6b7.
Import Qz6b9 Qz6b6 Qz569.
Import Qz1c5a Qz6ba.
Import Qz509 Qz507 Qz165 Qz50d Qz50c Qz164.
Import Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze9d Qze95.
Import Qze9e Qze9f Qz582 Qzea2.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qzead Qz527.
Import Qzeae Qzeb5 Qzea8.
Import Qzeb6.
Import Qzeb7 Qzeb8.

Import Qzed5 Qzee5 Qzee1 Qzee4 Qz66e.
Import Qzee9 Qzed4.
Import Qzcd5.
Import Qzef9.
Import Qzefd Qzefa.
Import Qz64c Qz334.
Import Qz1c21 Qz1c22.
Import Qzf2f Qzf30 Qzf32 Qz61f.
Import Qzf33 Qz157f.
Import Qz1889 Qz1893 Qz1881.
Import Qz1ab8 Qz1a9f Qz1ae7 Qz121d Qzcf2.

Import Qz1b6f Qz1af4.
Import Qz1aff Qz1895 Qz1aeb Qz1312 Qz476.
Import Qz1af8 Qz1374 Qz1af5.
Import Qz121e Qz11c7 Qz927 Qzd2a.
Import Qz1580 Qz1577 Qz157d Qze6b Qz1576 Qz165d Qze72 Qz165e.
Import Qz1660.
Import Qz1b08 Qz189c Qz1375 Qz1867 Qz1372 Qz1377.
Import Qz1784 Qz1b0b Qz17f8.
Import Qz1c5e.
Import Qz1ba8.




Import Qz89b Qzd79 Qz5f7.

Import Qz718 Qz6b1 Qz172e Qz172f Qz1730.

Import Qz1c60 Qz1980 Qz1376 Qz136c Qz1b5d Qz188e Qz136f.
Import Qz18bd Qz18a0.
Import Qz188c Qz189f Qz188a.
Import Qz1874 Qz1898 Qz1957.
Import Qz1be6 Qz1981 Qz1b67.
Import Qzcd0.
Import Qz957 Qzaff Qzb00 Qzaea.
Import Qz5bf Qz3ad Qz317 Qz600 Qz5fa.
Import Qz3b3 Qz333 Qz3ac Qz628 Qz876 Qz877.
Import Qz88f.


Import Qz8dd Qz676 Qz8de.

Import Qzae4 Qzae5 Qzb01 Qzae6.
Import Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qzc49.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzd59 Qzcb7 Qzd5a.
Import Qzd4f Qzd5b Qz5ad Qzc06.
Import Qzd6f Qz6a8 Qzd71.
Import Qzde3 Qzde4 Qzcdb.

Import Qz1284 Qz1285.
Import Qz1286 Qz1287 Qz128a Qz1280.
Import Qz1295 Qz1297 Qz12b4 Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qz4bf Qz4ef Qz415.
Import Qz16d Qz712 Qz1ca Qz5c.
Import Qz1cb Qz86c Qz1d1 Qz4ee Qz2c0 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3.
Import Qzf53 Qzf55 Qzf62.
Import Qzf61 Qzf65 Qzf66 Qzf64 Qzf63.
Import Qzf6b Qzf6d.

Import Qzf94 Qzf95.
Import Qz12d1 Qz12dd Qz12da Qz12e2 Qz12e7.


Import Qz12e9 Qz12cd.


Import Qzf74 Qz871.
Import Qzf75.


Import Qzf90.
Import Qzf92.
Import Qzf93 Qzf91.
Import Qzf96.
Import Qz12eb.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.

Import Qz187b.

Import Qzf44 Qz1c66.
Import Qz1cd5.
Import Qz1c17 Qz1cd6.
Import Qz1cd7 Qz1cda.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1cea Qz3be.
Import Qz1959 Qz1ceb.
Import Qz1cec Qz12d5.

Import Qz1ced.
Import Qz1cee Qz472 Qz2e5 Qz46f.
Import Qz1cf7.

Import Qz1c5c Qz1c5d Qz1c5f.

Import Qz2e1.

Import Qz1282 Qz1281.
Import Qz1c59 Qz1c4e Qz1c58.
Import Qzed Qz4b5.

Import Qz130c Qz1bf0.

Import Qz1304.
Import Qz1cf8 Qz1305 Qz1bf1 Qz1b51 Qz1c1f.
Import Qzf3b Qzf39.
Import Qz133d Qz1310 Qz130e Qz12fe Qz130f Qzf3d Qzf42.
Import Qz133e.
Import Qz1899 Qz1300.
Import Qzeff Qzf79 Qz1c4d.
Import Qzf76.

Import Qzf77 Qzf11.
Import Qzf86 Qzf87 Qzf78.
Import Qzf88.
Import Qz1296 Qz1299.
Import Qz12bc Qz12de Qz127f Qz127e Qz129a Qz12e4.
Import Qz12e6.
Import Qz18d.
Import Qzf84 Qz12e5.
Import Qz1c23 Qz189e Qz12c1 Qz127b Qz188f Qz188b.
Import Qzd70.

Import Qz14b Qze98 Qze9b Qze9a Qz5bc.
Import Qze9c Qzebd Qzec2.
Import Qzf00.
Import Qz1c3a Qz1524 Qz1556 Qz1466 Qz1844.
Import Qz1551 Qz1566 Qz1560 Qz1538.
Import Qz155d Qz16ea Qz1ba Qzd52 Qz1561 Qz153f Qz1522.

Import Qz8a9.


Import Qz717 Qz186e.
Import Qz123e.
Import Qz630.
Import Qz1c2b Qz1cfa Qz152f Qz1c2d Qz1c5b Qz1cfb Qz1197.
Import Qz31c Qz457 Qz2ef Qz2df.
Import Qz459.

Import Qz45b Qz32d Qz32f Qz32c Qz5d1 Qz5d4 Qz314 Qz5d3 Qz5d0.
Import Qz76 Qz75 Qz8 Qz4.
Import Qza Qz44c Qz9 Qz19a.
Import Qz458.

Import Qz5f3 Qze37.
Import Qz478.

Import Qze38.
Import Qzf6e.
Import ReachReturning Qzf8a.

Import Qz68.
Import Qzf1e.
Import Qz206d Qz1f22 Qz1cf9.
Import Qzf89.
Import Qze67.
Import Qzf70 Qzea0 Qze68.

Import Qzd7f.
Import Qz1a8 Qze4a Qzf22 Qz702.

Import Qzf72.
Import Qz9e Qz2b4.
Import Qz2c7.
Import ReachKey Qzf97 Qzf8c Qzf8b Qzf71 Qz2c8.
Import Qz608 Qzab1 Qz31d Qz609.
Import Qz332 Qz454.
Import Qzbcc Qz19b Qz9a Qza1.
Import Qzbcd Qz622.
Import Qzbce Qzbcf Qzcfd Qz651.

Import Qzcfe.
Import Qz4c4 Qz7 Qz494.
Import Qz6ff Qz190 Qz1c5.
Import Qz700 Qz175 Qz480.
Import Qz701.
Import Qz872 Qz1cc.


Import Qz157 Qz80.
Import Qz2071 Qzf6c Qz185 Qzf73.


Import Qzeb2 Qz508.
Import Qzed3 Qzeef Qzef5.


Import Qz2073 Qz2072 Qz2070 Qz206f Qz165f Qz1bee Qzf6f.
Import Qzf46 Qzf Qzf52 Qzf28 Qze6a Qzf51.

Import Qz1a99 Qz1a9c Qz1a9d Qz1a9b Qz46d Qzf50 Qz325.

Import Qz1aa2 Qz152b.
Import Qz1aa9 Qz1aac Qz152c Qz1aad.



Import Qz207c Qz207a Qz2079 Qz2078 BBCall Qz2075 Qz2074 Qz207d Qz1a9e Qz1aba Qz1ab5 Qz1ab3 Qz1aae Qz1aa3 Qz1ab2 Qz1a9a Qz1870.


























Import Qz2cff.



Import Qz8f2.
Import Qz8b9 Qz8d0 Qz4a5.
Import Qz453 Qz8d4 Qz6a4 Qz6a6 Qz184 Qz64a Qz874.
Import Qz67 Qz8ec.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz4fa.
Import Qzcad Qz1c2.
Import Qzc0b.



Import Qzde1 Qzde5.


Import Qze12.

Import Qze04.


Import Qz11 Qz1d2.

Import Qz13a1 Qz13b0 Qz118b Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1.
Import Qz19a2.
Import Qz8b0 Qz150f.
Import Qzc0d Qz1218 Qze63.

Import Qz16fc.



Import Qzde7 Qzde0 Qzde8.
Import Qzdf8 Qzdfc Qz5ff Qz5c0.

Import Qze44 Qze17.
Import Qze47 Qze48.





Import Qz13a9 Qzab6 Qz5bd.
Import Qze0b Qze1e Qz9a6 Qze10.

Import Qzf19 Qzf1a Qzf1c.



Import Qze30.
Import Qze22.
Import Qz1b79 Qz1b78 Qzf01 Qze24.
Import Qz1b7a Qz1b7b Qz1b7c Qz1b7d.
Import Qze52 Qze51.
Import Qze54 Qze56.
Import Qz1985.
Import Qz1196.
Import Qzdf6.
Import Qz663 Qzc07 Qz662.
Import Qzd5f.
Import Qzdda Qz455 Qz319 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import Qz672.
Import Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e.
Import Qz16b Qz5b6 Qz54b.
Import Qz384 Qz15a.
Import Qz8d6.
Import Qz8d8.
Import Qz150 Qzcde Qzaa1.
Import Qzdf0.

Import Qzdf5.
Import Qze19.
Import Qze2c.

Import Qze32 Qze3f.
Import Qze40.

Import Qzdf2 Qz8c3 Qz8d5 Qzd60.

Import Qze1b Qzdf7 Qze1c Qzdef.
Import Qzdc6 Qze23 Qze25 Qze27 Qze29 Qze09.
Import Qz316 Qz323 Qz6ce Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd.
Import Qz6fe Qz873 Qz648 Qz875.
Import Qz895 Qz898 Qz381 Qz3b1 Qz64e.
Import Qzd74 Qzd77 Qz8b2.
Import Qzcf0.
Import Qzdc1 Qzdc2 Qz8b4 Qz1b3.
Import Qz8e5.
Import Qzace Qz8c9.
Import Qzdc4.
Import Qzdc5 Qzc0 Qzc3.
Import Qzdc7.
Import Qz4d.
Import Qz906.
Import Qzb6.
Import Qz1c Qzfd Qz9d Qz16a.
Import Qze0a Qz18e.
Import Qz515 Qz5b2 Qz5b0.
Import Qze0c.
Import Qze1f.
Import Qze21.
Import Qzec Qzeb Qz1b0 Qz1a9 Qz1bd Qz2c Qzc Qz40.
Import Qz3bd Qz2e2.
Import Qzf2 Qz2c9.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca.
Import Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca.
Import Qz3cd.
Import Qz3d3 Qz3db.


Import Qz60b Qz60d Qz60a Qz469.
Import Qz60e Qz49f.
Import Qz611.




Import Qz170.

Import Qzaa4 Qzaa5.


Import Qzaac.

Import Qzcf7 Qzcf8 Qzcf9.





Import Qz64.
Import Qze26.
Import Qze28.


Import Qzef0 Qzed2 Qzc09 Qz189.
Import Qz5be Qz7c1 Qzc54 Qz3ab Qz19a9.
Import Qz1857.
Import Qz19aa.
Import Qze18 Qzdc8 Qzdfe Qzdc9 Qze06 Qze05.
Import Qzf18.



Import Qz13bf Qze1a Qze1d Qze2a Qze31 Qz1283 Qze41 Qz1b81 Qze57 Qze58 Qz1986 Qze53 Qze2b Qz13c0 Qz19a7 Qz19ab Qze42 Qz1987 Qz13c1 Qze59.
Import Qz19ac Qz8b8.
Import Qz2d01 Qz2d00.



Import Qz1732 Qz8ad.






















Import Qz19ae Qz19a6.



Import Qz4ff.
Import Qz6aa.
Import Qz8cb.



Import Qzcb8.

Import Qzcca.
Import Qz8c5.


Import Qzddf Qz8c4 Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda.
Import Qzddb Qzde6.
Import Qzde9 Qzdeb Qzdec Qzdf1.
Import Qzdfb.
Import Qze16.


Import Qzd61.




Import Qz89a.

Import Qzccc.
Import Qz19b3.

Import Qz8c7.

Import Qzcbf.
Import Qzd5c.





Import Qzd5e Qzce0.


Import Qzd63 Qz10e3 Qzd5d Qzd64.
Import Qz176d Qz19b7.


Import Qz6ad.

Import Qz44f Qz8eb.
Import Qzcc1 Qzcc3 Qzcc2.
Import Qz8cc.
Import Qz1393.
Import Qz19b6 Qz19b5.


Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz32a Qze7.
Import Qz3b5 Qze6.
Import Qz3b6.
Import Qz2db Qz2f0.
Import Qz2f1 Qz2f2.
Import Qz19ba Qz19bb Qz2cfd.

Import Qz207f Qz207e.
Import Qz1d30 Qzdbc Qz899 Qzef.
Import Qz19b4 Qz4a1 Qzd75 Qzdbf Qzd76 Qzdc3.
Import Qz382 Qz8ae Qz1fe3 Qz19d1 Qzd66.
Import Qzd62 Qz107e Qz1e08 Qz15c2 Qz1003 Qz1397 Qz1620 Qz6a5.
Import Qz1d1b.
Import Qzeed Qzebc Qz11ab Qze96 Qzddd Qzc0c Qz19d2 Qzeb3.
Import Qz1fdb.

Import Qz1fde.
Import Qz1fe1 Qz1fe6 Qz2d04 Qz1d54 Qz1ea3 Qz18b0 Qz1e2f Qz1d52 Qz1010 Qz1f54.
Import Qz776 Qz1fe0 Qz1fdd Qz4a6.
Import Qz1dc2 Qze14 Qze11.
Import Qzf54 Qz1659 Qz2d02 Qz14a.

Import Qzdbd Qz1fe5 Qzf45.
Import Qz2d05.
Import Qzf31.
Import Qz170e Qz16af Qz170b Qzf0d Qz150a Qz1d2a Qz140e Qz670.
Import Qz2d07 Qz1d2b Qz1345.
Import Qz1e32 Qz2d06.
Import Qz473 Qzaad Qz479 Qz2ec Qz3e4 Qze1 Qz17b Qz17a Qz149 Qz173.
Import Qz1731 Qze7c Qz4b7 Qz186f.
Import Qz1da Qz18ae Qz18af Qz18b1 Qz18b2 Qz18b3 Qz308c Qzf1b Qzaaf Qzaae Qzab0 Qzaaa Qz31e Qze7b.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz612 Qz477 Qz50 Qz618.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz610 Qz61d.
Import Qz621 Qz86f Qz620.
Import Qz870 Qzaa2 Qzaa3.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import Qzab3.
Import Qz8b5 Qzd0e Qze07.
Import Qze08 Qzac9 Qz4a2.
Import Qzd04 Qzd05 Qzd06 Qzd07 Qzcfa.
Import Qzab4 Qzd08 Qz6b4 Qzd0d Qz63.
Import Qz4cb Qz491 Qz48f Qz48e.
Import Qz5d5 Qz330 Qz2bc Qz197 Qz56.
Import Qze33 Qz4e8 Qz378 Qzdc0 Qzdbe.
Import Qz31b Qz1c6 Qz320 Qze0 Qz301 Qz897 Qze34 Qzd0f Qze35 Qz2e9.
Import Qz1c7 Qz4f Qzddc Qze50 Qz771 Qz32b.
Import Qz51 Qze5b Qz8af.
Import Qze91 Qzd7b Qz49e Qze43.
Import Qz1597.
Import Qz171a Qz18a3 Qze01 Qzd0b Qzd0a Qz60f Qz2b5 ProtectedGlobal Qz17c Qz456 Qz45c Qz1e Qze3.
Import Qz18ad Qz18a5 Qz1fc7 Qz1ff6 Qz18a2 Qz18a4 Qz19a5 Qz36d Qz10.
Import Qze99.
Import Qzd65 Qzef6 Qzf0c Qz1763 Qze97 Qz1344 Qzf1f Qz6f5 Qz158 Qzd4 Qz4a Qzde Qzc08 Qzf20 Qz159 Qzd78 Qz321 Qz81 Qz5 Qz3 Qz8b1 Qze6f Qz1733 Qz172d.
Import Qz36e.
Import Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz1af Qz54 Qz3df Qz3d1 Qz3d2 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz4ab.
Import Qze61 Qzabb Qze60 Qze5f.
Import Qze62 Qzf67 Qzf68 Qz3dd.
Import Qz2cfe.
Import Qz55 Qz1 Qz2ac Qz3b4 Qz328 Qz896 Qz3ba Qz3b7 Qzf7 Qz2ea Qz3b8 Qz8b7 Qzf69 Qz8c Qz1d3 Qz8f Qz133c Qzf26 Qzf21 Qze93 Qz331e Qz3dc Qz3e2 Qz890.
Import List.
Import Qz2ac Qz331f Qz3490 Qz8c Qz1d3 Qz8f Qz133c Qzf26 Qz331e Qz890.
Import Qz8b7 Qzd4 Qzf69 Qz1 Qzde Qz3495 Qz3b8 Qzf21 Qz3ba Qz1da Qz3b7 Qz5d5 Qz3dc Qze93 Qz81 Qz54 Qz55 Qz896 Qz321 Qzf7 Qz2ea Qz3b4 Qz328 Qz3e2 Qz5 Qz1e Qz3493 Qz3499.
Import Qz349a Qz349b.
Import Qz307b Qz3082.
Import Qz308b Qz308a Qz30a7 Qz30a8 Qz30b1 Qz377e Qz3079.

Import Qz3320 Qz331f Qz30ad Qzc08 Qz8b7.
Import Qz3491 Qz18b3 Qz308c Qz1fe6 Qz1f3e Qz1ecd.
Import Qz3493 Qz3494.
Import HostMemory.
Import Qz34eb Qz207e Qz348f Qz34b7 Qz34b3 Qz349a Qz34bb Qz34b8 Qz34b9 Qz34bc Qz2d79 Qz34b6 Qz2dfe Qz34d8 Qz34df Qz34e5 Qz34ed Qz207f.
Import Qz1f3e Qz1fe5 Qz34bd Qz2d0f Qz5d5 Qz1fe6 Qz1ecd Qz18b3 Qz308c Qze3 Qz5 Qz2d78 Qz2d05 Qz34be Qz2f7e Qz1e Qz2f0b Qz2e92.
Import Qz3495 Qz3494 Qz34bf Qz24b3 Qz2f70 Qz2f6f.
Import Qz30ae Qz1ecf.
Import Qz37cd Qz3a39 Qz34b2 Qz34a1 Qz3490 Qz3491 Qz349c Qz3946 Qz30b1 Qz3493 Qz3499.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import words.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).

(* A root launch keeps the linked child rows, whatever route built the message.
   Only the table regions during the value transfer are left to the caller. *)
Theorem root_start_links input ctxt s0 k lower (x y:St) child rec bs pl rows n bo arr tx log builder msg fence first (a b:table_instance):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
setter_tables_from start(lower+1) ->exited_authorizations start lower ->timed_transfer_sites start lower ->
reached Qz1e.entry_call start process_launch_tail x ->evaluate(start_call,x)=(None,y) ->lower<=clock y ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->startup_stack x child rec ->
linked_driver_memory x bs pl rows n bo arr tx log builder msg fence first child a b ->
(forall en z outcome,reached Qz1e.entry_call start prologue en ->state_frame en=state_frame x ->
evaluate(prologue,en)=(outcome,z) ->prologue_exit outcome ->lower<=clock z ->
startup_move_regions en lower child rec bs pl rows n bo arr tx log builder msg fence first a b) ->
linked_frame_state y child rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D start U P Se Auth Sites Rx Sy Ly Fr Lo Gap Stack Lx Moves.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
pose proof(returned_discard_has_clock _ _ _ _ Sy)as Tick.
destruct(ordinary_call_exit _ _ _ _ _ Sy Logic.I)as(vs & body & args & sh & ret & last & [= <-] & Look & Body & _ & Ey).
pose proof Look as Lookup;rewrite(proj1 Mx),frame_start_lookup in Look;injection Look as <- <- <-.
set(st:=set_locals FEMPTY(dec_clock x))in *.
assert(Act:reached Qz1e.entry_call start(function_body guestFn_frame_start)st).
{ refine(reached_child _ _ Qz321.start_call x _ _ _
(called_run _ _ _ _ _ _ One _)).
- exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _)).
- exists [];exact(conj eq_refl(conj Lookup Tick)). }
rewrite Ey in Ly|-*.
refine(linked_frame_transfer last (set_locals(locals x)last) child rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl _).
refine(linked_start_exit st last child rec ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Fr Lo Gap _ _ Body).
- exact(linked_frame_transfer x st child rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl (conj Stack Lx)).
- intros en z r Inside Frame Call Good Time.
pose proof(reached_trans _ _ _ _ _ _ Act Inside)as At.
pose proof(N.le_trans _ _ _ Ly Time)as Cut.
pose proof(Moves en z r At Frame Call Good Cut)as Move.
assert(CutX:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Sy)as B;rewrite Ey in B;exact(N.le_trans _ _ _ Ly B)).
refine(linked_prologue_writers en lower child rec bs pl rows n bo arr tx log builder msg fence first a b z r
(path_mapped _ _ _ _ M At)
(linked_frame_transfer x en child rec bs pl rows n bo arr tx log builder msg fence first a b Frame(conj Stack Lx))
Call Good Cut _ _ _).
+ exact(linked_move_regions en lower child rec bs pl rows n bo arr tx log builder msg fence first a b
(path_mapped _ _ _ _ M At) Fr Gap
(root_transfer_high_timed_exited input ctxt s0 k lower x en r z child rec D U P Se Auth Sites
CutX Rx (proj1 Stack)(proj1(proj2 Stack)) At Frame Call Good Cut) Move).
+ exact(root_linked_emitter_timed_exited input ctxt s0 k lower x en r z child rec bs pl rows n bo arr tx log builder msg fence first a b
D U P Se Auth Sites CutX Rx (proj1 Stack)(proj1(proj2 Stack)) At Frame Call Good Cut).
+ exact(linked_pre_regions en lower child rec bs pl rows n bo arr tx log builder msg fence first a b input ctxt s0 k D U P At Fr
(root_precompile_cells en lower child rec bs pl rows n bo arr tx log builder msg fence first a b input ctxt s0 k D At Fr)).
Qed.

(* The value transfer reads the address rows of the message, which every launch has at the later facts. *)
Theorem root_launch_links input ctxt s0 k lower (x y:St) child rec bs pl rows n bo arr tx log builder msg fence first (a b:table_instance):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
later_system_returns start(lower+1) ->later_transaction_returns start(lower+1) ->timed_package_residuals64 start(lower+1) ->
setter_tables_from start(lower+1+1) ->completed_authorizations start(lower+1) ->timed_transfer_sites start(lower+1) ->
reached Qz1e.entry_call start process_launch_tail x ->evaluate(start_call,x)=(None,y) ->lower+1<=clock y ->lower+1+1<=clock x ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->startup_stack x child rec ->
gas_cell x child 112=Word msg ->
linked_driver_memory x bs pl rows n bo arr tx log builder msg fence first child a b ->
linked_frame_state y child rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D start U P Systems Txs Pack Se Au Sites Rx Sy Ly Lx0 Fr Lo Gap Stack PtrX Lx.
refine(root_start_links input ctxt s0 k (lower+1) x y child rec bs pl rows n bo arr tx log builder msg fence first a b
D U P Se (proj1 Au) Sites Rx Sy Ly Fr Lo Gap Stack Lx _).
intros en z r At Eq Body Good Cut site args u als art rv v Here Visit Entry Move Time Live.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
assert(Ev:active_child en child)by(change(active_child(state_frame en)child);rewrite Eq;exact(proj1 Stack)).
assert(Ptr:gas_cell en child 112=Word msg)by(change(gas_cell(state_frame en)child 112=Word msg);rewrite Eq;exact PtrX).
assert(NQ:~quiet_transfer en msg).
{ intro Q.
assert(NE:r<>Some Error)by(intro H;subst r;contradiction).
destruct(prologue_domains en z child msg r Ev Ptr Body NE)as(D1 & D2).
exact(quiet_excludes_move_ether en u site args child msg (path_code _ _ C _ _ At) Ev D1 Ptr D2 Q Visit Here). }
destruct(prepared_message_root_exited input ctxt s0 k x (lower+1) D U P Se (proj1 Au) ltac:(lia) Rx)
as(ev' & rec' & Root & _).
pose proof Root as(E1 & E2 & _).
pose proof(proj1 Stack)as Evx;pose proof(proj1(proj2 Stack))as Curx.
unfold active_child in Evx;rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof(launch_rows_direct input ctxt s0 k lower x en child rec msg D U P Systems Txs Pack Se Au Lx0 Rx At Eq Root Fr Lo Gap Ptr NQ)as Index.
destruct(stable_key_root input ctxt s0 k (lower+1) en child msg site args u als art rv v bs pl rows n bo arr tx log builder fence first
D U P At Ev Fr Ptr Index Here Visit Entry Move Time (proj1(proj2 Live)))as(Tables & Warm).
exact(conj Tables(conj (proj1(proj2(proj2 Warm)))
(stable_warm_linked u v bs pl rows n bo arr tx log builder msg fence first child a b (proj2 Live) Warm))).
Qed.
End Qz3f0d.

Module Qz3f0e.
Import Qzd4.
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
Import Qze5c Qz1870 Qz2e5 Qz3de Qz450 Qz326 Qz1da Qz1b4 Qz1b3.
Import Qz1881 Qz1874 Qzf Qzf46 Qz740.
Import Qz1898 Qz18a2 Qz171a Qz18a4 Qz1597 Qze93 Qz5f7 Qz63 Qz1880 Qz6b4 Qz189a Qz771 Qz36e Qz328 Qze6f Qz3d2 Qze34 Qz32b Qz51.
Import Qz18a5 Qzc Qz10 Qz8b4 Qze63 Qz3df Qz55 Qzd78 Qz8f Qz49f.
Import Qz60d Qz60c Qz477 Qz4f5 Qz56 Qz31b Qz479 Qz165f.
Import Qz1f53.
Import Qz1.
Import Qz1b61 Qz2c5 Qze86 Qz50 Qz4a Qz473 Qz2c2 Qz8b1 Qz1010 Qz186f Qze3 Qz718 Qze76 Qzf2.
Import Qz1b62 Qz1971 Qz1240 Qz616 Qz17c Qz3e4 Qz17a Qz1218.
Import Qz18ac Qz329 Qz173 Qz1b60 Qz1ec8.
Import Qz3c9.
Import Qzf56.
Import Qzd4 Qz3 Qz2ec Qzde Qz8c Qz197a Qz5d5 Qz3dc Qz1b5f Qz1ecd Qze1 Qz81 Qz54 Qz321 Qz3e2 Qz5 Qz1e Qz1732 Qz1872 Qz60e Qz1ece.
Import Qz18b1 Qz18b0 Qz60b Qz618 Qz36d Qz4e8 Qz172e Qz172f Qzd0e Qz18b3 Qzf1b Qz621 Qz18 Qz23 Qz2ac Qz31e Qz1ba3.
Import Qz8b3 Qze5f Qz1bea.
Import Qz18bd Qz60f.
Import Base.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.
Import Qz185e Qz1ec7 Qzd4 Qzde Qz3d2 Qz8b1 Qz3dc Qz1ec8 Qz18bd Qz1af Qz150a Qz60f Qz1ec9 Qz8d7 Qz55.
Import Parameters.
Import extra.
Import Qz14f9 Qz12a1 Qze50.
Import Qz1ecd Qz18b3 Qz1ba3.
Import Qz1bd8 Qz1ecf Qzd04 Qzcf9 Qzcf8 Qz150a Qz17a Qzab0 Qzaaf Qzcf7 Qzaae Qz68 Qz450.

Import Qz1ed0.
Import Qz1fe6 Qz1872 Qz1871.
Import Qz123e Qz1b5e Qz18c0 Qz18bc Qz124a Qz2ec Qz60e Qz1232 Qze89 Qzfcf Qze78 Qz318 Qz1732 Qz18bf Qz5d5 Qz6f8 Qz321 Qz3e2 Qz60f Qz60b.
Import Qz54 Qz186f.
Import Qz172e Qz1010.
Import Qz195d Qz1b60 Qz1b5b Qz60d Qz172f Qz4a Qz18bd Qz8b1 Qz18.
Import Qz18ac Qz3c9 Qz2c2 Qzc14 Qz50 Qz8b8 Qzc.
Import Qz60c Qz479 Qz55 Qz3dc Qz4ac Qz1e Qz81 Qze1 Qz5 Qz3 Qz31e Qze3 Qz473 Qz477 Qz616 Qz1971 Qz197a Qzde Qz17c Qz3e4.
Import Qz8c Qze5f Qzd4 Qz1be9.
Import Qz1fe8 Qz1fef.
Import Qz1240.
Import list.
Import Qz195f Qz616 Qz1212 Qz122c Qz122d Qz1960 Qz1961 Qz1962 Qz1963 Qz1965 Qz196a Qz1970 Qz124a Qz1232 Qz1210 Qz1024 Qz1218 Qzfcf SiteEm.
Import Qz1971 Qz1fe8 Qz1fe9 Qz1fea Qz1feb Qz1fec Qz1fed.
Import Qz197a.
Import Qz1b5f Qz1b61 Qz1ff0 Qz1fee Qz18bd Qz1ed0 Qz1732 Qz172f.
Import Qz18a5.
Import Qz3e3 Qz195d Qz12c1 Qze5c Qz12d3.

Import Qz8af Qz8b2 Qz321 Qz895 Qz703 Qz1c6 Qz8f.

Import Qz472 Qz46f Qz40 Qzf03.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf42 Qzf2e Qze97.
Import Qzf45.
Import Qz12d4 Qz12d2 Qze70.
Import Qz12d5 Qz12d7.
Import Qz12d9.
Import Qz12da.

Import Qz18ae Qz186f Qz1874.
Import Qz1bb1 Qz1bb2.
Import Qz1bb7.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz8b1 Qz8b5 Qz1da Qz1b3 Qz81 Qz54.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63.
Import Qz157c Qz157e.
Import Qz86b Qz86d Qz1958 Qz466 Qz740 Qz1b4 Qz60b Qz1959 Qz1ba3 Qz1b9b Qz5f7 Qz3d1 Qz1bd Qz759 Qz749 Qz741 Qz89d Qz6f6 Qz3d0 Qz1af Qz3c3 Qz2e2 Qz8ad Qz6f8 Qz74a.
Import Qz1ba4 Qz3be Qz4b6 Qz1957 Qz3ca.
Import Qz1ba5 Qz1ba6 Qz1af9 Qz3de Qz1ba7 Qz1ba9 Qz1baa Qz1af0 Qz1bab Qz1bae.
Import Qz1b72 Qz1aea Qz1582 Qz189e.
Import Qz1bb0 Qz1b07 Qz127b.
Import Qzf47 Qz31b.
Import Qz1fc4 Qz15aa Qz1ff1 Qz1fce Qz1bb4.
Import Qz15a3.
Import Qz1ff2.
Import Qz1ff3 Qz1fd9 Qz1fda Qz1f3e Qz1ff4.
Import Qz18b3 Qz5d5 Qz18ad Qz1bb3 Qz1b73.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fc3 Qz1fbc Qz1882 Qz1881 Qz6f8 Qz1874 Qz89d Qz1ed0 Qz1ecd Qz1ecf Qz1fcf Qz1fd0 Qz60b Qz1fd1 Qz1fcd Qz1898 Qz1959 Qz1fcc Qz1f7 Qz1f0 Qz1f1 Qz208 Qz19fb Qz19fe Qz1454 Qzcb8 Qz8ad.
Import Qz1ff5.
Import Qz1fe6 Qz1ff6 Qz1fe5.

Import Qz1bd8 Qz8af Qz18b1 Qz18ae Qzd04 Qz150a Qz18b3 Qz1e Qz18 Qz3 Qz5 Qz81 Qz4a Qz450 Qz23 Qz1 Qzd4 Qze3 Qz54 Qz3dc Qz618 Qz621 Qzaae Qzcf7 Qzab1 Qzab0 Qzaac Qz1bd7 Qz1bd3 Qzaa5 Qz870 Qzaa4 Qz31e Qzaa6 Qz610 Qz18ad Qz1bb4 Qz1ba3 Qz1bb7 Qz5d5 Qz36d Qz17a Qze1 Qzaaf Qzcf8 Qzcf9 Qz17c Qz3e4 Qz1bb3 Qz1b73.
Import Qz8b1 Qz55 Qz1fc5 Qz15aa Qz15ac Qz8c Qz1b3 Qz1b0 Qz1bd Qz1a9 Qz1b9 Qz189e Qz1893 Qz188a Qz1da Qzc Qz10 Qzde Qz2ec Qz63 Qz2c.
Import Qz1fc7 Qz1fc6 Qz1f3e.

Import Relations.
Import Qzfb4 Qz1b13 Qzf46 Qz1fc6 Qz5d5 Qz6f8 Qz31b Qz189a Qzf47 Qz1b4 Qz1b3 Qz1 Qz8b1 Qz4a Qz6f5 Qz2e2 Qz1bd Qz3b9 Qze3 Qz2ac Qz1fce Qzd4 Qzf Qz2e5 Qz3de Qz1fc7 Qz3cf Qz2eb Qz1da.
Import Qz1ff3.
Import Qz1957 Qz1958 Qz60b Qz1874 Qz1882 Qz71b Qz86b Qz3d1.
Import panSem.
Import Qz6ed Qz6f5 Qz86b Qz71b Qz1374 Qz63 Qz6b4 Qz60f Qze6f Qz1597 Qzde Qz4a Qzd4 Qz3b9 Qz50 Qz54.
Import Qz1890 Qze93.
Import lemmas.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.


Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f.
Import Qz325.

Import Qz487 Qz1310 Qze6f Qz1303 Qz12fe Qz8b1 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314.
Import Qz713 Qz492 Qz494 Qz48c Qz1316 Qz2dd.
Import Qz496 Qz17b Qz2b2 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz133b.
Import Qz133e Qz1347 Qz1348 Qze67 Qz133f.

Import Qz48a.
Import Qz12d2 Qz5d5.
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qzfa2.
Import Qz1958 Qz127b.
Import Qz1f4d Qz1bb4 Qzf46.
Import Qz189e.
Import Qz1959 Qz1957 Qz188f.
Import finite_map alist.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz2ac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qz208 Qz1e Qz63 Qz218 Qz278 Qz281 Qz285 Qz283.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz1b4 Qz1b3 Qz2c9 Qz2c7 Qzd4 Qz80 Qzf Qz73.
Import Qz2ca.
Import Qz2e2 Qz3b9.
Import Qz2ea Qz3c2 Qz3cf Qz3cb.
Import Qz3d1 Qzcb Qz107 Qz147 Qzb5.
Import Qz60a Qz469 Qz3e0.
Import Qz60b Qz1893.
Import Qz1bb3.
Import Qz1f4e.
Import Qz31e Qze1 Qz319 Qz458 Qz456 Qzd09 Qz61c Qz36d Qz2df ProtectedGlobal Qz31c Qz60f Qz45c Qz45f Qz3e3 Qz318.
Import Qz17b Qze3 Qz31b Qzd0a Qz332 Qz459 Qze78 Qze81.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import alist.
Import panProps.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz7b Qz26 Qz38b Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz44d Qz44b.
Import Qz2f0 Qz2f1.

Import Qz313 Qz2f4 Qz2dc Qz2e0.
Import Qz45b Qz45f Qz454.
Import Qz1b4.
Import Qz5d7 Qz32d.
Import Qz5d8 Qz5f6 Qz460.



Import Qzd1 Qzf4 Qz5c Qzf5.
Import Qzf6 Qz122.
Import MessageFields Qz4e.
Import Qz1cf Qz1d0.
Import Qz2b7.


Import Qz2e1.


Import Qz13d0.
Import Qz13d1.
Import Qz13d2.
Import Qz36d.
Import Qz13d3 Qz327.
Import Qz9c Qz40 Qz50 Qz51.
Import Qz185 Qz191 Qz1a7 Qz18f.
Import Qz167 Qz18d Qz11.
Import Qz12f2 Qz142d.
Import Qz1ae.
Import Qz1af.
Import Qz1b0 Qz1b2.
Import Qz469.



Import Qz1f4e Qz1ff7 Qz46f.
Import Qz12d5.
Import Qz1959 Qz1ae9.
Import Qz1b70 Qz1afc Qz1af5 Qz1af8 Qz1afa.
Import Qz1b0f Qz1b07 Qz127b.
Import Qz1b16.
Import Qz1b13 Qzfb0.
Import Qz189b Qz1591 Qz491 Qz48e Qz1593.
Import Qz1ff8 Qz1aea Qz1b72 Qz1bb4 Qz1bb3.

Import Qz1ff9 Qz472 Qz1af9.
Import Qz1578 Qz157b.
Import Qz1580 Qz1585.
Import Qze70 Qz157d Qz1595 Qz159f Qz15a0.

Import Qz15af Qz1981 Qz15b0.
Import Qz1afd Qz1982 Qz189f Qz1893 Qz1376 Qz1375 Qz1374 Qz188c Qz1899 Qz188a Qz1377.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qzf05 Qz4f6.
Import Qz74d Qz74e Qz757.
Import Qzf08 Qzf09.
Import Qz1afe Qzf0a Qzf2e Qz189e.
Import Qz1bb2 Qz1b73 Qz5f7 Qz189a.
Import Qz1ffb Qz1ffc Qz1582.
Import BBJump Qz1ffe Qz1594.
Import BBSwap Qz2000.
Import Qz2001 Qz2002 Qz1fc6 Qz15ac.
Import Qz2003 Qz2004.
Import Qz2005 BBPc.
Import Qz2006 Qz2007 Qz1ac2.
Import Qz2008 Qz2009 Qz200a Qz200b Qz1be3 Qz1bb6 Qz1bb7 Qz1b1b Qz1b24.
Import BBCopy Qz2065.
Import Qz1454 Qz64f Qz1238.

Import Qzea0 Qz16f2 Qz60c.
Import Qz1715.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz1681 Qz1576 Qz1ba.
Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz14a Qzd87 Qzdb0 Qz1717 Qz1722 Qz1723.
Import Qz1b39 Qz1218.
Import Qz1b3c Qz1b3a Qz1b3b Qz1263.



Import Qz46e Qz46d Qzf42 Qzf3d Qz46c Qz1bc Qz1c Qz464 Qz46b Qz2e4 Qzf43.
Import Qz15c0 Qzf44.
Import Qz320 Qz325 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d.
Import Qz171e Qz201a Qz1713 Qz150a Qz15c4 Qz1712 Qz1710 Qz170f Qz171a.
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

Import Qzdca Qz11fd.

Import Qz41a Qz41b.
Import Qz1386.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz382 Qz1384 Qzdf7 Qz6ac Qzd52.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzf83 Qzf13 Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz1540 Qz1524.
Import Qz1382.
Import Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz143c Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzeed Qzef0.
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
Import Qz1668 Qze9f Qzeb3.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1568 Qz1ba.
Import Qz167d Qz16f1 Qz1680 Qz167f Qz16f4.
Import Qze68 Qzea0.
Import Qzddd.
Import Qze67 Qz4c0.
Import Qz100c.
Import Qze66 Qz16f5.



Import Qz1d0.
Import Qz11 Qz131c Qz712 Qz2b.
Import Qz131d Qz18f Qz1325 Qz18d.
Import Qz5d9.

Import Qz1bca.
Import Qz1326 Qz1bcf Qz202c Qz165e.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz4f9 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qze77 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz101d Qzfbf Qz1017 Qz17d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz1c6 Qz100d Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211 Qz11f1 Qz120d Qz1212.
Import Qz122d Qz122e Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz389 Qzc8d Qz122f.
Import Qz202b Qz1230.
Import Qz1714 Qz2013.


Import Qz202f Qz2030 Qz2031 Qz2032.
Import Qz2018 Qz2033 Qz2034 Qz1b3d.
Import Qz2035 Qz2036 Qz48b.
Import Qz2ef Qz2037 Qz2039 Qz135a.
Import Qz203a Qz202a.
Import Qz31f Qz32a.
Import Qzf47.
Import Qzf48.
Import Qzf4b Qzef5.

Import Qz64f Qz64e Qz629.

Import Qz45a.



Import Qz203b Qz1884 Qze50 Qz1e84.
Import Qz1e85 Qz1e87 Qz1e89 Qz1ecb Qz1e26 Qz203c.
Import Qz203f.
Import Qz2040 Qz2042 Qz2017.
Import Qz187e Qzf49 Qz187f.
Import Qz3cb Qz86a.


Import Qzf3c.
Import Qz64 Qz46f Qz1b9 Qz472 Qz489.

Import Qz471 Qz1bc Qz46e.
Import Qz48d Qz49.
Import Qz48e.
Import Qz48f Qz491 Qz499.
Import Qz715.
Import Qz2043 Qz1e83 Qz716 Qz1a.
Import Qz1218 Qz1383 Qz2044 Qz6ff Qz1262 Qz7.
Import Qz2046.
Import Qz8b8.

Import Qz458 Qz45c Qze82 Qze78 Qz44f Qz740.
Import Qz60c Qz1068 Qz477 Qz150a.
Import Qz1875 Qze76 Qz46c.
Import Qz1876 Qzf4d Qzf4c Qz1238.
Import Qz46b Qz46a.
Import Qzf51.


Import Qz4eb Qz4e9 Qz4b7.
Import Qz4c4 Qz4be Qz4b9 Qze6d Qze6e Qz4bf Qz4bd Qz4bc.
Import Qz39 Qz3a.

Import Qz1e9e Qz1b6b Qz1e9f Qz1ea0 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz2b4 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd2 Qze6b Qz2dd Qz1c5 Qz12c1.
Import Qzef6 Qz1336 Qz131a Qzf4e Qz1338 Qz486 Qzebc Qzc08 Qze9a.
Import Qz10ff Qzf34.
Import Qz1349 Qz127b.
Import Qz12a6 Qz2f2 Qz332 Qz318 Qz44d Qz454 Qz453 Qz44a.
Import Qz1ea2 Qz1ea1 Qz2014 Qz2066.
Import Qz204a Qz2067.
Import Qz8ad.
Import Qz5d5 Qz1873 Qz89d Qz1874 Qz6f8 Qze3 Qzf46 Qzf4a Qzf4f Qz46d Qzf50 Qzf42 Qzf3d Qz3b7 Qz4ff Qz330 Qz316 Qz3b8 Qz31b Qz463 Qz8b1 Qz3e7.
Import Qz6e0 Qz2e0 Qz1877 Qz187d Qz630 Qz1880 Qze5c Qz1870 Qz323 Qz6f9 Qz1732 Qz8b4.
Import Qz1b6d Qz1959.
Import Qze6f.
Import Qz2c3 Qz2c0 Qz1bf Qz2b7.
Import Qz2c4.

Import Qz6b3 Qz6b4.

Import Qz6bd.
Import Qz2bd Qz6af Qz6b0.
Import Qz2be Qz1274 Qzd7a Qz76 Qz6b2 Qz6ae.


Import Qz2e3 Qz2c8 Qz2c7.
Import Qzec Qzeb Qz1b0 Qz2c.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qz2c9 Qz149.
Import Qz3bf.
Import Qz3c0.
Import Qz2ed Qz3c1 Qz3c2 Qz2ca Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9.
Import Qz3d1 Qz3cd.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55.
Import Qz3df Qz3e1.
Import Qz1da Qz321 Qz326 Qz1c7 Qze1 Qz1e.
Import Qz23.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qzd3 Qz4e8 Qz2c2 Qz3de Qz706.
Import Qz6c4 Qz2bf Qz2b6.
Import Qz1276 Qz63.
Import Qz1275 Qz1278 Qz1279 Qz1273 Qz1277 Qz6f5.
Import Qz127a Qz136b Qz1352 Qz718 Qz6b1 Qz1369 Qz1350 Qz134e Qz378 Qz1044.
Import Qz136c Qz136e Qz136f.

Import Qzf21 Qzf22 Qzf25.
Import Qzf64 Qzf26.
Import Qz1596 Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1882 Qz1885.
Import Qz1889 Qz3ca Qz3be Qz4b6 Qz2ec.
Import Qz704 Qz1b4.
Import Qz1375 Qz1893 Qz188b.
Import Qz202d Qz60f Qz86b Qz71b.
Import Qz324 Qzef Qz173.
Import Qz325.
Import Qz464.
Import Qz2049 Qz202e Qz2045 Qz465 Qz189a Qz2e5 Qzd7b.
Import Qz1881 Qz3d2.
Import Qz1f4d Qz195a Qz1b6e Qz1958 Qz188f Qz3b9 Qz466 Qz1374 Qz1597 Qze93 Qz188a.
Import Qz2068 Qz2006 Qz450 Qz2028.
Import Qz2069.
Import Qzd0 Qza1 Qz67 Qz20 Qz14a Qz42.
Import Qz19 Qzf0.
Import Qz14c Qzf4 Qzd1.
Import Qz14d Qz41.


Import Qz160.
Import Qz14f Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.

Import Qzf2.
Import Qz562 Qz561 Qz51e.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz6c8 Qz151 Qz14e.
Import Qz169 Qz155 Qz639 Qz17e Qz1c Qz6cc.
Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.
Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.
Import Qz135e.
Import Qz1362.
Import Qz1363 Qz1272 Qz1866.
Import Qz64c.



Import Qz4bd.
Import Qz1576 Qze6c.

Import Qzf64.
Import Qzfb1 Qz1886 Qz1882.
Import Qz1887 Qze66 Qze6e Qzf23 Qze6d Qz4c4 Qz4c0 Qzf24.
Import Qz190 Qz4c6.


Import Qz1784.
Import Qz1321.
Import Qz1982.

Import Qz1b28.
Import Qz75.
Import Qz1b34 Qz1b2b Qz1577 Qz2ef Qz19d2 Qz1b33 Qz1b2a Qz18b4 Qzfbb Qz123d Qz1b16 Qz49.
Import Qz4b5 Qz1b1d.
Import Qz1b38 Qz15b0.
Import Qz1b43 Qz1b48.

Import Qze68 Qz1b47 Qz1ca Qz1984.


Import Qz1b27 Qzfcc Qz1a8 Qz1197 Qz1abc Qze6a Qz17d Qz165e Qzf98.
Import Qz1b4b.
Import Qz1b4e.


Import Qz1b4f Qze01 Qz1b50.

Import Qz1af7.
Import Qz1b54.
Import Qz1ae8 Qz1582 Qzf33.

Import Qzf27.
Import Qz12d3 Qze70.
Import Qz12d4.
Import Qz470 Qz899.
Import Qz1d11.
Import Qz206a Qz206b Qz2008 Qz2069.
Import Qz1ac0.
Import Qze89.
Import Qz1011 Qz978 Qz1b58 Qz370.

Import Qz4bc Qzd1 Qzdd Qz4b9 Qz51.
Import Qzf21 Qzf06.
Import Qz1305 Qz1303.
Import Qz1b44 Qz48b Qz3c6 Qz4e8 Qzd0e.
Import Qz1b59 Qz132e.
Import Qzf61 Qzf26.
Import Qz12fe Qz15a6 Qzdde.
Import Qz1b3f Qz1b5c Qzdbc.
Import Qzf59.
Import Qzf57 Qzf5c.
Import Qzf5d.
Import Qz1369 Qz1279 Qz170f.

Import Qz18a4 Qz195a Qz463.

Import Qz18a5 Qz18ad Qz60f Qze82 Qz458 Qz45c Qz12a6 Qz321.
Import Qz195c.
Import Qz195b Qz461 Qz2c5.

Import Qz18ac.
Import Qze91 Qz49e Qz2c4 Qze43 Qz4b6 Qz378 Qz68 Qz2c2 Qz704 Qze72 Qzd7b.

Import Qzd78 Qzf5e Qze75 Qza1 Qzf3 Qz4d.

Import Qzf56.
Import Qz88c.

Import Qz1d1 Qz1d2 Qz3e6 Qz3e7 Qz3e5 MessageFields.


Import Qz1b5d Qz1b62 Qz172f Qze86 Qz136c Qz197f Qz172e.
Import Qz1b63 Qz18bd Qz3dc Qz1980 Qz10ff.
Import Qzf6b Qz86c Qz2c0.
Import Qz8b1.

Import Qz6c0 Qz135f Qz6ba Qz1273 Qz1271 Qz6b7.
Import Qz1895 Qz1897 Qz189b Qz157c Qz1894 Qz1372 Qze6f Qz4b7.
Import Qz189c Qz189d Qz1587 Qz1594 Qz2ee Qz3c8 Qze63 Qz3c9.
Import Qz159b Qz159a Qz1596 Qz1597.
Import Qz1889 Qz1881 Qz6f5.

Import Qz1867.
Import Qz18a0 Qz1899.
Import Qz1b65 Qz1376 Qz188c Qz136f Qz1377 Qz188e.
Import Qz1374.
Import Qz1b64 Qz1be8.
Import Qz1bea Qz1240 Qze5f Qz171a.




Import Qz1b4c Qz491 Qz48e Qz48f Qz490 Qz1cd Qz101f Qzd7f.
Import Qz1b4a Qz1bee Qz1b49 Qz712 Qz1c.
Import Qz188b Qzf46.
Import Qz1981 Qz1b42.
Import Qz1be7 Qz1be6 Qz186f Qz1b67.

Import Qz1c18 Qz1c17 Qz165f.
Import Qz872 Qz479 Qz71b.
Import Qz2e5.
Import Qz1b6c Qzf2 Qz1b9 Qz133e Qzf0c Qz1349 Qz1364.
Import Qz1959 Qz1b6e Qz1311 Qz188a Qz1375.
Import Qz1afe Qz188f Qz1957 Qz189f Qz189e.
Import Qz1aff Qz1aea Qz1ae9.
Import Qz1958 Qz1b66 Qz1893 Qz1b68.
Import Qz1b08 Qz1afc Qz1afa Qz1b4.
Import Qz1b6f Qz1aa2 Qz1af8 Qzf0d Qz1828 Qz1af5.
Import Qz1b10 Qz1ab1.
Import Qz1b71 Qz1b70.
Import Qz1b11 Qz1b0f Qz1b73 Qz5f7.
Import Qz1b1c Qz1b1b Qz1bb7.
Import Qz1b1e Qz1ac2.
Import Qz1b25.
Import Qz1b24.
Import Qz1bbe.
Import Qz1be5 Qz1be4 Qz1be3.
Import Qz1b36 Qz1b35 Qz1b29 Qz1983 Qz1010.
Import Qz1b56.

Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz40.

Import Qz473.
Import Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde.
Import Qz486 Qzd3.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz3d1 Qz2e3.


Import Qz1beb Qz1b51 Qz1b4d Qzf0 Qz3de Qze50.
Import Qz498.
Import Qz12c1 Qze93.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzc Qz10 Qz11 Qzc7 Qz80 Qzcf Qz106.
Import Qz1cc Qz1c7.

Import Qz1bec Qz1b26.
Import Qz67d.

Import Qz1c29 Qz1bef Qz12d2 Qz1c2a Qz1bed.
Import Qz1c1a Qz1c19 Qz1c1b.
Import Qz1c1c Qz1c1f Qz1c20 Qz1c1e Qz1c1d.
Import Qz1c21.
Import Qz1c2b Qz1c22.
Import Qz8c3 Qz515.
Import Qz5ae Qz50e Qz5b7 Qz640 Qz63e.
Import Qz16b Qz873 Qz50 Qz5b2 Qz5b6 Qz189 Qz54b.
Import Qz679 Qz384 Qz15a Qz5b0.
Import Qz8d5 Qz672 Qz662 Qz8d6.
Import Qz3ba Qz8cc Qz8d8 Qz3b7.
Import Qz66f.
Import Qz150 Qzcde Qzaa1 Qz4f5 Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0.
Import Qzdf1.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzeff.

Import Qzf83 Qzebc.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qz12ae.
Import Qz8b7.
Import Qzd65 Qze99.
Import Qz2f2 Qz197 Qz12ac Qz455 Qz129b Qz12ab Qzd6f Qzdda Qzcee Qzd14.

Import Qzcc9 Qz8d7 Qzd13 Qz8e9 Qze78 Qz8e8 Qzc74 Qzab6.
Import Qz1c4a.
Import Qz6a8.
Import Qzd5d.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz7 Qz18.
Import Qze3 Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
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
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Ast HostMemory.
Import Qz1c49 Qz12a0 Qzbfc Qz12ab.
Import Qzf6e Qz2c8 Qzf6f Qzf71.
Import Qzebd Qzec2 Qzf76 Qzeed Qzd62 Qz4e8.
Import Qzf7a Qzed2 Qze9c Qze96.
Import Qzed5 Qzf7c.
Import Qzef0 Qzf7d Qzf7b Qzf14 Qzf13 Qzf15.
Import Qzf83.




Import Qz185e.
Import Qz8d5.
Import Qz663 Qzc07.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd64 Qzd6f.
Import Qzd71.
Import Qzdf2 Qzd60.

Import Qzdf4.
Import Qzf0f.

Import Qzefe.
Import Qze19.
Import Qzdda Qz197 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.

Import Qze31 Qze32 Qze3f.
Import Qze41 Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qz8f2 Qz1287.
Import Qze1c.

Import Qz1296.
Import Qz12b4 Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be.
Import Qzeb2.
Import Qze98 Qz1710 Qz170f Qzc0c Qzd65 Qz8c5 Qz1270 Qzc08 Qzc06 Qz11ab.
Import Qz128b Qz128d Qz128c Qz1291 Qzebc.
Import Qz1299 Qz1298 Qz127c Qz12bf Qz1293 Qz1292 Qz1828 Qz1c4b Qz1c4c.
Import Qzf84.

Import Qz56 Qz42 Qz378 Qz154 Qz384 Qz629 Qz74.
Import Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330.
Import Qz631 Qz630 Qz628.
Import Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz64a Qz50e.
Import Qz5af Qz5ae Qz54b.
Import Qz64b.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320.
Import Qz8df Qz8eb Qz6ad Qz4a6.
Import Qz8ec Qzbe7.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Import Qzcc7 Qz8e8 Qz8e9 Qzcc8 Qzab6.


Import Qzcc9 Qz129b.
Import Qz12ca Qz1c52 Qz1c53 Qz1c51 Qz1c4f Qz1c4d Qz185f Qz1c4e Qze99 Qz1297 Qz1295.

Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qz12ad Qze97 Qz1281 Qz1280 Qz127e Qzf19.
Import Qz1282 Qz129a Qz12af Qz12b2.
Import Qz1c54 Qz185d Qz1c55 Qzf79.
Import Qz187b.
Import Qz150 Qz708 Qz5bb Qz389.
Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6.
Import Qzbfd Qzcbb Qzcbc Qzc49.
Import Qzad2.
Import Qz1e Qze3d.
Import Qze0 Qz54.
Import Qz1c57 Qz1c56 Qze3e Qz906 Qzab5 Qz1c50 Qz186f.

Import Qz2b5 Qz36d Qz1da Qz55 Qzc Qz10.
Import Qz76 Qzbce Qz12c6 Qz334 Qz12c5.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz17a.
Import Qz2f2.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qz159 Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.
Import Qz8f6 Qz362 Qz170.
Import Qz3ad Qz333 Qz332 Qz8fe.
Import Qz1982 Qz189c Qz189f Qz1984.
Import Qz15b0 Qz1981 Qz1375 Qz1279 Qzf0d Qzddd.
Import Qz4f Qz2ef Qz19d2 Qz1b26.
Import Qz1011 Qz1b25.
Import Qz1b1d Qzf98 Qz1abc Qz1b1e Qze3 Qz49.

Import Qz17c Qz159b Qz159a Qz159d Qzf07 Qzf0a Qz1b9.
Import Qz1c21 Qz1c22 Qz1c1f.
Import Qz1b27 Qz1899 Qz188c Qz1b51.
Import Qz36e Qz12c7 Qzc54 Qz1c23.

Import Qzf34 Qzf36.
Import Qz11c7 Qz1ae7 Qz450 Qz23 Qz624 Qz625 Qz121d.
Import Qz1aef Qz4f5 Qz4bb Qz1c Qz1d2 Qz185 Qz1af2 Qz1af1.
Import Qz1892 Qze6a Qze68 Qz1af6.
Import Qz1af8 Qz1afb Qz1595 Qz476.
Import Qz479.
Import Qz1afc Qz1aeb.
Import Qze6e Qz4c4 Qz17b ProtectedGlobal.
Import Qz1aec Qz1aed Qz4c6 Qz491.
Import Qz8c Qzed Qz744 Qzeb Qz1b3 Qz1b0 Qz1bd Qza1.
Import Qz1af0 Qz67 Qz4b5 Qzf09 Qzec.
Import Qz40.
Import Qz6e3.
Import Qz429 Qz1aee Qz190.
Import Qz1ae6 Qzf35 Qz1b07 Qz1ae8 Qz1af7 Qz60c.
Import Qz1b08 Qz1b09 Qz1b0a Qz1b06 Qz1b03 Qz1b05 Qz1895 Qz1aff Qz1889 Qz1577 Qz1576 Qz1580 Qz1582 Qze92.
Import Qz1b11 Qz1b16 Qz1b1a Qz1b1b Qz1ac0.
Import Qz5 Qz3 Qz1 Qzb Qzf99 Qz4a Qzd4 Qzde Qz18 Qze9 Qzea Qz127b Qze6f Qz6f5 Qz3c3 Qz63 Qze93 Qz2c2 Qz4d Qz68 Qz18e Qz50 Qz8b1.
Import Qz189e Qz1893 Qz188f Qz188b Qz1881 Qz188a Qz1597 Qz2ec.
Import Qz12c1 Qz9d Qz3b9.
Import Qz1b12 Qzfc1 Qz1ada Qzfc0 Qz81 Qze1 Qz2ac Qzd7b Qz51 Qz3d2 Qzd3 Qz149.
Import Qz1b13 Qz1b14.
Import Qz1b15 Qz165e Qz14f9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qz1f0 Qz1f1 Qz1f7 Qz3e1 Qz14ef Qz19d6 Qz19ea Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Import Qz1a95 Qz19fb Qz19fe Qz1454.
Import Qz1a97.




Import Qz1ab1.

Import Qz1ab9.
Import Qz1abb Qz1abe Qzf98 Qzfa2 Qz1abd.
Import Qz1abf Qz1ac2.
Import Qz1ac3 Qz1ac7.
Import Qz1ab4 Qz1ac9.
Import Qz4f6 Qze6c Qze71 Qze73.
Import Qz17d.
Import Qz1aca Qz1acb Qz1ac1 Qz1ac0 Qz12d4 Qz12d2.
Import Qz1acc Qz1017 Qz120 Qzdb Qz1acd Qz1ad9 Qzfbb Qz1595 Qz47f Qz1593 Qzfc1 Qz1ada Qzf9a Qzfb0.
Import Qz1011.
Import Qz1b1c Qz1b1f Qz1ade Qz1adc.
Import Qz1abc Qz1b1d Qz1b16 Qz49 Qz1ae2.

Import Qzc01.
Import Qz165b.
Import Qz1aaf Qz1b11 Qz1b10.
Import Qz1b1e.
Import Qz1b20 Qz4f2 Qz1b21 Qz1b22 Qz1b23 Qz1b24.

Import Qz1afe Qz15af.


Import Qz1368 Qz1352 Qz1350.
Import Qz335.
Import Qz1370 Qz1363 Qz6c0 Qz1270.
Import Qzd1.
Import Qz710 Qz1371.
Import Qz1128.
Import Qz134f Qz1d0 Qz1373 Qz136e.

Import Qzdcd Qzdd3.


Import Qz1395 Qz1321.
Import Qz1896 Qz1323 Qz1273 Qz135f.
Import Qz148.
Import Qz1279 Qz1369.

Import Qz1828 Qz170f.


Import Qze86 Qz10ff.
Import Qz18a1 Qz18ac Qz8b3.
Import Qz15b0.
Import Qz18ba Qz18b9.
Import Qz1866.
Import Qz1432.
Import Qz167 Qz12f.
Import Qz154 Qz156 Qz152 Qz86.
Import Qz155 Qz169 Qz16c.

Import Qz17e Qz183.
Import Qz14e.
Import Qz186.
Import Qz187 Qz188.

Import Qz500.
Import Qz501 Qz166.

Import Qz50f Qz5b1.
Import Qz153 Qz6b8 Qz6b7.
Import Qz6b9 Qz6b6 Qz569.
Import Qz1c5a Qz6ba.
Import Qz509 Qz507 Qz165 Qz50d Qz50c Qz164.
Import Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze9d Qze95.
Import Qze9e Qze9f Qz582 Qzea2.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qzead Qz527.
Import Qzeae Qzeb5 Qzea8.
Import Qzeb6.
Import Qzeb7 Qzeb8.

Import Qzed5 Qzee5 Qzee1 Qzee4 Qz66e.
Import Qzee9 Qzed4.
Import Qzcd5.
Import Qzef9.
Import Qzefd Qzefa.
Import Qz64c Qz334.
Import Qz1c21 Qz1c22.
Import Qzf2f Qzf30 Qzf32 Qz61f.
Import Qzf33 Qz157f.
Import Qz1889 Qz1893 Qz1881.
Import Qz1ab8 Qz1a9f Qz1ae7 Qz121d Qzcf2.

Import Qz1b6f Qz1af4.
Import Qz1aff Qz1895 Qz1aeb Qz1312 Qz476.
Import Qz1af8 Qz1374 Qz1af5.
Import Qz121e Qz11c7 Qz927 Qzd2a.
Import Qz1580 Qz1577 Qz157d Qze6b Qz1576 Qz165d Qze72 Qz165e.
Import Qz1660.
Import Qz1b08 Qz189c Qz1375 Qz1867 Qz1372 Qz1377.
Import Qz1784 Qz1b0b Qz17f8.
Import Qz1c5e.
Import Qz1ba8.




Import Qz89b Qzd79 Qz5f7.

Import Qz718 Qz6b1 Qz172e Qz172f Qz1730.

Import Qz1c60 Qz1980 Qz1376 Qz136c Qz1b5d Qz188e Qz136f.
Import Qz18bd Qz18a0.
Import Qz188c Qz189f Qz188a.
Import Qz1874 Qz1898 Qz1957.
Import Qz1be6 Qz1981 Qz1b67.
Import Qzcd0.
Import Qz957 Qzaff Qzb00 Qzaea.
Import Qz5bf Qz3ad Qz317 Qz600 Qz5fa.
Import Qz3b3 Qz333 Qz3ac Qz628 Qz876 Qz877.
Import Qz88f.


Import Qz8dd Qz676 Qz8de.

Import Qzae4 Qzae5 Qzb01 Qzae6.
Import Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qzc49.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzd59 Qzcb7 Qzd5a.
Import Qzd4f Qzd5b Qz5ad Qzc06.
Import Qzd6f Qz6a8 Qzd71.
Import Qzde3 Qzde4 Qzcdb.

Import Qz1284 Qz1285.
Import Qz1286 Qz1287 Qz128a Qz1280.
Import Qz1295 Qz1297 Qz12b4 Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qz4bf Qz4ef Qz415.
Import Qz16d Qz712 Qz1ca Qz5c.
Import Qz1cb Qz86c Qz1d1 Qz4ee Qz2c0 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3.
Import Qzf53 Qzf55 Qzf62.
Import Qzf61 Qzf65 Qzf66 Qzf64 Qzf63.
Import Qzf6b Qzf6d.

Import Qzf94 Qzf95.
Import Qz12d1 Qz12dd Qz12da Qz12e2 Qz12e7.


Import Qz12e9 Qz12cd.


Import Qzf74 Qz871.
Import Qzf75.


Import Qzf90.
Import Qzf92.
Import Qzf93 Qzf91.
Import Qzf96.
Import Qz12eb.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.

Import Qz187b.

Import Qzf44 Qz1c66.
Import Qz1cd5.
Import Qz1c17 Qz1cd6.
Import Qz1cd7 Qz1cda.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1cea Qz3be.
Import Qz1959 Qz1ceb.
Import Qz1cec Qz12d5.

Import Qz1ced.
Import Qz1cee Qz472 Qz2e5 Qz46f.
Import Qz1cf7.

Import Qz1c5c Qz1c5d Qz1c5f.

Import Qz2e1.

Import Qz1282 Qz1281.
Import Qz1c59 Qz1c4e Qz1c58.
Import Qzed Qz4b5.

Import Qz130c Qz1bf0.

Import Qz1304.
Import Qz1cf8 Qz1305 Qz1bf1 Qz1b51 Qz1c1f.
Import Qzf3b Qzf39.
Import Qz133d Qz1310 Qz130e Qz12fe Qz130f Qzf3d Qzf42.
Import Qz133e.
Import Qz1899 Qz1300.
Import Qzeff Qzf79 Qz1c4d.
Import Qzf76.

Import Qzf77 Qzf11.
Import Qzf86 Qzf87 Qzf78.
Import Qzf88.
Import Qz1296 Qz1299.
Import Qz12bc Qz12de Qz127f Qz127e Qz129a Qz12e4.
Import Qz12e6.
Import Qz18d.
Import Qzf84 Qz12e5.
Import Qz1c23 Qz189e Qz12c1 Qz127b Qz188f Qz188b.
Import Qzd70.

Import Qz14b Qze98 Qze9b Qze9a Qz5bc.
Import Qze9c Qzebd Qzec2.
Import Qzf00.
Import Qz1c3a Qz1524 Qz1556 Qz1466 Qz1844.
Import Qz1551 Qz1566 Qz1560 Qz1538.
Import Qz155d Qz16ea Qz1ba Qzd52 Qz1561 Qz153f Qz1522.

Import Qz8a9.


Import Qz717 Qz186e.
Import Qz123e.
Import Qz630.
Import Qz1c2b Qz1cfa Qz152f Qz1c2d Qz1c5b Qz1cfb Qz1197.
Import Qz31c Qz457 Qz2ef Qz2df.
Import Qz459.

Import Qz45b Qz32d Qz32f Qz32c Qz5d1 Qz5d4 Qz314 Qz5d3 Qz5d0.
Import Qz76 Qz75 Qz8 Qz4.
Import Qza Qz44c Qz9 Qz19a.
Import Qz458.

Import Qz5f3 Qze37.
Import Qz478.

Import Qze38.
Import Qzf6e.
Import ReachReturning Qzf8a.

Import Qz68.
Import Qzf1e.
Import Qz206d Qz1f22 Qz1cf9.
Import Qzf89.
Import Qze67.
Import Qzf70 Qzea0 Qze68.

Import Qzd7f.
Import Qz1a8 Qze4a Qzf22 Qz702.

Import Qzf72.
Import Qz9e Qz2b4.
Import Qz2c7.
Import ReachKey Qzf97 Qzf8c Qzf8b Qzf71 Qz2c8.
Import Qz608 Qzab1 Qz31d Qz609.
Import Qz332 Qz454.
Import Qzbcc Qz19b Qz9a Qza1.
Import Qzbcd Qz622.
Import Qzbce Qzbcf Qzcfd Qz651.

Import Qzcfe.
Import Qz4c4 Qz7 Qz494.
Import Qz6ff Qz190 Qz1c5.
Import Qz700 Qz175 Qz480.
Import Qz701.
Import Qz872 Qz1cc.


Import Qz157 Qz80.
Import Qz2071 Qzf6c Qz185 Qzf73.


Import Qzeb2 Qz508.
Import Qzed3 Qzeef Qzef5.


Import Qz2073 Qz2072 Qz2070 Qz206f Qz165f Qz1bee Qzf6f.
Import Qzf46 Qzf Qzf52 Qzf28 Qze6a Qzf51.

Import Qz1a99 Qz1a9c Qz1a9d Qz1a9b Qz46d Qzf50 Qz325.

Import Qz1aa2 Qz152b.
Import Qz1aa9 Qz1aac Qz152c Qz1aad.



Import Qz207c Qz207a Qz2079 Qz2078 BBCall Qz2075 Qz2074 Qz207d Qz1a9e Qz1aba Qz1ab5 Qz1ab3 Qz1aae Qz1aa3 Qz1ab2 Qz1a9a Qz1870.


























Import Qz2cff.



Import Qz8f2.
Import Qz8b9 Qz8d0 Qz4a5.
Import Qz453 Qz8d4 Qz6a4 Qz6a6 Qz184 Qz64a Qz874.
Import Qz67 Qz8ec.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz4fa.
Import Qzcad Qz1c2.
Import Qzc0b.



Import Qzde1 Qzde5.


Import Qze12.

Import Qze04.


Import Qz11 Qz1d2.

Import Qz13a1 Qz13b0 Qz118b Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1.
Import Qz19a2.
Import Qz8b0 Qz150f.
Import Qzc0d Qz1218 Qze63.

Import Qz16fc.



Import Qzde7 Qzde0 Qzde8.
Import Qzdf8 Qzdfc Qz5ff Qz5c0.

Import Qze44 Qze17.
Import Qze47 Qze48.





Import Qz13a9 Qzab6 Qz5bd.
Import Qze0b Qze1e Qz9a6 Qze10.

Import Qzf19 Qzf1a Qzf1c.



Import Qze30.
Import Qze22.
Import Qz1b79 Qz1b78 Qzf01 Qze24.
Import Qz1b7a Qz1b7b Qz1b7c Qz1b7d.
Import Qze52 Qze51.
Import Qze54 Qze56.
Import Qz1985.
Import Qz1196.
Import Qzdf6.
Import Qz663 Qzc07 Qz662.
Import Qzd5f.
Import Qzdda Qz455 Qz319 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import Qz672.
Import Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e.
Import Qz16b Qz5b6 Qz54b.
Import Qz384 Qz15a.
Import Qz8d6.
Import Qz8d8.
Import Qz150 Qzcde Qzaa1.
Import Qzdf0.

Import Qzdf5.
Import Qze19.
Import Qze2c.

Import Qze32 Qze3f.
Import Qze40.

Import Qzdf2 Qz8c3 Qz8d5 Qzd60.

Import Qze1b Qzdf7 Qze1c Qzdef.
Import Qzdc6 Qze23 Qze25 Qze27 Qze29 Qze09.
Import Qz316 Qz323 Qz6ce Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd.
Import Qz6fe Qz873 Qz648 Qz875.
Import Qz895 Qz898 Qz381 Qz3b1 Qz64e.
Import Qzd74 Qzd77 Qz8b2.
Import Qzcf0.
Import Qzdc1 Qzdc2 Qz8b4 Qz1b3.
Import Qz8e5.
Import Qzace Qz8c9.
Import Qzdc4.
Import Qzdc5 Qzc0 Qzc3.
Import Qzdc7.
Import Qz4d.
Import Qz906.
Import Qzb6.
Import Qz1c Qzfd Qz9d Qz16a.
Import Qze0a Qz18e.
Import Qz515 Qz5b2 Qz5b0.
Import Qze0c.
Import Qze1f.
Import Qze21.
Import Qzec Qzeb Qz1b0 Qz1a9 Qz1bd Qz2c Qzc Qz40.
Import Qz3bd Qz2e2.
Import Qzf2 Qz2c9.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca.
Import Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca.
Import Qz3cd.
Import Qz3d3 Qz3db.


Import Qz60b Qz60d Qz60a Qz469.
Import Qz60e Qz49f.
Import Qz611.




Import Qz170.

Import Qzaa4 Qzaa5.


Import Qzaac.

Import Qzcf7 Qzcf8 Qzcf9.





Import Qz64.
Import Qze26.
Import Qze28.


Import Qzef0 Qzed2 Qzc09 Qz189.
Import Qz5be Qz7c1 Qzc54 Qz3ab Qz19a9.
Import Qz1857.
Import Qz19aa.
Import Qze18 Qzdc8 Qzdfe Qzdc9 Qze06 Qze05.
Import Qzf18.



Import Qz13bf Qze1a Qze1d Qze2a Qze31 Qz1283 Qze41 Qz1b81 Qze57 Qze58 Qz1986 Qze53 Qze2b Qz13c0 Qz19a7 Qz19ab Qze42 Qz1987 Qz13c1 Qze59.
Import Qz19ac Qz8b8.
Import Qz2d01 Qz2d00.



Import Qz1732 Qz8ad.






















Import Qz19ae Qz19a6.



Import Qz4ff.
Import Qz6aa.
Import Qz8cb.



Import Qzcb8.

Import Qzcca.
Import Qz8c5.


Import Qzddf Qz8c4 Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda.
Import Qzddb Qzde6.
Import Qzde9 Qzdeb Qzdec Qzdf1.
Import Qzdfb.
Import Qze16.


Import Qzd61.




Import Qz89a.

Import Qzccc.
Import Qz19b3.

Import Qz8c7.

Import Qzcbf.
Import Qzd5c.





Import Qzd5e Qzce0.


Import Qzd63 Qz10e3 Qzd5d Qzd64.
Import Qz176d Qz19b7.


Import Qz6ad.

Import Qz44f Qz8eb.
Import Qzcc1 Qzcc3 Qzcc2.
Import Qz8cc.
Import Qz1393.
Import Qz19b6 Qz19b5.


Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz32a Qze7.
Import Qz3b5 Qze6.
Import Qz3b6.
Import Qz2db Qz2f0.
Import Qz2f1 Qz2f2.
Import Qz19ba Qz19bb Qz2cfd.

Import Qz207f Qz207e.
Import Qz1d30 Qzdbc Qz899 Qzef.
Import Qz19b4 Qz4a1 Qzd75 Qzdbf Qzd76 Qzdc3.
Import Qz382 Qz8ae Qz1fe3 Qz19d1 Qzd66.
Import Qzd62 Qz107e Qz1e08 Qz15c2 Qz1003 Qz1397 Qz1620 Qz6a5.
Import Qz1d1b.
Import Qzeed Qzebc Qz11ab Qze96 Qzddd Qzc0c Qz19d2 Qzeb3.
Import Qz1fdb.

Import Qz1fde.
Import Qz1fe1 Qz1fe6 Qz2d04 Qz1d54 Qz1ea3 Qz18b0 Qz1e2f Qz1d52 Qz1010 Qz1f54.
Import Qz776 Qz1fe0 Qz1fdd Qz4a6.
Import Qz1dc2 Qze14 Qze11.
Import Qzf54 Qz1659 Qz2d02 Qz14a.

Import Qzdbd Qz1fe5 Qzf45.
Import Qz2d05.
Import Qzf31.
Import Qz170e Qz16af Qz170b Qzf0d Qz150a Qz1d2a Qz140e Qz670.
Import Qz2d07 Qz1d2b Qz1345.
Import Qz1e32 Qz2d06.
Import Qz473 Qzaad Qz479 Qz2ec Qz3e4 Qze1 Qz17b Qz17a Qz149 Qz173.
Import Qz1731 Qze7c Qz4b7 Qz186f.
Import Qz1da Qz18ae Qz18af Qz18b1 Qz18b2 Qz18b3 Qzf1b Qzaaf Qzaae Qzab0 Qzaaa Qz31e Qze7b.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz612 Qz477 Qz50 Qz618.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz610 Qz61d.
Import Qz621 Qz86f Qz620.
Import Qz870 Qzaa2 Qzaa3.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import Qzab3.
Import Qz8b5 Qzd0e Qze07.
Import Qze08 Qzac9 Qz4a2.
Import Qzd04 Qzd05 Qzd06 Qzd07 Qzcfa.
Import Qzab4 Qzd08 Qz6b4 Qzd0d Qz63.
Import Qz4cb Qz491 Qz48f Qz48e.
Import Qz5d5 Qz330 Qz2bc Qz197 Qz56.
Import Qze33 Qz4e8 Qz378 Qzdc0 Qzdbe.
Import Qz31b Qz1c6 Qz320 Qze0 Qz301 Qz897 Qze34 Qzd0f Qze35 Qz2e9.
Import Qz1c7 Qz4f Qzddc Qze50 Qz771 Qz32b.
Import Qz51 Qze5b Qz8af.
Import Qze91 Qzd7b Qz49e Qze43.
Import Qz1597.
Import Qz171a Qz18a3 Qze01 Qzd0b Qzd0a Qz60f Qz2b5 ProtectedGlobal Qz17c Qz456 Qz45c Qz1e Qze3.
Import Qz18ad Qz18a5 Qz1fc7 Qz1ff6 Qz18a2 Qz18a4 Qz19a5 Qz36d Qz10.
Import Qze99.
Import Qzd65 Qzef6 Qzf0c Qz1763 Qze97 Qz1344 Qzf1f Qz6f5 Qz158 Qzd4 Qz4a Qzde Qzc08 Qzf20 Qz159 Qzd78 Qz321 Qz81 Qz5 Qz3 Qz8b1 Qze6f Qz1733 Qz172d.
Import Qz36e.
Import Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz1af Qz54 Qz3df Qz3d1 Qz3d2 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz4ab.
Import Qze61 Qzabb Qze60 Qze5f.
Import Qze62 Qzf67 Qzf68 Qz3dd.
Import Qz2cfe.
Import Qz55 Qz1 Qz2ac Qz3b4 Qz328 Qz896 Qz3ba Qz3b7 Qzf7 Qz2ea Qz3b8 Qz8b7 Qzf69 Qz8c Qz1d3 Qz8f Qz133c Qzf26 Qzf21 Qze93 Qz331e Qz3dc Qz3e2 Qz890.
Import List.
Import Qz2ac Qz3490 Qz8c Qz1d3 Qz8f Qz133c Qzf26 Qz331e Qz890.
Import Qzd4 Qzf69 Qz1 Qzde Qz3495 Qz3b8 Qzf21 Qz3ba Qz1da Qz3b7 Qz5d5 Qz3dc Qze93 Qz81 Qz54 Qz55 Qz896 Qz321 Qzf7 Qz2ea Qz3b4 Qz328 Qz3e2 Qz5 Qz1e Qz3499.
Import Qz349a Qz349b.
Import Qz307b Qz3082.
Import Qz308b Qz308a Qz30a7 Qz30a8 Qz30b1 Qz377e Qz3079.
Import Qz3320 Qz331f Qz30ad Qzc08 Qz8b7.
Import Qz3491 Qz18b3 Qz1fe6 Qz1f3e Qz1ecd.
Import Qz3493 Qz3494.
Import HostMemory.
Import Qz34eb Qz207e Qz348f Qz34b7 Qz34b3 Qz349a Qz34bb Qz34b8 Qz34b9 Qz34bc Qz2d79 Qz34b6 Qz2dfe Qz34d8 Qz34df Qz34e5 Qz34ed Qz207f.
Import Qz1f3e Qz1fe5 Qz34bd Qz2d0f Qz5d5 Qz1fe6 Qz1ecd Qz18b3 Qze3 Qz5 Qz2d78 Qz2d05 Qz34be Qz2f7e Qz1e Qz2f0b Qz2e92.
Import Qz3495 Qz3494 Qz34bf Qz24b3 Qz2f70 Qz2f6f.
Import Qz30ae Qz1ecf.
Import Qz37cd Qz3a39 Qz34b2 Qz34a1 Qz3490 Qz3491 Qz349c Qz3946 Qz30b1 Qz3493 Qz3499.
Open Scope N_scope.
Import ListNotations.
Import Qz1e1b Qzaa3.
Import Qz1d30 Qz1e24.
Import Qz3316 Qz1e09.
Import Qz1e15 Qz3318 Qz873 Qz673.
Import Qz3627.
Import Qz3936 Qz1d2f.
Import Qz3937 Qzd65 Qz8b7 Qz8f2.
Import Qz3311.
Import Qz331b Qze44 Qzd0e Qz4a.
Import Qz150a.
Import Qz3317 Qzaa2 Qzaaf Qzdc0 Qz3e4 Qz173 Qz17c.
Import Qz31e.
Import Qz3310 Qz618 Qz479.
Import Qze17 Qz621.
Import Qz331c Qz165b.
Import Qz330e.
Import Qz3305.
Import Qz362a Qz1e6f.
Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Import Qz30ae.
Import Qz364a Qz308b.
Open Scope N_scope.
Import Qz330b Qz3328 Qz3302 Qz3218.
Import Qz3304 Qz3329 Qz473 Qz3dc Qz332a Qz670 Qzde.
Import Qz393a Qz394d Qz3730 Qz3938 Qz362a.
Open Scope N_scope.
Import Qz4f.
Import Qz51.
Import Qze5c.
Import Qz8c.
Import Qz50.
Import Qz3de.
Import Qzd52.
Import Qz3305 Qz34f2 Qz35ad Qz35ae Qz35af Qz35b9 Qze48 Qzdef Qz26ab Qz26ba Qz3952 Qz362c Qz3640.
Import Qz3641 Qz396d Qz3642.
Import Qz8b3.
Import Qz616.
Import Qz1956.
Import Qz123e.
Import Qz396e.
Import Qz394e Qz3648 Qz396f Qz3970 Qz2e23 Qz328.
Import Qz1fe6.
Open Scope N_scope.
Import Qz18b3.
Import Qz308c.

Import Qz1ecd.
Import Qz1ed0.

Import Qz26ea.
Import Qz3f0d Qz3ec0.
Import Qz18a2 Qz171a Qz19a5 Qz10 Qze6f Qz186f Qz18a4 Qzc Qz36d Qz4a.
Import Qzf21 Qzf26 Qze97 Qzef6 Qzf0c Qzebc Qzeb3 Qz1345 Qz1e32 Qz2cfe Qze5b Qz1c60 Qz133c Qze93 Qz3de Qz2c2 Qz8b7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).

(* The two warm links of the message are the insertion links of its two tables. *)
Lemma linked_from_prepared {F}(s:state 64 F)child bs pl rows n bo arr tx log builder msg fence first:
prep_links s bs pl rows n bo arr tx log builder msg fence first child ->frame_record child ->
exists a b,linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros(Tables & Links & Aa & Ak) Fr.
pose proof Tables as(hp & old & fresh & warm & H & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & Dis & _).
unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_ & WordA) & Wa & _);change(gas_cell s msg 152=Word(table_address a))in WordA.
destruct BindB as((_ & WordB) & Wb & _);change(gas_cell s msg 160=Word(table_address b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
assert(Ne:table_address a<>table_address b).
{ rewrite map_app in Dis;apply List.NoDup_app_remove_l in Dis;cbn in Dis;inversion Dis as[|x xs No Nd];subst;intro E;apply No;left;exact(eq_sym E). }
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
assert(Ta:truncate_row s hp a)by exact(conj RA(warm_link_instance s msg 152 hp a Aa WordA RA)).
assert(Tb:truncate_row s hp b)by exact(conj RB(warm_link_instance s msg 160 hp b Ak WordB RB)).
assert(A:load_table(memory s)msg 152=table_address a)by(change(theWord(gas_cell s msg 152)=table_address a);now rewrite WordA).
assert(B:load_table(memory s)msg 160=table_address b)by(change(theWord(gas_cell s msg 160)=table_address b);now rewrite WordB).
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L & _);lia).
exists a,b;split;[exact Tables|split;[|exact Links]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB ltac:(intro E;apply Ne;congruence))
(conj(older_instance_apart_child s hp a child RA Floor)(older_instance_apart_child s hp b child RB Floor))))))).
Qed.

(* The operand stack of an opened root frame is still placed after its preparation. *)
Theorem prepared_stack input ctxt s0 k c (p s:St) child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(c+1) ->saved_pair_words Qz1e.entry_call start(c+1) ->
setter_tables_from start(c+1) ->completed_authorizations start c ->
reached Qz1e.entry_call start preparation p ->evaluate(preparation,p)=(None,s) ->c+1<=clock s ->active_child p child ->
placed_stack s child.
Proof.
intros D start U P Setters Auth AtP Prep Time Act.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(completed_operand_fields input ctxt s0 k c D U P Setters Auth)as Depth.
pose proof(evaluate_clock _ _ _ _ Prep).
destruct(initialized_preparation_operand_bank input ctxt s0 k c p D U P AtP ltac:(lia))as(child' & rec & Fr' & Lo & Gap & Stk & _).
destruct Stk as(Act' & Cur & Emp & Pl).
unfold active_child in Act,Act';rewrite Act in Act';injection Act' as <-.
destruct(source_work_total statement_steps preparation p)as(j & W).
destruct(normal_preparation_mapped_trace p s j(path_code _ _(proj1 M)_ _ AtP)Prep W)
as[(Eq & _)|(en & fin & v & cost & C & Same & Body & Grade & End & _ & _ & Inside)].
- exact(placed_stack_same_data p s child Eq Pl).
- assert(Cut:c<=clock fin)by(pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Prep Body);lia).
pose proof(Depth p en fin child rec v AtP Act Cur Fr' Gap Inside Same Body Cut)as Keep.
pose proof(depth_stack_from_fields en fin child false v C(placed_stack_same_data p en child Same Pl)Body Keep)as Pfin.
exact(placed_stack_same_data fin s child End Pfin).
Qed.

(* A root frame whose tables are linked after the preparation starts its driver with both warm links. *)
Theorem prepared_launch_linked input ctxt s0 k c (p s z x y:St) child bs pl rows n bo arr tx log builder msg fence first (a b:table_instance):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(c+1) ->saved_pair_words Qz1e.entry_call start(c+1) ->
later_system_returns start(c+1) ->later_transaction_returns start(c+1) ->timed_package_residuals64 start(c+1) ->
setter_tables_from start(c+1) ->completed_authorizations start c ->timed_transfer_sites start(c+1) ->
reached Qz1e.entry_call start process_child_tail p ->evaluate(preparation,p)=(None,s) ->clock x<=clock s ->
evaluate(snapshot_store,z)=(None,x) ->memory_globals z=memory_globals s ->(exists w,has_word z(strlit "snapshot")w) ->
reached Qz1e.entry_call start process_launch_tail x ->evaluate(start_call,x)=(None,y) ->c+1<=clock y ->
opened_child_layout p child ->gas_cell p child 112=Word msg ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first child a b ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first y.
Proof.
intros D start U P Systems Txs Pack Setters Auth Sites Rp Prep Txs0 Store Same (w & Snap) Rx Sy Ly Layout Link Ls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(TimeX:c+1+1<=clock x).
{ pose proof(returned_discard_has_clock _ _ _ _ Sy)as Tick.
destruct(ordinary_call_exit _ _ _ _ _ Sy Logic.I)as(vs & body & args & sh & ret & last & _ & _ & Body & _ & Ey).
pose proof(evaluate_clock _ _ _ _ Body)as B;change(clock last<=clock x-1)in B.
rewrite Ey in Ly;change(c+1<=clock last)in Ly;lia. }
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(AtP:reached Qz1e.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Rp(child_tail_preparation_site p)).
pose proof(path_mapped _ _ _ _ M Rp)as Mp;pose proof(path_mapped _ _ _ _ M Rx)as Mx;pose proof(mapped_preserved _ _ _ _ Prep Mp)as Ms.
pose proof Layout as(Fr & Ev & rec & Cur & Gap).
destruct(preparation_record_bounds input ctxt s0 k c p D U P AtP ltac:(lia))as(rec1 & Cur1 & Lo & _).
rewrite Cur in Cur1;injection Cur1 as <-.
assert(CurS:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(normal_preparation_keys p s(proj1 Mp)Prep _(or_intror eq_refl));exact Cur).
assert(EvS:FLOOKUP(globals s)(strlit "ev")=Some(ValWord child))by(rewrite(normal_preparation_keys p s(proj1 Mp)Prep _(or_introl eq_refl));exact Ev).
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
destruct(snapshot_store_effect z x rec w ltac:(rewrite Gz;exact CurS) Snap Store)as(Gx0 & Keep0).
assert(Gx:globals x=globals s)by(rewrite Gx0;exact Gz).
assert(Keep:forall a,a<>(rec+n2w 24)%w ->memory x a=memory s a)by(intros q Na;rewrite(Keep0 q Na);now rewrite Mz).
assert(Top:w2n child+280<=2965299200)by(destruct Fr as(_ & Hi & _);exact Hi).
assert(Off:w2n(rec+n2w 24)%w=w2n rec+24)by(apply add_small_w;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:forall i,i<=232 ->gas_cell x child i=gas_cell s child i).
{ intros i I;unfold gas_cell;apply Keep;intro E;apply(f_equal w2n)in E.
rewrite Off,add_small_w in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(completed_child_cells input ctxt s0 k c p s child D U P Setters Auth AtP Layout Prep ltac:(lia))as Prepared.
assert(PtrX:gas_cell x child 112=Word msg)by(rewrite Cells by lia;rewrite Prepared by(cbn;auto);exact Link).
pose proof(prepared_stack input ctxt s0 k c p s child D U P Setters Auth AtP Prep ltac:(lia) Ev)as PlacedS.
pose proof(snapshot_placed_stack s x child rec PlacedS Fr Gap Gx Keep)as PlacedX.
assert(StackX:startup_stack x child rec).
{ split;[unfold active_child;rewrite Gx;exact EvS|split;[rewrite Gx;exact CurS|split;[|exact PlacedX]]].
exact(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty")D Rx ltac:(cbn;auto)). }
assert(Bx:be x=be s)by(destruct(evaluate_invariants _ _ _ _ Prep)as(_ & _ & Byte & _);rewrite Byte,(reached_be _ _ _ _ Rp),(reached_be _ _ _ _ Rx);reflexivity).
assert(Lx:linked_driver_memory x bs pl rows n bo arr tx log builder msg fence first child a b).
{ apply(linked_driver_heap_words s x bs pl rows n bo arr tx log builder msg fence first child a b Ls).
- intros key _;now rewrite Gx.
- rewrite(proj2 Mx),(proj2 Ms);reflexivity.
- exact Bx.
- intros addr Low;apply Keep;intro E;apply(f_equal w2n)in E;rewrite Off in E;lia.
- intros off [->| ->];apply Cells;lia. }
exists child,rec,a,b;split;[exact Fr|split;[exact Lo|split;[exact Gap|]]].
exact(root_launch_links input ctxt s0 k c x y child rec bs pl rows n bo arr tx log builder msg fence first a b
D U P Systems Txs Pack (setter_tables_next _ _ Setters) (completed_authorizations_up start c(c+1)ltac:(lia)Auth) Sites Rx Sy Ly TimeX Fr Lo Gap StackX PtrX Lx).
Qed.
Theorem prepared_launch_warm input ctxt s0 k c (p s z x y:St) child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(c+1) ->saved_pair_words Qz1e.entry_call start(c+1) ->
later_system_returns start(c+1) ->later_transaction_returns start(c+1) ->timed_package_residuals64 start(c+1) ->
setter_tables_from start(c+1) ->completed_authorizations start c ->timed_transfer_sites start(c+1) ->
reached Qz1e.entry_call start process_child_tail p ->evaluate(preparation,p)=(None,s) ->clock x<=clock s ->
evaluate(snapshot_store,z)=(None,x) ->memory_globals z=memory_globals s ->(exists w,has_word z(strlit "snapshot")w) ->
reached Qz1e.entry_call start process_launch_tail x ->evaluate(start_call,x)=(None,y) ->c+1<=clock y ->
opened_child_layout p child ->gas_cell p child 112=Word msg ->
prep_links s bs pl rows n bo arr tx log builder msg fence first child ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first y.
Proof.
intros D start U P Systems Txs Pack Setters Auth Sites Rp Prep Txs0 Store Same Snap Rx Sy Ly Layout Link Linked.
destruct(linked_from_prepared s child bs pl rows n bo arr tx log builder msg fence first Linked (proj1 Layout))as(a & b & Ls).
exact(prepared_launch_linked input ctxt s0 k c p s z x y child bs pl rows n bo arr tx log builder msg fence first a b
D U P Systems Txs Pack Setters Auth Sites Rp Prep Txs0 Store Same Snap Rx Sy Ly Layout Link Ls).
Qed.
End Qz3f0e.

Module Qz3f0f.
Import Qz111f Qzd54 Qz17c Qz4e8 Qz2c2 Qz6ad Qze5c Qz3de Qze40 Qz3d2 Qz1734 Qz1700 Qz3724.
Import Qz2bf9 Qz2c05 Qz2c39 Qz1695 Qz16ab Qz1697 Qz1765 Qz19ac Qz2d01 Qzd66 Qz3725 Qz372f Qz3731.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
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
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qz1c2.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qz3b7.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qzd75 Qz3b1.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze17 Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz8b1.
Import Qze59.
Import Qz1988 Qz198b Qz12c1 Qz127b.
Import Qz13c1 Qz1987 Qz18a3 Qze6f Qzd0b Qz60f.
Import Qz198a.
Import Qz13cd.
Import Qze5a.
Import Qz198c.
Import Qz18a2 Qze93.
Import Qz198d Qz12d2.
Import Qz198e.
Import Qzde Qz301.
Import Qzdff.

Import Qzdc9 Qze06.

Import Qze5c Qze5d Qze5b Qz321 Qzd7f Qzabc Qzd78 Qze64.
Import Qzf0b.
Import Qzf43 Qz198f Qzf02 Qz2c2 Qz3de.
Import Qz1990 Qz12d5.
Import Qz1991 Qzfb0.
Import Qz172d.
Import extra.
Import option.
Import Qzc Qz10 Qz11 Qz1d2 Qze7.
Import Qz378 Qz17a Qz17b.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qz8b7 Qz4a2 Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1 Qzd61 Qz158.
Import Qz19a2.
Import Qz1010 Qz51 Qz328 Qz8b0 Qz150f Qz50.
Import asm.
Import list.
Import alist.
Import Qzc0d Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qzf69 Qz1d3.
Import Qz19a5 Qze96.
Import Qzebc Qzeed Qzef0 Qz11ab Qz16fc Qz19a6.
Import Qz1857 Qz19a7 Qz19ab.

Import Qz19ac.
Import Qz1764.
Import Qz776 Qz8ae.
Import Qz19ad.
Import Qz1426.
Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz2ea.
Import Qz3b6.
Import Qz42 Qz3b9 Qz68 Qz3ba Qz9f Qz3bc Qz4a0 Qz9d Qz2e8.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz74 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Import Qzacc.
Import Qzacd Qz677 Qz631.
Import Qzace.

Import Qz1732 Qz8ad Qz6f8.
Import Qz1733.

Import Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e.
Import Qz380.
Import Qz381 Qz2e0.
Import Qzdf Qz3af.
Import Qz3b0 Qz56.
Import Qz320 Qzc3.
Import Qz3b2 Qzf0.
Import Qz894.
Import Qz771 Qz89b Qz897 Qz3da Qz49e Qz896 Qz3dc.
Import Qz2c4.
Import Qz6f5 Qzdbc Qzd7b.
Import Qze13.
Import Qz14a.
Import Qz1c7 Qz2c9.
Import Qzf54 Qze14.

Import Qzf6.
Import Qz19ae.
Import Qzd76.
Import Qz5c Qz2b.
Import Qz194 Qz80 Qzc7.
Import Qz4a7.
Import Qz8da Qz8bc.
Import Qz8cf Qz8e0 Qz770.
Import Qzdfd Qz8dc Qzdc4 Qzdc5.
Import Qzac9 Qz8e5.
Import Qzdc3.
Import Qzf0c Qz89a.

Import Qzcc4.
Import Qzbfd Qzcbc.
Import Qzaa1 Qzccb.
Import Qz895.
Import Qzccf Qzccc.
Import Qz19af Qzce5 Qzcec Qz19b0 Qz19b1 Qz19b2 Qzcdf.
Import Qzc84 Qz625.
Import Qzcc7 Qzcc6 Qz5bd Qzc74.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzce7.
Import Qz20f4 Qzabc Qz4a Qz51 Qz50 Qz8c Qz2d01 Qz3723 Qz36e Qze5b Qz19b3.
Import Qz19b4.
Import Qze15.
Import Qz4fd Qz1c Qz9a.
Import Qz891 Qz893 Qz892.
Import Qz62d Qz602 Qz630.
Import Qz5f9.
Import ffi.
Import Qz323.
Import Qzd77 Qzdf9.
Import Qzdfa.
Import Qz8c6 Qz8c7 Qz8c9 Qz8ca.
Import Qz66f.
Import Qza9d.
Import Qza9e.
Import Qzaa0.
Import Qz8d8 Qz8d6.
Import Qzab8 Qz8ce.
Import Qzaca Qzacb Qz785.
Import Qz4f8 Qz7ce Qz170 Qzab7.
Import Qz61c Qz5ba.
Import Qzad1.
Import Qzccd Qzcbb.
Import Qzdea.
Import Qz97b.
Import Qz87 Qz4e Qz2ef Qz334 Qz76.

Import Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f.
Import Qz365 Qz175.
Import Qz393.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz26 Qz398 Qz38b Qz30a.
Import Qz399 Qz79.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz41a Qz44d Qz44b.
Import Qz2f0 Qz2f1.
Import Qz332 Qz2f2 Qz319.
Import Qz455 Qz454.
Import Qz31a Qz31c Qz31d.
Import Qz601 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608.
Import Qz609 Qz623.

Import Qz4f6 Qz197 Qz389.
Import Qz4f7 Qz19b Qz75 Qz90.
Import Qz199 Qz19d Qz37f.
Import Qz4fb Qz4fc Qz415.
Import Qz4fe.

Import Qzce0.
Import Qzcbf.
Import Qzce1.
Import Qz154 Qz629.
Import Qz62f.

Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz50e.
Import Qz5af Qz54b.
Import Qz64b Qz64c.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672.
Import Qz673 Qz153.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693.


Import Qz8c2.
Import Qzd5c.
Import Qzd63.
Import Qzdda Qzcee Qzd14 Qzd13.
Import Qzcba Qzcbd.
Import Qzcbe.

Import Qz31b Qz19b7 Qz176d.
Import words alignment.
Import SourceSemantics Parameters.
Import Qzd65 Qz1c13 Qz20d6 Qz1f38 Qz8b7 Qzd4 Qz1edc Qzde9 Qz1393 Qz4ff Qz318 Qze50 Qzd52 Qz11ce Qz15c8 Qz11c8 Qz22f1 Qz3251 Qz3220 Qz3254 Qzde8 Qz670 Qzc08 Qz889 Qz8f2 Qzdeb Qzdec Qzddd Qz10e4 Qzd61 Qzc0d.
Import Qz1c09.
Import Qz5d5.
Import Qz5 Qz3 Qz81 Qz17c Qz1.
Import Qz1e Qz18.
Import Qze3 Qz4f9 Qz3b8 Qz159.
Import Qz2ac Qz23 Qz6a5.
Import Qz450 Qz44f Qz8eb.
Import Qz54.
Import Qzcca.
Import Qz8c5.
Import Qzd5d.
Import Qzd64.
Import Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7.
Import Qzddb Qzde6.
Import Qzdf1 Qz3b7.
Import finite_map alist.
Import panSem.
Import Qz5 Qz3 Qz81.
Import panProps.
Import Qz1e.
Import Qzef Qz1.
Import Qz3b8.

Import Qz4f9.
Import Qzce0 Qz8f2.
Import Qz3b7.
Import Qz8cc Qz8c7.
Import Qzd64 Qzcca Qz8b8 Qzcbf Qza9f.
Import Qz8d7.
Import Qzddb.
Import Qzde4.
Import Qz679.
Import Qz8c4.
Import Qzde3 Qzcdb.
Import Qz31b Qz19b7 Qz3253 Qz3255.
Import Qz19ba Qz1f0c Qz19b8 Qz3732.
Import Qzd65 Qz1f0a Qz1c13 Qz1f38 Qzdfe Qzd4 Qze11 Qze17 Qze50 Qze47 Qz184 Qz18 Qz1da Qz36d Qz8af Qzdbd Qz2ac Qz3d2 Qze01 Qz621 Qz81 Qz54 Qz55 Qz3242 Qz3240 Qzd66 Qz3b4 Qze3 Qz5 Qz159 Qzddd Qzc0d.
Import Base.
Import Qz450 Qz3240 Qz324d Qzd0e.
Import Qz1c13 Qz2e9 Qzdfe Qz8b7 Qzd7f Qzd4 Qze11 Qz44f Qze50 Qze47 Qze0 Qz771 Qzdf7 Qz301 Qz8af Qzdbd Qze1 Qz11c8 Qz3b4 Qzc08 Qz8f2 Qz1c7 Qz4f.
Import Qz1 Qz50 Qz8c Qz51 Qz10 Qzc Qz36e Qze44 Qz4e8 Qz3d2 Qz8b8 Qz3242 Qzddd Qz329 Qz36d Qze17 Qze01 Qz328 Qze5b Qz324e Qz324f Qz3250 Qz372b.
Import Qzd65 Qz1f0a Qz1f38 Qz3 Qz4a Qz2c2 Qz8b1 Qz23 Qze5c Qz3de Qze64 Qz18 Qz1da Qzddc Qz2ac Qz5d5 Qz26e8 Qzd78 Qze25 Qz81 Qz54 Qz323b Qzd66 Qz26dc Qz321 Qze3 Qz5 Qz1e Qze63 Qz159 Qzc0d.
Import HostMemory.
Import pan_commonProps.
Import Qz1f0a Qz1f38 Qz1736 Qz1f4f Qz8b7 Qzd4 Qz3d1 Qz8b1 Qzd52 Qzdf7 Qz2e5 Qz5d5 Qzd78 Qz22f1 Qz3068 Qz323e Qzd66 Qz60b Qz1700 Qz670 Qzc08 Qzc0d.
Import Qz679 Qz18 Qz329 Qzbfc Qz323c Qz323f.
Import Qz54 Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Import Qz3734 Qz3735 Qz3730.
Import Qz20f4 Qzabc Qz4a Qz51 Qz50 Qz8c Qz3723 Qz36e Qze5b Qz19b3 Qz19b7.
Import Qzcb8 Qzf0c Qz19b4 Qzde Qz2d01 Qz15af Qze93 Qz22e7 Qz2fd0 Qz2fce Qz1733 Qz1281 Qz18a2 Qz355d Qz2cfe Qz1401 Qze40 Qz3738 Qz3739 Qz373d Qz373f.
Import Qzf68 Qz3740.
Import panSem.
Open Scope N_scope.
Import Qz890 Qz18b3 Qze93 Qz3782 Qz2e92 Qz1dc1 Qz3741 Qz3785 Qz37cd Qz3943 Qz39ff Qz31b3 Qz308b Qz30ae Qz34e5.
Import Qz2cfe Qz2d01 Qze97 Qz1e32 Qzef6 Qzf21 Qzf26 Qz133c Qz1870.
Import Qz3ec0 Qz3f0e.
Import panSem.
Import Qz308c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).

(* After its preparation, the frame launched by a message call or by a creation has both links of its message. *)
Definition message_launch_links (start:St) c:Prop:=
forall x p s msg,(created_launch start x p msg \/ordinary_launch start x p msg) ->
evaluate(preparation,p)=(None,s) ->c+1+1<=clock x ->
exists child bs pl rows n bo arr tx log buf fence first,
opened_child_layout p child /\gas_cell p child 112=Word msg /\
prep_links s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first child.

(* Every system call starts with its catalog and its cache. *)
Lemma system_entries_ready input ctxt s0 k c sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(c+1) ->saved_pair_words Qz1e.entry_call start(c+1) ->
later_system_returns start(c+1) ->later_transaction_returns start(c+1) ->
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->c+1<=clock sys ->
system_entry_ready start sys.
Proof.
intros D start U P Systems Txs Rs Ts.
destruct(beacon_entry_ready input ctxt s0 k sys(c+1)D U P Rs Ts)as(b & f & B & Fi & _ & Ready & [E|Later]).
- subst f;exact Ready.
- exact(proj1(later_system_packets input ctxt s0 k c D U P Systems Txs sys b f Rs Ts B Fi Later)).
Qed.

(* Every root launch, from the links after the preparation of the calls and creations.
   A system call has them from its own catalog. *)
Theorem root_launch_warm input ctxt s0 k c (x y:St):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(c+1) ->saved_pair_words Qz1e.entry_call start(c+1) ->
later_system_returns start(c+1) ->later_transaction_returns start(c+1) ->timed_package_residuals64 start(c+1) ->
setter_tables_from start(c+1) ->completed_authorizations start c ->timed_transfer_sites start(c+1) ->
message_launch_links start c ->
reached Qz1e.entry_call start process_launch_tail x ->evaluate(start_call,x)=(None,y) ->c+1<=clock y ->c+1+1<=clock x ->
exists bs pl rows n bo arr tx log buf msg fence first,
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first y.
Proof.
intros D start U P Systems Txs Pack Setters Auth Sites Messages Rx Sy Ly Lx.
destruct(prefix_cache_open_exact input ctxt s0 k x (c+1) D U P Rx)
as(p & s & o & child & t & msg & Rp & Prep & Txs0 & (z & Store & Same & Snap) & Ro & Msg & Ep & Cases).
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
assert(Calls:(created_launch start x p msg \/ordinary_launch start x p msg) ->
exists bs pl rows n bo arr tx log buf msg fence first,
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first y).
{ intro Route;destruct(Messages x p s msg Route Prep Lx)
as(ch & bs & pl & rows & n & bo & arr & tx & log & buf & fence & first & Layout & Link & Linked).
exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first.
exact(prepared_launch_warm input ctxt s0 k c p s z x y ch bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Systems Txs Pack Setters Auth Sites Rp Prep Txs0 Store Same Snap Rx Sy Ly Layout Link Linked). }
destruct Cases as[C|[I|(sc & Rc & Mc & Tpc & ScP & Lay)]];[exact(Calls(or_introl C))|exact(Calls(or_intror I))|clear Calls].
destruct(initialized_system_three_rows input ctxt s0 k sc (c+1) D Rc ltac:(lia) U P)as(sys & ready & Rs & Rr & Fr & _).
pose proof(reached_trans _ _ _ _ _ _ Rr(route_reaches _ _ _ _ _ Fr))as Rsc.
pose proof(reached_trans _ _ _ _ _ _ Rsc ScP)as Child.
pose proof(path_clock_bound _ _ _ _ Child)as Tps.
destruct(system_entries_ready input ctxt s0 k c sys D U P Systems Txs Rs ltac:(lia))as(bo & arr & pl & rows & n & bs & cell & Cat & Cache & Lo & _).
assert(Tt:c+1<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Lay sys Rs Rsc ltac:(lia) Tt bs pl rows n bo arr cell Cat Cache Lo)
as(fence & first & te & tab & ak & Facts & TabLow & TabGap & Layout & _ & Link & Handle & Links & tx & log & buf & EndTx & _ & _ &
world & item & Work & _ & Cached & Pl & _ & Group & _ & _ & _ & _ & _ & FirstEq & _).
destruct Facts as(Empty & (_ & S152) & (_ & S160) & E0 & Eak & Inputs).
rewrite FirstEq in *.
assert(Order:storage_key_order bs tx)by exact(conj Lo EndTx).
assert(Floor:w2n sponge_frontier<=w2n bs).
{ pose proof(proj1 Work)as LowW;destruct Cached as(_ & (_ & SlotW) & _ & RoomW & _);destruct Pl as(lo & hi & _ & tb & _ & _ & _ & _ & MemW & FitW & _).
unfold gas_cell in SlotW;rewrite MemW in SlotW;injection SlotW as Etb;rewrite <-Etb in RoomW;lia. }
destruct(aa_truncate_at p bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first first Group S152 E0)as(h & r & Hs & Tr & Ea & By).
destruct(prep_prefix_access_tables_lt 152 (or_introl eq_refl) input ctxt s0 k sys p s (c+1) child msg te bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first h r
D Rs Child U P ltac:(lia) Layout Link Empty Inputs Group Order Floor Handle Tr ltac:(rewrite Ea;exact S152) Hs (fun _=>By) Prep)
as(GroupS & _).
destruct(opened_empty_child_rows p bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ak child Group (proj1 Layout) Links
S152 S160 E0 Eak TabGap)as(hopen & a & storage & RowsP & La & Lb).
destruct(prefix_child_access_rows_lt input ctxt s0 k sys p s (c+1) child msg te bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first hopen a storage
D Rs Child U P ltac:(lia) Layout Link Empty Inputs Group Order Floor Handle RowsP Links La Lb Prep)
as(_ & hprep & acc & RowsS & LinksS).
exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first.
refine(prepared_launch_linked input ctxt s0 k c p s z x y child bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first acc storage
D U P Systems Txs Pack Setters Auth Sites Rp Prep Txs0 Store Same Snap Rx Sy Ly Layout Link _).
split;[exact(seed_runtime_message _ _ _ _ _ _ _ _ _ _ _ _ _ GroupS)|split;[exists hprep;exact RowsS|exact LinksS]].
Qed.

(* Every driver head is started by a root launch that is two ticks earlier. *)
Theorem launch_links_from_messages input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
payment_seeds start(lower+1) ->later_transaction_returns start(lower+1+1) ->timed_package_residuals64 start(lower+1+1) ->
message_launch_links start(lower+1) ->launch_links start lower.
Proof.
intros D start U P Seeds Txs Pack Messages s At Time.
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
pose proof(system_returns_hold input ctxt s0 k(lower+1)D U P Seeds)as Systems.
destruct(Seeds(lower+1)(N.le_refl _))as(Setters & Auth & _).
destruct(Seeds(lower+1+1)ltac:(lia))as(_ & _ & Sites & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(timed_driver_startup_cutoff start s(proj1 M)At)as(x & y & Tx & Ty & Rx & Sy & Eq).
assert(Lx:lower+1+1+1<=clock x).
{ pose proof(returned_discard_has_clock _ _ _ _ Sy)as Tick.
destruct(ordinary_call_exit _ _ _ _ _ Sy Logic.I)as(vs & body & args & sh & ret & last & _ & _ & Body & _ & Ey).
pose proof(evaluate_clock _ _ _ _ Body)as B;change(clock last<=clock x-1)in B.
rewrite Ey in Ty;change(clock s+1<=clock last)in Ty;lia. }
destruct(root_launch_warm input ctxt s0 k(lower+1)x y D U1 P1 Systems Txs Pack (setter_tables_next _ _ Setters) Auth Sites Messages Rx Sy ltac:(lia) Lx)
as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & ev & rec & a & b & Fr & Lo & Gap & Stack & Linked).
pose proof(path_mapped _ _ _ _ M Rx)as Mx;pose proof(mapped_preserved _ _ _ _ Sy Mx)as My;pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(By:be s=be y).
{ destruct(evaluate_invariants _ _ _ _ Sy)as(_ & _ & Byte & _);rewrite Byte,(reached_be _ _ _ _ At),(reached_be _ _ _ _ Rx);reflexivity. }
pose proof(f_equal fst Eq:memory s=memory y)as Em;pose proof(f_equal snd Eq:globals s=globals y)as Eg.
exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first;split;[exact Ms|].
exists ev,rec,a,b;split;[exact Fr|split;[exact Lo|split;[exact Gap|split;[exact(startup_stack_data y s ev rec Eq Stack)|]]]].
apply(linked_driver_heap_words y s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev a b Linked).
- intros key _;now rewrite Eg.
- rewrite(proj2 Ms),(proj2 My);reflexivity.
- exact By.
- intros addr _;now rewrite Em.
- intros off _;unfold gas_cell;now rewrite Em.
Qed.
End Qz3f0f.

Module Qz3f10.
Import Qz1e1b Qzaa3.
Import Qz1d30 Qz1e24.
Import Qz3316 Qz1e09.
Import Qz1e15 Qz3318 Qz873 Qz673.
Import Qz3627.
Import Qz3936 Qz1d2f.
Import Qz3937 Qzd65 Qz8b7 Qz8f2.
Import Qz3311.
Import Qz331b Qze44 Qz8af Qzd0e Qz450 Qz1dc1 Qz4a.
Import Qz150a.
Import Qz3317 Qzaa2 Qzaaf Qzdc0 Qz3e4 Qz173 Qz17c.
Import Qz31e.
Import Qz3310 Qz170e Qz16af Qz170b Qz618 Qz81 Qz479 Qz4e8 Qze01.
Import Qze17 Qz621.
Import Qz331c Qz165b.
Import Qz330e.
Import Qz3305.
Import Qz362a Qz1e6f.
Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Import Qz30ae.
Import Qz308b.
Open Scope N_scope.
Import Qz330b Qz3328 Qz3302 Qz3218.
Import HostMemory.
Import Qz3304 Qz3329 Qz473 Qz3dc Qz332a Qz670 Qzde.
Import alignment.

Import Qz394d Qz3938 Qz362a.
Import Qz4f.
Import Qz51.
Import Qze5c.
Import Qz8c.
Import Qz50.
Import Qz3de.
Import Qzd52.
Import Qz3305 Qz34f2 Qz35ae Qz35af Qz35b9 Qze48 Qzdef Qz26ab Qz26ba Qz3952 Qz362c Qz3640.
Import Qz3641 Qz396d Qz3642.

Import Qz8b3.
Import Qz616.
Import Qz1956.
Import Qz123e.
Import Qz396e.
Import Qz394e Qz3648 Qz3970 Qz2e23 Qz328.
Import Qz1fe6.
Import Qz18b3.

Import Qz1ecd.
Import Qz1ed0.

Import Qz26ea.
Import Qz3784 Qz3971 Qz3972 Qz354f Qz2fac Qz2faa Qz2fab Qz2e2c Qz306b Qz30e3 Qz3217 Qz2797 Qz15af Qz1765 Qz1f3e Qz3212 Qz35ad.
Import Qz60b.
Import Qz2e5.
Import Qz662.
Import Qz3b9.
Import Qz3076.
Import Qz31db.
Import Qzd54.
Import Qz44f.


Import Qz1fc7.
Import Qz1ff6.


Import Qz3075.
Import Qz114a.
Import Qzc08.
Import Qz3223.
Import Qz3995 Qz3997 Qz39b8 Qz3733 Qz393a Qz396f Qz3b7 Qz4a6 Qz3b8 Qz36ff Qz8b8 Qz3730 Qz3785 Qz3741 Qz2c1c Qz2c04.





Import Qzf0c Qzdf7 Qz1659 Qze97 Qz1345 Qz2ef Qz4ff Qz31b Qze1 Qz3502 Qz1e32 Qz2fd9 Qz2d10 Qz2d78 Qz2e92 Qz89a Qz3ba Qz382 Qzf7 Qzd62 Qz352c Qz1620.
Import Qz39d1 Qz39cd Qz39cf Qz39b9 Qz3939 Qz3996 Qz3734 Qz37cd Qz3943 Qz3a77 Qz1dc1.
Import Qz3ec0 Qz3ec1 Qz3f0c Qz3f0f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).

(* A message packet on the ordinary route is the one the invocation names. *)
Lemma ordinary_route_message (sc w:St) els m msg:
code sc=guest_table ->has_word sc(strlit "m")m ->
Qz81.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper els One ->
follows_route to_ordinary route_body(set_locals els(dec_clock sc))(plain_route(strlit "process_message"))w ->
has_word w(strlit "msg")msg ->m=msg.
Proof.
intros C Mc (vs & Args & Look & _) Route Mw.
assert(D:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))
by(vm_compute;reflexivity).
rewrite C in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ D Look)as(q & -> & Lm & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Mc;rewrite Mc in Args;injection Args as Eq.
pose proof(routed_local _ _ _ _ (strlit "msg") _ _ ordinary_route_checked (proj1 msg_routes_keep_pointer) (C:code(set_locals els(dec_clock sc))=guest_table) Route)as Keep.
unfold has_word in Mw;change(locals(set_locals els(dec_clock sc)))with els in Keep.
rewrite Mw,Lm in Keep;injection Keep as E;congruence.
Qed.

(* Both routes of a message to the launch, up to the preparation. *)
Definition created_warm (start:St) c:Prop:=forall x p msg,c+1+1<=clock x ->created_launch start x p msg ->
warm_link_at p msg 152 /\warm_link_at p msg 160.

Theorem ordinary_launch_links input ctxt s0 k c (x p s:St) msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(c+1) ->saved_pair_words Qz1e.entry_call start(c+1) ->
later_system_returns start(c+1) ->later_transaction_returns start(c+1) ->timed_package_residuals64 start(c+1) ->
(forall child bs pl rows n bo arr tx log buf fence first,opened_child_layout p child ->gas_cell p child 112=Word msg ->
runtime_message_tables p bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
prepared_message start(c+1) p child bs tx msg fence first) ->
preparation_links start(c+1) ->
ordinary_launch start x p msg ->evaluate(preparation,p)=(None,s) ->c+1+1<=clock x ->
exists child bs pl rows n bo arr tx log buf fence first,
opened_child_layout p child /\gas_cell p child 112=Word msg /\
prep_links s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first child.
Proof.
intros D start U P Systems Txs Rest Message Keep Launch Prep TimeX.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct Launch as(s1 & z & o & ls & rt & child & t & w & lw & sc & els & Rp & Prep1 & Txs0 & Store & Same & Snap & Ro & Ent & Open & Ep & Mo & Mw & Men & Gen & WP & EP & PX & Rc & (m & Mc) & Enter & Route).
pose proof(eq_trans(eq_sym Prep1)Prep)as Es;injection Es as ->.
set(e:=set_locals els(dec_clock sc))in *;set(en:=set_locals lw(dec_clock w))in *.
assert(ToE:reached invoke_message sc route_body e).
{ assert(Shape:exists key sh q,invoke_message=DecCall key sh (strlit "process_message_call")[Var Local(strlit "m")]q)by(do 3 eexists;vm_compute;reflexivity).
destruct Shape as(key0 & sh0 & q0 & Shape);rewrite Shape.
exact(reached_child _ _ _ _ _ _ (reached_root _ sc)(bound_run _ _ _ _ _ _ _ _ _ Enter)). }
pose proof(reached_trans _ _ _ _ _ _ WP EP)as ToW.
assert(ToP:reached invoke_message sc process_child_tail p)
by exact(reached_trans _ _ _ _ _ _ ToE(reached_trans _ _ _ _ _ _ (route_reaches _ _ _ _ _ Route)ToW)).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:c+1+1<=clock p)by lia.
pose proof(path_clock_bound _ _ _ _ ToP)as Tsc.
pose proof(invocation_facts_hold input ctxt s0 k sc c D U P Systems Txs Rest Rc ltac:(lia))as Facts.
destruct(invocation_links_hold input ctxt s0 k sc c D U P Systems Txs Rest Rc ltac:(lia))as(Reserve & Links & FeeSite).
pose proof Facts as(e1 & b1 & bo1 & arr1 & pl1 & rows1 & n1 & bs1 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (env & Indexed) & _).
assert(Indexed1:indexed_admission start sc env (c+1)).
{ destruct Indexed as((pr & md & R1 & R2 & R3 & R4 & R5 & R6) & pre & mid & fst0 & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & ws0 & cells0 & (A1 & A2 & A3 & A4 & A5)).
assert(Lo:c+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
pose proof(ordinary_warm_orders_hold input ctxt s0 k c D U P Rest)as Warm.
destruct(ordinary_open_framed input ctxt s0 k c sc els w lw o ls rt child t msg D U P Facts Reserve Links (FeeSite (ex_intro _ env Indexed1)) Rc Enter Route Mw WP Men Ro Gen Mo Ent Open
ltac:(rewrite <-Ep;exact EP) ltac:(rewrite <-Ep;exact TimeP) (fun m0 Hm=>Warm sc m0 Rc ltac:(lia) Hm))
as(bo & arr & pl & rows & n & bs & ws & key & tx & log & buf & dir & floor & fence & first & packet & stop & OpenS & (_ & ChildLinks) & _).
rewrite <-Ep in OpenS,ChildLinks.
destruct OpenS as((_ & _ & SpPl & PlBs & _ & _ & _ & _ & Geo & BsKey & KeyLog & _) & _ & _ & (Layout & Link & _) & ((Tables & _) & _) & _ & _ & _ & _ & _ & (Callers & _)).
pose proof Geo as(_ & LogBo & BoArr & ArrTx & _).
assert(RM:runtime_message_tables p bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ refine(runtime_table_restriction p bs tx msg fence first _ _ _ Tables).
intros b len R;left;left;left;exact R. }
pose proof(ordinary_route_message sc w els m msg (path_code _ _ (proj1 M) _ _ Rc) Mc Enter Route Mw)as ->.
pose proof(package_of_residuals64 input ctxt s0 k c D U P Rest)as Pk.
destruct(invoke_route_root_sc2_floors input ctxt s0 k o ls rt t child msg p e sc w c D U P(package_catalogs _ _ Pk)(package_links _ _ Pk)
Ro Mo Ep Ent Open Rc Mc eq_refl Route(eq_sym Gen)ToE ToW ltac:(lia))as(_ & _ & _ & _ & L152 & L160 & _ & _).
exists child,bs,pl,rows,n,bo,arr,tx,log,buf,fence,first;split;[exact Layout|split;[exact Link|]].
refine(Keep p s child bs pl rows n bo arr tx log buf msg fence first Rp Prep ltac:(lia) Layout Link
(conj BsKey _) _ (receipt_lookup_indexes _ _ _ _ _ _ _ _ _ _ _ _ _ RM Callers _) (conj RM(conj ChildLinks(conj L152 L160)))
(Message child bs pl rows n bo arr tx log buf fence first Layout Link RM));lia.
Qed.

Theorem created_launch_links input ctxt s0 k c (x p s:St) msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(c+1) ->saved_pair_words Qz1e.entry_call start(c+1) ->
later_system_returns start(c+1) ->later_transaction_returns start(c+1) ->timed_package_residuals64 start(c+1) ->
(forall child bs pl rows n bo arr tx log buf fence first,opened_child_layout p child ->gas_cell p child 112=Word msg ->
runtime_message_tables p bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
prepared_message start(c+1) p child bs tx msg fence first) ->
preparation_links start(c+1) ->created_warm start c ->
created_launch start x p msg ->evaluate(preparation,p)=(None,s) ->c+1+1<=clock x ->
exists child bs pl rows n bo arr tx log buf fence first,
opened_child_layout p child /\gas_cell p child 112=Word msg /\
prep_links s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first child.
Proof.
intros D start U P Systems Txs Rest Message Keep WarmC Launch Prep TimeX.
destruct(WarmC x p msg TimeX Launch)as(L152 & L160).
destruct(created_launch_opened input ctxt s0 k c x p msg D U P Systems Txs Rest TimeX Launch)
as(sc & c1 & child & bo & arr & pl & rows & n & bs & ws & tx & log & buf & dir & floor & fence & first & packet & stop & base & wide &
_ & _ & _ & Entry & Inc & OpenS & _).
destruct Launch as(s1 & z & o & ls & rt & child1 & t & w & lw & Rp & Prep1 & Txs0 & _).
pose proof(eq_trans(eq_sym Prep1)Prep)as Es;injection Es as ->.
destruct Entry as(_ & SpPl & PlBs & Protect & Geo & BsKey & KeyLog & _).
destruct OpenS as(_ & _ & (Layout & Link & _ & ChildLinks & _) & ((Tables & _) & _) & _ & _ & ((Callers & _) & _) & _).
pose proof Geo as(_ & LogBo & BoArr & ArrTx & _).
assert(RM:runtime_message_tables p bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ refine(runtime_table_restriction p bs tx msg fence first _ _ _ Tables).
intros b len R;exact(Inc b len(Protect b len(or_introl R))). }
exists child,bs,pl,rows,n,bo,arr,tx,log,buf,fence,first;split;[exact Layout|split;[exact Link|]].
refine(Keep p s child bs pl rows n bo arr tx log buf msg fence first Rp Prep ltac:(lia) Layout Link
(conj BsKey _) _ (receipt_lookup_indexes _ _ _ _ _ _ _ _ _ _ _ _ _ RM Callers _) (conj RM(conj ChildLinks(conj L152 L160)))
(Message child bs pl rows n bo arr tx log buf fence first Layout Link RM));lia.
Qed.

(* Every driver head has linked warm tables, up to the preparation of its launch and the warm
 links of a creation. *)
Theorem launch_links_from_preparation input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
payment_seeds start(lower+1) ->later_history start(lower+1) ->
later_transaction_returns start(lower+1+1) ->timed_package_residuals64 start(lower+1+1) ->
preparation_links start(lower+1+1) ->created_warm start(lower+1) ->
launch_links start lower.
Proof.
intros D start U P Seeds Later Txs Pack Keep WarmC.
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
pose proof(system_returns_hold input ctxt s0 k(lower+1)D U P Seeds)as Systems.
refine(launch_links_from_messages input ctxt s0 k lower D U P Seeds Txs Pack _).
intros x p s msg Route Prep TimeX.
assert(Message:forall child bs pl rows n bo arr tx log buf fence first,opened_child_layout p child ->gas_cell p child 112=Word msg ->
runtime_message_tables p bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
prepared_message start(lower+1+1) p child bs tx msg fence first)
by(intros child bs pl rows n bo arr tx log buf fence first Layout Link RM;
exact(prepared_message_holds input ctxt s0 k lower x p s child bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Later Route TimeX Prep Layout Link RM)).
destruct Route as[Created|Ordinary].
- exact(created_launch_links input ctxt s0 k(lower+1)x p s msg D U1 P1 Systems Txs Pack Message Keep WarmC Created Prep TimeX).
- exact(ordinary_launch_links input ctxt s0 k(lower+1)x p s msg D U1 P1 Systems Txs Pack Message Keep Ordinary Prep TimeX).
Qed.
End Qz3f10.

Module Qz3f11.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.

Import Qze3 Qz31b Qz5d5 Qz1e Qz374d Qz1dc1 Qz31b3 Qz2f7a Qz2f7e Qz2ef1 Qz207e Qz374c Qz2e92 Qz3a71 Qz3ec0 Qz3ec1 Qz3ec6 Qz3ec3 Qz3ed5 Qz3f0a Qz3f0b Qz3f10 Qz5 Qz3a77 Qz37cd.
Import SourceSemantics Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The warm heads at a cut from the later facts.  Open are only the links kept by a normal return of
   prepare_dispatch and the warm links of a created message. *)
Theorem warm_heads_closed input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall lower,prepare_dispatch_links start(lower+1+1) ->created_warm start(lower+1) ->
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
later_history start(lower+1) ->payment_seeds start(lower+1) ->
inflight_heads start(lower+1) ->
later_meter start(lower+1) ->
Qz377a.saved_publications start(lower+1) ->
timed_package_residuals64 start(lower+1+1) ->
later_transaction_returns start(lower+1+1) ->
payment_light_sites start(lower+1) ->
selected_transfer_targets start(lower+1) ->
all_creation103 start(lower+1) ->
bb_aw_head start(lower+1) /\warm_prefixes start(lower+1).
Proof.
intros D start lower Dispatch WarmC U P History Seeds Heads Meter Pub Pack Txs Light Paid Created.
pose proof(proj2(proj1(proj2(Seeds(lower+1+1)ltac:(lia)))))as Auth.
pose proof(preparation_links_kept input ctxt s0 k(lower+1)D U P Auth Dispatch)as Keep.
pose proof(warm_heads_later start lower History U P)as Later.
pose proof(launch_links_from_preparation input ctxt s0 k lower D U P Seeds History Txs Pack Keep WarmC)as Launch.
pose proof(linked_dispatch_holds input ctxt s0 k lower D U P Light Paid Later Created)as Linked.
pose proof(chained_dispatch_holds input ctxt s0 k lower D U P Light Paid Later Created)as Chained.
exact(warm_heads_from_launches input ctxt s0 k lower D Launch Linked Chained
U P History Seeds Heads Meter Pub Pack Txs Light Paid Created).
Qed.
End Qz3f11.

Module Qz3f12.
(* A creation transaction keeps the insertion links of the two warm tables of its message up to its first frame. *)
Import pan_commonProps.
Import List.
Import lemmas.
Import extra.
Import asm.
Import list.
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
Import alignment.
Import Qz2434 Qz1345 Qz12a0 Qz220e Qz2449 Qz2e06 Qz1b57 Qz2022 Qz32d9 Qz2e1c Qz19d2 Qz2e5c Qz164a Qz1659 Qz2e5b Qz12ab Qzc8 Qzf19 Qz182f Qzaa9 Qz1000 Qz4a1 Qz11fe Qz376 Qzdc3 Qz0 Qz11c7 Qzff8 Qz1386 Qzdf7 Qz1388 Qz2013 Qz1c Qz186f Qz1b5f Qz208 Qzf Qz10 Qz1981 Qze97 Qz1189 Qz4a5 Qz453 Qz8ea Qz648 Qz6ac Qz31b Qz1620 Qze1 Qz1941 Qz3502 Qz1003 Qz1397 Qz2fd0 Qz39cc Qz2e03 Qz2e04 Qz2e3e Qz3216 Qz4fd Qzd65 Qz8b7 Qz8f2 Qz4a Qz1e6f Qz31b3 Qz107e Qz22e9 Qzd4 Qz3 Qz1 Qzd62 Qz23 Qz18 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qz15bf Qz1dc1 Qz3b4 Qze3 Qzf0d Qz5 Qz1e Qz159 Qzddd Qz1c7 Qz22e7 Qz670 Qz4f Qzd52 Qz1ed0 Qz3212 Qz44f Qz3733 Qz3939 Qz393a Qz3b8 Qzf7 Qz37cd Qz4ff Qz3627 Qz39ba Qz39cd Qz39cf Qz3734 Qzd76 Qz3b7 Qz3ba Qz3b5 Qz382 Qz3995 Qz39b9 Qze50 Qz39d1 Qze0 Qzdbd.
Import Qz3de Qz2fd9 Qz2fa9 Qz11fd Qz2ef Qz229a Qz2424 Qz2d78 Qz2e92 Qz3eea Qz3eec Qz3eee Qz3f02 Qz3f03 Qz3d44.

Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation creation_body:=Qz3b5.creation_body.
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).
Local Abbreviation nonce_fn:=(function_body guestFn_increment_nonce).
Local Abbreviation commit_fn:=(function_body guestFn_modify_state_commit).
Local Abbreviation getter_fn:=(function_body guestFn_get_account).

(* What an account commit needs of the globals and of the places of the journal and the key buffer. *)
Definition commit_globals {F}(x:state 64 F)bs tx log:Prop:=
storage_key_order bs tx /\FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals x)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals x)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).

(* indexed_nonce_warm for the address of a creation, at any place of the program. *)
Theorem created_nonce_warm input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached Qz1e.entry_call boot nonce_fn s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
(forall x,reached nonce_fn s commit_fn x ->FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs) ->commit_globals x bs tx log) ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce_fn,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
warm_peers s t msg.
Proof.
intros D boot Site U P I Addr K Globals Floor Call Time.
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
set(Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first).
set(Key:=fun u:S=>created_key u bs tx msg fence first ca).
assert(Read:forall g z val,reached nonce_fn s getter_fn g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(getter_fn,g)=(Some(panSem.Return val),z) ->(Tables z /\Key z) /\Tables g /\Key g).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
pose proof(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) K)as Kg.
destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Kg Floor Get ltac:(lia))as(New & Keep & _).
exact(conj(conj New(created_key_keep g z _ _ _ _ _ _ Keep Kg))(conj L Kg)). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(proj1(Read g z val V E Arg Get))))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as(((Live & Ix & Ord & Links) & Kz) & Ig & Kg).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u) by exact(created_key_keep z u _ _ _ _ _ _ (fun X H=>proj1(relocation_heap z u _ _ _ _ _ hp top Frame X H)) Kz).
pose proof New as(Ru & IxU & OrdU & LinksU).
pose proof Ru as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bu & _).
destruct(Globals u At Bu)as(Order & Sk & Before & After & J & Cap).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site At))as Mu.
refine(warm_peers_trans s g t msg (warm_peers_frame s g msg E) _).
refine(warm_peers_trans g z t msg (getter_warm_peers input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D (reached_trans _ _ _ _ _ _ Site Visit) U P (proj1 Ig) (proj1(proj2 Ig)) Arg (or_intror Kg) Floor Get ltac:(lia)) _).
refine(warm_peers_trans z u t msg (table_frame_warm z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ru Frame) _).
exact(warm_peers_trans u last t msg (created_commit_warm_peers u last bs pl rows n bo arr tx log builder msg fence first v ca
Mu Ru IxU OrdU LinksU Order Sk Before After J Cap A Ku Body) (warm_peers_frame last t msg End)).
Qed.

Lemma caller_indexed_tables {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->caller_table_links s ->w2n(block_key_address bs)+59<=w2n tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R Links Gap;pose proof(proj2(proj2(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first R Links Gap)))as Ix.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
destruct(Links bs tx B T)as(Order & Fields & _);exact(conj R(conj Ix(conj Order Fields))).
Qed.

(* The address of a creation, from the owned query of its key. *)
Lemma route_created_key {F}(s:state 64 F)bs tx msg fence first owns key:
creation_key_at_route s bs tx msg fence first owns ->creation_placement s msg ->gas_cell s msg 32=Word key ->
created_key s bs tx msg fence first key.
Proof.
intros(key0 & extra & Cell & R & Q) Place C;rewrite C in Cell;injection Cell as <-.
destruct(Place key C)as(Al & Room);exact(owned_created_key s bs tx msg fence first _ key R Al Room Q).
Qed.

(* From the body of process_create_message to its call of process_message: the storage of the address is empty, and its mark
   and its nonce are written to other tables. *)
Theorem created_prefix_warm input ctxt s0 k lower (c w:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->owns b size) ->
creation_journal_bounds bs tx log bo arr floor ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
Qz3627.wrapper_packet_origin start lower creation_body c msg packet ->
reached Qz1e.entry_call start creation_body c ->w2n msg+176<=w2n packet ->
has_word c(strlit "msg")msg ->creation_journal_seed c bs tx log msg fence first owns ->caller_table_links c ->
caller_path(child_binding(strlit "process_message"))create_route w creation_body c ->lower<=clock w ->
registered_heap c bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
warm_peers c w msg.
Proof.
intros D start U P Sponge Protect Bounds BSKey KeyLog Origin Root Room Msg
((Storage & Key) & Names & _ & _ & Place & _) Links Path Cut Init.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof Bounds as(BsLog & LogBo & BoArr & ArrTx & _).
set(reg:=fun u:S=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
assert(RM:forall u,reg u ->runtime_message_tables u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(intros u R;exact(runtime_table_restriction u bs tx msg fence first owns _ (fun b len O=>Protect b len(or_introl O))(proj1 R))).
destruct(cleared_creation_prefix c w msg tx fence M Msg (proj1 Storage) Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz19d2.path_seq_r creation_body c _ create_route w _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qz19d2.path_seq_r creation_body c _ create_route w _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz1b57.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
assert(Rz:reg z).
{ pose proof(proj1 Init)as(h & a & b & e & Ptr & Al & Max & _).
pose proof(f_equal fst Data:memory z=memory c)as Mem.
pose proof(f_equal snd Data:globals z=globals c)as Gl.
refine(registered_table_heap_frame c z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init (Protect _ _(or_intror(conj eq_refl eq_refl))) Room _ _ _).
- constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
pose proof(caller_table_links_data c z Data Dom Byte Links)as Lz.
pose proof(creation_key_data c z bs tx msg fence first owns Data Dom Byte Key)as Kz.
assert(CellZ:forall off,gas_cell z msg off=gas_cell c msg off)by(intro off;unfold gas_cell;now rewrite(f_equal fst Data:memory z=memory c)).
assert(PlaceZ:creation_placement z msg)by(intros key C;rewrite CellZ in C;exact(Place key C)).
destruct(mark_creation_target_keeps_query c z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Protect Mz Rz Key Data Dom Byte Named Execute)as(_ & NamedKey & _ & Rt & _).
pose proof(payment_mark_call c z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Protect Mz Rz Key Data Dom Byte Named Execute Lz)as Lt.
pose proof Kz as(ca & _ & CaZ & _).
pose proof(Named ca ltac:(rewrite <-CellZ;exact CaZ))as TargetZ.
pose proof(route_created_key z bs tx msg fence first owns ca Kz PlaceZ CaZ)as CkZ.
(* The mark. *)
destruct(plain_call_none z marked _ _ Execute)as(pc & ls & sh & v & fin & (args & Actual & Lookup & Tick) & Body & _ & Em).
assert(Fn:FLOOKUP guest_table(strlit "mark_account_created")=Some([(strlit "addr",One)],(function_body guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(a1 & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in TargetZ;rewrite TargetZ in Actual;injection Actual as <-.
set(call:=set_locals ls(dec_clock z))in *.
assert(Tcall:indexed_transfer_tables call bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ apply(indexed_transfer_tables_same_data z call bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl eq_refl eq_refl).
exact(caller_indexed_tables z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(RM z Rz)Lz ltac:(lia)). }
pose proof(created_key_keep z call _ _ _ _ _ _ (preserve_reservations_frame z call _ _ _ _ _ eq_refl) CkZ)as CkCall.
pose proof(mark_created_warm call fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ca v Mz Tcall Addr Body)as Warm1.
destruct(resident_mark_created call fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ca v Mz Tcall Addr CkCall Body)
as(_ & Keep & _ & MsgKeep).
pose proof(created_key_keep call fin _ _ _ _ _ _ Keep CkCall)as CkFin.
assert(CkMark:created_key marked bs tx msg fence first ca)
by(rewrite Em;exact(created_key_keep fin (set_locals(locals z)fin) _ _ _ _ _ _ (preserve_reservations_frame fin (set_locals(locals z)fin) _ _ _ _ _ eq_refl) CkFin)).
assert(CaMark:gas_cell marked msg 32=Word ca).
{ rewrite <-CaZ,Em;change(gas_cell fin msg 32=gas_cell call msg 32);refine(MsgKeep(msg+n2w 32)%w _).
pose proof(w2n_lt packet);unfold contained_word;rewrite frame_slot_offset by lia;lia. }
(* The nonce. *)
destruct NamedKey as(key & TargetM & CellM);rewrite CaMark in CellM;injection CellM as <-.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
destruct(plain_call_none marked w _ _ Inc)as(pc2 & ls2 & sh2 & v2 & fin2 & Enter2 & Body2 & _ & Ew).
pose proof Enter2 as(args2 & Actual2 & Lookup2 & Tick2).
assert(Fn2:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(nonce_fn,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Lookup2;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn2 Lookup2)as(a2 & -> & Addr2 & ->).
cbn[extra.OPT_MMAP eval]in Actual2;unfold has_word in TargetM;rewrite TargetM in Actual2;injection Actual2 as <-.
set(call2:=set_locals ls2(dec_clock marked))in *.
assert(Visit:reached creation_body c nonce_fn call2)
by(eapply reached_child;[eapply reached_child;[exact AtMark|apply seq_left_run]|eapply called_run;exact Enter2]).
assert(Tcall2:indexed_transfer_tables call2 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ apply(indexed_transfer_tables_same_data marked call2 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl eq_refl eq_refl).
exact(caller_indexed_tables marked bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(RM marked Rt)Lt ltac:(lia)). }
assert(Warm2:warm_peers call2 fin2 msg).
{ refine(created_nonce_warm input ctxt s0 k call2 fin2 ca lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first v2
D (reached_trans _ _ _ _ _ _ Root Visit) U P Tcall2 Addr2
(created_key_keep marked call2 _ _ _ _ _ _ (preserve_reservations_frame marked call2 _ _ _ _ _ eq_refl) CkMark) _ Sponge Body2 _).
- intros y AtY By;pose proof(reached_trans _ _ _ _ _ _ Visit AtY)as Path2.
destruct(creation_journal_reached creation_body c _ y log (proj1 M) ltac:(split;reflexivity) Path2 Names)as(J & Cap).
destruct(Qz3627.wrapper_path_key input ctxt s0 k lower creation_body c msg packet _ y D Origin Path2)as(bs' & B' & Sk).
rewrite By in B';injection B' as <-.
assert(KeyTx:w2n(block_key_address bs)+64<=w2n tx)by lia.
assert(LogTx:w2n log+journal_bytes<=w2n tx)by lia.
exact(conj(conj BSKey KeyTx)(conj Sk(conj BsLog(conj LogTx(conj J Cap))))).
- rewrite Ew in Cut;exact Cut. }
refine(warm_peers_trans c z w msg (warm_peers_same c z msg (f_equal fst Data) Dom Byte) _).
refine(warm_peers_trans z call w msg (warm_peers_frame z call msg eq_refl) _).
refine(warm_peers_trans call fin w msg Warm1 _).
refine(warm_peers_trans fin marked w msg (warm_peers_frame fin marked msg ltac:(rewrite Em;reflexivity)) _).
refine(warm_peers_trans marked call2 w msg (warm_peers_frame marked call2 msg eq_refl) _).
exact(warm_peers_trans call2 fin2 w msg Warm2 (warm_peers_frame fin2 w msg ltac:(rewrite Ew;reflexivity))).
Qed.

(* From the call of process_message_call to the end of account_deployable. The table places are those of created_entry_holds. *)
Theorem wrapper_deploy_warm input ctxt s0 k cut (sc mid midd:S) els lsd rtd val msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(cut+1) ->saved_pair_words Qz1e.entry_call start(cut+1) ->
invocation_facts start sc cut ->caller_table_links sc ->
reached Qz1e.entry_call start invoke_message sc ->
Qz81.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper els One ->
let e:=set_locals els(dec_clock sc)in
follows_route out_path route_body e route_site mid ->follows_route[seq_first;conditional_yes]route_site mid create_branch mid ->has_word mid(strlit "msg")msg ->
let en:=set_locals lsd(dec_clock mid)in
Qz81.entry_call mid(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)lsd rtd ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),midd) ->cut+1+1<=clock midd ->
warm_peers sc midd msg.
Proof.
intros D start U P Facts SiteLinks Rsc Enter e Steps1 Pick Mw en EnterD RunD Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(At:reached Qz1e.entry_call start message_wrapper e)by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(route_reaches _ _ _ _ _ Steps1)as VisitMid.
pose proof(route_reaches _ _ _ _ _ Pick)as ToBranch.
pose proof(reached_trans _ _ _ _ _ _ At VisitMid)as Rmid.
assert(ToDep:reached create_branch mid (function_body guestFn_account_deployable) en)
by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact EnterD]).
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rmid ToBranch) ToDep)as Ren.
pose proof(path_clock_bound _ _ _ _ ToDep)as Tw.
pose proof(evaluate_clock _ _ _ _ RunD)as Td.
pose proof(path_clock_bound _ _ _ _ VisitMid)as Te.
assert(Tsc:cut+1<=clock sc)by(change(clock e)with(clock sc-1)in Te;lia).
destruct Facts as(en0 & b & bo & arr & pl & rows & n & bs & ws & Ren0 & Path0 & Rb & Pl & CatB & Places & SpBs & KeyBo & St & Indexed & CacheSc & Packet & Fee & _ & _).
assert(BoArr0:w2n bo<=w2n arr)by(pose proof CatB as(_ & (idx & hx & k0 & lg & ow & tb & _ & _ & _ & _ & _ & _ & _ & BA & _) & _);lia).
assert(KeyLo:w2n(block_key_address bs)<=w2n bo)by lia.
destruct Fee as(Inv & Env & _).
destruct Env as
((tx & log & buf & dir & floor & fence & e0 & ToE & ToSite & Fence & J & B & Buf & Floor & Group & Scan & Seed & Install &
msg0 & first & Named & Warm & Regular & SenderRegion & Empty & ptr & Target & Dest & Safe) & Position).
set(base:=with_receipt_region(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(block_key_address bs)arr).
destruct(Install msg0 first Warm)as(Tables & Cold & _).
pose proof(message_interval_shrink sc bs tx msg0 fence first _ _ bo arr KeyLo BoArr0 Tables)as Small.
assert(Low:ptr=n2w 0 \/sourceBase<=w2n ptr)by(destruct Safe as[Z|[L H]];auto).
assert(Fields0:ordinary_wrapper_fields sc bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first)
by(exact(conj Named(conj Target(conj Low(conj J(conj B(conj Buf(conj Floor(conj Small Scan))))))))).
pose proof(prefix_wrapper_entry_fields input ctxt s0 k (cut+1) bo arr pl rows n bs ws sc els
msg0 ptr tx log buf dir floor fence first D U P Rsc Enter ltac:(cbv zeta;change(cut+1<=clock e);lia) Inv Fields0)as Layout.
pose proof(wrapper_creation_journal e bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first
(ordinary_request_frame _ _ _ _ _ _ _ sc e (path_mapped _ _ _ _ M Rsc) eq_refl Inv) Layout)as Journal.
pose proof(proj2 Journal)as(BsLog & LogBo & BoArr & ArrTx & FloorBound).
pose proof Layout as(NamedE & Region & Cell & _).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(proj1 Ms)as Ce.
destruct(output_prefix_target e mid route_site msg0 ptr Ce NamedE Region Cell Steps1)as(_ & Mmid & CellMid & _).
assert(msg0=msg)by(unfold has_word in Mw,Mmid;rewrite Mw in Mmid;injection Mmid as E;exact(eq_sym E)).
subst msg0.
destruct(created_selection mid mid msg ptr Mmid CellMid ToBranch Pick)as(Zero & _).
assert(Null:gas_cell mid msg 24=Word(n2w 0))by(rewrite CellMid,Zero;reflexivity).
destruct Region as(packet & fp & sp & Arena & Ordered & Room).
destruct(output_prefix_heap e mid route_site packet fp sp Ce Arena Ordered Steps1)as(Ptrs & Order & Span & Keep).
set(stop:=heap_next packet(n2w 96))in *.
pose proof Order as(_ & Max & FpLo & SpLo & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n heap_limit)by(change(w2n stop<=w2n heap_limit)in Max;lia).
assert(Keys:forall key0,List.In key0 [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals mid)key0=FLOOKUP(globals e)key0).
{ intros key0 In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(prefix_keeps_key key0(Reflected key0 In) e mid route_site packet fp sp Ce Arena Ordered Steps1). }
assert(Heap:table_heap_frame e mid packet stop).
{ constructor;try assumption;[exact(proj1 Arena)|exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|
exact(reached_domain _ _ _ _ VisitMid)|exact(reached_byte_order _ _ _ _ VisitMid)]. }
assert(BSKey:w2n bs+80<=w2n(block_key_address bs))
by(pose proof Places as(b2 & _ & _ & _ & _ & _ & _ & _ & Kb & _);exact Kb).
assert(Cover:forall b0 len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b0 len ->base b0 len)
by(intros b0 len Own;left;exact Own).
pose proof(creation_key_from_wrapper sc mid els ptr bs tx msg fence first packet stop base (path_code _ _ (proj1 M) _ _ Rmid)
(Cover _ _ ltac:(left;left;left;auto)) Cold Tables Target (proj2 Dest) Heap Room ltac:(lia) Mmid Null lsd rtd EnterD)
as((key & extra & Addr & Owning & Query) & CellKey).
pose proof(creation_placement_at_route sc mid els ptr msg packet stop Target (proj2 Dest) Heap Room Null)as Place.
destruct(Place key (CellKey key Addr))as(AlKey & KeyRoom).
pose proof(owned_created_key en bs tx msg fence first _ key Owning AlKey KeyRoom Query)as Created.
assert(Ten:runtime_message_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by exact(runtime_table_restriction en bs tx msg fence first _ _ (fun b0 len O=>or_introl(or_introl(Cover b0 len O))) Owning).
assert(Tsc0:runtime_message_tables sc bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by exact(runtime_table_restriction sc bs tx msg fence first base _ Cover(seed_owned_runtime_tables sc bs tx msg fence first base Tables)).
pose proof(caller_table_links_frame mid en eq_refl (payment_prefix_links e mid bs tx msg fence first packet stop base Tables Heap
(caller_table_links_frame sc e eq_refl SiteLinks)))as LinksEn.
assert(Global:global_word start(strlit "ev")).
{ change(global_word s0(strlit "ev"));refine(install_word (strlit "ev") guestAst _ s0 false _ D _);[discriminate|vm_compute;reflexivity]. }
destruct(reached_global_word _ _ _ _ _ Ren Global)as(ev & Ev).
assert(KeyTx:w2n(block_key_address bs)+64<=w2n tx)by lia.
assert(KeyTx0:w2n(block_key_address bs)+59<=w2n tx)by lia.
assert(TimeD:cut+1<=clock midd)by lia.
refine(warm_peers_trans sc e midd msg (warm_peers_frame sc e msg eq_refl) _).
refine(warm_peers_trans e mid midd msg (table_frame_warm e mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
(runtime_msg_state_frame sc e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tsc0) (runtime_msg_state_frame en mid _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ten) Heap) _).
refine(warm_peers_trans mid en midd msg (warm_peers_frame mid en msg eq_refl) _).
exact(deploy_warm_peers input ctxt s0 k en midd ev sp key val (cut+1) bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Ren U P RunD TimeD Ev (proj2(proj2 Ptrs)) (N.le_trans _ _ _ FpLo SpLo) SpBs (conj BSKey KeyTx) Addr Created
(receipt_lookup_indexes en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Ten LinksEn KeyTx0)).
Qed.

(* At the first frame of a creation transaction both warm tables of the message have their insertion links. *)
Theorem created_warm_links input ctxt s0 k lower (x p:S) msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
later_system_returns start(lower+1) ->later_transaction_returns start(lower+1) ->timed_package_residuals64 start(lower+1) ->
lower+1+1<=clock x ->Qz3734.created_launch start x p msg ->
warm_link_at p msg 152 /\warm_link_at p msg 160.
Proof.
intros D start U P Systems Txs Rest Late0 (s1 & z & o & ls & rt & child & t & w & lw & Rp & _ & _ & _ & _ & _ & Ro & Ent & Open & Ep & Mo & Mw & Men & Gen & WP & EP & PX & Rw).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(TimeP:lower+1+1<=clock p)by(pose proof(path_clock_bound _ _ _ _ PX);lia).
destruct(created_route_back start w msg M Rw Mw)as(site & sc & els & e & u & lsd & rtd & val & mid & c &
In0 & _ & Rsc & Msc & Enter & Ee & CE & Me & Steps & Pick & Ru & _ & Mu & EnterD & RunD & DC & SameC & Late & Mc & Rc & Path).
pose proof(path_clock_bound _ _ _ _ EP)as T1.
pose proof(path_clock_bound _ _ _ _ WP)as T2.
pose proof(path_clock_bound _ _ _ _ (Qz1623.cut_path_reaches _ _ _ _ _ Path))as T3.
assert(ToP:reached site sc process_child_tail p).
{ refine(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Pick)
(reached_trans _ _ _ _ _ _ DC(reached_trans _ _ _ _ _ _(Qz1623.cut_path_reaches _ _ _ _ _ Path)(reached_trans _ _ _ _ _ _ WP EP)))))). }
pose proof(path_clock_bound _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k (lower+1) sc u els msg D U P Rsc Msc ltac:(lia) (reached_trans _ _ _ _ _ _ Rsc CE) Me Steps Pick). }
pose proof(invocation_facts_hold input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(invocation_links_hold input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve & Links & FeeSite).
pose proof Facts as(e1 & b1 & bo1 & arr1 & pl1 & rows1 & n1 & bs1 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (env & Indexed) & _).
assert(Indexed1:indexed_admission start sc env (lower+1)).
{ destruct Indexed as((pr & md & R1 & R2 & R3 & R4 & R5 & R6) & pre & mid0 & fst0 & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & ws0 & cells0 & (A1 & A2 & A3 & A4 & A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
pose proof(package_links start(lower+1)(package_of_residuals64 input ctxt s0 k lower D U P Rest) sc msg Rsc ltac:(lia) Msc)as LinksSc.
pose proof(wrapper_deploy_warm input ctxt s0 k lower sc u mid els lsd rtd val msg D U P Facts Links Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia))as Deploy.
destruct(created_entry_holds input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P
(fun m0 Hm=>ordinary_warm_orders_hold input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia) Hm)
(invocation_read_area input ctxt s0 k (lower+1) (lower+1) sc env D U P Systems Txs Indexed1 (N.le_refl _)) Facts Reserve Links (FeeSite (ex_intro _ env Indexed1))
Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia) DC SameC Mc)
as(bo & arr & pl & rows & n & bs & ws & tx & log & buf & dir & floor & fence & first & packet & stop & base & Entry & _ & _).
pose proof Entry as(Nib & SpPl & PlBs & Protect & Geo & BSKey & KeyLog & Src & Room & Span & _ & Seed & Ln & FeeC & Bag & Before & Reg & _).
set(en:=set_locals lw(dec_clock w))in *.
assert(Tw:lower+1<=clock w)by(change(clock en)with(clock w-1)in T1;lia).
pose proof(created_prefix_warm input ctxt s0 k (lower+1) c w bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D U P ltac:(lia) Protect Geo BSKey KeyLog Src Rc Room Mc Seed Ln Path Tw Reg)as Prefix.
destruct(created_open input ctxt s0 k (lower+1) c w o t lw ls rt child bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D U P Nib SpPl PlBs Protect Geo BSKey KeyLog Src Rc Room Span Mc Seed Ln FeeC Bag Before Reg Path WP Men Ro Gen Mo Ent Open
ltac:(rewrite <-Ep;exact EP) ltac:(rewrite <-Ep;exact TimeP))as(wide & Inc & OpenS & _).
rewrite <-Ep in OpenS.
pose proof Geo as(BsLog & LogBo & BoArr & ArrTx & FloorBound).
destruct(Qz39cc.creation_prefix_registered input ctxt s0 k (lower+1) c w en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P Nib SpPl ltac:(lia) ltac:(lia) ltac:(lia) Protect Geo Src Rc Room Mc Seed Ln Path Tw eq_refl Reg)as(RegEn & _).
assert(Ten:runtime_message_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by exact(runtime_table_restriction en bs tx msg fence first _ _ (fun b0 len O=>Protect b0 len(or_introl O)) (proj1 RegEn)).
assert(Tp:runtime_message_tables p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by exact(runtime_table_restriction p bs tx msg fence first _ _ (fun b0 len O=>Inc b0 len(Protect b0 len(or_introl O))) (proj1(proj1(proj1(proj2(proj2(proj2 OpenS))))))).
pose proof Ten as(top & _ & _ & _ & PtrEn & _ & TopHi & _ & _ & _ & MsgFirst & TopFirst & _).
change(w2n heap_limit)with scratchStart in TopHi.
assert(MsgLow:w2n msg+176<=scratchStart)by lia.
assert(Tt:lower<=clock t)by(rewrite Ep in TimeP;change(lower+1+1<=clock t)in TimeP;lia).
destruct(opened_root_heap_words input ctxt s0 k o ls rt t child lower D U P Ro Ent Open Tt msg Mo MsgLow)as(_ & HeapT).
assert(OpenPeers:warm_peers en p msg).
{ refine(heap_warm_peers bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first en p top Ten Tp PtrEn
(reached_domain _ _ _ _ EP)(reached_byte_order _ _ _ _ EP) _).
intros a _ Hi;rewrite Ep;change(memory t a=memory en a);rewrite HeapT by lia;exact(f_equal(fun m=>m a)(f_equal fst Gen)). }
refine(warm_peers_links sc p msg _ LinksSc).
refine(warm_peers_trans sc mid p msg Deploy _).
refine(warm_peers_trans mid c p msg (warm_peers_frame mid c msg SameC) _).
refine(warm_peers_trans c w p msg Prefix _).
exact(warm_peers_trans w en p msg (warm_peers_frame w en msg eq_refl) OpenPeers).
Qed.

(* The form that the start of the frame loops asks for. *)
Theorem created_warm_holds input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
payment_seeds start(lower+1) ->
later_transaction_returns start(lower+1+1) ->timed_package_residuals64 start(lower+1+1) ->
Qz3f10.created_warm start(lower+1).
Proof.
intros D start U P Seeds Txs Rest x p msg Late Launch.
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
exact(created_warm_links input ctxt s0 k(lower+1)x p msg D U1 P1(Qz3943.system_returns_hold input ctxt s0 k(lower+1)D U P Seeds)Txs Rest Late Launch).
Qed.
End Qz3f12.

Module Qz3f13.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qze3 Qz5d5 Qz5f7 Qz31b Qz44f Qzde Qz18 Qz8b1 Qz8b7 Qzdf7 Qze97 Qz12bc Qzf6f Qz621 Qz22eb Qz229a Qz1d30 Qz1e32 Qz1be8 Qze93.

Import Qz81.
Import Qzd4.
Import Qz3ec3.
Import Qz1.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The two routes of prepare_dispatch.  The creation route ends with its own Return. *)
Definition creation_route:prog 64:=match dispatch_body with Dec _ _ _ (Seq(If _ p _)_)=>p|_=>Skip end.
Definition recipient_route:prog 64:=match dispatch_body with Dec _ _ _ (Seq _ q)=>q|_=>Skip end.
Example dispatch_routes:dispatch_body=
Dec(strlit "msg")One(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 112)]))
(Seq(If(Cmp asm.Equal(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 24)]))(Const(n2w 0)))creation_route Skip)recipient_route).
Proof. reflexivity. Qed.

(* The invariant of both routes: the frame ev is its own root, so both of its warm words name the tables of msg. *)
Definition dispatch_ready (x:S)ev rec bs pl rows n bo arr tx log buf msg fence first:Prop:=
message_setup_state x ev rec ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
lookup_indexes x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.

(* The creation route keeps the invariant. *)
Definition creation_route_ready (start:S)c:Prop:=
forall x z v ev rec ca bs pl rows n bo arr tx log buf msg fence first,
reached Qz1e.entry_call start creation_route x ->
evaluate(creation_route,x)=(Some(panSem.Return v),z) ->c<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->has_word x(strlit "msg")msg ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
gas_cell x msg 32=panSem.Word ca ->created_key x bs tx msg fence first ca ->
dispatch_ready x ev rec bs pl rows n bo arr tx log buf msg fence first ->
dispatch_ready z ev rec bs pl rows n bo arr tx log buf msg fence first.
End Qz3f13.

Module Qz3f14.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd65 Qz662 Qz2c50 Qz2cf2 Qz2ab3 Qz2c4d Qzd4 Qz3 Qz1 Qze0b Qz1b87 Qzaa3 Qze0a Qz1b84 Qz4a Qzde Qz12bc Qz184 Qz12de Qz1300 Qz18 Qzddc Qz12fe Qz2ac Qz1b77 Qze1f Qz1c Qze25 Qz81 Qz54 Qz1620 Qzd66 Qz679 Qze97 Qz5 Qz670 Qz9a6 Qz8f2 Qz159 Qze55.
Import finite_map.
Import panLang.
Import SourceSemantics.
Import lemmas.
Import asm.

Import Qzc Qz10 Qz4bf Qz4c4 Qz8c Qz7.
Import Qz55 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz56 Qz4ee Qz2c0 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz2c4 Qz49e Qz2c2 Qz1e Qz3de.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qzf6b Qzf68.
Import Qzf6d Qz872 Qz480.
Import Qzf57 Qz1cc.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzebd Qzec2 Qzf76 Qzdf2 Qzeed Qz6a5 Qz158 Qzd62 Qz8b1.
Import Qzf78 Qzf15 Qz54b Qz54a Qzf79 Qzf7b Qzef0 Qz4f.
Import Qz189 Qz16b.
Import Qzf13 Qzf14 Qzf84 Qzf16.
Import Qzf83 Qzf85.
Import Qzddd Qzf1e.
Import Qz150 Qz1c6 Qzf8d Qze0d Qzfd Qz9d Qz16a.
Import Qzf8e Qzf86.
Import Qzf8f Qz12df Qz1281 Qz1282 Qz1296 Qz1299.
Import Qz1287 Qz12b3 Qz129a Qz127e.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b.
Import Qzf75 Qz4f5.
Import Qzf88 Qzf89.
Import Qzf73 Qzf8a.
Import Qzf90 Qzf8b.
Import Qze67 Qzf92.
Import Qzf91.
Import Qz12d0 Qz12c1 Qz127b Qz8b6.
Import Qz12e6.
Import Qz12bd.


Import Qze0a Qze1e Qz3ec3.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

(* The address of delegated code in prepare_dispatch: a copy on the heap, whose warming keeps the tables of the
   message and their links, for every frame whose message the tables belong to. *)
Section Delegated.
Context {F:Type}(ev rec:word 64)(bs pl rows n bo arr tx log:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Local Abbreviation St:=(state 64 F).
Definition setup_ready (u:St):Prop:=
message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
lookup_indexes u bs pl rows n bo arr tx log builder msg fence first.
(* An address that can be read and inserted into the warm table. *)
Definition warm_ready (u:St)key:Prop:=
setup_ready u /\lookup_key u bs tx key /\warm_relative_key u(load_table(memory u)ev 168)key.

Lemma setup_ready_data (s t:St):memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->setup_ready s ->setup_ready t.
Proof.
intros E D B(L & I);split;[exact(message_setup_same s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E D B L)|exact(lookup_indexes_data s t _ _ _ _ _ _ _ _ _ _ _ _ I E D B)].
Qed.

Lemma warm_ready_data (s t:St)key:memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->warm_ready s key ->warm_ready t key.
Proof.
intros E D B(R & K & hp & H & Sup);split;[exact(setup_ready_data s t E D B R)|split;[exact(lookup_key_data s t _ _ _ K E D B)|]].
pose proof(f_equal fst E:memory t=memory s)as Mu;pose proof(f_equal snd E:globals t=globals s)as Gl.
exists hp;split;[unfold heap_ptr_at;rewrite Gl;exact H|rewrite Mu;exact Sup].
Qed.

Theorem alloc_copy_ready (s t:St)name src rest:
mapped s ->frame_record ev ->setup_ready s ->
evaluate(alloc_copy_twenty name src rest,s)=(None,t) ->
exists hp u last,has_word u name hp /\warm_ready u hp /\
reached(alloc_copy_twenty name src rest)s rest u /\evaluate(rest,u)=(None,last) /\state_frame t=state_frame last.
Proof.
intros M Ev (Live & Tables & Cache & Acc & Block) Run;pose proof Live as((hp & fp & top & (Ptr & _) & Ord) & _).
pose proof Ord as(_ & Ceiling & _ & _ & _ & Al & _).
pose proof Tables as(h0 & old & fresh & warm & Ptr0 & _ & _ & BsFit & TxFit & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run,Site at 1.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Site Run)as(vs & b & ls & rt & val & z & last & Args & Look & _ & Alloc & _ & At & Body & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 24) val (proj1 M) eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(heap_ptr_at s p)in H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(heap_next hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
destruct(seq_done (copy_twenty name src) rest before last Body)as(u & Copy & Tail).
assert(Mb:mapped before)by exact(mapped_preserved _ _ _ _ Alloc M).
assert(K:has_word before name hp)by apply bind_same.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Copy)as(Names & Globals & Kept).
set(stop:=heap_next hp(n2w 24))in *.
assert(BG:globals u=globals s |+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:heap_ptr_at u stop)by(unfold heap_ptr_at;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1 & _ & B1 & _);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2 & _ & B2 & _).
assert(Old:forall a,w2n a+8<=w2n hp ->memory u a=memory s a)by(intros q Bound;rewrite(Kept q)by(left;exact Bound);exact(f_equal(fun m=>m q)Mem)).
assert(High:forall a,scratchStart<=w2n a ->memory u a=memory s a).
{ intros q B;rewrite(Kept q)by(right;change(w2n stop<=scratchStart)in Limit;lia);exact(f_equal(fun m=>m q)Mem). }
assert(Heap:table_heap_frame s u hp stop).
{ constructor;[exact Ptr|exact S|unfold stop,heap_next;apply aligned_align|lia|apply Keys;discriminate|apply Keys;discriminate
|exact(eq_trans D2 D1)|exact(eq_trans B2 B1)|exact Old]. }
destruct(copied_address_read_indexes s u bs pl rows n bo arr tx log builder msg fence first hp stop Tables Acc Block Ptr S Al ltac:(lia) (eq_trans D2 D1)(eq_trans B2 B1) Old)as(Au & Bu).
exists hp,u,last;split;[unfold has_word;rewrite Names;exact K|split;[|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|reflexivity]]]].
split;[split;[exact(fresh_heap_setup s u ev rec ev bs pl rows n bo arr tx log builder msg fence first hp stop Ev Ev Heap Keys High Live)|]|split;[right;exact(conj Au Bu)|]].
- split;[exact(runtime_heap_frame s u bs pl rows n bo arr tx log builder msg fence first hp stop Tables Heap)|split].
+ exact(linked_cache_older_words s u hp stop tx(block_key_address bs) Cache Ptr S ltac:(lia) ltac:(lia) (eq_trans D2 D1)(eq_trans B2 B1) Old).
+ exact(conj(forget_account_read_position true u tx hp Au)(forget_block_read_position u bs hp Bu)).
- exact(fresh_address_key s u ev rec ev bs pl rows n bo arr tx log builder msg fence first hp stop Ev Live Ptr S ltac:(lia) Old High).
Qed.

(* A charge changes two gas words of the frame. *)
Lemma fee_ready (s t:St)fee key:
mapped s ->frame_record ev ->warm_ready s key ->evaluate(fee_for fee,s)=(None,t) ->locals t=locals s /\warm_ready t key.
Proof.
intros M Fr((Live & Ix) & Key & Rel)Run.
destruct(returning_delegation_fee s t ev fee M (proj1(proj1(proj2(proj2 Live)))) Run)as(Loc & Gl & Kept).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof Ix as((hp & old & fresh & warm & H & Al & Lim & Rest) & _).
destruct(lookup_heap_frame s t bs pl rows n bo arr tx log builder msg fence first hp key Ix Key H Gl D B)as(It & Kt).
{ intros a Bound;apply Kept;intro Eq;rewrite Eq in Bound;destruct Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof;
rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;lia. }
split;[exact Loc|split;[split;[|exact It]|split;[exact Kt|]]].
- apply(message_setup_slot_frame s t ev rec ev bs pl rows n bo arr tx log builder msg fence first Fr Fr(or_introl eq_refl)Gl D B);[|exact Live].
intros a Apart;apply Kept;apply Apart;cbn;auto.
- apply(Qz12e3.gas_keeps_warm_key s t ev rec ev bs pl rows n bo arr tx log builder msg fence first key Fr Live Gl);[|exact Rel].
intros a Apart;apply Kept;apply Apart;cbn;auto.
Qed.

Lemma warm_step_ready (s t:St)key:
mapped s ->frame_record ev ->has_word s(strlit "daddr")key ->warm_ready s key ->evaluate(delegated_warm,s)=(None,t) ->
locals t=locals s /\setup_ready t /\lookup_key t bs tx key.
Proof.
intros M Fr Word((Live & Ix) & Mode & Key)E;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(warm_actual_operand s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(message_setup_same s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)as Le.
assert(Sup:supported_warm_entry en ev)by(right;right;exists key;auto).
pose proof(warm_account_setup en z ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Le Sup Run)as Lz.
destruct(warm_address_lookup_indexes en z ev rec ev bs pl rows n bo arr tx log builder msg fence first key rv Fr Fr M Le
(lookup_indexes_data s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)(lookup_key_data s en _ _ _ Mode eq_refl eq_refl eq_refl) Addr Sup Run)as(Iz & Kz).
pose proof(f_equal(@memory_globals _)Frame)as E1;pose proof(f_equal(@memaddrs 64 F)Frame)as E2;pose proof(f_equal(@be 64 F)Frame)as E3.
split;[exact Loc|split;[exact(setup_ready_data z t E1 E2 E3(conj Lz Iz))|exact(lookup_key_data z t _ _ _ Kz E1 E2 E3)]].
Qed.

(* The access charge, with or without the warming. *)
Theorem delegated_access_ready (s t:St)key:
mapped s ->frame_record ev ->has_word s(strlit "daddr")key ->warm_ready s key ->
evaluate(dispatch_copy_rest,s)=(None,t) ->
exists u last,reached dispatch_copy_rest s after_warming u /\evaluate(after_warming,u)=(None,last) /\state_frame t=state_frame last /\
has_word u(strlit "daddr")key /\setup_ready u /\lookup_key u bs tx key.
Proof.
intros M Fr K Ready Run;pose proof(reached_root dispatch_copy_rest s)as At.
rewrite(proj1 cold_access_shape)in At at 2;rewrite(proj1 cold_access_shape)in Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & fin & Args & Look & _ & Test & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in K;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(warm_lookup_data_frame c z _ (proj1 M) Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom & _ & Byte & _).
pose proof(warm_ready_data s mid key Data Dom Byte Ready)as Rm.
assert(Km:has_word mid(strlit "daddr")key)by(unfold mid,restored_bindings,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(seq_done _ _ _ _ Tail)as(u & Branch & End).
exists u,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(fee_ready mid u 100 key Mm Fr Rm Branch)as(Nm & R & Kt & _).
split;[unfold has_word;rewrite Nm;exact Km|exact(conj R Kt)].
- destruct(seq_done _ _ _ _ Branch)as(paid & Fee & Warm).
destruct(fee_ready mid paid 3000 key Mm Fr Rm Fee)as(Np & Rp).
assert(Kp:has_word paid(strlit "daddr")key)by(unfold has_word;rewrite Np;exact Km).
destruct(warm_step_ready paid u key(mapped_preserved _ _ _ _ Fee Mm)Fr Kp Rp Warm)as(Nw & Rw).
split;[unfold has_word;rewrite Nw;exact Kp|exact Rw].
Qed.
End Delegated.
End Qz3f14.

Module Qz3f15.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qzd5d Qz6a4 Qz8f2.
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
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qz1c2.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qzd65.
Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import Qz3317 Qz35b0 Qz35af Qzdcb Qz1ba.
Import Qz1e1b Qz1e1a.
Import Qz1d2e Qz1864 Qz1659 Qz9d.
Import Qzf31 Qze50 Qz8b1 Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qz2ec Qz50 Qz51 Qz3e4 Qz17b Qz17a Qz74 Qz149.
Import Qz1d2b Qz1c6c Qz170e Qz16af Qz170b Qzf0d Qz1d2a Qz140e Qz621 Qz870 Qzaa2 Qz620 Qz1d2c Qz150a Qz123e Qz16f7 Qz19d2 Qz107e Qz36e Qz2b5 Qzaa4 Qzaa5.
Import Qzaa3 Qz1d2d.
Import Qz2025 Qz201c Qzcf7 Qz86.
Import extra.
Import Qz3310 Qz330f Qz3307 Qz1d34 Qz3218 Qz3302.
Import HostMemory.
Import Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e.
Import Qzd0e.
Import Qz5f7 Qz8b7 Qzdf7 Qz12bc Qzf6f Qz22eb Qz229a Qz1d30 Qz1e32 Qz1be8 Qze93.

Import Qz3ec3.

Import Qz1e32 Qz35b2 Qz3f13.
Import Qzed2.
Import Qz3d2.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma forall2_left {A B}(R:A->B->Prop)xs ys x:List.Forall2 R xs ys ->List.In x xs ->exists y,List.In y ys /\R x y.
Proof. induction 1 as[|a b xs ys H T IH];intros I;[contradiction|destruct I as[<-|I]];[exists b;cbn;auto|destruct(IH I)as(y & J & K);exists y;cbn;auto]. Qed.

(* A step below the heap pointer that changes no word outside the message record, and in the record neither
   warm word, keeps the tables of the message, the lookup tables and the warm links. *)
Theorem record_writes_keep {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->warm_link_at s msg 152 ->warm_link_at s msg 160 ->
heap_ptr_at s hp ->heap_ptr_at t hp ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->w2n a<w2n msg \/w2n msg+176<=w2n a \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w ->memory t a=memory s a) ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first /\warm_link_at t msg 152 /\warm_link_at t msg 160.
Proof.
intros(RM & Cache & Acc & Blk)L1 L2 Ptr Stop BG TG Dom Byte Keep.
pose proof RM as(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof(w2n_lt hp)as Bh.
assert(Seg:forall r b len cell,List.In r((old++fresh)++warm) ->instance_segments r b len ->contained_word b len cell ->memory t cell=memory s cell).
{ intros r b len cell I Sg(Low & End).
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Sg)as(_ & _ & Limit).
pose proof(proj2(proj1 Gr r I)(fence)(w2n first-w2n fence)b len(or_intror(conj eq_refl eq_refl))Sg)as Ap;unfold segment_apart in Ap.
apply Keep;lia. }
assert(Row:forall r,List.In r((old++fresh)++warm) ->truncate_row s hp r ->truncate_row t hp r)
by(intros r I T;exact(truncate_row_segments s t hp r T Dom Byte(fun b len cell=>Seg r b len cell I))).
assert(Find:forall base specs items spec item,List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
(forall x,List.In x items ->List.In x((old++fresh)++warm)) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->List.In item((old++fresh)++warm)).
{ intros base specs items spec item R I Sub(_ & Sl)T;destruct(forall2_left _ _ _ _ R I)as(y & J & (_ & Sy) & _).
rewrite Sy in Sl;injection Sl as E;pose proof(proj1(proj1 Gr y(Sub y J)))as Ry.
rewrite<-(reusable_address_unique s hp hp y item Ry(proj1 T)E);exact(Sub y J). }
assert(Slot:forall base off v,w2n base+off+8<=w2n msg ->leaf_table_slot s base off v ->leaf_table_slot t base off v).
{ intros base off v B(D & G);split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite Keep;[exact G|..]];rewrite frame_slot_offset by lia;lia. }
assert(SubO:forall x,List.In x old ->List.In x((old++fresh)++warm))by(intros;apply in_or_app;left;apply in_or_app;auto).
assert(SubF:forall x,List.In x fresh ->List.In x((old++fresh)++warm))by(intros;apply in_or_app;left;apply in_or_app;auto).
assert(SubW:forall x,List.In x warm ->List.In x((old++fresh)++warm))by(intros;apply in_or_app;auto).
assert(TxSpec:forall off,off=8 \/off=40 ->exists spec,List.In spec tx_rows /\record_offset spec=off).
{ intros off O.
assert(E:List.existsb(fun q=>record_offset q=?off)tx_rows=true)by(destruct O as[->| ->];vm_compute;reflexivity).
apply List.existsb_exists in E as(q & I & E);apply N.eqb_eq in E;eauto. }
assert(TxRow:forall off h item,off=8 \/off=40 ->heap_ptr_at s h ->leaf_table_slot s tx off(table_address item) ->truncate_row s h item ->
leaf_table_slot t tx off(table_address item) /\truncate_row t h item).
{ intros off h item O Hh Sl T;unfold heap_ptr_at in Hh;rewrite Ptr in Hh;injection Hh as <-.
destruct(TxSpec off O)as(spec & I & <-).
split;[apply Slot;[destruct O as[->| ->];lia|exact Sl]|exact(Row item(Find tx _ _ spec item Tx I SubF Sl T)T)]. }
split;[split;[|split;[|split]]|].
- exists hp,old,fresh,warm;split;[exact Stop|split;[exact Ah|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split.
-- apply(msg_rows_frame s t msg warm Warm Dom);apply Keep;auto;rewrite frame_slot_offset by lia;lia.
-- split;[|split;[exact Unique|exact Bounds]].
exact(runtime_group_data_frame s t hp hp _ _ Gr(N.le_refl _)Dom Byte(fun r b len a I=>Seg r b len a I)).
- destruct Cache as(h & item & Hh & Sl & T & Rest);destruct(TxRow 40 h item(or_intror eq_refl)Hh Sl T)as(A & B).
exists h,item;split;[unfold heap_ptr_at in *;rewrite Stop,<-Ptr;exact Hh|auto].
- destruct Acc as(h & item & Hh & Sl & T & Rest);destruct(TxRow 8 h item(or_introl eq_refl)Hh Sl T)as(A & B).
exists h,item;split;[unfold heap_ptr_at in *;rewrite Stop,<-Ptr;exact Hh|auto].
- destruct Blk as(h & item & Hh & Sl & T & Rest);unfold heap_ptr_at in Hh;rewrite Ptr in Hh;injection Hh as <-.
assert(I:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
exists hp,item;split;[exact Stop|split;[apply Slot;[lia|exact Sl]|split;[|exact Rest]]].
exact(Row item(Find bs _ _ account_index_table item Block I SubO Sl T)T).
- assert(Link:forall off,off=152 \/off=160 ->warm_link_at s msg off ->warm_link_at t msg off).
{ intros off O(h & r & W & T).
assert(Ws:exists spec,List.In spec message_access_rows /\record_offset spec=off)
by(destruct O as[->| ->];[exists(Build_record_table 152 20 24 4)|exists(Build_record_table 160 52 56 4)];cbn;auto).
destruct Ws as(spec & I & <-);destruct(forall2_left _ _ _ _ Warm I)as(y & J & (_ & Sy) & _).
rewrite W in Sy;injection Sy as E;pose proof(proj1(proj1 Gr y(SubW y J)))as Ry.
pose proof(reusable_address_unique s hp h y r Ry(proj1 T)(eq_sym E))as <-.
assert(Ty:truncate_row s hp y)by exact(conj Ry(proj2 T)).
exists hp,y;split;[|exact(Row y(SubW y J)Ty)].
unfold gas_cell in *;rewrite Keep;[exact W|rewrite frame_slot_offset;destruct O as[->| ->];lia|destruct O as[->| ->];auto]. }
exact(conj(Link 152(or_introl eq_refl)L1)(Link 160(or_intror eq_refl)L2)).
Qed.

Section Tail.
Context(ev rec:word 64)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Definition dispatch_kept (x:S):Prop:=
prep_links x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev /\
lookup_indexes x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\opened_stack x ev rec.

Lemma kept_moves (s t:S)hp fp sp bm:
heap_ptr_at s hp ->(forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord bm) ->w2n fp<=w2n bm<=w2n sp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->w2n a<w2n msg \/w2n msg+176<=w2n a \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w ->memory t a=memory s a) ->
(forall i,List.In i [8;16;168;176;232] ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w) ->
dispatch_kept s ->dispatch_kept t.
Proof.
intros Ptr Keys Fp Sp Sp' Range Dom Byte Keep Frame((RM & (C1 & C2) & L1 & L2) & Ix & Fr & Gap & (f & u & Fa & Ua & Ar) & (Act & Cur & (e & Em) & Pl)).
rewrite Fp in Fa;injection Fa as <-;rewrite Sp in Ua;injection Ua as <-.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by discriminate;exact Ptr).
destruct(record_writes_keep s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp Ix L1 L2 Ptr Stop
(Keys (strlit "bs") ltac:(discriminate))(Keys (strlit "ts") ltac:(discriminate))Dom Byte Keep)as(It & W1 & W2).
pose proof RM as(h & old & fresh & warm & H & _ & Hi & _ & _ & _ & Top & First & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;pose proof(w2n_lt hp)as Bh.
assert(M1:memory t(msg+n2w 152)%w=memory s(msg+n2w 152)%w)by(apply Keep;auto;rewrite frame_slot_offset by lia;lia).
assert(M2:memory t(msg+n2w 160)%w=memory s(msg+n2w 160)%w)by(apply Keep;auto;rewrite frame_slot_offset by lia;lia).
split;[split;[exact(proj1 It)|split;[|exact(conj W1 W2)]]|split;[exact It|split;[exact Fr|split;[exact Gap|split]]]].
- unfold child_message_links,load_table in *;rewrite !(Frame 168),!(Frame 176),M1,M2 by(cbn;auto 6);exact(conj C1 C2).
- exists fp,bm;split;[rewrite Keys by discriminate;exact Fp|split;[exact Sp'|lia]].
- split;[unfold active_child in *;rewrite Keys by discriminate;exact Act|split;[rewrite Keys by discriminate;exact Cur|split;[exists e;rewrite Keys by discriminate;exact Em|]]].
destruct Pl as(base & top & cap & f & u & P1 & P2 & P3 & A1 & A2 & A3 & A4 & P4 & P5 & A5 & A6 & A7).
rewrite Fp in P5;injection P5 as <-;rewrite Sp in P4;injection P4 as <-.
exists base,top,cap,fp,bm;unfold gas_cell in *.
rewrite (Frame 8),(Frame 16),(Frame 232) by(cbn;auto 6).
split;[exact P1|split;[exact P2|split;[exact P3|split;[exact A1|split;[exact A2|split;[exact A3|split;[exact A4|]]]]]]].
split;[exact Sp'|split;[rewrite Keys by discriminate;exact Fp|split;[exact A5|lia]]].
Qed.

(* A step that changes only the words that the predicate allows, and no global. *)
Lemma kept_writes (s t:S)hp:
heap_ptr_at s hp ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->w2n a<w2n msg \/w2n msg+176<=w2n a \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w ->memory t a=memory s a) ->
(forall i,List.In i [8;16;168;176;232] ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w) ->
dispatch_kept s ->dispatch_kept t.
Proof.
intros Ptr Gl Dom Byte Keep Frame K;pose proof K as(_ & _ & _ & _ & (f & u & Fa & Ua & Ar) & _).
refine(kept_moves s t hp f u u Ptr _ Fa Ua _ _ Dom Byte Keep Frame K);[intros k _;now rewrite Gl|rewrite Gl;exact Ua|lia].
Qed.

Lemma kept_data (s t:S):memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->dispatch_kept s ->dispatch_kept t.
Proof.
intros E D B K;pose proof(proj1(proj1 K))as(hp & _ & _ & _ & Ptr & _);pose proof(f_equal fst E:memory t=memory s)as Mu.
refine(kept_writes s t hp Ptr(f_equal snd E)D B _ _ K);intros;now rewrite Mu.
Qed.

(* The stores of prepare_dispatch and its bitmap. *)
Section Sites.
Context(en:S)(Men:mapped en)(Act:active_child en ev)(Link:gas_cell en ev 112=panSem.Word msg)(Rec:frame_record ev).
Lemma tail_frame_cells:handler_frame_cells ev.
Proof. apply constructor_cells;rewrite <-(proj2 Men);apply(scalar_frame_access en ev _ Men Rec);[lia|reflexivity|lia|reflexivity]. Qed.
Lemma tail_active q s:reached dispatch_body en q s ->active_child s ev.
Proof. intro At;unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Men) dispatch_keeps_ev At));exact Act. Qed.

Lemma message_store_kept a e (s t:S):
reached dispatch_body en(Store a e)s ->dispatch_message_write(Store a e)=true ->evaluate(Store a e,s)=(None,t) ->
dispatch_kept s ->locals t=locals s /\dispatch_kept t.
Proof.
intros At Msg Run K;pose proof tail_frame_cells as Cells.
destruct(dispatch_message_offset _ _ Msg)as(i & Inside & ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Men);apply(proj2 Cells);[lia|reflexivity]).
pose proof(dispatch_message_store_argument en s ev msg _ (proj1 Men) Act Slot Link At Msg)as Named.
destruct(Qz1d2c.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body FEMPTY dispatch_message_shapes
en s _ _ (proj1 Men) ltac:(intros k sh Bad;discriminate Bad) At Msg v V)as[w ->].
destruct(store_keeps_bindings _ _ _ _ Run)as(Loc & Gl);destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run)))as Kept.
pose proof(proj1(proj1 K))as(hp & _ & _ & _ & Ptr & _ & Hi & _ & _ & _ & Top & First & _);pose proof(w2n_lt hp)as Bh.
change(w2n hp<=scratchStart)in Hi;pose proof(proj1 Rec)as Low.
assert(Ib:i=104 \/i=112 \/i=120 \/i=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];auto).
split;[exact Loc|refine(kept_writes s t hp Ptr Gl Dom Byte _ _ K)].
- intros q Fit Away;apply Kept;intros ->;rewrite frame_slot_offset in Away by lia.
destruct Away as[A|[A|[A|A]]];try lia;apply(f_equal w2n)in A;rewrite !frame_slot_offset in A by lia;lia.
- intros j J;apply Kept;intro E;apply(f_equal w2n)in E;destruct Cells as(Hc & _).
assert(j<=232)by(cbn in J;intuition lia);rewrite !frame_slot_offset in E by lia;lia.
Qed.

Lemma frame_store_kept a e (s t:S):
reached dispatch_body en(Store a e)s ->dispatch_frame_write(Store a e)=true ->evaluate(Store a e,s)=(None,t) ->
dispatch_kept s ->locals t=locals s /\dispatch_kept t.
Proof.
intros At Msg Run K;pose proof tail_frame_cells as Cells;pose proof(tail_active _ _ At)as Cur.
destruct(dispatch_frame_offset _ _ Msg)as(i & Inside & ->).
destruct(Qz1d2c.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s _ _ (proj1 Men) ltac:(intros k sh Bad;discriminate Bad) At Msg v V)as(w & ->).
destruct(store_keeps_bindings _ _ _ _ Run)as(Loc & Gl);destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj2(proj2(stored_word s t _ _ _ _ (gas_address_eval s _ ev i Cur)V Run)))as Kept.
pose proof(proj1(proj1 K))as(hp & _ & _ & _ & Ptr & _ & Hi & _);change(w2n hp<=scratchStart)in Hi;pose proof(proj1 Rec)as Low.
destruct Cells as(Hc & _).
assert(Ib:i=48 \/i=56 \/i=80)by(destruct Inside as[<-|[<-|[<-|[]]]];auto).
split;[exact Loc|refine(kept_writes s t hp Ptr Gl Dom Byte _ _ K)].
- intros q Fit _;apply Kept;intros ->;rewrite frame_slot_offset in Fit by lia;lia.
- intros j J;apply Kept;intro E;apply(f_equal w2n)in E.
assert(Jb:j=8 \/j=16 \/j=168 \/j=176 \/j=232)by(cbn in J;intuition lia);rewrite !frame_slot_offset in E by lia;lia.
Qed.

Lemma bitmap_kept (x z:S)args body ls rt v:
mapped x ->Qz81.entry_call x(strlit "compute_jumpdests")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->dispatch_kept x ->dispatch_kept z.
Proof.
intros Mx Enter Eval K;set(call:=set_locals ls(dec_clock x))in *.
pose proof(kept_data x call eq_refl eq_refl eq_refl K)as Kc.
pose proof Kc as(_ & _ & _ & _ & (fp & sp & Fp & Sp & Ar) & (_ & _ & _ & Pl)).
pose proof(proj1(proj1 Kc))as(hp & _ & _ & _ & Ptr & _ & Hi & _);change(w2n hp<=scratchStart)in Hi.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
destruct(bitmap_call_length x z args body ls rt v Mx Enter Eval)as(len & -> & N & Fit).
destruct(compute_jumpdest_footprint call z len fp sp v (proj1 Mx) N Fit Fp Sp (proj1 Ar) Eval)as(bm & _ & Base & End & G & Keep).
assert(Fl:scratchStart<=w2n fp)by(destruct Pl as(b0 & h0 & c0 & f0 & u0 & _ & _ & _ & _ & _ & _ & _ & _ & F0 & Fl & _);rewrite Fp in F0;injection F0 as <-;exact Fl).
destruct tail_frame_cells as(Hc & _);pose proof(proj1(proj2 Kc))as _.
assert(Up:w2n sp<=w2n ev)by(destruct Kc as(_ & _ & _ & Gap & _);lia).
refine(kept_moves call z hp fp sp bm Ptr _ Fp Sp _ _ D B _ _ Kc).
- intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- lia.
- intros a Fa _;apply Keep;left;lia.
- intros i I;apply Keep;right;assert(i<=232)by(cbn in I;intuition lia);rewrite frame_slot_offset by lia;lia.
Qed.
End Sites.
End Tail.
End Qz3f15.

Module Qz3f16.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qze3 Qz5d5 Qz5f7 Qz31b Qz44f Qzde Qz18 Qz8b1 Qz8b7 Qzdf7 Qze97 Qz12bc Qzf6f Qz621 Qz22eb Qz229a Qz1d30 Qz1e32 Qz1be8 Qze93.

Import Qz81.
Import Qzd4.
Import Qz3ec3.
Import Qz1.
Import alignment.
Import Qzd65 Qz662 Qz2c50 Qz2cf2 Qz2ab3 Qz2c4d Qz3 Qze0b Qz1b87 Qzaa3 Qze0a Qz1b84 Qz4a Qz184 Qz12de Qz1300 Qzddc Qz12fe Qz2ac Qz1b77 Qze1f Qz1c Qze25 Qz54 Qz1620 Qzd66 Qz679 Qz5 Qz670 Qz9a6 Qz8f2 Qz159 Qze55.
Import lemmas.
Import asm.

Import Qzc Qz10 Qz4bf Qz4c4 Qz8c Qz7.
Import Qz55 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz56 Qz4ee Qz2c0 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz2c4 Qz49e Qz2c2 Qz1e Qz3de.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qzf6b Qzf68.
Import Qzf6d Qz872 Qz480.
Import Qzf57 Qz1cc.
Import Qzf6e Qz2c8 Qzf71 Qz31e Qz479.
Import Qzebd Qzec2 Qzf76 Qzdf2 Qzeed Qz6a5 Qz158 Qzd62.
Import Qzf78 Qzf15 Qz54b Qz54a Qzf79 Qzf7b Qzef0 Qz4f.
Import Qz189 Qz16b.
Import Qzf13 Qzf14 Qzf84 Qzf16.
Import Qzf83 Qzf85.
Import Qzddd Qzf1e.
Import Qz150 Qz1c6 Qzf8d Qze0d Qzfd Qz9d Qz16a.
Import Qzf8e Qzf86.
Import Qzf8f Qz12df Qz1281 Qz1282 Qz1296 Qz1299.
Import Qz1287 Qz12b3 Qz129a Qz127e.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b.
Import Qzf75 Qz4f5.
Import Qzf88 Qzf89.
Import Qzf73 Qzf8a.
Import Qzf90 Qzf8b.
Import Qze67 Qzf92.
Import Qzf91.
Import Qz12d0 Qz12c1 Qz127b Qz8b6.
Import Qz12e6.
Import Qz12bd.

Import Qze1e.

Import Qz3f13 Qz3ec3.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
(* The rest of prepare_dispatch once the code of the recipient is known. *)
Definition resolved_route:prog 64:=
match recipient_route with Dec _ _ _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ q)))=>q|_=>panLang.Skip end.
Definition alive_route:prog 64:=match recipient_route with Dec _ _ _ (DecCall _ _ _ _ (Seq p _))=>p|_=>panLang.Skip end.
Example recipient_route_shape:recipient_route=
Dec(strlit "recipient")One(panLang.Load One(Op asm.Add[Var Local(strlit "msg");panLang.Const(n2w 32)]))
(DecCall(strlit "vz")One(strlit "u256_is_zero")[panLang.Load(Comb[One;One;One;One])(Op asm.Add[Var Local(strlit "msg");panLang.Const(n2w 56)])]
(Seq alive_route(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]resolved_route))).
Proof. reflexivity. Qed.
(* A call of ext_code_of that returns keeps the invariant. *)
Definition ext_code_ready (start:S)c:Prop:=
forall x z v ev rec bs pl rows n bo arr tx log buf msg fence first key,
reached Qz1e.entry_call start(function_body guestFn_ext_code_of)x ->
evaluate(function_body guestFn_ext_code_of,x)=(Some(panSem.Return v),z) ->c<=clock z ->
frame_record ev ->w2n rec<=w2n ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word x(strlit "addr")key ->lookup_key x bs tx key ->
dispatch_ready x ev rec bs pl rows n bo arr tx log buf msg fence first ->
dispatch_ready z ev rec bs pl rows n bo arr tx log buf msg fence first.
(* A call of is_account_alive that returns keeps it as well. *)
Definition account_alive_ready (start:S)c:Prop:=
forall x z v ev rec bs pl rows n bo arr tx log buf msg fence first key,
reached Qz1e.entry_call start(function_body guestFn_is_account_alive)x ->
evaluate(function_body guestFn_is_account_alive,x)=(Some(panSem.Return v),z) ->c<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word x(strlit "addr")key ->readable_key bs tx msg fence first x key ->
dispatch_ready x ev rec bs pl rows n bo arr tx log buf msg fence first ->
dispatch_ready z ev rec bs pl rows n bo arr tx log buf msg fence first.
End Qz3f16.

Module Qz3f17.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qzd5d Qz6a4 Qz8f2.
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
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qz1c2.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qzd65.
Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import Qz3317 Qz35b0 Qz35af Qzdcb Qz1ba.
Import Qz1e1b Qz1e1a.
Import Qz1d2e Qz1864 Qz1659 Qz9d.
Import Qzf31 Qze50 Qz8b1 Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qz2ec Qz50 Qz51 Qz3e4 Qz17b Qz17a Qz74 Qz149.
Import Qz1d2b Qz1c6c Qz170e Qz16af Qz170b Qzf0d Qz1d2a Qz140e Qz621 Qz870 Qzaa2 Qz620 Qz1d2c Qz150a Qz123e Qz16f7 Qz19d2 Qz107e Qz36e Qz2b5 Qzaa4 Qzaa5.
Import Qzaa3 Qz1d2d.
Import Qz2025 Qz201c Qzcf7 Qz86.
Import extra.
Import Qz3310 Qz330f Qz3307 Qz1d34 Qz3218 Qz3302.
Import HostMemory.
Import Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e.
Import Qzd0e.
Import Qz5f7 Qz8b7 Qzdf7 Qz12bc Qzf6f Qz22eb Qz229a Qz1d30 Qz1e32 Qz1be8 Qze93.

Import Qz3ec3.
Import Qz35b2 Qz3f13.
Import Qzed2.
Import Qz3d2.
Import Qz662 Qz2c50 Qz2cf2 Qz2ab3 Qz2c4d Qze0b Qz1b87 Qze0a Qz1b84 Qz12de Qz1300 Qzddc Qz12fe Qz1b77 Qze1f Qz1c Qze25 Qz1620 Qz679 Qz9a6 Qze55.
Import asm.

Import Qzc Qz10 Qz4bf Qz4c4.
Import Qzd3 Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz68 Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3.
Import Qzf2 Qze91 Qze43 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzdbc Qzf55.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qzf6b Qzf68.
Import Qzf6d Qz872 Qz480.
Import Qzf57 Qz1cc.
Import Qzf6e Qz2c8 Qzf71.
Import Qzebd Qzec2 Qzf76 Qzdf2 Qz158.
Import Qzf78 Qzf15 Qz54b Qz54a Qzf79 Qzf7b Qzef0.
Import Qz189 Qz16b.
Import Qzf13 Qzf14 Qzf84 Qzf16.
Import Qzf83 Qzf85.
Import Qzf1e.
Import Qz150 Qzf8d Qze0d Qzfd Qz16a.
Import Qzf8e Qzf86.
Import Qzf8f Qz12df Qz1281 Qz1282 Qz1296 Qz1299.
Import Qz1287 Qz12b3 Qz129a Qz127e.
Import Qzf74 Qz871 Qzf70.
Import Qzf75.
Import Qzf88 Qzf89.
Import Qzf73 Qzf8a.
Import Qzf90 Qzf8b.
Import Qze67 Qzf92.
Import Qzf91.
Import Qz12d0 Qz12c1 Qz127b Qz8b6.
Import Qz12e6.
Import Qz12bd.

Import Qze1e Qzc14 Qz1c4d Qz2244.
Import alist.
Import Qz2da.
Import Qz2dc Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316.
Import Qz323 Qzef Qz35 Qz40.
Import Qzd0 Qz3e5.
Import Qz3e6.
Import list.
Import Qz3e7 Qz461.
Import Qz325.
Import Qz462 Qz148 Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467.
Import Qz326 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz1a9.

Import Qz2c.
Import Qz474.
Import Qz475 Qz476.

Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz482.
Import Qz3d1 Qz2e2.
Import Qz3c3 Qzd2 Qz3be.
Import Qz486.
Import Qz488 Qz489 Qz2b4 Qz2b2.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3df.
Import Qz496 Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz2e3.
Import Qz1d31 Qz1d33.


Import Qz5f7 Qz1d2e Qz479 Qz1345 Qz3edf.

Import Qze89 Qzf0.
Import Qz498 Qz1d34 Qze1e.
Import Qz3f14 Qz3f15 Qz3f13 Qz3ec3 Qz3f16.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The arenas at the entry of prepare_dispatch. *)
Definition dispatch_entry_observer(p:prog 64):=match p with
|Dec m One _ (Seq (If _ _ _)(Dec r One _ _))=>bool_decide(m=strlit "msg") &&bool_decide(r=strlit "recipient")
|_=>false end.
Theorem dispatch_entry_arenas {F}(start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start dispatch_body en ->lower<=clock en ->guest_arenas en.
Proof.
intros M B U P At Cut.
refine(paired_source_arena dispatch_entry_observer start en dispatch_body lower _ _ _ _ _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros [];reflexivity.
- intros [] tail;reflexivity.
Qed.

Lemma local_field_value (s:S)name base i a q:
has_word s name base ->gas_cell s base i=panSem.Word a ->
eval s(panLang.Load One(Op asm.Add[Var Local name;panLang.Const(n2w i)]))=Some q ->q=ValWord a.
Proof.
intros K G E;change(Op asm.Add[Var Local name;panLang.Const(n2w i)])with(increment name(n2w i))in E;cbn[eval]in E;rewrite(increment_eval _ _ _ _ K)in E.
cbn [ValWord mem_load mem_load_f is_wf_shape]in E;unfold gas_cell in G;destruct(classical_dec _)in E;[rewrite G in E;now injection E|discriminate E].
Qed.
Lemma seq_return (s z:S)p q v:evaluate(Seq p q,s)=(Some(panSem.Return v),z) ->
evaluate(p,s)=(Some(panSem.Return v),z) \/exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return v),z).
Proof.
intro E;rewrite(evaluate_eqn(Seq p q))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u];[left;exact E|right;eauto].
Qed.
Lemma if_view (s z:S)g p q r:evaluate(If g p q,s)=(r,z) ->r<>Some panSem.Error ->
exists w,eval s g=Some(ValWord w) /\child_run(If g p q)s(if negb(bool_decide(w=n2w 0))then p else q)s /\
evaluate(if negb(bool_decide(w=n2w 0))then p else q,s)=(r,z).
Proof.
intros E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:V;try(injection E as <- _;congruence).
exists w;split;[reflexivity|split;[exact(branch_run g p q s w V)|]].
destruct(negb _);exact E.
Qed.
Lemma zero_test (s:S)e w:eval s(Cmp asm.Equal e(panLang.Const(n2w 0)))=Some(ValWord w) ->
exists a,eval s e=Some(ValWord a) /\(negb(bool_decide(w=n2w 0))=true <->a=n2w 0).
Proof.
intro E;cbn[eval]in E;destruct(eval s e)as[[[a]| |]|];try discriminate E;exists a;split;[reflexivity|].
change(Some(ValWord(if bool_decide(a=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in E;injection E as <-.
destruct(bool_decide(a=n2w 0))eqn:B.
- apply bool_decide_spec in B;split;[auto|vm_compute;reflexivity].
- assert(Ne:a<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in B;discriminate B).
split;[|contradiction].
rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl);discriminate.
Qed.
(* A call with one local argument. *)
Lemma unary_entry (s:S)f sh body k w b ls rt:
mapped s ->FLOOKUP guest_table f=Some([(strlit "addr",One)],(body,sh)) ->has_word s k w ->
Qz81.entry_call s f[Var Local k]b ls rt ->b=body /\has_word(set_locals ls(dec_clock s))(strlit "addr")w.
Proof.
intros M Fn K(vs & Args & Look & _);cbn[extra.OPT_MMAP eval]in Args;unfold has_word in K;rewrite K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;split;reflexivity|discriminate Look].
Qed.
Lemma reader_data (s z:S)f args b ls rt r:
mapped s ->arithmetic_reader 8 f=true ->Qz81.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->
memory_globals z=memory_globals s.
Proof.
intros M Reader(vs & _ & Look & _)Run;rewrite(proj1 M)in Look.
exact(arithmetic_reader_sound 8 f Reader vs b ls rt Look (set_locals ls(dec_clock s)) z r (proj1 M) Run).
Qed.
Lemma bound_other (s:S)k v n:n<>k ->FLOOKUP(locals s|+(k,v))n=FLOOKUP(locals s)n.
Proof. intro Ne;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.

Example dispatch_callee_facts:evm_quiet_fn(strlit "compute_jumpdests")=true /\
arithmetic_reader 8(strlit "u256_is_zero")=true /\arithmetic_reader 8(strlit "get_delegated_code_address")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example dispatch_callee_bodies:
FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)) /\
FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])).
Proof. vm_compute;split;reflexivity. Qed.

Section Links.
Context(ev rec:word 64)(bs pl rows n bo arr tx log buf msg fence first:word 64)(Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev).
Local Abbreviation Ready:=(setup_ready ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Local Abbreviation Kept:=(dispatch_kept ev rec bs pl rows n bo arr tx log buf msg fence first).

Lemma ready_kept (s:S):Ready s ->Kept s.
Proof.
intros((_ & Ar & St & Links & (a & b & L)) & Ix).
pose proof L as W;apply driver_warm_links in W;split;[exact(conj(proj1 Ix)(conj Links W))|split;[exact Ix|exact(conj Fr(conj Gap(conj Ar St)))]].
Qed.
Lemma kept_ready (s:S):guest_arenas s ->Kept s ->Ready s.
Proof.
intros Ga((RM & Links & L1 & L2) & Ix & _ & _ & Ar & St).
split;[|exact Ix];split;[exact Ga|split;[exact Ar|split;[exact St|split;[exact Links|]]]].
exact(warm_links_root_memory s ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Fr Links L1 L2).
Qed.

Lemma state_charge_ready (s t:S)args:
mapped s ->Ready s ->evaluate(panLang.Call(Some(None,None))(strlit "charge_state_gas")args,s)=(None,t) ->locals t=locals s /\Ready t.
Proof.
intros M R Run;destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & ret & z & (vs & _ & Look & _) & Body & Frame & Loc).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Qz1c19.charge_lookup Look)as ->.
split;[exact Loc|].
set(en:=set_locals ls(dec_clock s))in *;pose proof(proj1(proj1(proj2(proj2(proj1 R)))))as Act.
pose proof(Qz1c19.charge_globals en z _ (proj1 M) Body)as Gl.
destruct state_charge_writes_checked as(Calls & Globals & Slots).
assert(Outside:forall addr,(forall i,List.In i state_charge_slots ->addr<>(ev+n2w i)%w) ->memory z addr=memory s addr).
{ intros addr Far;assert(Cn:code en=guest_table)by exact(proj1 M);pose proof(bound_slots_separate _ en ev _ _ addr Cn Act (slot_globals_checked _ _ Globals)(bound_slot_calls_checked _ _ Calls) Slots Far) as Safe.
change(memory z addr=memory en addr);exact(run_memory_cell _ _ _ Cn Safe (_,en) (reached_root _ _) eq_refl _ _ Body). }
pose proof(f_equal globals Frame:globals t=globals z)as Gt;pose proof(f_equal memory Frame:memory t=memory z)as Mt.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(ready_kept s R)as K;pose proof(proj1(proj1 K))as(hp & _ & _ & _ & Ptr & _ & Hi & _);change(w2n hp<=scratchStart)in Hi.
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
apply kept_ready.
- destruct R as((Ga & _) & _);unfold guest_arenas,arena_pointers in *;rewrite Gt,Gl;exact Ga.
- refine(kept_writes ev rec bs pl rows n bo arr tx log buf msg fence first s t hp Ptr(eq_trans Gt Gl)D B _ _ K).
+ intros a Fit _;rewrite Mt;apply Outside;intros i I ->;rewrite frame_slot_offset in Fit by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);lia.
+ intros j J;rewrite Mt;apply Outside;intros i I E;apply(f_equal w2n)in E.
rewrite !frame_slot_offset in E by(cbn in I,J;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I,J;intuition lia.
Qed.

(* The stores of prepare_dispatch and its bitmap, over any phrase that has no other call. *)
Lemma tail_phrase (en:S)p:
mapped en ->active_child en ev ->gas_cell en ev 112=panSem.Word msg ->
site_invariant_check dispatch_scan_leaf(fun _ f=>bool_decide(f=strlit "compute_jumpdests"))p=true ->
preserves_phrase dispatch_body en Kept p.
Proof.
intros M Act Link Checked.
refine(mapped_site_invariant_check dispatch_body en Kept _ _ p M _ _ _ Checked).
- intros x y _ E D B K;exact(kept_data ev rec bs pl rows n bo arr tx log buf msg fence first x y E D B K).
- intros q Test s o t At K Run Good.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Test as[Pure|Store].
+ exact(kept_data ev rec bs pl rows n bo arr tx log buf msg fence first s t (arithmetic_read_only_sound no_reads no_reads_sound q Pure s t o (proj1 Ms)Run)D B K).
+ apply orb_true_iff in Store as[Store|Store];(destruct q;try discriminate Store);pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
* exact(proj2(message_store_kept ev rec bs pl rows n bo arr tx log buf msg fence first en M Act Link Fr _ _ s t At Store Run K)).
* exact(proj2(frame_store_kept ev rec bs pl rows n bo arr tx log buf msg fence first en M Act Fr _ _ s t At Store Run K)).
- intros site f args Test Here x body ls rt o y At K Enter Run Good;apply bool_decide_spec in Test;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x y _ args body ls rt o (proj1 Mx) (proj1 dispatch_callee_facts) Enter Run Good)as[ret ->].
exact(bitmap_kept ev rec bs pl rows n bo arr tx log buf msg fence first en M Fr x y args body ls rt ret Mx Enter Run K).
Qed.
End Links.

Definition common_stores:prog 64:=match resolved_route with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ q)))=>q|_=>panLang.Skip end.
Definition delegated_alloc:prog 64:=match resolved_route with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq (If _ q _)_)))=>q|_=>panLang.Skip end.
Definition delegated_source:exp 64:=match delegated_alloc with DecCall _ _ _ _ (Seq (panLang.Call _ _ (_::e::_))_)=>e|_=>panLang.Const(n2w 0) end.
Example resolved_route_shape:exists e1 e2 xs g,resolved_route=
Dec(strlit "code")One e1(Dec(strlit "code_n")One e2(DecCall(strlit "da")One(strlit "get_delegated_code_address")xs
(Seq(If g delegated_alloc panLang.Skip)common_stores))).
Proof. do 4 eexists;reflexivity. Qed.
Example delegated_alloc_shape:delegated_alloc=alloc_copy_twenty(strlit "daddr")delegated_source dispatch_copy_rest.
Proof. reflexivity. Qed.
Example alive_route_shape:alive_route=
If(Cmp asm.Equal(Var Local(strlit "vz"))(panLang.Const(n2w 0)))
(DecCall(strlit "alive")One(strlit "is_account_alive")[Var Local(strlit "recipient")]
(If(Cmp asm.Equal(Var Local(strlit "alive"))(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "charge_state_gas")[panLang.Const(n2w 183600)])panLang.Skip))panLang.Skip.
Proof. reflexivity. Qed.
Example tails_checked:
site_invariant_check dispatch_scan_leaf(fun _ f=>bool_decide(f=strlit "compute_jumpdests"))common_stores=true /\
site_invariant_check dispatch_scan_leaf(fun _ f=>bool_decide(f=strlit "compute_jumpdests"))delegated_result_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
(* The creation route always leaves with a value. *)
Lemma creation_returns (s t:S):evaluate(creation_route,s)=(None,t) ->False.
Proof.
intro E;unfold creation_route in E;cbn[dispatch_body function_body guestFn_prepare_dispatch body]in E.
pose proof(reached_root creation_route s)as At;change creation_route with(DecCall(strlit "pre")One(strlit "get_pre_state_account")(match creation_route with DecCall _ _ _ a _=>a|_=>[] end)(match creation_route with DecCall _ _ _ _ q=>q|_=>panLang.Skip end))in At at 2.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At E)as(_ & _ & _ & _ & v & z & l & _ & _ & _ & _ & _ & At2 & E2 & _).
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At2 E2)as(_ & _ & _ & _ & v2 & z2 & l2 & _ & _ & _ & _ & _ & _ & E3 & _).
destruct(seq_done _ _ _ _ E3)as(m & _ & End);rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;discriminate End.
Qed.
Example parts_fall:falls_through alive_route=true /\(forall g,falls_through(If g delegated_alloc panLang.Skip)=true).
Proof. split;[|intro g];vm_compute;reflexivity. Qed.
Local Opaque recipient_route resolved_route alive_route common_stores delegated_alloc delegated_source delegated_result_tail dispatch_copy_rest after_warming creation_route dispatch_body.

(* prepare_dispatch keeps the links of the message, its lookup tables and the open stack. *)
Theorem prepare_dispatch_linked input ctxt s0 k c:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start c ->saved_pair_words Qz1e.entry_call start c ->
creation_route_ready start c ->ext_code_ready start c ->account_alive_ready start c ->
prepare_dispatch_links start c.
Proof.
intros D start U P Creation Ext Alive x z v ev rec bs pl rows n bo arr tx log buf msg fence first At Run Time Opn Link Order Fence Ix PL Recipient.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof Opn as(Fr & Gap & Ar & St);pose proof(proj1 St)as Act.
assert(Sub:forall p s r t,reached dispatch_body x p s ->evaluate(p,s)=(r,t) ->c<=clock t)
by(intros p s r t S E;exact(N.le_trans _ _ _ Time(Qz186f.reached_subrun_clock _ _ _ _ _ _ _ _ S Run E))).
assert(Cx:c<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
set(Ready:=setup_ready ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first : S->Prop).
set(Kept:=dispatch_kept ev rec bs pl rows n bo arr tx log buf msg fence first).
change(Kept z);assert(Kx:Kept x)by exact(conj PL(conj Ix Opn)).
pose proof(kept_ready ev rec bs pl rows n bo arr tx log buf msg fence first Fr x (dispatch_entry_arenas start x c M Base U P At Cx) Kx:Ready x)as Rx.
assert(Rd:forall s t:S,state_frame t=state_frame s ->Ready s ->Ready t)
by(intros s t E R;exact(setup_ready_data ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s t (f_equal(@memory_globals _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)R)).
assert(Kd:forall s t:S,state_frame t=state_frame s ->Kept s ->Kept t)
by(intros s t E R;exact(kept_data ev rec bs pl rows n bo arr tx log buf msg fence first s t (f_equal(@memory_globals _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)R)).
assert(Slot:memaddrs x(ev+n2w 112)%w)by(rewrite(proj2 Mx);apply(proj2(tail_frame_cells ev x Mx Fr));[lia|reflexivity]).
pose proof(reached_root dispatch_body x)as Root.
assert(Run0:=Run);rewrite dispatch_routes in Run0;rewrite dispatch_routes in Root at 2.
destruct(returned_decl _ _ _ _ _ _ _ Run0)as(mv & u1 & Rv & Run1 & ->).
assert(Mv:mv=ValWord msg)by(pose proof(frame_slot_read x ev 112 msg Act Slot Link)as Q;exact(f_equal(fun o=>match o with Some a=>a|None=>mv end)(eq_trans(eq_sym Rv)Q))).
subst mv;pose proof(reached_child _ _ _ _ _ _ Root(dec_run _ _ _ _ _ _ Rv eq_refl))as S1.
clear Rv.
set(x1:=set_var(strlit "msg")(ValWord msg)x)in *.
assert(N1:has_word x1(strlit "msg")msg)by(unfold x1,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Rd x x1 eq_refl Rx)as R1.
apply(Kd u1);[reflexivity|];clear Run0.
assert(Zero:forall w a,gas_cell x msg 24=panSem.Word a ->
eval x1(Cmp asm.Equal(panLang.Load One(Op asm.Add[Var Local(strlit "msg");panLang.Const(n2w 24)]))(panLang.Const(n2w 0)))=Some(ValWord w) ->
negb(bool_decide(w=n2w 0))=true <->a=n2w 0).
{ intros w a G E;destruct(zero_test _ _ _ E)as(q & Q & T).
pose proof(local_field_value x1 _ msg 24 a _ N1 G Q)as Same;injection Same as ->;exact T. }
destruct(seq_return _ _ _ _ _ Run1)as[Stop|(m & Skip & Rest)].
- destruct(if_view _ _ _ _ _ _ Stop ltac:(discriminate))as(w & W & Step & Body).
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ S1(seq_left_run _ _ _)) Step)as S2.
destruct(negb(bool_decide(w=n2w 0)))eqn:T;[|rewrite evaluate_eqn in Body;discriminate Body].
destruct Recipient as[(ptr & Lo & Hi & G24 & _)|(ca & _ & G32 & Ck)].
{ pose proof(proj1(Zero w ptr G24 W)T)as ->;exfalso;change(sourceBase<=0)in Lo;revert Lo;vm_compute;intro Q;exact(Q eq_refl). }
apply(ready_kept ev rec bs pl rows n bo arr tx log buf msg fence first Fr Gap).
refine(Creation x1 u1 v ev rec ca bs pl rows n bo arr tx log buf msg fence first (reached_trans _ _ _ _ _ _ At S2) Body (Sub _ _ _ _ S2 Body) Fr Gap N1 Order Fence G32 _ R1).
destruct Ck as(Al & Low & owns & Own & Reg);exact(conj Al(conj Low(ex_intro _ owns(conj(Qz1c4d.owning_state_frame x x1 bs tx msg fence first owns eq_refl Own)Reg)))).
- destruct(if_view _ _ _ _ _ _ Skip ltac:(discriminate))as(w & W & Step & Body).
destruct Recipient as[(ptr & Lo & Hi & G24 & G32)|(ca & G24 & _)].
2:{ rewrite(proj2(Zero w (n2w 0) G24 W)eq_refl)in Body,Step.
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ S1(seq_left_run _ _ _)) Step)as S2.
exfalso;exact(creation_returns x1 m Body). }
destruct(negb(bool_decide(w=n2w 0)))eqn:T.
{ pose proof(proj1(Zero w ptr G24 W)T)as ->;exfalso;change(sourceBase<=0)in Lo;revert Lo;vm_compute;intro Q;exact(Q eq_refl). }
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as <-.
pose proof(reached_child _ _ _ _ _ _ S1(seq_right_run _ _ _ _ Skip))as S2;clear Zero W Step Skip S1 T.
rewrite recipient_route_shape in Rest,S2.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(rv & u2 & Rv & Run2 & ->).
pose proof(local_field_value x1 _ msg 32 ptr rv N1 G32 Rv)as ->.
pose proof(reached_child _ _ _ _ _ _ S2(dec_run _ _ _ _ _ _ Rv eq_refl))as S3;clear Rest.
set(x2:=set_var(strlit "recipient")(ValWord ptr)x1)in *.
assert(K2:has_word x2(strlit "recipient")ptr)by(unfold x2,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Rd x1 x2 eq_refl R1)as R2;apply(Kd u2);[reflexivity|].
destruct(Qz1cfc.dec_step _ _ _ _ _ _ _ _ _ _ S3 Run2 I)as(b & ls & rt & r0 & y & En & Sb & Eb & Gb & [(vz & -> & S4 & l4 & Run4 & F4)|(tag & ex & Ex & Bad & _)]);[|rewrite Ex in Bad;discriminate Bad].
refine(Kd l4 u2 F4 _).
pose proof(path_mapped _ _ _ _ Mx S3)as M2.
pose proof(reader_data x2 y _ _ _ _ _ _ M2 (proj1(proj2 dispatch_callee_facts)) En Eb)as Dy.
destruct(evaluate_invariants _ _ _ _ Eb)as(A1 & _ & B1 & _).
set(x3:=set_var(strlit "vz")vz(set_locals(locals x2)y))in *.
assert(R3:Ready x3)by exact(setup_ready_data ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x2 x3 Dy A1 B1 R2).
assert(K3:has_word x3(strlit "recipient")ptr)by(unfold x3,has_word;cbn[set_var set_locals locals];rewrite bound_other by discriminate;exact K2).
destruct(Qz1c6.returning_sequence _ _ _ _ _ (proj1 parts_fall) Run4)as(x4 & Al & Run5).
pose proof(path_mapped _ _ _ _ Mx S4)as M3.
assert(Part:has_word x4(strlit "recipient")ptr /\Ready x4).
{ pose proof(reached_child _ _ _ _ _ _ S4(seq_left_run _ _ _))as Sa;rewrite alive_route_shape in Sa,Al.
destruct(if_view _ _ _ _ _ _ Al ltac:(discriminate))as(w1 & _ & Step1 & Body1).
pose proof(reached_child _ _ _ _ _ _ Sa Step1)as Sc;destruct(negb(bool_decide(w1=n2w 0)));[|rewrite evaluate_eqn in Body1;cbn[evaluate_body]in Body1;injection Body1 as <-;exact(conj K3 R3)].
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Sc Body1)as(vs & b1 & l1 & r1 & av & y1 & e1 & Ar1 & Lk1 & Sd & Eb1 & _ & Se & Run6 & ->).
assert(En1:Qz81.entry_call x3(strlit "is_account_alive")[Var Local(strlit "recipient")]b1 l1 r1).
{ exists vs;split;[exact Ar1|split;[exact Lk1|]].
intro Tick;rewrite evaluate_eqn in Body1;cbn[evaluate_body]in Body1;rewrite Ar1,Lk1,Tick in Body1;discriminate Body1. }
destruct(unary_entry x3 _ One (function_body guestFn_is_account_alive) _ ptr _ _ _ M3 (proj1 dispatch_callee_bodies) K3 En1)as(-> & Ka).
assert(Ry:Ready y1).
{ refine(Alive _ y1 av ev rec bs pl rows n bo arr tx log buf msg fence first ptr (reached_trans _ _ _ _ _ _ At Sd) Eb1 (Sub _ _ _ _ Sd Eb1) Fr Gap Order Fence Ka _ (Rd x3 (set_locals l1(dec_clock x3)) eq_refl R3)).
left;left;lia. }
set(x5:=set_var(strlit "alive")av(set_locals(locals x3)y1))in *.
assert(K5:has_word x5(strlit "recipient")ptr)by(unfold x5,has_word;cbn[set_var set_locals locals];rewrite bound_other by discriminate;exact K3).
pose proof(Rd y1 x5 eq_refl Ry)as R5.
assert(Q:locals e1=locals x5 /\Ready e1).
{ destruct(if_view _ _ _ _ _ _ Run6 ltac:(discriminate))as(w2 & _ & _ & Body2);destruct(negb(bool_decide(w2=n2w 0)));
[exact(state_charge_ready ev rec bs pl rows n bo arr tx log buf msg fence first Fr Gap x5 e1 _ (path_mapped _ _ _ _ Mx Se) R5 Body2)
|rewrite evaluate_eqn in Body2;cbn[evaluate_body]in Body2;injection Body2 as <-;exact(conj eq_refl R5)]. }
destruct Q as(Lq & Rq);split;[|apply(Rd e1);[reflexivity|exact Rq]].
unfold leave_local,has_word;cbn[set_locals locals];rewrite Lq,Qzc14.res_var_lookup;destruct(decide _)as[Bad|_];[discriminate Bad|exact K5]. }
destruct Part as(K4 & R4);clear R3 K3.
pose proof(reached_child _ _ _ _ _ _ S4(seq_right_run _ _ _ _ Al))as S5;clear Al Run4 Run2.
destruct(Qz1cfc.dec_step _ _ _ _ _ _ _ _ _ _ S5 Run5 I)as(b2 & l2 & r2 & r02 & y2 & En2 & Sb2 & Eb2 & _ & [(cv & -> & S6 & l6 & Run6 & F6)|(tag & ex & Ex & Bad & _)]);[|rewrite Ex in Bad;discriminate Bad].
refine(Kd l6 l4 F6 _).
pose proof(path_mapped _ _ _ _ Mx S5)as M4.
destruct(unary_entry x4 _ _ (function_body guestFn_ext_code_of) _ ptr _ _ _ M4 (proj2 dispatch_callee_bodies) K4 En2)as(-> & Ke).
assert(R6:Ready(set_var(strlit "rcode")cv(set_locals(locals x4)y2))).
{ apply(Rd y2);[reflexivity|].
refine(Ext _ y2 cv ev rec bs pl rows n bo arr tx log buf msg fence first ptr (reached_trans _ _ _ _ _ _ At Sb2) Eb2 (Sub _ _ _ _ Sb2 Eb2) Fr _ Order Fence Ke _ (Rd x4 (set_locals l2(dec_clock x4)) eq_refl R4)).
- lia.
- exact(lookup_key_data x4 (set_locals l2(dec_clock x4)) bs tx ptr (Qz2244.paid_low_key x4 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ptr (proj2 R4) ltac:(lia)) eq_refl eq_refl eq_refl). }
set(x6:=set_var(strlit "rcode")cv(set_locals(locals x4)y2))in *.
destruct resolved_route_shape as(e1 & e2 & xs & g & Shape);rewrite Shape in S6,Run6.
destruct(returned_decl _ _ _ _ _ _ _ Run6)as(cp & u7 & V7 & Run7 & ->);apply(Kd u7);[reflexivity|].
assert(Sh7:One=shape_of cp).
{ rewrite evaluate_eqn in Run6;cbn[evaluate_body]in Run6;rewrite V7 in Run6;destruct(bool_decide _)eqn:Q in Run6;[now apply bool_decide_spec in Q|discriminate Run6]. }
pose proof(reached_child _ _ _ _ _ _ S6(dec_run _ _ _ _ _ _ V7 Sh7))as S7.
set(x7:=set_var(strlit "code")cp x6)in *;pose proof(Rd x6 x7 eq_refl R6)as R7.
destruct(returned_decl _ _ _ _ _ _ _ Run7)as(cn & u8 & V8 & Run8 & ->);apply(Kd u8);[reflexivity|].
assert(Sh8:One=shape_of cn).
{ rewrite evaluate_eqn in Run7;cbn[evaluate_body]in Run7;rewrite V8 in Run7;destruct(bool_decide _)eqn:Q in Run7;[now apply bool_decide_spec in Q|discriminate Run7]. }
pose proof(reached_child _ _ _ _ _ _ S7(dec_run _ _ _ _ _ _ V8 Sh8))as S8.
set(x8:=set_var(strlit "code_n")cn x7)in *;pose proof(Rd x7 x8 eq_refl R7)as R8.
destruct(Qz1cfc.dec_step _ _ _ _ _ _ _ _ _ _ S8 Run8 I)as(b3 & l3 & r3 & r03 & y3 & En3 & Sb3 & Eb3 & _ & [(da & -> & S9 & l9 & Run9 & F9)|(tag & ex & Ex & Bad & _)]);[|rewrite Ex in Bad;discriminate Bad].
refine(Kd l9 u8 F9 _).
pose proof(path_mapped _ _ _ _ Mx S8)as M8.
pose proof(reader_data x8 y3 _ _ _ _ _ _ M8 (proj2(proj2 dispatch_callee_facts)) En3 Eb3)as Dy3.
destruct(evaluate_invariants _ _ _ _ Eb3)as(A3 & _ & B3 & _).
set(x9:=set_var(strlit "da")da(set_locals(locals x8)y3))in *.
assert(R9:Ready x9)by exact(setup_ready_data ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x8 x9 Dy3 A3 B3 R8).
destruct(Qz1c6.returning_sequence _ _ _ _ _ (proj2 parts_fall g) Run9)as(xa & Dl & Runa).
pose proof(tail_phrase ev rec bs pl rows n bo arr tx log buf msg fence first Fr x common_stores Mx Act Link (proj1 tails_checked))as Stores.
refine(Stores xa _ l9 (reached_child _ _ _ _ _ _ S9(seq_right_run _ _ _ _ Dl)) _ Runa I).
pose proof(reached_child _ _ _ _ _ _ S9(seq_left_run _ _ _))as Sd.
destruct(if_view _ _ _ _ _ _ Dl ltac:(discriminate))as(w3 & _ & Step3 & Body3).
pose proof(reached_child _ _ _ _ _ _ Sd Step3)as Se;destruct(negb(bool_decide(w3=n2w 0)));
[|rewrite evaluate_eqn in Body3;cbn[evaluate_body]in Body3;injection Body3 as <-;exact(ready_kept ev rec bs pl rows n bo arr tx log buf msg fence first Fr Gap x9 R9)].
rewrite delegated_alloc_shape in Se,Body3.
destruct(alloc_copy_ready ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x9 xa _ _ _ (path_mapped _ _ _ _ Mx S9) Fr R9 Body3)as(key & ub & lb & Kb & Wb & Sb4 & Eb4 & Fb).
refine(Kd lb xa Fb _).
pose proof(reached_trans _ _ _ _ _ _ Se Sb4)as Sf.
destruct(delegated_access_ready ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ub lb key (path_mapped _ _ _ _ Mx Sf) Fr Kb Wb Eb4)as(uc & lc & Sc & Ec & Fc & Kc & Rc & Lc).
refine(Kd lc lb Fc _).
pose proof(reached_trans _ _ _ _ _ _ Sf Sc)as Sg;rewrite delegated_result_site in Sg,Ec.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Sg Ec)as(vs & b5 & l5 & r5 & dv & y5 & e5 & Ar5 & Lk5 & Sh & Eb5 & _ & Si & Runz & ->).
apply(Kd e5);[reflexivity|].
assert(En5:Qz81.entry_call uc(strlit "ext_code_of")[Var Local(strlit "daddr")]b5 l5 r5).
{ exists vs;split;[exact Ar5|split;[exact Lk5|]].
intro Tick;rewrite evaluate_eqn in Ec;cbn[evaluate_body]in Ec;rewrite Ar5,Lk5,Tick in Ec;discriminate Ec. }
destruct(unary_entry uc _ _ (function_body guestFn_ext_code_of) _ key _ _ _ (path_mapped _ _ _ _ Mx Sg) (proj2 dispatch_callee_bodies) Kc En5)as(-> & Kf).
assert(Ry5:Ready y5).
{ refine(Ext _ y5 dv ev rec bs pl rows n bo arr tx log buf msg fence first key (reached_trans _ _ _ _ _ _ At Sh) Eb5 (Sub _ _ _ _ Sh Eb5) Fr ltac:(lia) Order Fence Kf _ (Rd uc (set_locals l5(dec_clock uc)) eq_refl Rc)).
exact(lookup_key_data uc (set_locals l5(dec_clock uc)) bs tx key Lc eq_refl eq_refl eq_refl). }
pose proof(tail_phrase ev rec bs pl rows n bo arr tx log buf msg fence first Fr x delegated_result_tail Mx Act Link (proj2 tails_checked))as Results.
refine(Results _ _ e5 Si _ Runz I).
exact(ready_kept ev rec bs pl rows n bo arr tx log buf msg fence first Fr Gap _ (Rd y5 (set_var(strlit "dcode")dv(set_locals(locals uc)y5)) eq_refl Ry5)).
Qed.
End Qz3f17.

Module Qz3f18.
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
Import Qzd65 Qz21de Qzd4 Qz1665 Qz4a Qzdcd Qze9a Qzefe Qz670 Qzc08 Qz185a Qz159 Qzd60 Qz8c5.

Import Qz8d5.
Import Qzc0c Qz6aa Qzebc Qzeed.
Import Qz24dc Qz12fe Qz184 Qz6f5.
Import Qz1848 Qz16fc.
Import Qz27bb Qz24a5.

Import Qz27bc Qz1282 Qz1299.
Import Qz2224 Qz1297 Qz1281.
Import Qz1c5b Qz217f Qz2223 Qz1f3a Qz129f Qz44f Qz184e Qz23 Qzd52 Qz1c50 Qz186f Qz185f Qz1c4f Qz5d5 Qze3 Qze99 Qz12ad Qz1e.
Import Qz27bd Qz27be Qz27ae Qz24dd Qz1860 Qzed2 Qz22ec.
Import Qz8c3 Qz1c6 Qz8d7 Qz8b7 Qz3 Qz1 Qz18 Qz185e Qze1c Qz2ac Qzcdb Qz81 Qzf19 Qz54 Qz203d Qze97 Qz5 Qz6a5 Qz2296.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz1c5b Qz27bf Qz2244 Qz27ae Qz22eb Qz220e Qz24cc Qz27c3 Qz186f Qze3 Qze97.
Import Qz129a.
Import Qz1345 Qz24dc Qz24dd Qz27bc Qz27bb Qz22f3 Qz225e Qz2258 Qz12bf.
Import Qz4f5 Qz229a Qz2a49 Qz2a43 Qz22f7 Qz1862 Qz21c0 Qz182f Qz1 Qz44f Qz23 Qz12bc Qz18 Qz2ac Qz24f9 Qz5d5 Qz1e.
Import Qz3eea.
Import Qz1c59 Qz2d13 Qz12c7 Qz76 Qz334 Qz12c5 Qz36e Qz2b5 Qz1288 Qz12be Qzf79 Qz127e Qz1287 Qz12b1 Qz1299.
Import Qz24c6 Qz203d Qzab5 Qz1194 Qz55.
Import Qzf6f Qzf21 Qzef6 Qzf0c Qze93 Qze6f Qz63 Qz1be8 Qzde Qz8b1.
Import Qz24be.
Import Qzddd Qze99.
Import Qz3edf Qz3eed.
Import Qz2c2.
Import Qz8f2.
Import Qz1280.
Import Qz1295.
Import Qz12af.
Import Qz1d00.
Import Qzdf7.
Import Qz24eb.
Import Qzbfc.
Import Qz906.
Import Qz64.
Import Qz679.
Import Qz173.
Import Qz81 Qz5 Qz3 Qzd4 Qz6f5.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account).
Local Abbreviation query:=(function_body guestFn_get_pre_state_account_optional).

(* The setup of a message moves along any step that keeps the frame words, the frame globals and both warm tables. *)
Theorem setup_moves {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->w2n sponge_frontier<=w2n bs ->
(forall k,List.In k Qz24be.frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall i,List.In i [8;16;168;176;232] ->gas_cell t ev i=gas_cell s ev i) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->warm_peers s t msg ->
message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
message_setup_state t ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Sponge Gk Up Rt Pe ((hp0 & fp & top & (_ & Fp & Top) & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Dr).
destruct(driver_warm_links s ev bs pl rows n bo arr tx log builder msg fence first a b Dr)as((h1 & r1 & C1 & _) & (h2 & r2 & C2 & _)).
destruct Dr as(_ & (floor & (Ea & Eb & Wa & Wb & Ra & Rb & Apart)) & _).
destruct(Pe 152 (or_introl eq_refl))as(E1 & H1);destruct(Pe 160 (or_intror eq_refl))as(E2 & H2).
assert(Ka:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev"))by(apply Gk;cbn;tauto).
assert(Kc:FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont"))by(apply Gk;cbn;tauto).
assert(Ke:FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty"))by(apply Gk;cbn;tauto).
assert(Kf:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr"))by(apply Gk;cbn;tauto).
assert(Ks:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr"))by(apply Gk;cbn;tauto).
assert(L1:load_table(memory t)ev 168=load_table(memory s)ev 168)by(exact(f_equal theWord(Up 168 ltac:(cbn;tauto)))).
assert(L2:load_table(memory t)ev 176=load_table(memory s)ev 176)by(exact(f_equal theWord(Up 176 ltac:(cbn;tauto)))).
assert(M1:load_table(memory t)msg 152=load_table(memory s)msg 152)by exact(f_equal theWord E1).
assert(M2:load_table(memory t)msg 160=load_table(memory s)msg 160)by exact(f_equal theWord E2).
assert(A1:gas_cell s msg 152=panSem.Word(table_address a)).
{ rewrite C1;f_equal;rewrite Ea,Av;exact(eq_sym(f_equal theWord C1)). }
assert(A2:gas_cell s msg 160=panSem.Word(table_address b)).
{ rewrite C2;f_equal;rewrite Eb,Sv;exact(eq_sym(f_equal theWord C2)). }
assert(Links:child_message_links t ev msg)by(unfold child_message_links;split;congruence).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Lim & I1 & I2 & I3 & I4 & I5 & _).
split;[|split;[|split;[|split;[exact Links|]]]].
- exists hp,fp,top;split;[unfold arena_pointers;split;[exact Hp|split;[now rewrite Kf|now rewrite Ks]]|].
destruct Ord as(_ & _ & Rest).
assert(Base:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
change(w2n hp<=scratchStart)in Lim.
unfold ordered_arenas;destruct Rest as(O1 & O2 & O3 & _ & O5 & O6);repeat split;assumption||lia.
- destruct Ar as(f & u & X & Y & Z);exists f,u;split;[now rewrite Kf|split;[now rewrite Ks|exact Z]].
- split;[unfold active_child in *;now rewrite Ka|split;[now rewrite Kc|split;[unfold empty_word in *;now rewrite Ke|]]].
destruct Stack as(base & sp & cap & f & upper & B1 & B2 & B3 & X1 & X2 & X3 & X4 & X5 & X6 & X7);exists base,sp,cap,f,upper.
rewrite !Up by(cbn;tauto);rewrite Kf,Ks;tauto.
- exists a,b;split;[exact Rt|split;[|exact Links]].
exists floor;split;[congruence|split;[congruence|split;[exact Wa|split;[exact Wb|split;[exact(H1 floor a A1 Ra)|split;[exact(H2 floor b A2 Rb)|exact Apart]]]]]].
Qed.

Local Lemma query_shape:query=Seq(mark_read_call 8 "addr")block_lookup_tail.
Proof. exact(proj2 installed_account_marks). Qed.

(* The optional read of the block state keeps the tables, their indexes, both warm tables and the words above the scratch pointer. *)
Theorem query_keeps input ctxt s0 k (s t:S) sp key rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start query s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(query,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n(block_key_address bs) ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first /\warm_peers s t msg /\
forall a,w2n sp<=w2n a ->scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros D start At U P Run Time Floor Low (R & C & Idx) Tk Bk Addr Sp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Run as Run0;rewrite query_shape in Run0.
destruct(returning_sequence (mark_read_call 8 "addr")block_lookup_tail s t rv eq_refl Run0)as(u & Mark & Tail).
assert(AtTail:reached query s block_lookup_tail u).
{ rewrite query_shape;exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
set(buf:=block_key_address bs).
set(Q:=fun x:S=>(linked_code_cache x tx buf /\read_indexes x bs tx) /\warm_peers s x msg).
destruct(resident_mark bs pl rows n bo arr tx log builder msg fence first Q
ltac:(intros x y a Rm _ Mx K A Mk ((Cache & _ & Bl) & W);
pose proof(account_read_mark_keeps_code_cache x y bs pl rows n bo arr tx log builder msg fence first buf
(Build_record_table 8 20 24 32) "addr" a Rm Cache (or_introl eq_refl) eq_refl Mx A Mk)as Cy;
pose proof(transaction_read_keeps_block_index x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" a Rm Bl (or_introl eq_refl) Mx A Mk)as By;
destruct(returning_transaction_mark_keeps_resident_key x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 a (or_introl eq_refl) ltac:(cbn;lia) Mx Rm K A Mk)as(_ & hp & r & H & Slot & Row & Size & _);
split;[split;[exact Cy|split;[exists hp,r;auto|exact By]]|
exact(warm_peers_trans s x y msg W (account_warm_peers bs pl rows n bo arr tx log builder msg fence first x y a Rm Mx A Mk))])
s u key R Ms Tk Bk Addr Mark (conj(conj C Idx)(warm_peers_frame s s msg eq_refl)))as(Ru & _ & Bu & Qu).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtTail Run Tail)as Tt.
destruct(resident_block bs pl rows n bo arr tx log builder msg fence first query s Ms Q
ltac:(intros x y _ E ((A & B) & W);exact(conj(conj(linked_cache_state_frame x y _ _ E A)(read_indexes_state_frame x y _ _ E B))
(warm_peers_trans s x y msg W (warm_peers_frame x y msg E))))
ltac:(intros x y a v Rm _ Mx K A Mk ((Cache & Ac & _) & W);
pose proof(block_mark_keeps_account_index x y bs pl rows n bo arr tx log builder msg fence first v Rm Ac Mx Mk)as Ay;
pose proof(block_account_mark_keeps_code_cache x y bs pl rows n bo arr tx log builder msg fence first buf v Rm Cache Mx Mk)as Cy;
destruct(returning_block_mark_keeps_resident_key x y bs pl rows n bo arr tx log builder msg fence first
a v Mx Rm K A Mk)as(_ & hp & r & H & Slot & Row & Size & _);
split;[split;[exact Cy|split;[exact Ay|exists hp,r;auto]]|
exact(warm_peers_trans s x y msg W (block_warm_peers bs pl rows n bo arr tx log builder msg fence first x y v Rm Mx Mk))])
ltac:(intros x y v Hit Rx Read ((Cache & Index) & W);
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Read)as End;
pose proof(Qze3.reached_trans _ _ _ _ _ _ At Hit)as Where;
destruct(scoped_witness_read_indexes input ctxt s0 k x y lower bs pl rows n bo arr tx log builder msg fence first buf v
D Where U P Rx Index Cache Low Floor Read ltac:(lia))as(Ry & Cy & Iy);
destruct(indexed_witness_nibble_order input ctxt s0 k x D Where)as(bs' & nib & B & Nib & Before);
pose proof Rx as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _);
rewrite Bs in B;injection B as <-;
destruct(returning_witness_block_heap_effect input ctxt s0 k x y lower bs hp nib v D Where U P ltac:(lia) H Al ltac:(lia) Floor Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep);
split;[exact Ry|split;[exact(conj Cy Iy)|
exact(warm_peers_trans s x y msg W (heap_warm_peers bs pl rows n bo arr tx log builder msg fence first x y hp Rx Ry H Dom Be Keep))]])
u t key rv AtTail Ru Bu Au Tail Qu)as(Rt & (Ct & It) & Wt).
split;[exact(conj Rt(conj Ct It))|split;[exact Wt|]].
intros a Cap High.
pose proof(transaction_read_mark_high s u bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" key R (or_introl eq_refl) Ms Addr Mark a High)as H1.
pose proof(transaction_read_mark_layout s u bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" key R (or_introl eq_refl) Ms Addr Mark)as G1.
assert(Su:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite G1 by(unfold setter_layout_keys;cbn[List.map List.In];tauto);exact Sp).
rewrite <-H1.
exact(block_lookup_high_ga input ctxt s0 k u t key rv a sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At AtTail) Ru Au Su Cap High U P Tail Time).
Qed.

Local Lemma pre_shape:pre=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")]
(Seq(If empty_sender_test empty_sender_call panLang.Skip)(panLang.Return(Var Local(strlit "a")))).
Proof. reflexivity. Qed.

Local Example pre_keys:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
call_global_check k(enabled(checked_keys k))pre)Qz24be.frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example pre_scratch:arena_check ext_scratch_calls pre=true.
Proof. vm_compute;reflexivity. Qed.

(* The full read, with the empty account it may allocate. *)
Theorem pre_read_keeps input ctxt s0 k (s t:S) sp key rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start pre s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(pre,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
created_key s bs tx msg fence first key ->has_word s(strlit "addr")key ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first /\warm_peers s t msg /\
(forall a,w2n sp<=w2n a ->scratchStart<=w2n a ->memory t a=memory s a) /\
forall g,List.In g Qz24be.frame_keys ->FLOOKUP(globals t)g=FLOOKUP(globals s)g.
Proof.
intros D start At U P Run Time Floor Order Ix Key Addr Sp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Low:w2n bs<=w2n(block_key_address bs))by(unfold storage_key_order in Order;lia).
enough(G:lookup_indexes t bs pl rows n bo arr tx log builder msg fence first /\warm_peers s t msg /\
(forall a,w2n sp<=w2n a ->scratchStart<=w2n a ->memory t a=memory s a)).
{ destruct G as(G1 & G2 & G3);split;[exact G1|split;[exact G2|split;[exact G3|]]].
intros g In;pose proof(proj1(List.forallb_forall _ _)pre_keys g In)as Gk.
apply orb_true_iff in Gk as[Gk|Gk].
- apply bool_decide_spec in Gk;subst g;rewrite Sp.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) _) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) _) ext_scratch_helpers ext_scratch_seed (@ext_scratch_seed_env HostMemory.HostMemory sp))as Env.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ pre_scratch s t _ Ms Sp Run Logic.I).
- exact(full_globals_sound g _ (@checked_keys_sound _ g) _ Gk s t _ (proj1 Ms) Run). }
set(Good:=fun x:S=>lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\warm_peers s x msg /\
(forall a,w2n sp<=w2n a ->scratchStart<=w2n a ->memory x a=memory s a)).
assert(Same:forall x y:S,state_frame y=state_frame x ->Good x ->Good y).
{ intros x y E (A & B & C);split;[exact(lookup_indexes_frame x y _ _ _ _ _ _ _ _ _ _ _ _ E A)|split;[exact(warm_peers_trans s x y msg B(warm_peers_frame x y msg E))|]].
intros a L H;rewrite <-(C a L H);exact(f_equal(fun z=>memory z a)E). }
change(Good t).
pose proof At as At0;pose proof Run as Run0;rewrite pre_shape in At0,Run0.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run0)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(query,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run0 Get)as Tq.
pose proof(lookup_indexes_frame s e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
pose proof(created_key_keep s e bs tx msg fence first key (preserve_reservations_frame s e _ _ _ _ _ eq_refl)Key)as Ke.
destruct(created_key_reads e bs tx msg fence first key Ke (proj2(proj2 Ie)))as(Tk & Bk).
pose proof(query_keeps input ctxt s0 k e mid sp key value lower bs pl rows n bo arr tx log builder msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ At0 ReadSite) U P Get ltac:(lia) Floor Low Ie Tk Bk eq_refl Sp)as Gm.
assert(Gb:Good mid).
{ destruct Gm as(A & B & C);split;[exact A|split;[exact(warm_peers_trans s e mid msg(warm_peers_frame s e msg eq_refl)B)|exact C]]. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
pose proof(Same mid b eq_refl Gb)as Gb0.
destruct(returning_sequence (If empty_sender_test empty_sender_call panLang.Skip)(panLang.Return(Var Local(strlit "a"))) b last rv eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Gb0].
pose proof(Qze3.reached_trans _ _ _ _ _ _ At0 Post)as Root.
assert(AtE:reached Qz1e.entry_call start empty_sender_call b).
{ refine(reached_child _ _ (If empty_sender_test empty_sender_call panLang.Skip) b _ _
(reached_child _ _ _ _ _ _ Root(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Gb0 as(Ib & Wb & Hb).
pose proof Ib as(Rb & Cb & Xb).
pose proof Rb as(hp & old & fresh & warm & H & Al & Lim & B1 & B2 & B3 & B4 & B5 & _).
destruct(returning_empty_account_heap_frame start b u hp M (Qz450.declaration_base _ _ _ D)
AtE H Al Lim ltac:(lia) Empty)as(next & HF & _).
pose proof(runtime_heap_frame b u _ _ _ _ _ _ _ _ _ _ _ _ hp next Rb HF)as Ru.
split;[split;[exact Ru|split]|split].
- exact(linked_cache_older_words b u hp next tx (block_key_address bs) Cb H(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
- exact(read_indexes_block_words b u bs pl rows n bo arr tx log builder msg fence first hp next Rb Xb H(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha)).
- exact(warm_peers_trans s b u msg Wb (heap_warm_peers bs pl rows n bo arr tx log builder msg fence first b u hp Rb Ru H
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))).
- intros a L High;rewrite <-(Hb a L High).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_empty")_ Empty)
as(pc & lz & rz & v & z & Enter & Body & Fz & _).
assert(Fe:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M AtE)as Mb.
pose proof Enter as(vz & _ & Lz & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fe Lz)as ->.
assert(AtB:reached Qz1e.entry_call start (function_body guestFn_acct_empty)(set_locals lz(dec_clock b)))
by(eapply reached_child;[exact AtE|econstructor;exact Enter]).
change(memory(state_frame u)a=memory b a);rewrite Fz.
exact(empty_account_high input ctxt s0 k _ z a v D AtB High Body).
Qed.
End Qz3f18.

Module Qz3f19.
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
Import Qzd65 Qz21de Qzd4 Qz1665 Qz4a Qzdcd Qze9a Qzefe Qz670 Qzc08 Qz185a Qz159 Qzd60 Qz8c5.

Import Qz8d5.
Import Qzc0c Qz6aa Qzebc Qzeed.
Import Qz24dc Qz12fe Qz184 Qz6f5.
Import Qz1848 Qz16fc.
Import Qz27bb Qz24a5.

Import Qz27bc Qz1282 Qz1299.
Import Qz2224 Qz1297 Qz1281.
Import Qz1c5b Qz217f Qz2223 Qz1f3a Qz129f Qz44f Qz184e Qz23 Qzd52 Qz1c50 Qz186f Qz185f Qz1c4f Qz5d5 Qze3 Qze99 Qz12ad Qz1e.
Import Qz27bd Qz27be Qz27ae Qz24dd Qz1860 Qzed2 Qz22ec.
Import Qz8c3 Qz1c6 Qz8d7 Qz8b7 Qz3 Qz1 Qz18 Qz185e Qze1c Qz2ac Qzcdb Qz81 Qzf19 Qz54 Qz203d Qze97 Qz5 Qz6a5 Qz2296.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz1c5b Qz27bf Qz2244 Qz27ae Qz22eb Qz220e Qz24cc Qz27c3 Qz186f Qze3 Qze97.
Import Qz129a.
Import Qz1345 Qz24dc Qz24dd Qz27bc Qz27bb Qz22f3 Qz225e Qz2258 Qz12bf.
Import Qz4f5 Qz229a Qz2a49 Qz2a43 Qz22f7 Qz1862 Qz21c0 Qz182f Qz1 Qz44f Qz23 Qz12bc Qz18 Qz2ac Qz24f9 Qz5d5 Qz1e.
Import Qz3eea.
Import Qz1c59 Qz2d13 Qz12c7 Qz76 Qz334 Qz12c5 Qz36e Qz2b5 Qz1288 Qz12be Qzf79 Qz127e Qz1287 Qz12b1 Qz1299.
Import Qz24c6 Qz203d Qzab5 Qz1194 Qz55.
Import Qzf6f Qzf21 Qzef6 Qzf0c Qze93 Qze6f Qz63 Qz1be8 Qzde Qz8b1.
Import Qz24be.
Import Qzddd Qze99.
Import Qz3edf Qz3eed.
Import Qz2c2.
Import Qz8f2.
Import Qz1280.
Import Qz1295.
Import Qz12af.
Import Qz1d00.
Import Qzdf7.
Import Qz24eb.
Import Qzbfc.
Import Qz906.
Import Qz64.
Import Qz679.
Import Qz173.

Import Qz2e38 Qze01 Qzdc8 Qz2025 Qz2e39 Qz68 Qz621.
Import Qz3f18 Qz3f13.
Import Qz81 Qz5 Qz3 Qzd4 Qz6f5.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Example creation_route_arm:creation_route=create_arm.
Proof. reflexivity. Qed.

Local Example fee_keys:
List.forallb(fun k=>call_global_check k(enabled(checked_keys k))after_creation_read)Qz24be.frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque creation_route create_arm after_creation_read function_body.

Section Fee.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first ev:word 64.
Variable a0:S.
Definition fee_kept (y:S):Prop:=
lookup_indexes y bs pl rows n bo arr tx log builder msg fence first /\warm_peers a0 y msg /\
forall i,List.In i [8;16;168;176;232] ->gas_cell y ev i=gas_cell a0 ev i.

Lemma fee_data (x y:S):memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->fee_kept x ->fee_kept y.
Proof.
intros E D B(A & W & C);pose proof(f_equal fst E:memory y=memory x)as Mu.
split;[exact(lookup_indexes_data x y _ _ _ _ _ _ _ _ _ _ _ _ A E D B)|split;[exact(warm_peers_trans a0 x y msg W(warm_peers_same x y msg Mu D B))|]].
intros i In;rewrite <-(C i In);unfold gas_cell;now rewrite Mu.
Qed.

Lemma fee_step (x y:S)hp:table_heap_frame x y hp hp ->(forall a,outside_fee_words ev a ->memory y a=memory x a) ->fee_kept x ->fee_kept y.
Proof.
intros HF Out((Rb & Cb & Xb) & W & C).
pose proof Rb as(h0 & old & fresh & warm & H0 & Al & Lim & B1 & B2 & B3 & B4 & B5 & _).
pose proof(table_heap_before _ _ _ _ HF)as H;unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
pose proof(runtime_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ hp hp Rb HF)as Ru.
split;[split;[exact Ru|split]|split].
- exact(linked_cache_older_words x y hp hp tx (block_key_address bs) Cb H(table_heap_after _ _ _ _ HF)(N.le_refl _)ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
- exact(read_indexes_block_words x y bs pl rows n bo arr tx log builder msg fence first hp hp Rb Xb H(table_heap_after _ _ _ _ HF)(N.le_refl _)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha)).
- exact(warm_peers_trans a0 x y msg W (heap_warm_peers bs pl rows n bo arr tx log builder msg fence first x y hp Rb Ru H
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))).
- intros i In;rewrite <-(C i In);apply Out;intros j J E;apply Qz68.offset_equal in E;cbn in In,J;change(dimword 64)with 18446744073709551616 in *;intuition lia.
Qed.
End Fee.

(* The creation route of prepare_dispatch keeps the frame, its message and every lookup index. *)
Theorem creation_route_keeps input ctxt s0 k c:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start c ->saved_pair_words Qz1e.entry_call start c ->
creation_route_ready start c.
Proof.
intros D start U P x z v ev rec ca bs pl rows n bo arr tx log buf msg fence first At Run Time Fr Gap Msg Order Floor Ca Key (Live & Ix).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Mx.
rewrite creation_route_arm in At,Run.
destruct(finished_creation_read false create_arm x x z msg ca v (reached_root _ _) (proj1 Mx) Msg Ca Run)
as(en & fin & v1 & post & last & In & Addr & Fe & Read & Post & Fp & Tail & Fz).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Read)as Tr.
pose proof Live as(_ & _ & (Act & _ & _ & (base & h & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Bound)) & _).
pose proof(lookup_indexes_frame x en _ _ _ _ _ _ _ _ _ _ _ _ Fe Ix)as Ie.
pose proof(created_key_keep x en bs tx msg fence first ca (preserve_reservations_frame x en _ _ _ _ _ Fe)Key)as Ke.
assert(Se:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals(state_frame en))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fe;exact Sp).
destruct(pre_read_keeps input ctxt s0 k en fin sp ca v1 c bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ At In) U P Read ltac:(lia) Floor Order Ie Ke Addr Se)as(If & Wf & High & Gf).
assert(Gp:forall g,List.In g Qz24be.frame_keys ->FLOOKUP(globals post)g=FLOOKUP(globals x)g).
{ intros g I;change(FLOOKUP(globals(state_frame post))g=FLOOKUP(globals x)g);rewrite Fp;change(FLOOKUP(globals fin)g=FLOOKUP(globals x)g);rewrite(Gf g I);
exact(f_equal(fun s=>FLOOKUP(globals s)g)Fe). }
pose proof(path_mapped _ _ _ _ Mx Post)as Mp.
assert(Ap:active_child post ev)by(unfold active_child;rewrite Gp by(cbn;tauto);exact Act).
pose proof(creation_after_read (fee_kept bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev post) ev Fr
(fun a b _ E Dm B Q=>fee_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b E Dm B Q)
ltac:(intros a (((hp & old & fresh & warm & Hp & Al & Lim & _) & _) & _);exists hp;split;[exact Hp|split;[exact Al|exact Lim]])
(fun a b hp _ HF _ _ Out Q=>fee_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b hp HF Out Q)
false post last v Mp
(conj(conj(lookup_indexes_frame fin post _ _ _ _ _ _ _ _ _ _ _ _ Fp If)(conj(warm_peers_frame post post msg eq_refl)(fun i _=>eq_refl)))Ap) Tail)
as(Il & Wl & Cl).
assert(Iz:lookup_indexes z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(lookup_indexes_frame last z _ _ _ _ _ _ _ _ _ _ _ _ Fz Il).
split;[|exact Iz].
apply(setup_moves x z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Fr Floor);[| |exact(proj1 Iz)| |exact Live].
- intros g I;rewrite <-(Gp g I);change(FLOOKUP(globals(state_frame z))g=FLOOKUP(globals post)g);rewrite Fz;
change(FLOOKUP(globals last)g=FLOOKUP(globals post)g).
exact(full_globals_sound g _ (@checked_keys_sound _ g) _ (proj1(List.forallb_forall _ _)fee_keys g I) post last _ (proj1 Mp) Tail).
- intros i I;transitivity(gas_cell last ev i);[exact(f_equal(fun s=>gas_cell s ev i)Fz)|].
rewrite(Cl i I);transitivity(gas_cell fin ev i);[exact(f_equal(fun s=>gas_cell s ev i)Fp)|].
transitivity(gas_cell en ev i);[|exact(f_equal(fun s=>gas_cell s ev i)Fe)].
assert(E:w2n(ev+n2w i)%w=w2n ev+i).
{ destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;cbn in I;intuition lia. }
unfold gas_cell;apply High;rewrite E;[lia|destruct Fr as(Lo & _);lia].
- refine(warm_peers_trans x en z msg (warm_peers_frame x en msg Fe)(warm_peers_trans en fin z msg Wf _)).
exact(warm_peers_trans fin post z msg(warm_peers_frame fin post msg Fp)(warm_peers_trans post last z msg Wl(warm_peers_frame last z msg Fz))).
Qed.
End Qz3f19.

Module Qz3f1a.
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
Import Qzd65 Qz21de Qzd4 Qz1665 Qz4a Qzdcd Qze9a Qzefe Qz670 Qzc08 Qz185a Qz159 Qzd60 Qz8c5.

Import Qz8d5.
Import Qzc0c Qz6aa Qzebc Qzeed.
Import Qz24dc Qz12fe Qz184 Qz6f5.
Import Qz1848 Qz16fc.
Import Qz27bb Qz24a5.

Import Qz27bc Qz1282 Qz1299.
Import Qz2224 Qz1297 Qz1281.
Import Qz1c5b Qz217f Qz2223 Qz1f3a Qz129f Qz44f Qz184e Qz23 Qzd52 Qz1c50 Qz186f Qz185f Qz1c4f Qz5d5 Qze3 Qze99 Qz12ad Qz1e.
Import Qz27bd Qz27be Qz27ae Qz24dd Qz1860 Qzed2 Qz22ec.
Import Qz8c3 Qz1c6 Qz8d7 Qz8b7 Qz3 Qz1 Qz18 Qz185e Qze1c Qz2ac Qzcdb Qz81 Qzf19 Qz54 Qz203d Qze97 Qz5 Qz6a5 Qz2296.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz1c5b Qz27bf Qz2244 Qz27ae Qz22eb Qz220e Qz24cc Qz27c3 Qz186f Qze3 Qze99 Qze97.
Import Qz129a.
Import Qz1345 Qz24dc Qz24dd Qz27bc Qz27bb Qz22f3 Qz225e Qz2258 Qz12bf.
Import Qz4f5 Qz229a Qz2a49 Qz2a43 Qz22f7 Qz1862 Qz21c0 Qz182f Qz3 Qz1 Qz44f Qz23 Qz12bc Qz18 Qz2ac Qz24f9 Qz5d5 Qz81 Qz5 Qz1e.
Import SourceSemantics Parameters.
Import Qz229a Qz2244 Qz24dd Qz24cc Qze99.
Import Qz8f2 Qz3 Qz5 Qz18 Qzde Qze97 Qz63 Qz4f Qz456 Qz2df.
Import Qz1bef Qz1c2d Qz1c23 Qz2b5 Qz491 Qz12c2 Qz1cf9 Qz458 Qz32d.
Import Qz24ea Qz1c2b Qz1f22 Qz1e Qz5d5 Qz44f Qz129a Qzdf7 Qz1 Qz12bc Qz23 Qz2ac Qze3 Qz81 Qz1cfc Qz54 Qzf19 Qz1c5b Qz186f Qz221a Qz173 Qz1d01 Qz906 Qz12de.
Import Qz1f21 Qzf0c Qz6f5 Qz4a Qzd7b Qzd4 Qz1cfb Qz16fc Qzc08 Qz1345 Qz1848.
Import Qz1c5a Qz27ae Qz159 Qz220e Qz225e Qz27bf.
Import Qz2e71.
Import Qzf21 Qzf45 Qzdde Qz1299 Qz1296.
Import Qz21c1 Qz2226 Qz2238 Qz235a Qz1cfe Qz21bf Qz1aff Qz1895 Qz1cfd Qz3c9 Qz1889 Qz188a Qz127b Qz1bee Qz473 Qz480 Qz477 Qz3004 Qz3471 Qzf64 Qz2c8 Qz1197 Qz31e Qz479 Qz12c1.
Import Qzf90 Qz24f0 Qz24ed Qzf88 Qze05 Qz1a9 Qz872 Qz12fd Qz24f3 Qz2e96 Qz2e76 Qz2e97 Qz302d Qz3172 Qz1cc Qz207b Qz2072.
Import Qz24fe Qz22f3 Qz27c3 Qz27c4 Qz24ff Qz206d Qz24eb Qz2e70 Qz55 Qz3ef8 Qz3f13 Qz3f16 Qzf6f Qz24f9 Qz22eb.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation optional:=(function_body guestFn_get_account_optional).
Local Abbreviation alive:=(function_body guestFn_is_account_alive).

Theorem ext_code_ready_holds input ctxt s0 k c:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start c ->saved_pair_words Qz1e.entry_call start c ->
ext_code_ready start c.
Proof.
intros D start U P x z v ev rec bs pl rows n bo arr tx log buf msg fence first key At Run Time Fr Gap Order Sponge Addr Key (Su & Ix);split.
- exact(ext_lookup_setup input ctxt s0 k x z v c ev rec bs pl rows n bo arr tx log _ msg fence first key D At U P Time Sponge Fr Gap Su Ix Order Addr Key Run).
- exact(local_ext_indexes input ctxt s0 k x z v c bs pl rows n bo arr tx log _ msg fence first key D At U P Time Sponge Ix Order Addr Key Run).
Qed.

(* get_account_optional for a separated key or the key of a creation. *)
Lemma optional_readable input ctxt s0 k (x y:S) v c sp bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start optional x ->
unpaired_releases_from Qz1e.entry_call start c ->saved_pair_words Qz1e.entry_call start c ->
evaluate(optional,x)=(Some(panSem.Return v),y) ->c<=clock y ->w2n sponge_frontier<=w2n bs ->
has_word x(strlit "addr")key ->readable_key bs tx msg fence first x key ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->pinned_reads x x bs tx msg ->
FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\pinned_reads x y bs tx msg /\
forall a,w2n sp<=w2n a ->memory y a=memory x a.
Proof.
intros D start At U P Run Time Sponge Addr Key RM Pin Sp Lo.
pose proof Pin as((_ & Ix & _) & _).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
assert(High:readable_phase true x tx key ->forall a,w2n sp<=w2n a ->memory y a=memory x a)
by(intros Kp a A;exact(readable_optional_high input ctxt s0 k x y key v a sp c bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp A ltac:(lia) U P Run Time)).
destruct Key as[Sep|Own].
- assert(Mode:lookup_key x bs tx key)
by(destruct Sep as[Low|Hi];[exact(transfer_low_key x bs pl rows n bo arr tx log builder msg fence first key RM Ix Low)|now left]).
destruct(key_facts_of_lookup x bs tx key Ix Mode)as(Tx & Bl).
split;[|split;[|exact(High(or_introl Tx))]].
+ exact(proj1(optional_relocation input ctxt s0 k x y v c bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Sponge key Tx Bl Addr RM _ RM)).
+ exact(located_optional_reads x input ctxt s0 k x y v c bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Sponge key Tx Bl Addr RM Pin).
- destruct(created_key_reads x bs tx msg fence first key Own Ix)as(Tx & Bl).
split;[|split;[|exact(High(or_intror Tx))]].
+ refine(proj1(resident_optional bs pl rows n bo arr tx log builder msg fence first optional x Mx (fun _=>True)
_ _ _ _ x y key v (reached_root _ _) RM Tx Bl Addr Run Logic.I));try(intros;exact Logic.I).
intros a b rv AtW Rm Read _;split;[|exact Logic.I].
pose proof(Qze3.reached_trans _ _ _ _ _ _ At AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt s0 k a D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
exact(returning_witness_keeps_runtime_tables input ctxt s0 k a b c bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read).
+ exact(resident_optional_reads x input ctxt s0 k x y v c bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Sponge key Tx Bl Addr RM Pin).
Qed.

Theorem account_alive_ready_holds input ctxt s0 k c:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start c ->saved_pair_words Qz1e.entry_call start c ->
account_alive_ready start c.
Proof.
intros D start U P en z ret ev rec bs pl rows n bo arr tx log buf msg fence first target Visit Run0 Time Fr Gap _ Sponge Addr Created (Su & Ix).
pose proof Run0 as Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
pose proof Su as(Arena & (fp & sp & Fp & Sp & _ & SpRec) & _).
pose proof Arena as(hp & f & top & (_ & _ & Top) & _ & _ & Lo & Bound & _).
rewrite Sp in Top;injection Top as <-.
assert(SpLo:scratchStart<=w2n sp)by lia.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached Qz1e.entry_call start optional x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with optional in Run end.
destruct(evaluate(optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck;change(c<=clock last)in Time.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log _ msg fence first Ix eq_refl eq_refl eq_refl)as(Rx & Cx0 & Ix0).
pose proof(message_setup_same en x ev rec ev bs pl rows n bo arr tx log _ msg fence first eq_refl eq_refl eq_refl Su)as Sx.
assert(Cx:readable_key bs tx msg fence first x target).
{ destruct Created as[Sep|Own];[now left|right;exact(created_key_keep en x bs tx msg fence first target (preserve_reservations_frame en x _ _ _ _ _ eq_refl)Own)]. }
assert(Pin:pinned_reads x x bs tx msg)
by(split;[exact(conj Cx0(conj Ix0(setup_linked_rows x ev rec bs pl rows n bo arr tx log _ msg fence first Sx)))|auto]).
destruct(optional_readable input ctxt s0 k x y _ c sp bs pl rows n bo arr tx log _ msg fence first target
D At U P B (N.le_trans _ _ _ Time Ck) Sponge eq_refl Cx Rx Pin Sp SpLo)as(Ry & Py & High).
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
lazymatch goal with |-dispatch_ready ?q _ _ _ _ _ _ _ _ _ _ _ _ _ _=>set(z:=q)in * end.
assert(Dz:memory_globals z=memory_globals y)by exact Data.
assert(Domz:memaddrs z=memaddrs y)by exact Dom.
assert(Bz:be z=be y)by exact Byte.
pose proof Py as((Cy & Iy & Ay & By) & Slots).
pose proof(lookup_indexes_data y z bs pl rows n bo arr tx log _ msg fence first (conj Ry(conj Cy Iy)) Dz Domz Bz)as Iz.
split;[|exact Iz].
refine(message_setup_same y z ev rec ev bs pl rows n bo arr tx log _ msg fence first Dz Domz Bz _).
pose proof(f_equal snd Dz:globals z=globals y)as Gz.
refine(setup_frame_above en y ev rec bs pl rows n bo arr tx log _ msg fence first Fr ltac:(lia) Su _ _ _ _ Ry _ _).
- pose proof(arenas_after input ctxt s0 k c en z alive _ D U P Visit alive_safe alive_complete Run0 Logic.I Time Arena)as Az.
unfold guest_arenas,arena_pointers in *;rewrite Gz in Az;exact Az.
- intros k0 Ik;rewrite <-Gz;cbn[frame_keys List.map List.In]in Ik.
pose proof(is_account_alive_frame_keys en z _ (proj1 M) Run0)as K4.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];try(apply K4;tauto).
rewrite Gz;transitivity(Some(ValWord sp));[exact(get_account_optional_returns_scratch x y sp _ M Sp B)|symmetry;exact Sp].
- intros a Ha;exact(High a ltac:(lia)).
- exact Slots.
- destruct Ry as(h & old & fresh & warm & Ptr & _);exists h;auto.
- destruct Ry as(h & old & fresh & warm & Ptr & _);exists h;auto.
Qed.
End Qz3f1a.

Module Qz3f1b.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qz5d5 Qz5f7.

Import Qz3ec3 Qz3f17 Qz3f19 Qz3f1a.
Open Scope N_scope.

(* A normal return of prepare_dispatch keeps the links of the message, from the memory arguments alone. *)
Theorem prepare_dispatch_links_holds input ctxt s0 k c:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start c ->saved_pair_words Qz1e.entry_call start c ->
prepare_dispatch_links start c.
Proof.
intros D start U P;exact(prepare_dispatch_linked input ctxt s0 k c D U P
(creation_route_keeps input ctxt s0 k c D U P)
(ext_code_ready_holds input ctxt s0 k c D U P)
(account_alive_ready_holds input ctxt s0 k c D U P)).
Qed.
End Qz3f1b.

Module OpusTopCertificate.

Import Qz377b.
Import Qz377d.
Import Qz37cf.

Import Qz374c Qz207e Qz2e92.
Import Qz3755 Qz1873 Qz377f Qz30ae Qz37d8.
Import Qz24b3 Qz1fcb.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qz208.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qz1e Qz3852 Qz1dc1 Qz3945 Qz2f01 Qz1f3e Qz206a Qz1959 Qzcb8 Qz1fe5 Qz1fbc Qz1f0 Qz1454 Qz8ad Qz37cd Qz19fb Qz5d5 Qz1f1 Qz1fe6 Qz1ecd Qz18b3 Qz308c Qz81 Qz31b3 Qz1fcd Qz1f7 Qz60b Qz34be Qz1fc3 Qz1ff3 Qz2f03 Qz2f0b Qz2f1c Qz3703.
Import Qz24e7 Qz2e93 Qz34bd Qz2d05 Qz2332 Qz21e5 Qz2499 Qz2ef1.
Import Qz3948.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst.

Import Qz31b Qz374d Qz3a77 Qz3944 Qz2e92 Qze3 Qz5.
Local Opaque evaluate guest_table.

Import Qz3a78 Qz3a9d Qz3a9e Qz3a9f.

Import Qz3aa0 Qz3acd Qz3ace Qz3acf Qz3ad1 Qz3adc.

Import Qz30b3 Qz308b Qz3ac9 Qz3ac5 Qz3ac6 Qz3ac8 Qz375d Qz3aa3 Qz3ac3 Qz3ab9 Qz3ab8 Qz3ac7 Qz370f Qz3aca Qzf Qz1b3 Qz1b4 Qz1da Qzf46.

Import Qz3ae3.
Import Qz3b20.

Import Qz3a71 Qz2f7a Qz2f7e.

Import Qz3b21 Qz3e9c.


(* The package residuals of each cut come from its seeds and the later facts. *)
Lemma package_closed:every_covered_start package_at_cuts.
Proof.
intros input _ out events _ _ _ _ _ _ ctxt s0 k res t _ D _ _ lower U P Hist Seeds Prior Returns.
exact(Qz3ebf.paid_package_residuals input ctxt s0 k lower D U P Seeds Prior Hist Returns).
Qed.

(* The one fact that is still open: the warm heads and warm prefixes of each cut. *)
Definition warm_heads_theorem:Prop:=forall input ctxt s0 k,
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->warm_heads_at_cuts(set_clock k s0).

(* The setter tables are proved inside sites_from_open_facts, so no premise on them is left here. *)
Theorem literal_certificate_from_warm_heads:warm_heads_theorem ->
Certificate(with_budget baselineSubmission word_grant_literal)(finite word_grant_literal).
Proof.
intro Warm;refine(certificate_from_open_facts package_closed _).
intros input _ out events _ _ _ _ _ _ ctxt s0 k res t _ D _ _;exact(Warm input ctxt s0 k D).
Qed.



Lemma warm_heads_hold:warm_heads_theorem.
Proof.
intros input ctxt s0 k D lower U P Hist Seeds Heads Meter Pub Pack Txs Light Paid Created.
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
exact(Qz3f11.warm_heads_closed input ctxt s0 k D lower
(Qz3f1b.prepare_dispatch_links_holds input ctxt s0 k(lower+1+1)D U1 P1)
(Qz3f12.created_warm_holds input ctxt s0 k lower D U P Seeds Txs Pack)
U P Hist Seeds Heads Meter Pub Pack Txs Light Paid Created).
Qed.

Theorem literal_certificate:
Certificate(with_budget baselineSubmission word_grant_literal)(finite word_grant_literal).
Proof. exact(literal_certificate_from_warm_heads warm_heads_hold). Qed.
End OpusTopCertificate.
