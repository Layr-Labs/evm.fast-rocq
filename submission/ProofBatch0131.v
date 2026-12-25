From Candidate Require Import ProofBatch0130 ProofBatch0100 ProofBatch0128 ProofBatch0123 ProofBatch0038 ProofBatch0034 ProofBatch0076 ProofBatch0122 ProofBatch0129 ProofBatch0121 ProofBatch0097 ProofBatch0006 ProofBatch0060 ProofBatch0002 ProofBatch0096 ProofBatch0071 ProofBatch0007 ProofBatch0092 ProofBatch0091 ProofBatch0082 ProofBatch0044 ProofBatch0126 ProofBatch0089 ProofBatch0013 ProofBatch0000 ProofBatch0035 ProofBatch0087 ProofBatch0053 ProofBatch0024 ProofBatch0004 ProofBatch0021 ProofBatch0030 ProofBatch0011 ProofBatch0073 ProofBatch0022 ProofBatch0014 ProofBatch0070 ProofBatch0069 ProofBatch0023 ProofBatch0010 ProofBatch0054 ProofBatch0057 ProofBatch0056 ProofBatch0088 ProofBatch0119 ProofBatch0029 ProofBatch0072 ProofBatch0063 ProofBatch0115 ProofBatch0075 ProofBatch0094 ProofBatch0025 ProofBatch0039 ProofBatch0078 ProofBatch0065 ProofBatch0077 ProofBatch0081 ProofBatch0106 ProofBatch0110 ProofBatch0041 ProofBatch0043 ProofBatch0055 ProofBatch0095 ProofBatch0083 ProofBatch0084 ProofBatch0059 ProofBatch0003 ProofBatch0005 ProofBatch0012 ProofBatch0001 ProofBatch0068 ProofBatch0105 ProofBatch0031 ProofBatch0036 ProofBatch0061 ProofBatch0051 ProofBatch0080 ProofBatch0124 ProofBatch0104 ProofBatch0090 ProofBatch0099 ProofBatch0086 ProofBatch0125 ProofBatch0127 ProofBatch0085 ProofBatch0109 ProofBatch0027 ProofBatch0101 ProofBatch0103 ProofBatch0042 ProofBatch0062 ProofBatch0114 ProofBatch0040 ProofBatch0113 ProofBatch0093 ProofBatch0067 ProofBatch0064 ProofBatch0074 ProofBatch0112 ProofBatch0052 ProofBatch0045 ProofBatch0066 ProofBatch0111 ProofBatch0048 ProofBatch0028 ProofBatch0120 ProofBatch0079 ProofBatch0032 ProofBatch0108 ProofBatch0058 ProofBatch0098.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE Require Parameters.

Module Qz3400.
Import Qz33ec Qz248c Qz3290 Qz3076 Qz5f7 Qz450 Qz189a Qz2f9d Qz2f92.
Import Qz33ed Qz303c Qz332b.
Import Qz24e7.
Import Qz33ae Qz3395 Qz2f7a.
Import Qz33a8 Qz188a Qz2332 Qzde.
Import Qz33ee Qz2f01 Qz10d5 Qz4f.
Import Qz33f0.
Import Qz33eb.
Import Qz33f1 Qz22eb.
Import Qz33f2 Qz304c Qz1631 Qz44f.
Import Qze3.
Import Qz33f3 Qz33f4 Qz33f5 Qz2090 Qz208f Qz20c4 BBCopy Qz1bb6 Qz8f2.
Import Qz33f8.
Import Qz33ff Qz33bd Qz31b3 Qz5d5 Qz1f4d Qz1b4 Qzf Qz473 Qz46c.
Import SourceSemantics.
Import Qz33b2 Qz1e6f Qz8b7 Qzd65 Qzd62.
Import Qz33ab Qz3068.
Import Qz33fe.
Import Qz31e.
Import Qz1 Qz5.
Import Qz1a9 Qz1b3 Qz81 Qz2ac.
Import Qz3c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz17c Qz175d Qz1bc Qz2c2 Qz8b1 Qz18 Qz1da Qz10 Qz15af Qz54 Qz234e Qz2348 Qz1576 Qz1759 Qz15bf Qz15c3 Qz2e4 Qz5 Qzc Qz159 Qzddd Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Import HostMemory.
Import Qz332b Qz3302 Qz3305 Qz1ef9 Qz330b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz33ac.
Import Qz46d Qz2e2a Qz1727 Qz464 Qz46c Qz46e Qz33af Qz3b5 Qz2e2c.
Import Qzd65 Qz22e9 Qz8b7 Qz3 Qz1e6f Qzd62 Qz167f Qz16f5 Qz1684 Qz18 Qz2ac Qz123e Qz31e Qz81 Qz2c04 Qz3074 Qz3071 Qz3072 Qz3059 Qz2485 Qz15bf Qz15c3 Qz5 Qz173 Qzf41 Qz22e7.
Open Scope N_scope.

Import alignment.
Import Qz33b0 Qz33a9 Qz33b1 Qz31b5.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3305.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_inputs (s:S) :=
(forall u,live_history G s u ->enters_loop frame_guard u=true ->lower+1<=clock u ->banked_buffer_head start u) /\
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin G s a lower ->G a ->
(forall q args x ls rt v z,reached Qz46d.epilogue_call a q x ->
calls_here q(strlit "state_restore")args ->
Qz81.entry_call x(strlit "state_restore")args (function_body guestFn_state_restore) ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(function_body guestFn_state_restore,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->state_frame call=state_frame a ->G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
((caller_table_links a /\history_read_limit a dir (w2n tx) /\
exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) \/
(caller_table_links call /\history_read_limit call dir (w2n tx) /\cache_journal_clear call bs arr tx log /\
exists address,floored_live call bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)))) /\
(forall ep,evaluate(Qz46d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->G ep ->
(forall en r z,reached child_arm ep Qz325.finish_body en ->
child_run child_invoke(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz325.finish_body en ->
state_frame en=state_frame ep ->evaluate(Qz325.finish_body,en)=(r,z) ->
finish_or_error r ->lower+1<=clock z ->G en ->driver_stack_placed z ->
forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->
ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(fun _=>True) en))) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->driver_stack_placed a ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
payment_origin G s a lower ->G a ->
history_dispatch_edge G s a b lower ->
forall pre,Qzf46.driver_prefix s pre ->live_history G s pre ->enters_loop frame_guard pre=true ->
lower+1+1<=clock pre ->state_frame a=state_frame pre ->
(List.In(w2n op)packet_writers ->
ordinary_storage_entry start s pre bs pl rows n bo arr tx log buf dir msg fence first owns G) /\
((w2n op=60 \/List.In(w2n op)log_bytes \/List.In(w2n op)packet_ranges) ->payment_meter pre)).

Lemma ordinary_cache_from_inputs (s:S) input ctxt s0 k last rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
under_output start driver s ->(forall p x,reached driver s p x ->creation_journal_names x log) ->
mapped start ->payment_seeds start lower ->reached Qz1e.entry_call start driver s ->
evaluate(driver,s)=(Some(panSem.Return rv),last) ->lower<=clock last ->
mapped s ->(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
w2n(block_key_address bs)+64<=w2n log ->w2n(block_key_address bs)+64<=w2n bo ->creation_journal_bounds bs tx log bo arr floor ->ordinary_cache_inputs s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros Decl Eq U P Nib Sponge Pl Out Names M0 Seeds Root Driver TimeLast M Base KeyLog KeyBo Bounds (Heads & Branches & Other).
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & (_ & _ & DestructReady & _ & _ & StoreReady & _) & Launch & Layout & Clean).
assert(U1:unpaired_releases_from Qz1e.entry_call start (lower+1)).
{ intros p st f args body ls sh Full Hit Here Enter Tick;exact(U p st f args body ls sh Full Hit Here Enter ltac:(lia)). }
assert(P1:saved_pair_words Qz1e.entry_call start (lower+1)).
{ intros tag st scratch frame Hit Tick;exact(P tag st scratch frame Hit ltac:(lia)). }
apply(ordinary_cache_split start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s M).
split.
2:{ intros a b op At Fetch No Body Cut Edge Origin Ga.
pose proof Origin as(pre & Past & On & Time & Same & Hist).
pose proof(banked_stack_frame start pre a (Heads pre Hist On Time)(eq_sym Same))as Stack.
assert(NP:~priced_stack_at a op)by(intro Test;exact(No(conj Test Stack))).
subst start.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(classic(read_arithmetic op))as[Ar|NotAr].
{ exact(ordinary_arithmetic_dispatch input ctxt s0 k a b op bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 Site Stack Ar Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(ordinary_blockhash _ a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
M0 Site Stack Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(ordinary_tload input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 Site Stack Fetch Body (fun x len X=>Base x len(or_introl X)) KeyBo Bounds Ga). }
pose proof(pending_read_byte a op NotAr Hash Temp NP)as Cases.
pose proof(returning_dispatch_time _ s a b lower Edge)as High.
pose proof Edge as(q & pc & Prefix & History & OnQ & Iter & Again & Extra & SameQ & Pc & NC).
assert(EqQ:state_frame a=state_frame q)by(rewrite SameQ;reflexivity).
assert(HQ:lower+1+1<=clock q).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Bound;change(clock b<=clock q-1)in Bound;lia. }
assert(TimeQ:lower+1<=clock q)by lia.
destruct(Other a b op At Fetch NP Stack Body Cut Origin Ga Edge q Prefix History OnQ HQ EqQ)as(Entry & Meter).
pose proof(fun H=>payment_dispatch_ranges _ a q (proj1 M0) Site EqQ (Meter H))as Metered.
destruct(classic(List.In(w2n op)packet_writers))as[Writer|Reader].
{ pose proof(Entry Writer)as PreData.
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a q (eq_sym EqQ) Ga)as Pre.
pose proof PreData as(Active & Storage & Query & sel & Cover & Clear & Incl).
pose proof(covered_incl q _ _ _ _ _ Incl Cover)as Covered.
pose proof(ordinary_account_entries _ s q bs pl rows n bo arr tx log buf dir msg fence first owns _
Prefix Pre Active Query (proj1(proj1 Pre)) Covered)as(Self & Balance).
assert(AtLog:ordinary_log_entry (set_clock k s0) q bs tx msg fence first dir).
{ pose proof Active as(_ & (Full & Pack & Owner & _) & _).
pose proof(consumer_arenas _ q frame_loop lower M0 (Qz450.declaration_base guestAst _ s0 Decl) U P eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached s q Prefix)) ltac:(lia))as Arena.
refine(conj(proj1 Self)(conj Full(conj Pack(conj Owner(conj Arena(conj(covered_limit _ _ _ _ _ Covered) _)))))).
intros ev rec tail Chain.
exact(proj1(proj2(proj2(Storage ev rec tail Chain)))
(proj2(proj1(packet_owner_reserved _ q bs tx msg fence first Full Pack Owner)) ev rec tail Chain)). }
destruct(N.eq_dec(w2n op)71)as[IsSelf|OtherByte].
{ destruct(Self)as(Links & Target).
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsSelf in Fetch.
destruct Out as(out & Init & Head).
exact(ordinary_self_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)
Nib Sponge Pl Bounds KeyBo Base Room (Heads q History OnQ TimeQ) EqQ Links Target Fetch Body Cut Ga). }
destruct(classic(w2n op=60 \/(w2n op=49 \/w2n op=63 \/w2n op=59)))as[IsBalance|NotBalance].
{ destruct Out as(out & Init & Head).
exact(ordinary_balance_dispatch input ctxt s0 k lower q a b (w2n op) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)
Nib Sponge Pl Bounds KeyBo Base Room EqQ Balance (Heads q History OnQ TimeQ) (fun Eq=>proj1(Metered(or_introl Eq))) IsBalance Fetch Body Cut Ga). }
destruct(N.eq_dec(w2n op)93)as[TempStore|NotTempStore].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite TempStore in Fetch.
exact(ordinary_tstore_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl M0 Site Bounds KeyLog (Names _ _ At) Base Room EqQ (proj1 Self)
(Heads q History OnQ TimeQ) Fetch Body Cut Ga). }
destruct(classic(List.In(w2n op)log_bytes))as[IsLog|NotLog].
{ pose proof(proj1(Metered(or_intror(or_introl IsLog))))as Ready.
assert(BK:w2n bs+80<=w2n(block_key_address bs)).
{ pose proof(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
apply block_key_above_record;lia. }
exact(ordinary_log_dispatch _ q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op lower
M0 Site IsLog EqQ (Heads q History OnQ TimeQ) AtLog Ready Stack Owned Room BK Fetch Body Cut Ga). }
assert(IsStorage:(w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)launch_bytes).
{ destruct(classic(w2n op=84 \/w2n op=85 \/w2n op=255))as[Is|Outside];[now left|right].
refine(packet_switch_byte _ Writer _ NotLog _);[|tauto].
unfold stationary_writer;cbn[List.In];intuition congruence. }
pose proof(history_dispatch_ready _ s a b _ lower op 85 (store_memory (lower+1)) Root Heads StoreReady
Edge At Fetch NP Writer Body)as Writes.
pose proof(history_dispatch_ready _ s a b _ lower op 255 destruct_fields Root Heads DestructReady
Edge At Fetch NP Writer Body)as Fields.
destruct Out as(out & Init & Head).
refine(ordinary_storage_dispatch input ctxt s0 k (lower+1) s q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op
Decl M0 Site U1 P1 (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) Nib Sponge Pl Bounds KeyLog Base Room
Prefix OnQ HQ EqQ Stack IsStorage _ Writes Fields Fetch Body High PreData Ga).
intros Byte Tables Linked.
refine(ordinary_launch_pins input ctxt s0 k lower s q a b bs pl rows n bo arr tx log buf msg fence first owns _ op
Decl Root U1 P1 Query Launch (fun p len R=>Base p len(or_introl R)) Prefix OnQ _ Pre Active Storage
Site Fetch Body NP Writer Byte (proj1(proj1 Pre)) Tables Linked).
exists pc;refine(conj Iter(conj Again(conj _ (conj SameQ(conj Pc NC)))));lia. }
assert(Kind:read_memory_code a(w2n op)).
{ unfold read_memory_code.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(Metered(or_intror(or_intror Ranges)))as(Copy & Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
exact(ordinary_memory_dispatch input ctxt s0 k s pre a b lower (w2n op) bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 U P Root At Past Time Same (Heads pre Hist On Time) Stack Kind Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
intros a b At D E Cut Origin Ga.
destruct(Branches a b At D E Cut Origin Ga)as(Replay & Child).
split.
2:{ intros ep Epi Kind Path Arm Ge.
pose proof(Child ep Epi Kind Path Arm Ge)as Rows.
assert(Sites:ordinary_finish_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep).
{ subst start.
refine(ordinary_returning_sites bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower
s a ep b last rv Decl Layout U1 P1 Clean M Root Driver TimeLast At D E Origin Heads Epi Arm Path _).
intros en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as Here.
refine(ordinary_rows_resolve (set_clock k s0) lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns _ en
(path_mapped _ _ _ _ M Here) (Rows en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts) _).
intros call Reach _.
pose proof(reached_trans _ _ _ _ _ _ Here Reach)as Site.
destruct Out as(out & Init & Head).
pose proof Bounds as(BL & LB & BA & AT & AF).
exact(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P Nib Sponge Pl ltac:(lia) ltac:(lia) Base ltac:(lia) Bounds (Names _ _ Site)
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head Site)))
(reached_trans _ _ _ _ _ _ Root Site) Room). }
exact(ordinary_child_arm start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep b (path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Path) Arm Cut Ge
(ordinary_body_from_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep
Base Bounds
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Path) Sites)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same Gc.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) (reached_trans _ _ _ _ _ _ (done_epilogue_site a D) Hit))as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
refine(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Room call z v Ms Base Bounds Ev Gc _).
intro Ne.
destruct(Replay q args x ls rt v z Hit Here Enter Ev Time Same Gc Ne)as[(L & Lim & frames & Head)|Direct];[|exact Direct].
exact(ordinary_replay_at_entry a call bs pl rows n bo arr tx log buf msg fence first frames dir Same L Lim Head).
Qed.
End Driver.
End Qz3400.

Module Qz3401.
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
Import Qzd65 Qz22e9 Qz184b Qz21f7 Qz8b7 Qzd4 Qz46c Qz46d Qz1 Qz1e6f Qz467 Qz325 Qz464 Qzf2 Qz1b3 Qz1b4 Qz3d1 Qz473 Qzf Qz18 Qz1da Qz2ac Qz15af Qz81 Qz54 Qz306f Qz31bc Qz3076 Qz31c5 Qz234e Qz3059 Qz234b Qz3061 Qz234d Qz2fe6 Qz306b Qz3068 Qz15bf Qze3 Qz5 Qz670 Qz22e7.
Import Qz31cf Qz31d0 Qz1e Qz44f Qzd62.
Import Qz31d1.
Import Qz31c3 Qz248e Qz1981 Qz1377 Qzde.
Import Qz2349 Qz2341 Qz8b8 Qz182f Qzf0d Qz4f Qzddd Qz8b1 Qz3.
Import Qz31ce.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Import Qz1f4d Qz3060 Qz31d2.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Lemma ordinary_parent_success (start x a ep en z:state 64 HostMemory.HostMemory) r lower:
mapped x ->mapped en ->banked_buffer_head start x ->
payment_packet start bs tx msg fence first x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
state_frame a=state_frame x ->evaluate(Qz46d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->state_frame en=state_frame ep ->epilogue_protected x en ->
payment_finish_frames en bs tx msg fence first ->G en ->
owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
evaluate(Qz325.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(history_setter_heap bs arr tx msg fence first) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower.
Proof.
intros Mx Me Bank Packet Storage Links Geo Same Epi Kind Entry High Frames Gn Owned Room Cover Run Flow Time Heap Cells.
destruct(selected_parent start x ep en Bank Kind Entry High)
as(child & rec & parent & prev & kind & pm & rest & Chain & _).
pose proof(Storage child rec _ Chain)as Head.
refine(history_success_from_head start x a ep en z child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns lower r
Frames (proj2 Gn) Mx Bank Chain Packet Links Geo Head Same Epi Entry
Me
(proj1(proj1 Gn)) Cover Run Flow _).
intros message Link sn mid Reach Eq K Kid Msg Pre Ret Fr LowRec Gap Cursor Reserve Park.
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
assert(Gu:G u).
{ refine(conj(registered_table_heap_frame en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
Me (proj1 Gn) Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
destruct(Heap u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as(Move & Keep).
pose proof(Cells u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as Preserve.
assert(Order:forall w:word 64,w2n rec<=w2n w ->history_order u w).
{ intros w Bound.
destruct Bank as(ev & slot & tail & root & stack & Ex & _).
destruct(proj1 Ex)as(_ & _ & _ & base & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & S0 & F0 & _ & Ord & _).
destruct Cursor as(sp & Ptr & Limit0).
rewrite (proj1(proj2 High)) in Ptr by(cbn;tauto).
rewrite S0 in Ptr;injection Ptr as <-.
exists fp,top;split;[rewrite FpStep,(proj1(proj2 High)) by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High)) by(cbn;tauto);exact S0|lia]. }
split;[intros w Bound _;exact(proj2(Preserve w ltac:(lia)(Order w Bound)))|].
split;[exact(proj1(Preserve rec LowRec (Order rec(N.le_refl _))))|split].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p q I base size Rel w Cell.
destruct Reserve as(O & R & Seg).
destruct(Seg p q I base size Rel)as(Held & Above).
refine(Keep O (Pass O R) base size w Held _ Cell).
destruct Geo as(_ & _ & _ & Tx & _).
destruct R as(h & os & fs & ws0 & _ & _ & _ & _ & TF & FM & _);lia.
Qed.
End Driver.
End Qz3401.

Module Qz3402.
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
Import Qzd65 Qz1959 Qz1b6d Qz27f8 Qz29c6 Qz29c7 Qz1f4d Qz8b7 Qzd4 Qz46d Qz1 Qz1e6f Qz1899 Qz467 Qz325 Qzf2 Qzde Qz1376 Qz3d1 Qz8b1 Qz473 Qz18 Qz1374 Qz1b6b Qz81 Qz54 Qz31bc Qz31be Qz3060 Qz248c Qz2fe6 Qz2ff3 Qz2fe5 Qz248e Qz2fcd Qz2ffa Qz3067 Qz3068 Qz71b Qz1981 Qzf0d Qz5 Qz3b9 Qz86b Qz1375 Qz22e7 Qz4f.
Import Qz1b6e Qze6f.
Import Qz21f7 Qz184b Qz464 Qz306b Qz2233 Qz21ab Qz1c09 Qz1377 Qz1f4a Qz2049.
Import HostMemory.
Open Scope N_scope.
Import ListNotations.
Import Qz1894.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Lemma parent_cache_after (start x ep en:S) bs pl rows n bo arr tx log buf msg fence first child rec parent prev:
banked_buffer_head start x ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame en=state_frame ep ->epilogue_protected x en ->
payment_packet start bs tx msg fence first x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
finish_entry_facts en child rec parent prev ->
(forall w q,live_cache x w q ->live_cache en w q) ->
forall mid:S,(forall a,w2n child+280<=w2n a ->memory mid a=memory en a) ->
(forall w q,live_cache mid w q ->live_cache en w q) ->
forall previous,packet_cache_gap msg mid [(parent,previous)].
Proof.
intros Bank Kind Entry High (Full & Floor & Own & Order) Storage Facts Carry mid Words Back previous.
destruct(selected_parent start x ep en Bank Kind Entry High)
as(kid & slot & pr & last & tag & pm & tail & Chain & _ & _ & _ & _ & _ & Ahead & Fr & _ & Child & Key & Saved & _).
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Kid & K & S0 & _).
unfold active_child in Child;rewrite Kid in Child;injection Child as <-.
rewrite K in Key;injection Key as <-;rewrite S0 in Saved;injection Saved as <-.
destruct(Storage child rec _ Chain)as((ws & item & _ & _ & Cache & _) & _ & Gap & _).
pose proof(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own)) child rec _ Chain)as All.
destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _).
pose proof(Packets parent last (or_introl eq_refl))as Before.
intros w q Curr p r [Eq|[]] b len Alloc;injection Eq as <- <-.
destruct(live_cache_unique en ws item w q (Carry ws item Cache) (Back w q Curr))as[-> ->].
refine(Gap All ws item Cache parent last (or_intror(or_introl eq_refl)) b len _).
refine(packet_headers_preserved x mid parent last Fr Before _ b len Alloc).
intros a A Low.
destruct Cache as(hp & H & _).
destruct(active_cell_classify x parent last hp a (full_pair x parent last Before) Fr H A)as[Low0|[Older _]];[lia|].
exact(eq_trans(Words a ltac:(lia))(proj1 High a Low)).
Qed.
End Qz3402.

Module Qz3403.
Import Qz31e0.
Import Qz33b3 Qz33b4 Qz31dc Qz31b8 Qz1cfe Qz31b9 Qz1010.
Import Qz33db Qz306f Qz31ed Qz234c Qz234b Qzf0c Qz22e9 Qz2049.
Import Qz3400 Qz3d1.
Import Qz33ec Qz248c Qz3290 Qz3076 Qz5f7 Qz450 Qz189a Qz2f9d Qz2f92.
Import Qz33ed Qz303c Qz332b.
Import Qz24e7.
Import Qz33ae Qz3395 Qz2f7a.
Import Qz33a8 Qz188a Qz2332 Qzde.
Import Qz33ee Qz2f01 Qz10d5 Qz4f.
Import Qz33f0.
Import Qz33eb.
Import Qz33f1 Qz22eb.
Import Qz33f2 Qz304c Qz1631 Qz44f.
Import Qze3.
Import Qz33f3 Qz33f4 Qz33f5 Qz2090 Qz208f Qz20c4 BBCopy Qz1bb6 Qz8f2.
Import Qz33f8.
Import Qz33ff Qz33bd Qz31b3 Qz5d5 Qz1f4d Qz1b4 Qzf Qz473 Qz46c.
Import SourceSemantics.
Import Qz33b2 Qz1e6f Qz8b7 Qzd65 Qzd62.
Import Qz33ab Qz3068.
Import Qz33fe.
Import Qz31e.
Import Qz1 Qz5.
Import Qz1a9 Qz1b3 Qz81 Qz2ac.
Import Qz3c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz17c Qz175d Qz1bc Qz2c2 Qz8b1 Qz18 Qz1da Qz10 Qz15af Qz54 Qz234e Qz2348 Qz1576 Qz1759 Qz15bf Qz15c3 Qz2e4 Qz5 Qzc Qz159 Qzddd Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Import HostMemory.
Import Qz332b Qz3302 Qz3305 Qz1ef9 Qz330b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz33ac.
Import Qz46d Qz2e2a Qz1727 Qz464 Qz46c Qz46e Qz33af Qz3b5 Qz2e2c.
Import Qzd65 Qz22e9 Qz8b7 Qz3 Qz1e6f Qzd62 Qz167f Qz16f5 Qz1684 Qz18 Qz2ac Qz123e Qz31e Qz81 Qz2c04 Qz3074 Qz3071 Qz3072 Qz3059 Qz2485 Qz15bf Qz15c3 Qz5 Qz173 Qzf41 Qz22e7.
Open Scope N_scope.

Import alignment.
Import Qz33b0 Qz33a9 Qz33b1 Qz31b5.
Import Qz31d2 Qz31ce Qz184b.
Import Qz8f2.
Import Qz3401 Qz31bc.
Import Qz3402 Qz33d8 Qz1c09.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3305.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

(* A single active-head invariant suffices both for dispatch and for
   replay of the journal at an epilogue with a changed snapshot. *)
Definition ordinary_head_inputs (s:S) :=
(forall u,live_history G s u ->enters_loop frame_guard u=true ->lower+1<=clock u ->
ordinary_storage_entry start s u bs pl rows n bo arr tx log buf dir msg fence first owns G) /\
payment_meter_origin s (lower+1) G.

Lemma ordinary_head_adapter s:mapped s ->creation_journal_bounds bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
(forall en,reached driver s Qz325.finish_body en ->history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells) ->
(forall en,reached driver s Qz325.finish_body en ->history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(history_setter_heap bs arr tx msg fence first)) ->
(forall en,reached driver s Qz325.finish_body en ->history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(ordinary_setter_low start bs)) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
ordinary_head_inputs s ->
ordinary_cache_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M Bounds Owned Room Publish Heap LowKeep Base InputGap (Heads & Meter).
split.
{ intros u Hist On Cut;exact(proj1(proj1(proj1(Heads u Hist On Cut)))). }
split.
2:{ intros a b op At Fetch NP Stack Body Cut Origin Ga Edge pre Prefix Hist On Time Same.
split;[intro;exact(Heads pre Hist On ltac:(lia))|].
intros Kind;apply(Meter pre Prefix On Time Hist a op Same At Fetch);tauto. }
intros a b At D E Cut Origin Ga.
pose proof Origin as(pre & Prefix & On & Tick & Eq & Hist).
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre (eq_sym Eq) Ga)as Pre.
destruct(Heads pre Hist On Tick)as(Active & Storage & Query & sel & Cover & Clear & Incl).
pose proof Active as(((ev & rec & tail & root & stack & X & Nest & Spill & _) & _) & _ & _ & Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_ & _ & _ & _ & _ & _ & Caller & _).
pose proof(proj1 X)as(EvHead & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
split.
2:{ intros ep Epi Kind Path Arm Ge en r z Here Edge Entry Run Flow End Gn Stack child slot parent prev Layout.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Data.
pose proof(caller_table_links_frame pre a Eq Caller)as Ca.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Bounds Ca Data Epi)as(Links & Protected & _).
pose proof(caller_table_links_frame ep en Entry Links)as Cen.
pose proof(payment_finish_head start pre a ep en bs tx msg fence first (proj1 Ma) Eq (proj1(proj1 Active))
(payment_active_key bs tx msg fence first pre (proj2(proj1 Active))) Epi Kind Entry Protected)as Frames.
assert(Child:child_message_links en child msg).
{ destruct(Journal Prefix Pre a Eq)as(_ & _ & _ & _ & Warm & _ & _).
destruct Warm as(kid & idx & aa & ak & Fc & _ & _ & (Ev & _) & _ & _ & L).
pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
unfold active_child in Ev.
change(FLOOKUP(globals(state_frame en))(strlit "ev")=Some(ValWord child))in Act;rewrite Entry in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 Protected))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as <-.
exact(child_message_links_frame ep en kid msg (f_equal memory Entry)
(history_epilogue_child a ep bs pl rows n bo arr tx log buf msg fence first _ floor kid Ma Bounds Ca Data Epi Fc L)). }
pose proof(history_limit_same pre a dir (w2n tx) Eq (covered_limit _ _ _ _ _ Cover))as Limit.
pose proof(history_epilogue_start bs pl rows n bo arr tx log buf dir msg fence first a ep _ floor ws packet (w2n stop-w2n packet)
Ma Ca Bounds Data (proj2(proj1 Ga)) Limit Epi)as Seed.
pose proof(mapped_preserved _ _ _ _ Epi Ma)as Mep.
pose proof(history_start_frame bs pl rows n bo arr tx log buf dir msg fence first ep en Mep Entry Seed)as SeedEn.
assert(Sizes:forall b len,owns b len ->88<=w2n b /\24<=len).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
intros b0 len O;destruct(Fit b0 len O)as(Low & Size & _);auto. }
assert(Reads:covered_reads dir (w2n arr+128) (w2n tx) owns en).
{ apply(covered_same _ _ _ _ ep en Entry).
refine(covered_epilogue dir tx (w2n arr+128) owns a ep bs pl rows n bo arr log buf msg fence first _ floor Ma
Ca Bounds Data Epi Sizes (covered_same _ _ _ _ pre a Eq (covered_incl pre _ _ _ _ _ Incl Cover))). }
pose proof(epilogue_trans pre a en (epilogue_frame pre a Eq) (epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as Through.
assert(Order:history_order en child).
{ pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
unfold active_child in EvHead,Act.
rewrite (proj1(proj2 Through))in Act by(cbn;tauto).
rewrite EvHead in Act;injection Act as <-.
destruct(proj1 X)as(_ & _ & _ & base & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & S0 & F0 & _ & Ord & Above).
exists fp,top;split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact F0|].
split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact S0|exact(conj Ord Above)]. }
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Here))as FinishAt.
assert(Mpre:mapped pre)by(change(mapped(state_frame pre));rewrite <-Eq;exact Ma).
pose proof(ordinary_parent_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start pre a ep en z r lower Mpre (path_mapped _ _ _ _ M FinishAt)
(proj1(proj1 Active)) (proj1(proj2 Active)) Storage Caller Bounds Eq Epi Kind Entry Through Frames
(conj(proj1 Gn)Cen) Owned Room Base Run Flow ltac:(lia) (Heap en FinishAt) (Publish en FinishAt))as Packed.
pose proof(epilogue_cache_clear start a ep bs pl rows n bo arr tx log buf dir msg fence first floor packet _
Ma Ca Bounds Data Limit (proj1(proj2 Ga))(proj2(proj2 Ga)) Epi)as(Gap & Carry).
assert(Live:forall w q,live_cache pre w q ->live_cache en w q).
{ intros w q Initial;change(live_cache(state_frame en)w q);rewrite Entry.
apply Carry;change(live_cache(state_frame a)w q);rewrite Eq;exact Initial. }
pose proof(parent_cache_after start pre ep en bs pl rows n bo arr tx log buf msg fence first child slot parent prev
(proj1(proj1 Active)) Kind Entry Through (proj1(proj2 Active)) Storage (proj1 Layout) Live)as EntryGap.
refine(child_rows_at_entry start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
en child slot parent prev r z Run End Reads Bounds SeedEn Sizes (proj1 Layout) Frames Order Owned Room (proj1 Gn)
(Publish en (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Here))) Base InputGap Cen Child Packed EntryGap
(proj2(proj2 Gn)) (Heap en FinishAt) (LowKeep en FinishAt) _).
intros site x args ls Lex Call.
pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _ & _ & _ & Fr & _).
assert(Ae:active_child ep child)by(change(active_child(state_frame ep)child);rewrite <-Entry;exact Act).
exact(replay_operand ep (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log buf dir msg fence first floor
Mep Bounds Links (proj1(proj2 Ge)) Gap Seed
(operand_heap_frame ep x _ eq_refl (@child_restore_prefix HostMemory.HostMemory ep child site x args Mep Ae Fr
(reached_trans _ _ _ _ _ _ Here (lreach_reached _ _ _ _ Lex)) Call))). }
intros q args x ls rt v z Hit Here Enter call Ev Time Same Gc Ne.
right;exact(ordinary_replay_at_entry pre call bs pl rows n bo arr tx log buf msg fence first _ dir
(eq_trans Same Eq) Caller (covered_limit _ _ _ _ _ Cover) (Storage ev rec tail Chain)).
Qed.
End Driver.
End Qz3403.

Module Qz3404.
Import Qz895 Qze1.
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
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzc Qz10 Qz17d Qz4d Qz184 Qzd4 Qz68 Qz185 Qz190 Qz191 Qz1a7 Qz18f Qz149.
Import Qz1a8 Qz2c Qz167 Qz18d Qz11.

Import Qz1a9 Qz1ae Qzf0.
Import Qz64.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz73 Qzf.
Import Qz1b4 Qz1af Qz1b1.

Import Qz1b9 Qz80 Qz2b.

Import Qz1bc Qz14fd Qz275e Qzf46 Qz2e5 Qz189a Qz1da Qze3 Qz1e Qz81 Qz54 Qz234d.

Lemma ordinary_iteration_strict {F}(s t:state 64 F) k:
code s=guest_table ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->clock t<clock s.
Proof.
intros C E W.
destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & fin & b & [= <-] & Body & B & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body B) as (mid & j & h & Select & J & Finish & H & ->).
destruct (frame_step_selection _ _ _ Select J) as [(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- pose proof(evaluate_clock _ _ _ _ Select)as Pre;change(clock mid<=clock s)in Pre.
assert (On:eval mid (Cmp NotEqual (Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1))) by (cbn [eval];rewrite D;reflexivity).
destruct (take_true_grade _ _ _ _ _ _ On Finish H) as (q & Selected & Q & _).
destruct (normal_sequence_work _ _ _ _ _ Selected Q) as (u & a & rest & Skip & A & Remaining & R & _).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct (normal_sequence_work _ _ _ _ _ Remaining R) as (z & c & d & Epi & Cost & Branch & U & _).
pose proof(call_clock_nonzero _ _ _ _ _ Epi)as Pos.
destruct (discard_returned_grade _ _ _ _ _ Epi Cost) as (vs & p & ls & sh & rv & last & g & Args & L & Run & G & -> & _).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock mid-1)in Le.
pose proof(evaluate_clock _ _ _ _ Branch)as End;change(clock fin<=clock last)in End.
change(clock fin<clock s);lia.
- pose proof(evaluate_clock _ _ _ _ Finish)as End;change(clock fin<=clock u)in End.
pose proof(call_clock_nonzero _ _ _ _ _ Call)as Pos;change(clock s<>0)in Pos.
destruct(frame_fetch_byte _ _ Call)as(byte & Byte).
destruct(frame_call_execution (frame_call_state (before_selection s) pc) u _ n C Byte Call N)as(z & q & Q & [(rv & Run & -> & _)|(exn & l & Run & Handler & _)]).
+ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le.
change(clock fin<=clock z)in End;change(clock fin<clock s);lia.
+ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le.
pose proof(evaluate_clock _ _ _ _ Handler)as L;change(clock u<=clock z)in L.
change(clock fin<clock s);lia.
Qed.

Lemma returning_active_ticks {F}(s t x:state 64 F) rv:
code s=guest_table ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
Qzf46.driver_prefix s x ->enters_loop frame_guard x=true ->
clock t+2<=clock x.
Proof.
intros C E Prefix Guard.
destruct(source_work_total statement_steps driver s)as(k & K).
destruct(run_frames_trace _ _ _ _ E K)as(fin & j & Trace & _).
destruct(prefix_trace s fin x j Trace Prefix)as(n & T).
inversion T as[st Off|st y last h rest On Run Work More];subst.
- unfold enters_loop in Guard;rewrite Off in Guard;discriminate.
- pose proof(buffer_prefix_reached s x Prefix)as At.
destruct(frame_loop_enter x Guard)as(w & G & NZ & Tick).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G NZ Tick))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite E,Run in Clock;cbn[snd]in Clock.
pose proof(ordinary_iteration_strict _ _ _ (path_code _ _ C _ _ Inside) Run Work)as Lt.
change(clock y<clock x-1)in Lt;lia.
Qed.
End Qz3404.

Module Qz3405.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2093 Qz2097 Qz20f8 Qz2092 Qz20cb Qz1f4d Qzd4 Qz1b3 Qz1b4 Qz8b1 Qz23 Qz189a Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz5d5 Qz10 Qz81 Qz234d Qz2f9d Qz2f92 Qz5 Qz1e Qzc Qz3e0 Qz63 Qz3 Qz450 Qz31d3 Qz31b Qz5f7 Qze3 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz33a8 Qz3403 Qz3305 Qz2f92 Qz3b9.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz31f3 Qz31d9 Qz4f Qze97.
Definition ordinary_range_debits (start:state 64 HostMemory.HostMemory) lower:=
forall head x y,reached Qz1e.entry_call start driver head ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->past_meter head (clock y) ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->
funded_pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.

Definition ordinary_range_roots (start:state 64 HostMemory.HostMemory) lower:=
forall head,reached Qz1e.entry_call start driver head ->lower<clock head ->
metered_head(Qz2e5.initial_frames head).


(* The reserve at +72 is separate. The additional charge at +192
   records only regular gas spent on state, so the regular startup
   allowance works for both ordinary and system launches. *)
Import Qz3404 Qz31de Qze1.

(* On a fixed live prefix all earlier heads have the same execution
   history. The caller can therefore use a different invariant in
   payment_iteration_heads without replaying the gas argument. *)
Lemma ordinary_prefix_meter s (G:S->Prop) x cut:
live_history G s x ->cut<clock x ->payment_meter_origin s cut G ->
forall Inv,payment_meter_origin s (clock x-1) Inv.
Proof.
intros Hist T Fuel Inv z P On Time _.
exact(Fuel z P On ltac:(lia) (earlier_history G s x Hist z P ltac:(lia))).
Qed.

Section Driver.
Variables (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Variables (s0:S) (k:N).
Local Abbreviation start:=(set_clock k s0).
Local Abbreviation G:=(Qz3305.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Entry s x:=(ordinary_storage_entry start s x bs pl rows n bo arr tx log buf dir msg fence first owns G).

Definition ordinary_entries (s:S) :=
forall x,live_history G s x ->enters_loop frame_guard x=true ->lower+1<clock x ->
(forall Inv,payment_meter_origin s (clock x-1) Inv) ->Entry s x.

Theorem ordinary_meter_heads input ctxt s finish out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
mapped start ->reached Qz1e.entry_call start driver s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(driver,s)=(Some(panSem.Return out),finish) ->lower<=clock finish ->
G s ->ordinary_entries s ->ordinary_range_roots start (lower+1) ->ordinary_range_debits start (lower+1) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros D M Root U P RunDriver EndDriver Live Build Roots Due.
assert(Block:forall x:S,G x ->local_block x).
{ intros x (((hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _) & _) & _).
exists bs;split;[exact Bs|change(w2n heap_limit)with scratchStart in Hi;lia]. }
assert(Move:history_meter_edges start s (lower+1) G (banked_buffer_head start)).
{ intros x y Pfx On Run Next Time Hist A B Prev.
exact(Due s x y Root Pfx On Run Next Time Prev). }
enough(Fuel:payment_meter_origin s (lower+1) G).
{ split;[|exact Fuel].
intros x Hist Guard Time.
pose proof(returning_active_ticks s finish x out (path_code _ _ (proj1 M) _ _ Root)
RunDriver (history_linked G s x Hist) Guard)as Tick.
exact(Build x Hist Guard ltac:(lia) (ordinary_prefix_meter s G x (lower+1) Hist ltac:(lia) Fuel)). }
intros last Past On End History.
pose proof(path_clock_bound _ _ _ _ (buffer_prefix_reached s last Past))as Limit.
pose proof(Roots s Root ltac:(lia))as Seed.
assert(Prev:past_meter s (clock last-1)).
{ refine(history_meter_cut input ctxt s0 k s (lower+1) G (clock last-1) D M Root _ _ Seed ltac:(lia) _ _ Move).
- intros p w f args b ls sh C0 S0 A E B;exact(U p w f args b ls sh C0 S0 A E ltac:(lia)).
- intros tag w sp fp S0 B;exact(P tag w sp fp S0 ltac:(lia)).
- intros x Prefix Guard Time.
pose proof(earlier_history G s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E L Succ];subst x.
+ destruct(Block s Live)as(w & WordAt & Small);exists w;exact(conj WordAt Small).
+ exact(Block b (Succ Guard)).
- intros c Le Fuel x H Guard T.
exact(proj1(proj1(proj1(Build x H Guard ltac:(lia) (ordinary_prefix_meter s G x c H T Fuel))))). }
exact(history_meter_sites s _ G Prev last Past On ltac:(lia) History).
Qed.
End Driver.
End Qz3405.

Module Qz3406.
Import Qz3380.
Import Qz3381.
Import Qz3382 Qz480.
Import Qz3383 Qz24bc Qz1b65 Qz20b3.
Import Qz3384.
Import Qz3068 Qz3387 Qz31db.
Import Qz24eb Qz3388 Qz2fa5 Qz22eb Qz673.
Import Qz3392 Qz127b.
Import Qz10d5 Qzdf7.
Import Qz473.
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
Import Qz22e9 Qz208f Qz2090 Qz8b7 Qz1 Qz1e6f Qz114a Qz188a Qz189f Qz1a9 Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qz15aa Qzf Qz1da Qz1374 Qz248f Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz3394 Qz2c04 Qz339b Qz234e Qz3061 Qz234d Qz248c Qz15bf Qz15c3 Qz5 Qz670 Qzc08 Qz1e Qz3b9 Qz159 Qz22e7 Qz4f.
Import Qz1aac Qz8f2.
Import Qz2f9d BBCopy Qz127b.
Import Qz339d Qz31db Qz3068.
Import Qz339e Qz2332 Qz22eb Qz2fa5 Qz2faa Qz2fac Qzd65 Qzf0d Qzd52 Qz2fd9 Qz30bd Qz23.
Import Qz339f Qz46d Qz46c Qz464 Qz2ac Qz18.
Import Qzde Qz3395 Qz2f7a.
Import Qz33a5 Qz33a6 Qz304c Qz1cfc Qz1631 Qz44f Qzf26.
Import Qz3076.
Import Qz33a2 Qz33a4 Qz5f7 Qz450 Qz5d5.
Import Qzd62 Qze3.
Import Qz332c Qz3290 Qz2f01.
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

Import Qz1d10 Qz1aac Qz1aad Qz33a0 Qz33a1 Qz332c Qz1528 Qz30bd Qz1e Qzde Qz8f2 Qzd52 Qz54 Qz150a.
Import SourceSemantics.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem history_balance_handler input ctxt s0 k head lower stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start driver head ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->input_nibble_order start pl ->
w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->creation_journal_bounds bs tx log bo arr floor ->
bytes=w2n stop-w2n packet ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
receipt_root_query head msg owns ->
history_after_log bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start (out & Init & In) U P Nib Sp Pl Bounds Size Room Base Query a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne Outside wide Why Incl.
assert(Kind:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/(w2n op=244 \/w2n op=250) \/w2n op=255 \/w2n op=85 \/w2n op=84 \/w2n op=71 \/w2n op=49 \/w2n op=63 \/w2n op=59 \/w2n op=60).
{ clear -Writer Ne Outside.
cbn[packet_writers log_bytes List.In]in Writer,Outside.
repeat destruct Writer as[W|Writer];try contradiction;rewrite <-W in *;try contradiction;tauto. }
destruct Origin as(pre & Prefix & On & Cut & Eq & History & Heads & Storage & Copy & Limit & sel & ReadSel & Clear & Pick).
destruct Heads as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & Jcap).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.

pose proof Bounds as(BL & LB & BA & AT & AF).
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & SizeM & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
pose proof(dispatch_key_gap input ctxt s0 k a bs tx log D M
(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At)) Bs Ts Jname Fit)as Gap.
assert(Order:storage_key_order bs tx)by(split;[apply block_key_above_record|];lia).
assert(Small:scratchStart<=w2n rec).
{ destruct(proj2 Live)as(p0 & r0 & _ & Low & _ & _ & Cr & _).
rewrite (proj1(proj2(proj1 Entry))) in Cr;now injection Cr as <-. }

assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Fresh].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Fresh)). }
destruct Kind as[Paid|Kind].
{ assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
pose proof(registered_creation_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At)) Fetch E Xa Fr Space (proj2 Links) U P
BufA (readable_target_frame bs tx msg fence first pre a ev Eq Target) Paid Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At))) Nib Sp Pl
)as Handler.
unfold payment_handler;rewrite Size.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_create")=function_body(opcode_decl 240))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_create2")=function_body(opcode_decl 245))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[Paid|Kind].
{ assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
pose proof(registered_paid_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At)) Fetch E Xa Fr Space (proj2 Links) U P
BufA (readable_target_frame bs tx msg fence first pre a ev Eq Target) Paid Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At))) Nib Sp Pl
)as Handler.
unfold payment_handler;rewrite Size.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_call")=function_body(opcode_decl 241))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_callcode")=function_body(opcode_decl 242))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[Quiet|Kind].
{ assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
pose proof(registered_quiet_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At)) Fetch E Xa Fr Space (proj2 Links) U P
BufA Quiet Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At))) Nib Sp Pl
)as Handler.
unfold payment_handler;rewrite Size.
destruct Quiet as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_delegatecall")=function_body(opcode_decl 244))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_staticcall")=function_body(opcode_decl 250))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[IsDestruct|Kind].
{ assert(Fetch255:eval a frame_opcode_fetch=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
unfold payment_handler;rewrite IsDestruct;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter Site Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_selfdestruct")=function_body guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg.
destruct(registered_destruct_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At)) Fetch255 E Xa Fr Space (proj2 Links) U P
(proj2(proj1 Live)) (readable_target_frame bs tx msg fence first pre a ev Eq Target) Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At))) Nib Sp Pl
call z res Site eq_refl Run Good Reg)as(Rz & Stack).
rewrite <-Size in Rz.
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space Stack)))]. }
destruct Kind as[IsStore|[IsSload|[Self|Kind]]].
{ assert(Fetch85:eval a frame_opcode_fetch=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
unfold payment_handler;rewrite IsStore;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter Site Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_sstore")=function_body guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg.
destruct(registered_store_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
((ev,rec)::tail) ws dir floor packet stop wide sel D
(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At)) Fetch85 E Xa Fr Space (proj2 Links) U P
(proj2(proj1 Live)) (readable_target_frame bs tx msg fence first pre a ev Eq Target) Time Bl Gap End Old
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At))) Nib Sp Pl
call z res Site eq_refl Run Good Reg)as(Rz & Stack).
rewrite <-Size in Rz.
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space Stack)))]. }
{ assert(Fetch84:eval a frame_opcode_fetch=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
unfold payment_handler;rewrite IsSload;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter Site Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_sload")=function_body guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg|-*.
destruct(registered_load_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
ws dir floor packet stop wide sel D
(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At)) Fetch84 E Xa Fr Space (proj2 Links) U P Time BufA Old
(proj2(proj1 Live)) (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Gap Bounds Room (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
call z res Site eq_refl Run Good Reg)as(St & Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )]. }
{ unfold payment_handler;rewrite Self;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter Site Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_selfbalance")=function_body guestFn_op_selfbalance)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg|-*.
assert(O:under_output start (function_body guestFn_op_selfbalance) call).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ In(reached_trans _ _ _ _ _ _ At Site))). }
destruct(registered_selfbalance bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p len R=>Incl p len(Base p len R)) Room input ctxt s0 k lower call z ev rec res
D U P O Nib Sp Pl Bounds ltac:(lia) Entry Fr Space
(lookup_indexes_frame a call _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (proj1 Handles))
(readable_target_frame bs tx msg fence first pre call ev Eq Target) Reg Run Good Tz)as(St & Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1 St))))]. }
assert(Whole:forall f,(ep_bodyof f=function_body guestFn_op_balance \/ep_bodyof f=function_body guestFn_op_extcodehash \/ep_bodyof f=function_body guestFn_op_extcodesize) \/ (ep_bodyof f=function_body guestFn_op_extcodecopy /\w2n op=60) ->
forall ls rt r z,Qz81.entry_call (dispatch_entry a(w2w op)) f nil (ep_bodyof f) ls rt ->
let call:=set_locals ls(dec_clock(dispatch_entry a(w2w op))) in
reached frame_dispatch_call a (ep_bodyof f) call ->
evaluate(ep_bodyof f,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
(registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes /\caller_table_links call) /\driver_stack_placed call ->
(registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes /\caller_table_links z) /\driver_stack_placed z).
{ intros f Body ls rt res z Enter call Site Run Good Tz ((Reg & Cl) & _).
assert(Ba:bal_inv a root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak a)
by exact(conj Nest(conj(conj Xa(conj Res(fun _ _=>eq_refl)))(conj(conj(proj1 Entry)(proj2 Links))Handles))).
destruct(bal_inv_frame a a call root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak eq_refl Ba)
as(_ & (Xc & Rc & _) & LF & Ic).
assert(Bc:bal_inv call root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak call)
by exact(conj Nest(conj(conj Xc(conj Rc(fun _ _=>eq_refl)))(conj LF Ic))).
rewrite Size in Reg|-*.
pose proof(covered_same dir _ _ _ pre call Eq Limit)as Read.
assert(O:under_output start (ep_bodyof f) call).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ In(reached_trans _ _ _ _ _ _ At Site))). }
destruct Body as[Body|(Body & Byte)].
- destruct(ready_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide ev rec
input ctxt s0 k lower call root stack tail l aa ak (ep_bodyof f) z res D U P Nib Sp Pl Bounds Order ltac:(lia) O Room
(fun x len R=>Incl x len(Base x len R)) Body Bc Run Good Tz
(conj(conj Reg(conj Cl(covered_incl call dir _ _ _ wide Incl Read)))(proj1(proj1 Xc))))as((Rz & Cz & _) & St).
split;[exact(conj Rz Cz)|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(BufC:placed_frame_buffer call ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
assert(CopyC:copy_ready call)by(exact(Copy(or_introl Byte))).
destruct(ready_copy_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide ev rec
input ctxt s0 k lower call root stack tail l aa ak (ep_bodyof f) z res D U P Nib Sp Pl Bounds Order ltac:(lia) O Room
(fun x len R=>Incl x len(Base x len R)) Body CopyC BufC Bc Run Good Tz
(conj(conj Reg(conj Cl(covered_incl call dir _ _ _ wide Incl Read)))(proj1(proj1 Xc))))as((Rz & Cz & _) & St).
split;[exact(conj Rz Cz)|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
unfold payment_handler;destruct Kind as[Byte|[Byte|[Byte|Byte]]];rewrite Byte;cbn[writer_callee];cbv zeta.
- apply(Whole(strlit "op_balance"));left;left;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodehash"));left;right;left;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodesize"));left;right;right;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodecopy"));right;split;[vm_compute;reflexivity|exact Byte].
Qed.
End Driver.

Lemma extend_root_query {F}(head:state 64 F)msg (small large:word 64->N->Prop):
receipt_root_query head msg small ->(forall b len,small b len ->large b len) ->
receipt_root_query head msg large.
Proof.
intros Root Ext key K;destruct(Root key K)as(Fit & Query).
split;[exact Fit|intros a W].
destruct(Query a W)as(p & len & R & C);exists p,len;exact(conj(Ext p len R)C).
Qed.
End Qz3406.

Module Qz3407.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz1 Qz1a9 Qz1b3 Qz18 Qz1da Qz2ac Qz15af Qz81 Qz2348 Qz15bf Qz15c3 Qz5 Qz159 Qzddd Qz22e7 Qz1576.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Import Qz234e Qz189a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

(* A continuing prefix need not be followed by a normal return. *)
Theorem payment_driver_history (s:state 64 F) lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
L s ->payment_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
forall x,Qzf46.driver_prefix s x ->enters_loop frame_guard x=true ->lower<=clock x ->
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
End Qz3407.

Module Qz3408.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz46c Qz46d Qz46e Qz1 Qz2e2a Qz464 Qz1a9 Qz1b3 Qz18 Qz3b5 Qz1da Qz2ac Qz15af Qz3052 Qz234e Qz3053 Qz2e2c Qz15bf Qz15c3 Qz2e0c Qze3 Qz5 Qz22e7.
Import Qz3059 Qz2349 Qz1727.
Import Qz184b.
Import Qz305a.
Import Qz3068 Qz306f Qz1e6f.
Import Qz54.
Import Qz15bc.
Import Qz3071 Qzd62 Qzd65 Qz8b7.
Import Qz3072.
Import Qz2c04 Qz3074 Qz31b5 Qz1684 Qz1683.
Import Qz31b8 Qz1cfe Qz16f5 Qz81 Qz31e.
Import Qz8b1 Qz31b9.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

(* Restrict restore and publication to the actual finishing iteration.
   A system transaction has no enclosing process_create_message call. *)
Definition history_finish_sites (s:state 64 F) lower:=
forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<=clock b ->payment_origin L s a lower ->L a ->
forall ep,evaluate(Qz46d.epilogue_call,a)=(None,ep) ->lower<=clock ep ->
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
End Qz3408.

Module Qz3409.
Import Qz2ac Qze3.
Import Qz23 Qz31b.
Import Qz31f0 Qz31f1 Qz2ffc Qz450 Qz189a Qz127b Qz54 Qz1b67 Qz248c Qz2489 Qz2ffa Qzf46 Qz2fc2 Qz2f78.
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
Import Qzd65 Qz1f3e Qz208f Qz2090 Qz8b7 Qzf0c Qz46c Qz1 Qz1e6f Qz464 Qz44f Qz1a9 Qz1b3 Qz1b4 Qz8b1 Qz15aa Qzf Qz18 Qz1da Qz2e5 Qz5d5 Qz15af Qz1fe6 Qz1ecd Qz18b3 Qz55 Qz2fba Qz305f Qz2f9d Qz3061 Qz2467 Qz303c Qz30e4 Qz30ea Qz2faa Qz2fac Qz2e2c Qz15bf Qz60b Qzf0d Qz5 Qzd2a Qz1e Qz8f2 Qz22e7.
Import Qz3193 Qz2f7a Qz316a.
Import Qz31b2.
Import Qz3060.
Import Qz31f2 Qz206a Qz2fc2 Qz2ffa Qz1b67 Qz2488 Qz2fb9 Qz133c Qz2ffc Qz248e Qz234d Qz234c Qzf46 Qz2e2 Qz3be Qz1f4d Qz1377 Qz10 Qz248c Qz1375 Qz1374 Qz3b9 Qz1af9 Qzc Qz1b9 Qz1dc1.
Import Qz306b Qz30e8 Qz30e9 Qz3067 Qz3068 Qz1981 Qz2045 Qzf4a Qz81 Qzf3d.
Import Qz31b3 Qz3407 Qz234e Qz305d Qz305a Qz33d4 Qz3408 Qz3059 Qz304c Qz1631 Qz2f9a Qz2c04 Qz2349 Qzd62 Qz46d Qz325 Qz31b9 Qz3d1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

(* The registered heap persists from the head to every enabled prefix. The
   remaining premises concern single opcode calls and child finishes that
   end by the cut. None of them asks the enclosing message to return. *)
Theorem ordinary_inflight_live input ctxt s0 k (s:state 64 HostMemory.HostMemory) lower:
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
payment_meter_origin s lower L ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a lower ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
input_nibble_order start pl ->under_output start driver s ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
L s ->
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin L s a lower ->L a ->forall ep,evaluate(Qz46d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) ->
history_finish_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower ->
forall x,Qzf46.driver_prefix s x ->enters_loop frame_guard x=true ->lower<=clock x ->live_history L s x /\L x.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch Nib Under SubR Init Inputs Restore.
pose proof Dispatch as Dispatch0;clear Dispatch.
assert(Dispatch:(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower))).
{ intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O.
exact(Dispatch0 a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(previous_payment_origin _ _ _ _ O)). }
assert(Map:mapped start)by exact(conj Code(declaration_domain _ _ _ D)).
pose proof(payment_pass bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
pose proof(history_creation_bindings bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s lower
D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch)as Step.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
assert(Earlier:receipt_creation_bindings start s (lower+1+1) bs tx msg fence first (payment_history L s)).
{ intros x y j Past On Run Next Lx Ly Time;exact(Step x y j Past On Run Next Lx Ly ltac:(lia)). }
destruct(Seeds lower (N.le_refl _))as(Ready & Auth & Prologue & Seed & Light & LaunchReady & Layout & Clean).
assert(Heads:forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(proj2(history_payment_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s (lower+1) D Up Sp (fun h B=>Seeds h ltac:(lia)) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _ _ _ Earlier _)).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intro T;exact(Entry ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time (pre & Past & On & Cut & Same & Hist) Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(EarlierTime:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)
(ex_intro _ pre (conj Past(conj On(conj EarlierTime(conj Same Hist))))) Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
assert(Ext:forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x).
{ intros x0 Hist0 On0 Time0.
refine(protected_chains input ctxt s0 k s(lower+1)bs pl rows n bo arr tx log buf msg fence first L
D At _ _ Entry (fun x Hist On Time=>proj1(proj2(Heads x Hist On Time)))
(memory_transitions input ctxt s0 k s(lower+1)bs pl rows n bo arr tx log buf msg fence first L
D At Up Sp (N.le_trans _ _ _ Sponge Low) _ _
(remaining_from_writers start s lower bs pl rows n bo arr tx log buf msg fence first L Map Fuel _ _))
x0 Hist0 On0 Time0).
1,3:exact(proj1 Geo).
1,2:destruct Geo as(_ & A & B & C & _);lia.
- intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e & r & tail & root & stack & Exec & _ & _ & _ & _ & Buf & _).
change(placed_frame_buffer(state_frame a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold active_child in E,Active.
rewrite(f_equal (@globals 64 _) Same:globals a=globals x),E in Active;injection Active as <-;exact Buf.
- refine(dispatch_storage input ctxt s0 k s lower lower bs pl rows n bo arr tx log buf msg fence first floor owns _
D At (N.le_refl _) Up Sp Bound Geo (N.le_trans _ _ _ Sponge Low) Query0 Journal _ Heads Light LaunchReady _
(storage_from_cleanup input ctxt s0 k lower lower s bs pl rows n bo arr tx log buf msg fence first floor _
D Layout Up Sp Clean At (N.le_refl _) Geo ltac:(destruct Geo as(_ & _ & _ & Last & _);lia))).
+ intros z ((R & Link) & _).
exact(conj(proj1 R)(conj(runtime_subset z bs tx msg fence first _ owns (proj1 R) Sub)Link)).
+ intros x Past On Time X Hx a u op Same Path Fetch No W Call T.
exact(Pass x Past On ltac:(lia) X Hx a u op Same Path Fetch No W Call ltac:(lia)). }
assert(Chained:forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->exists ev rec tail,current_chain x ev rec tail).
{ intros x Hist On Time.
destruct(proj1(proj1(proj2(history_payment_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Step Dispatch)x Hist On Time)))
as(ev & rec & tail & root & stack & Exec & _ & Spill & _).
pose proof(proj1 Exec)as(E & Cur & _);exists ev,rec,tail;exact(conj E(conj Cur Spill)). }
assert(Stored:forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x & Past & On & Time & Same & Hist).
destruct(Chained x Hist On Time)as(ev & rec & tail & Chain).
exists((ev,rec)::tail);exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Same(Ext x Hist On Time ev rec tail Chain)). }
assert(Sites:payment_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower).
{ refine(history_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower M Own Room SubR Geo Stored Restore _ _).
- intros a Hit Names.
refine(payment_code_publications input ctxt s0 k lower frame_finish_select a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U P Nib Sponge Low Arr Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ At Hit) Room).
+ split;reflexivity.
+ destruct Under as(o & Reach & Dr);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Dr Hit)).
- refine(payment_balance_sites input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
driver s s D U P Digit Nib Sponge Low Floor Arr Under At _ Room SubR Bound Geo Empty Target _);[constructor|].
refine(payment_storage_sound bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance _
(conj Fuel(conj Step(conj Inputs Dispatch0)))).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
exact(payment_driver_history bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower M Own Room Init Sites).
Qed.
End Driver.
End Qz3409.

Module Qz340a.
Import Qz33fb Qz31ec Qz24b3.
Import Qz1f4d Qzf46 Qz1b4 Qz55.
Import Qze6b Qz31e Qz477 Qze67 Qz1718 Qz123e.
Import Qz1713 Qz16f3 Qz1b3d Qz1ea0 Qz1010 Qz201a Qz3058 Qz3056 Qz18c9 Qz2027 Qz3057 Qz1336 Qz1719.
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
Import Qzd65 Qz22e9 Qz184b Qz21f7 Qz8b7 Qzd4 Qz46c Qz46d Qz1 Qz1e6f Qz467 Qz325 Qz464 Qzf2 Qz1b3 Qz1b4 Qz3d1 Qz473 Qzf Qz18 Qz1da Qz2ac Qz15af Qz81 Qz54 Qz306f Qz31bc Qz3076 Qz31c5 Qz234e Qz3059 Qz234b Qz3061 Qz234d Qz2fe6 Qz306b Qz3068 Qz15bf Qze3 Qz5 Qz670 Qz22e7.
Import Qz31cf Qz31d0 Qz1e Qz44f Qzd62.
Import Qz31d1.
Import Qz31c3 Qz248e Qz1981 Qz1377 Qzde.
Import Qz2349 Qz2341 Qz8b8 Qz182f Qzf0d Qz4f Qzddd Qz8b1 Qz3.
Import Qz31ce.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz31e5 Qz31e6 Qz2049 Qz2014 Qz2017 Qz1b6b Qz1714 Qz2926 Qzf51 Qz2f72 Qz60f Qz5d5 Qz4f Qz23 Qze6f.
Local Opaque guestAst.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Lemma timed_finish_rows_sound lower fin child rec parent prev:
finish_entry_facts fin child rec parent prev ->gas_cell fin parent 216=panSem.Word(n2w 0) ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid parent 216=panSem.Word(n2w 0)) ->
finish_rows bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns fin lower ->light_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns fin lower.
Proof.
intros Facts Zero Room Rows.
destruct Facts as(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38).
intros site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Reg.
destruct(classify_finish f)eqn:Kind;try exact Logic.I.
- apply classify_stack in Kind;subst f;intros ev Active.
destruct(finish_push_writable_room fin x site args rec parent prev hp ew H1 H3 H5 H7 H11
(or_introl Zero) H10 H9 H15 H16 H17 H31 H32
(fun sn mid A B C R=>match H33 sn mid A B C R with conj Pl(conj Room(conj Heap _))=>conj Pl(conj Room Heap) end)
H34 H35 Lex Here)as(Parent & _ & Write).
unfold active_child in Parent,Active;rewrite Parent in Active;injection Active as <-;exact Write.
- apply classify_copy in Kind;subst f.
exact(finish_copy_extent x z args body ls rt r (path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex)) Enter Eval End
(saved_finish_copy_above fin x site args rec parent H1 H3 H4 H7 H25 H30 Lex Here)).
- intros Choice ev Active;destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret.
+ apply bool_decide_spec in Ret;subst f;intro Nonliteral;left.
refine(nonliteral_capacity fin x site args rec parent ev H1 H3 H5 H7 Zero H31
(fun ds a T E R=>proj1(H32 ds a T E R)) _ H34 Lex Here Active Nonliteral).
exact Room.
+ refine(Rows site f args x body ls rt r z _ Lex Here Enter Eval End Cut Reg ev Active).
unfold light_call in Choice;rewrite Ret in Choice;cbn in Choice.
apply orb_true_iff in Choice as[T|T];apply bool_decide_spec in T;auto.
Qed.
End Driver.
End Qz340a.

Module Qz340b.
Import Qz33fb Qz31ec Qz24b3.
Import Qz340a.
Import Qz1bc Qz8b8.
Import Qz1dc1.
Import Qz1f4d Qzf46 Qz1b4 Qz55.
Import Qze6b Qz31e Qz477 Qze67 Qz1718 Qz123e.
Import Qz1713 Qz16f3 Qz1b3d Qz1ea0 Qz1010 Qz201a Qz3058 Qz3056 Qz18c9 Qz2027 Qz3057 Qz1336 Qz1719.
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
Import Qzd65 Qz22e9 Qz184b Qz21f7 Qz8b7 Qzd4 Qz46c Qz46d Qz1 Qz1e6f Qz467 Qz325 Qz464 Qzf2 Qz1b3 Qz1b4 Qz3d1 Qz473 Qzf Qz18 Qz1da Qz2ac Qz15af Qz81 Qz54 Qz306f Qz31bc Qz3076 Qz31c5 Qz234e Qz3059 Qz234b Qz3061 Qz234d Qz2fe6 Qz306b Qz3068 Qz15bf Qze3 Qz5 Qz670 Qz22e7.
Import Qz31cf Qz31d0 Qz1e Qz44f Qzd62.
Import Qz31d1.
Import Qz31c3 Qz248e Qz1981 Qz1377 Qzde.
Import Qz2349 Qz2341 Qz8b8 Qz182f Qzf0d Qz4f Qzddd Qz8b1 Qz3.
Import Qz31ce.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz31e5 Qz31e6 Qz2049 Qz2014 Qz2017 Qz1b6b Qz1714 Qz2926 Qzf51 Qz2f72 Qz60f Qz5d5 Qz4f Qz23 Qze6f.
Local Opaque guestAst.

Import Qz31ec Qz46b Qz206a Qz31e5 Qz1b4 Qzf46.
Lemma actual_child_path {F}(mid ep:state 64 F):
has_word mid(strlit "done")(n2w 1) ->
evaluate(Qz46d.epilogue_call,mid)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select mid child_arm ep.
Proof.
intros Done Epi Kind.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(Phase:reached frame_finish_select mid finish_when_done mid).
{ change(reached(If finish_condition finish_when_done panLang.Skip)mid finish_when_done mid).
eapply reached_child;[apply reached_root|exact(branch_run finish_condition finish_when_done panLang.Skip mid (n2w 1) On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached frame_finish_select mid(Seq Qz46d.epilogue_call choose_child)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Ch:reached frame_finish_select mid choose_child ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
eapply reached_child;[exact Ch|];exact(branch_run kind_test root_finish child_arm ep(n2w 0)Kind).
Qed.
Section Driver.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.


Let L:=fun s=>G s /\driver_stack_placed s.
Definition finish_rows_inputs (start s ep:state 64 HostMemory.HostMemory) lower :=
forall pre,live_history L s pre ->enters_loop frame_guard pre=true ->lower+1<=clock pre ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached child_arm ep Qz325.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) Qz325.finish_body en ->state_frame en=state_frame ep ->
epilogue_protected pre en ->mapped en ->
evaluate(Qz325.finish_body,en)=(r,z) ->finish_or_error r ->lower+1<=clock z ->G en ->
forall child rec parent prev,finish_entry_facts en child rec parent prev ->
gas_cell en parent 216=panSem.Word(n2w 0) ->
finish_rows bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.

Lemma timed_rows_at_cleanup input ctxt s0 k lower head a ep b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(lower+1) ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
clean_residuals start lower ->mapped head ->reached Qz1e.entry_call start driver head ->
reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower+1<=clock b ->
payment_origin L head a lower ->
(forall u,live_history L head u ->enters_loop frame_guard u=true ->lower+1<=clock u ->payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L u) ->
evaluate(Qz46d.epilogue_call,a)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->
finish_rows_inputs start head ep lower ->
light_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head ep lower.
Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Kind Arm Rows pre Hist On Cut Head en r z Here Edge Entry Through Men Body Flow Low Ge.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
destruct(timed_history_finish_stack input ctxt s0 k lower head a ep b en z r L D Layout Up Sp Clean M Root Hit Done Run Time Origin
(fun u H O T=>proj1(proj1(Heads u H O T))) Epi Arm Edge Body)as(Stack & child & rec & parent & prev & Facts & Zero & Room).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Hit
(reached_trans _ _ _ _ _ _ (actual_child_path a ep Done Epi Kind) Here)))as Visit.
assert(End:lower+1<=clock z).
{ pose proof(reached_return_time _ _ _ _ Here)as T;rewrite Arm,Body in T;cbn[snd]in T;lia. }
split;[|exact Stack].
exact(timed_finish_rows_sound bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
lower en child rec parent prev Facts Zero Room
(Rows pre Hist On Cut Head en r z Here Edge Entry Through Men Body Flow End Ge child rec parent prev Facts Zero)).
Qed.
End Driver.
End Qz340b.

Module Qz340c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze7a Qz8c Qz2ac Qz31e Qz5 Qz3 Qze68 Qzea0 Qz16f2 Qz46c Qz479 Qz60c Qz4f5 Qz55 Qz54 Qz473 Qz477 Qze3 Qz1e Qz18 Qz81.
Open Scope N_scope.
Import Qz16f3 Qz1483 Qz1715 Qz1010 Qze50 Qz2ac Qze3 Qze1.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.
Import Qz1716 Qz467.
Definition creation_writer f:=bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt") ||bool_decide(f=strlit "state_restore") ||bool_decide(f=strlit "create_finish").
Definition creation_leaf(p:prog 64):bool:=match p with
|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&
invariant_check return_handler(writes_or_reads creation_writer)h
|_=>base_leaf p end.
Example creation_checked:invariant_check creation_leaf(writes_or_reads creation_writer)creation_finish_prefix=true.
Proof. vm_compute;reflexivity. Qed.

Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,state_frame y=state_frame x ->P x ->P y.
Hypothesis store:forall de dv,return_store(panLang.Store de dv)=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,creation_writer f=true ->calls_here site f args ->preserves_lexical_invocation root start P site f args.
Local Lemma checked_finish_phrase leaf q:
(forall p,leaf p=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P p) ->
invariant_check leaf(writes_or_reads creation_writer)q=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Route))as Ms.
refine(mapped_lexical_check q s P leaf (writes_or_reads creation_writer) Ms (fun x y _=>transfer x y) _ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(join_lexical_paths _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(join_lexical_paths _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Path)))as C.
destruct En as(vs & _ & Lookup & _);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D & _ & B & _).
exact(transfer x t(arithmetic_reader_sound 5 f Read vs body ls rt Lookup (set_locals ls(dec_clock x))t o C R) D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(transfer x z);[|exact D|exact B|exact L].
exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Read x z r(proj1(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)))E).
Qed.
Theorem lexical_creation_effects:ProofBatch0068.Qz1483.preserves_lexical_phrase root start P creation_finish_prefix.
Proof.
refine(checked_finish_phrase creation_leaf _ _ creation_checked).
intros p Test.
assert(Cases:base_leaf p=true \/exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args /\
tag=strlit "EvmErr" /\f=strlit "create_finish" /\invariant_check return_handler(writes_or_reads creation_writer)h=true).
{ destruct p;try (left;exact Test).
destruct o as[[[a|] [[tag [key h]]|]]|];try (left;exact Test).
cbn[creation_leaf]in Test;apply andb_true_iff in Test as[T H];apply andb_true_iff in T as[T F0].
apply bool_decide_spec in T,F0;right;exists tag,key,h,m,l;auto. }
destruct Cases as[B|(tag & key & h & f & args & -> & Tg & -> & H)].
- exact(lexical_read p B).
- subst tag;apply ProofBatch0073.Qz1716.lexical_handled_call;[exact framed|reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase return_handler h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[return_store]in S;try discriminate S;now apply store.
Qed.
End Effects.
End Qz340c.

Module Qz340d.
Import Qz54.
Import Qz340c Qz467 Qz1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz150a Qz1713 Qz16f3 Qz325 Qz2c2 Qz2926 Qz3de Qz473 Qz1716 Qz1b3d Qz1ea0 Qz18 Qze7a Qze67 Qz2ac Qz31e Qz81 Qz8b8 Qz55 Qz234e Qz3059 Qz234b Qz1483 Qz15bf Qz5 Qz1710 Qz101f Qz1010 Qz17a Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Definition creation_mutators (en:state 64 F) lower (watch:word 64):=
forall site f args x body ls rt r z,(f=strlit "state_restore" \/f=strlit "create_finish") ->
lreach Qz325.finish_body en site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
G call ->memory call watch=memory en watch ->G z /\memory z watch=memory call watch.

Theorem creation_prefix_word (en z sn mid:state 64 F) r lower watch:
mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n watch+8<=scratchStart ->payment_finish_frames en bs tx msg fence first ->
creation_mutators en lower watch ->
evaluate(Qz325.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
lreach Qz325.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->memory mid watch=memory en watch.
Proof.
intros M EmptyAtEntry Owned Room BelowWatch (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation) Other Run Flow Cut Init Path Same0 Prefix.
set(Hold:=fun x:state 64 F=>G x /\memory x watch=memory en watch).
set(step:=fun x y=>Hold x ->Hold y).
assert(Scratch:forall p x y o,mapped x ->scratch_frame x y ->evaluate(p,x)=(o,y) ->step x y).
{ intros p x y o Mx Effect E (Rx & Same).
split;[exact(payment_scratch_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p x y o Mx Owned Room Effect E Rx)|].
exact(eq_trans(proj2 Effect watch BelowWatch)Same). }
set(P:=fun x:state 64 F=>exists y,mapped y /\Hold y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Hold x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B (u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->Hold x).
{ intros x(y & My & ((Ry & W) & Same) & E & D & B);injection E as Mem Gl.
split;[|now rewrite Mem].
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
refine(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h
My Owned Room D B Ptr _ _ (conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qz325.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0068.Qz1483.preserves_lexical_phrase Qz325.finish_body en P creation_finish_prefix).
{ refine(lexical_creation_effects Qz325.finish_body en P M Move _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal (@memory_globals F) E)|exact(f_equal (@memaddrs 64 F) E)|exact(f_equal (@be 64 F) E)].
- intros de dv H x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
split.
2:{ destruct(finish_frame_lexical en x _ kid rec parent(proj1 M) Active Cur Par Fk Fp Lex)as(ev & Ev & Fr).
destruct(reached_global_word _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[return_store]in H;destruct(ev_offset de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(vw_const _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(vw_global _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(misses_words_sound _ _ _ _ _ _ _ Write).
rewrite(ev_offset_eval x de k ev dst Off Ev Dst);cbn;split;[apply(scratch_frame_slot_disjoint ev (w2n k) a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry (set_locals ls(dec_clock x)) y (mapped_preserved _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
intros R;assert(Choice:finish_layout x f args \/step (set_locals ls(dec_clock x)) y).
{ assert(Cases:classify_finish f=finish_local \/f=strlit "state_restore" \/f=strlit "create_finish").
{ unfold creation_writer in Pick;repeat rewrite orb_true_iff in Pick.
destruct Pick as[[[H|H]|H]|H];apply bool_decide_spec in H;subst f;auto;left;reflexivity. }
destruct Cases as[Local|Mut].
- left;unfold finish_layout;rewrite Local;exact(finish_frame_lexical en x site kid rec parent(proj1 M) Active Cur Par Fk Fp Lex).
- right;intros (Rg & Same).
destruct(Other site f args x body ls rt o y Mut Lex Here Enter Body End (Time _ _ _ _ Inside Body) Rg Same)as(Gy & W).
exact(conj Gy(eq_trans W Same)). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Scratch body (set_locals ls(dec_clock x)) y o Mx
(laid_out_finish_frame x y f args body ls rt o Mx (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Layout Body End) Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
assert(Ps:P sn).
{ apply(Move en sn);[exact(f_equal (@memory_globals F) Same0)|exact(f_equal (@memaddrs 64 F) Same0)|exact(f_equal (@be 64 F) Same0)|exact(Intro en M(conj Init eq_refl))]. }
exact(proj2(Get mid(Plan sn None mid Path Ps Prefix I))).
Qed.
End Body.
End Qz340d.

Module Qz340e.
Import Qz340d Qz31bc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz8b7 Qz46c Qz1e6f Qz150a Qzd62 Qz1713 Qz16f3 Qz325 Qz2c2 Qz3de Qz473 Qz18 Qz2ac Qz31e Qz81 Qz31b5 Qz31b6 Qz31b4 Qz2349 Qz234a Qz3059 Qz234b Qz15bf Qze3 Qz5 Qz670 Qz1010 Qz1e Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.

Theorem creation_prefix_mutators initial (ep en:state 64 F) lower base len watch:
mapped initial ->reached Qz1e.entry_call initial child_arm ep ->mapped ep ->
reached child_arm ep Qz325.finish_body en ->
empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm ->
payment_publications ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm ->
payment_finish_frames en bs tx msg fence first ->
88<=w2n base ->24<=len ->w2n base+len<=w2n tx ->contained_word base len watch ->
history_creation_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower watch ->
creation_mutators bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation)
Low Size High Cell Create site f args x body ls rt o y Pick Lex Here Enter call Body End Time R Same.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct Pick as[->| ->].
- split.
+ exact(history_child_restores ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+ exact(history_child_restore_word ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R base len Low Size High watch Cell).
- assert(Other:payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y (strlit "create_finish") args).
{
destruct(payment_creation_at_finish en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx) Cur Active Creation Lex Here Enter)as(Ac & Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+ pose proof(entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(payment_other_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
initial site x body ls rt (strlit "create_finish") args o y lower M0 (reached_trans _ _ _ _ _ _ Root Hit) Here Time Mx Owned Room
(reached_global_word _ _ _ _ _ At Empty) Enter Body End
(payment_publications_reach ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm body _ Inside All) Other R).
+ exact(Create site args x body ls rt o y Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End Qz340e.

Module Qz340f.
Import Qz159.

Import Qz234d Qz31eb Qz234c.
Import Qz340d Qz340e Qz31bc Qz31ef Qz31e0 Qz2fe2 Qz31e1 Qz3061 Qz184b Qz467 Qz3ab Qz107e Qz2b5.
Import SourceSemantics.
Import Qzf.
Import Qz1f4d Qzf46 Qz1b4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd65 Qz22e9 Qz8b7 Qz46c Qz46d Qz1 Qz1e6f Qzd62 Qz325 Qz464 Qz1684 Qz1b3 Qz473 Qz18 Qz1da Qz2ac Qz15af Qz81 Qz54 Qz3065 Qz306f Qz3074 Qz3071 Qz3072 Qz3076 Qz234e Qz3059 Qz3068 Qz31b3 Qz15bf Qz15c3 Qz5 Qz670 Qz22e7.
Import Qz305d Qz31b4 Qz234b Qz3de Qz2c2 Qze3.
Import Qz31b7 Qz31b5 Qz31b8 Qz2349 Qz31b9 Qz1cfe Qz2e2a Qz1e Qz8b1.
Import Qz31ba Qz31e Qz1010.
Import Qz8f2 Qz31bb Qz1719 Qzde.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem creation_covered start s lower (sel:word 64->N->Prop):
mapped start ->reached Qz1e.entry_call start driver s ->
(forall a,reached driver s frame_finish_select a ->creation_journal_names a log ->
payment_publications a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns frame_finish_select) ->
(forall base len,sel base len ->88<=w2n base /\24<=len) ->(forall base len,sel base len ->owns base len) ->
mapped s ->w2n msg+176<=w2n packet ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower+1<=clock b ->payment_origin L s a lower ->
L a ->covered_reads dir (w2n arr+128) (w2n tx) sel a ->
forall ep,evaluate(Qz46d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->G ep ->
prepared_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s ep lower.
Proof.
intros M0 Root Publish Sizes Incl M Room KeyBound Cover Bounds Storage Body Heads a b At Done E Cut Origin (Ga & Sa) Read ep Epi Kind Path Arm Ge
pre Hist On T Ready en r z HereEn Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero Kid ReadsEn Packet
sn mid Lex E0 K Ch R0 Cost.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Storage a Origin)as(frames & Head).
pose proof(covered_limit _ _ _ _ _ Read)as Keep.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds (proj2 Ga) Head Epi)
as(Links & Protected & Move).
assert(Frames:payment_finish_frames en bs tx msg fence first).
{ destruct Origin as(x & Past & Enabled & Tick & Same & H).
pose proof(proj1(Heads x H Enabled Tick))as(Bank & Keys).
exact(payment_finish_head start x a ep en bs tx msg fence first (proj1 Ma) Same Bank
(payment_active_key bs tx msg fence first x Keys) Epi Kind Entry Protected). }
pose proof(reached_trans _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:empty_word a)by(destruct Sa as(_ & _ & _ & _ & _ & _ & _ & Empty & _);exact Empty).
assert(Cov:covered_reads dir (w2n arr+128) (w2n tx) sel en).
{ apply(covered_same _ _ _ _ ep en Entry).
exact(covered_epilogue dir tx (w2n arr+128) sel a ep bs pl rows n bo arr log buf msg fence first frames floor Ma
(proj2 Ga) Bounds Head Epi Sizes Read). }
enough(C:covered_reads dir (w2n arr+128) (w2n tx) sel mid).
{ destruct C as(h0 & ps & rs & zs & ix & Ptr & Fr & RegionSpan).
exists h0,ps,rs,zs,ix;split;[exact Ptr|split;[exact Fr|]].
intros p len Piece;destruct(RegionSpan p len Piece)as(Pick & RegionBounds).
exact(conj(Incl p len Pick)RegionBounds). }
destruct(deposit_prefix_growth en sn mid Men E0 R0)as(Dom & Grow).
destruct(evaluate_invariants _ _ _ _ R0)as(_ & _ & Byte & _).
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite E0).
refine(covered_band dir tx (w2n arr+128) sel en mid Men Cov _ Dom
(eq_trans Byte(f_equal be E0)) _ _ _).
- intros h H.
destruct(proj1(proj1 Gn))as(hp & _ & _ & _ & Ptr & _ & Max & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Grow (w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top & Stop & Gt & _).
exists top;auto.
- rewrite <-(f_equal globals E0:globals sn=globals en).
refine(full_globals_sound _ _ (preserves_key_sound _ 18) _ _ sn mid _ (proj1 Ms) R0);vm_compute;reflexivity.
- rewrite <-(f_equal globals E0:globals sn=globals en).
refine(full_globals_sound _ _ (preserves_key_sound _ 18) _ _ sn mid _ (proj1 Ms) R0);vm_compute;reflexivity.
- intros base len Pick LowBase High p Cell.
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max & _ & Tx & Fence & Msg & Fit & _).
change(w2n hp<=scratchStart)in Max;unfold contained_word in Cell;lia. }
refine(creation_prefix_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z sn mid r lower p
Men (reached_global_word _ _ _ _ _ ToEn Empty) (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Below Frames _
Run Flow ltac:(lia) Gn Lex E0 R0).
assert(Restore:history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(history_epilogue_start bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma (proj2 Ga) Bounds Head (proj2(proj1 Ga)) Keep Epi)as Seed0.
pose proof Sa as(ev & slot & Fr & _ & _ & Act & _).
assert(Ae:active_child ep ev).
{ unfold active_child;rewrite (proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(history_start_operand bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(mapped_preserved _ _ _ _ Epi Ma) Bounds Seed0
(operand_heap_frame ep site call eq_refl (@child_restore_prefix HostMemory.HostMemory ep ev q site args (mapped_preserved _ _ _ _ Epi Ma) Ae Fr Hit Here0))). }
assert(Names:creation_journal_names a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(payment_publications_reach a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
frame_finish_select child_arm ep Path (Publish a At Names))as All.
refine(creation_prefix_mutators bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower base len p M0 (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Path))
(mapped_preserved _ _ _ _ Epi Ma) HereEn (reached_global_word _ _ _ _ _ ToEn Empty)
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Cover Bounds Restore All Frames (proj1(Sizes base len Pick))
(proj2(Sizes base len Pick)) High Cell _).
exact(proj2(Body a b At Done E ltac:(lia) Origin (conj Ga Sa) ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow ltac:(lia) Gn Frames)base len p Pick LowBase High Cell).
Qed.
End Driver.
End Qz340f.

Module Qz3410.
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

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.



Theorem history_replay_event start head lower:
mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached driver head Qz325.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)) ->
forall a ep en z result child rec parent prev,
payment_origin L head a lower ->L a ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
evaluate(Qz46d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->state_frame en=state_frame ep ->
reached driver head Qz325.finish_body en ->mapped en ->caller_table_links en ->
evaluate(Qz325.finish_body,en)=(result,z) ->lower<=clock z ->
finish_entry_facts en child rec parent prev ->
forall sn mid,lreach Qz325.finish_body en creation_finish_prefix sn ->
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
End Qz3410.

Module Qz3411.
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
Import Qz1c09 Qz267a Qz3ae Qz318 Qz1b3 Qz1b4 Qz319 Qz2db Qz3ad Qz189a Qzf46 Qzf Qz1da Qz5be Qz7c1 Qz31e Qz81 Qz31d4 Qz306c Qz3ab Qz3b4 Qze3 Qz5.
Import Qz2ac Qz1051 Qz17c Qz107e Qz2e5 Qz2c04 Qz234d Qz114a Qz159 Qz670 Qz18 Qz54 Qz4f Qz31d5 Qze1 Qz1144 Qz118d Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example directory_checks:
forallb(entry_ok(strlit "bal_accounts")after_builder_name)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")after_builder_name frame_iteration=true /\
forallb(entry_ok(builder_index_name false)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)after_builder_name frame_iteration=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz31dc Qz3076 Qz31f4 Qz2c05 Qz2c39 Qz2bf9 Qz111f.







(* Reuse the same writer edges as history_live_limit. The extra bound
   comes from the previous block merge, independently of the current
   heap or transaction pointer. *)
End Qz3411.

Module Qz3412.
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
Import Qz2c1f Qzd4 Qzc08 Qz1855 Qz184 Qz150 Qz68b Qz683 Qz177b Qz6a5 Qz2b35 Qz1829 Qze97.
Open Scope N_scope.

(* Project just the members referenced by the block's storage directory.
   Prior transaction rows and discarded transaction inners need no frame. *)
Definition block_target {F}(s:state 64 F)bs v:=
exists tab nodes next (i:word 64),gas_cell s bs 32=panSem.Word tab /\
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 64 next /\
0<w2n i<w2n next /\node_link s nodes i 24 (n2w 20*n2w 8)%w /\node_link s nodes i 8 v.

Lemma choose_prior_rows (P:table_instance->Prop) (xs:list table_instance):
exists ys,forall q,List.In q ys <->List.In q xs /\P q.
Proof.
induction xs as[|r xs (ys & Y)].
- exists nil;intros q;cbn;tauto.
- destruct(classic(P r))as[Yes|No].
+ exists(r::ys);intros q;cbn;rewrite Y;split.
* intros[<-|[I Q]];auto.
* intros([E|I] & Q);auto.
+ exists ys;intros q;rewrite Y;cbn;split;[tauto|].
intros([<-|I] & Q);[contradiction|auto].
Qed.

Theorem prior_block_targets {F}(s:state 64 F)hp owns bs tx arr old others later:
top_state s hp owns bs tx arr old others ->
prior_block_inners s hp bs later old others ->
exists prior,prior_block_inners s hp bs later old prior /\
(forall q,List.In q prior ->List.In q others /\table_bytes q=32 /\
instance_ready s hp q /\block_target s bs (table_address q)) /\
(forall q,List.In q prior ->apart_from owns q /\apart_from(merge_gap bs arr)q) /\
(forall r q,List.In r prior ->List.In q prior ->table_address r<>table_address q ->apart_from(instance_segments r)q).
Proof.
intros (_ & _ & _ & _ & _ & _ & _ & _ & Group & _ & Gap & _) Prior.
destruct(choose_prior_rows (fun q=>table_bytes q=32 /\instance_ready s hp q /\
block_target s bs (table_address q)) others)as(prior & Pick).
exists prior;split.
- intros bw Slot;destruct(Prior bw Slot)as((nodes & next & Ns & Nx & Targets) & Links).
split;[|exact Links].
exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i v Index Tag Value.
destruct(Targets i v Index Tag Value)as((q & I & Addr & Width & Ready) & Low).
split;[|exact Low];exists q;split;[|auto].
apply Pick;refine(conj I(conj Width(conj Ready _))).
rewrite Addr;exists bw,nodes,next,i;auto 8.
- split;[intros q;apply Pick|split].
+ intros q I;apply Pick in I.
pose proof(in_or_app old others q(or_intror(proj1 I)))as J.
exact(conj(proj2(proj1 Group q J))(Gap q J)).
+ intros r q I J E;apply Pick in I;apply Pick in J.
exact(proj2 Group q r (in_or_app _ _ _(or_intror(proj1 J)))
(in_or_app _ _ _(or_intror(proj1 I)))(fun Eq=>E(eq_sym Eq))).
Qed.
End Qz3412.

Module Qz3413.
Import Base Classical.
Import words.
Import panSem.
Import Qz2c0f Qz3412 Qz1edc Qz10e4 Qzc08 Qzd4 Qz184.
Open Scope N_scope.

(* The directory in the first merge starts empty. Projecting the lower
   bound at a leaf avoids reserving the key workspace and the journal. *)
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
End Qz3413.

Module Qz3414.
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
Import Qz2c1f Qzd4 Qzc06 Qz1856 Qzeec Qzc08 Qzeb3 Qz11ab Qz1855 Qz11bd Qz4a Qz670 Qz158 Qz5 Qz3.
Open Scope N_scope.

(* Transport only the outer table and its resident 32-byte targets.
   Other tables in the old group need not be present in the new group. *)
Theorem prior_inners_frame {F}(s t:state 64 F)hp stop bs tx old others rows peers outer:
prior_block_inners s hp bs tx old others ->
gas_cell s bs 32=panSem.Word(table_address outer) ->
gas_cell t bs 32=gas_cell s bs 32 ->
List.In outer old ->instance_ready s hp outer ->
(forall r,List.In r rows ->table_address r=table_address outer ->r=outer) ->
w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
owns_kept(instance_segments outer)s t ->
(forall r,List.In r others ->table_bytes r=32 ->instance_ready s hp r ->
w2n(table_address r)<w2n tx ->List.In r peers /\owns_kept(instance_segments r)s t) ->
prior_block_inners t stop bs tx rows peers.
Proof.
intros Prior Slot Field I Ready Unique Grow Dom Byte Keep Carry bw Name.
rewrite Field,Slot in Name;injection Name as <-.
destruct(Prior _ Slot)as(Entries & Links).
split.
- refine(owned_terminal_mono t _ _ _ _ _
(owned_terminal_segment_frame s t hp outer _ _ Ready Entries Dom Keep)).
intros v ((q & J & Addr & Width & Good) & Low).
destruct(Carry q J Width Good ltac:(now rewrite Addr))as(Hit & Same).
split;[|exact Low].
exists q;refine(conj Hit(conj Addr(conj Width _))).
destruct Good as(Base & Key & Stride & Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(table_contents_frame s t hp stop _ _ _ (table_lanes q) _ Contents Grow Key eq_refl Dom Byte Same).
- intros r J Eq;rewrite (Unique r J Eq).
destruct(Links outer I eq_refl)as[Zero|(pos & next & live & tag & slots & root & P & Linked)].
+ left;unfold root_known_empty,gas_cell in *.
destruct Ready as(Base & Key & Stride & Contents).
destruct(table_contents_segments s hp _ _ _ _ Contents Base Stride (table_address outer) 88
(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
rewrite <-Zero;apply(Keep (table_address outer) 88);[left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ right;exists pos,next,live,tag,slots,root;split;[exact P|].
destruct Ready as(_ & Key & _ & _ & Al & _).
exact(linked_row_frame s t outer pos next live tag slots root Al Key Dom Byte Keep Linked).
Qed.
End Qz3414.

Module Qz3415.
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
Import Qz2c1f Qz3414 Qzd4 Qzc08 Qz1855 Qz177b Qze97 Qz2114 Qz2b33 Qz1466 Qz10e4 Qzed2 Qz11bd Qz3262 Qz2697 Qz2c1b Qz18 Qz1e Qz81 Qz2766 Qz129f Qz54 Qzc06 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Register the old block targets as peers after constructing the current
   transaction group with those same segments reserved. *)
Lemma history_restore_peers {F}(s:state 64 F)hp (owns:word 64->N->Prop) bs tx arr old others prior:
top_state s hp (fun b n=>owns b n \/storage_iterator_segments prior b n) bs tx arr old others ->
owns bs 80 ->owns tx 72 ->
(forall r,List.In r prior ->instance_ready s hp r /\apart_from owns r /\apart_from(merge_gap bs arr)r) ->
(forall r q,List.In r prior ->List.In q prior ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
exists peers,top_state s hp owns bs tx arr old peers /\
(forall r,List.In r others ->List.In r peers) /\
(forall r,List.In r prior ->table_bytes r=32 ->List.In r peers).
Proof.
intros (H & A & Max & Bs & Ts & Old & Fresh & Ready & Group & ND & Gap & Bounds & K & L & T & _) OB OT Good Pair.
destruct(merge_source_group s hp owns (old++others) prior Group ND
(fun r I _=>conj(fresh_instance_is_reusable s hp r (proj1(Good r I)))(proj1(proj2(Good r I)))) Pair)
as(xs & All & Unique & Sub & Cover).
exists(others++xs);split.
- unfold top_state;rewrite !app_assoc.
refine(conj H(conj A(conj Max(conj Bs(conj Ts(conj Old(conj _ (conj Ready(conj All(conj Unique _)))))))))).
+ intros spec I;destruct(Fresh spec I)as(q & J & Row).
exists q;split;[apply in_or_app;now left|exact Row].
+ split.
* intros r I;apply in_app_or in I as[J|J];[exact(Gap r J)|exact(proj2(proj2(Good r (proj1(Sub r J))))) ].
* exact(conj (fun b n O=>Bounds b n(or_introl O))(conj K(conj L(conj T(conj OB OT))))).
- split;[intros r I;apply in_or_app;now left|].
intros r I Width.
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl Width))))as(q & J & Eq & _).
assert(Same:q=r).
{ exact(reusable_address_unique s hp hp q r
(fresh_instance_is_reusable s hp q(proj1(Good q(proj1(Sub q J)))))
(fresh_instance_is_reusable s hp r(proj1(Good r I))) Eq). }
subst q;apply in_or_app;now right.
Qed.

Import Qz6a5 Qz2b3b Qz1855 Qz11bd Qz2c1b Qz3262.
Theorem history_merge_cache_frame {F}(initial s z:state 64 F)ret hp bs tx arr old others hp0 outer sources next:
let region:=merge_protected bs tx (scan_high_arrays (history_cut arr) next) in
mapped initial ->reached Qz1e.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
top_state s hp region bs tx arr old others ->
storage_iterator_directory s tx hp0 outer sources ->
(forall v,registered_storage_table sources v ->inner_member others v) ->
prior_block_inners s hp bs tx old others ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
transaction_fields_after_record s tx ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h rows peers R,
R (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (history_cut arr) next c k ->R c k) /\
owns_kept R s z /\state_frame w=state_frame z /\top_state w h R bs tx arr rows peers.
Proof.
intros region M At Top Directory Members Prior Floor Fields Run.
pose proof(Fields (Build_record_table 32 20 24 8) (table_address outer)
ltac:(cbn;tauto) (proj2(proj1(proj2 Directory))))as Bound.
destruct(history_merge_words initial s z ret hp region bs tx arr old others hp0 outer sources
M At Top Directory Members Prior Floor ltac:(lia) Run)as(Keep & w & h & rows & peers & Frame & Final).
exists w,h,rows,peers,region.
split;[right;left;split;reflexivity|split;[intros c k J;right;now right|]].
exact(conj Keep(conj Frame Final)).
Qed.

Theorem history_merge_prior_frame {F}(initial s z:state 64 F)ret hp bs tx arr old others hp0 outer sources next (prev:state 64 F) h0 previous prior br:
let region:=merge_protected bs tx (scan_high_arrays (history_cut arr) next) in
mapped initial ->reached Qz1e.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
top_state s hp (fun b n=>region b n \/storage_iterator_segments prior b n) bs tx arr old others ->
storage_iterator_directory s tx hp0 outer sources ->
(forall v,registered_storage_table sources v ->inner_member others v) ->
prior_block_inners prev h0 bs tx previous prior ->
gas_cell prev bs 32=panSem.Word(table_address br) ->gas_cell s bs 32=gas_cell prev bs 32 ->
List.In br previous ->instance_ready prev h0 br ->
(forall r,List.In r old ->table_address r=table_address br ->r=br) ->
w2n h0<=w2n hp ->memaddrs s=memaddrs prev ->be s=be prev ->
owns_kept(instance_segments br)prev s ->
(forall r,List.In r prior ->instance_ready prev h0 r /\owns_kept(instance_segments r)prev s /\
apart_from region r /\apart_from(merge_gap bs arr)r) ->
(forall r q,List.In r prior ->List.In q prior ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
transaction_fields_after_record s tx ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h rows peers R,
R (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (history_cut arr) next c k ->R c k) /\
owns_kept R s z /\state_frame w=state_frame z /\top_state w h R bs tx arr rows peers.
Proof.
intros region M At Top Directory Members Prior Slot Field I Ready Unique Grow Dom Byte Keep Carry Pair Floor Fields Run.
assert(Good:forall r,List.In r prior ->instance_ready s hp r /\apart_from region r /\apart_from(merge_gap bs arr)r).
{ intros r J;destruct(Carry r J)as((Base & Key & Stride & Contents) & Same & Rest).
split;[|exact Rest].
refine(conj Base(conj Key(conj Stride _))).
exact(table_contents_frame prev s h0 hp _ _ _ (table_lanes r) _ Contents Grow Key eq_refl Dom Byte Same). }
destruct(history_restore_peers s hp region bs tx arr old others prior Top
(or_introl(or_introl(conj eq_refl eq_refl)))(or_introl(or_intror(conj eq_refl eq_refl))) Good Pair)
as(peers & Final & New & Old).
refine(history_merge_cache_frame initial s z ret hp bs tx arr old peers hp0 outer sources next
M At Final Directory _ _ Floor Fields Run).
- intros v V;destruct(Members v V)as(q & J & E);exists q;exact(conj(New q J) E).
- refine(prior_inners_frame prev s h0 hp bs tx previous prior old peers br Prior Slot Field I Ready Unique Grow Dom Byte Keep _).
intros r J Width _ _;exact(conj(Old r J Width)(proj1(proj2(Carry r J)))).
Qed.
End Qz3415.

Module Qz3416.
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
Import Qz2c1f Qz3414 Qz3415 Qz3412 Qz2b35 Qz6a5 Qz670 Qzd4 Qzc08 Qz1855 Qz177b Qze97 Qz2114 Qz2b33 Qz1466 Qz10e4 Qzed2 Qz11bd Qz3262 Qz2697 Qz2c1b Qz18 Qz1e Qz81 Qz2766 Qz129f Qz54 Qzc06 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


(* The earlier merge protects the same prefix. Its table arrays also
   precede the newly allocated transaction, even if they grew earlier. *)
Theorem history_merge_from_return {F}(initial s z:state 64 F)ret bs tx arr hp0 outer sources next
(prev:state 64 F) h0 previous prior oldTx oldOwn:
let region:=merge_protected bs tx (scan_high_arrays (history_cut arr) next) in
mapped initial ->reached Qz1e.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
top_state prev h0 oldOwn bs oldTx arr previous prior ->
oldOwn (n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->
prior_block_inners prev h0 bs tx previous prior ->
gas_cell s bs 32=gas_cell prev bs 32 ->
memaddrs s=memaddrs prev ->be s=be prev ->
(forall br,List.In br previous ->gas_cell prev bs 32=panSem.Word(table_address br) ->
owns_kept(instance_segments br)prev s) ->
(forall q,List.In q prior ->table_bytes q=32 ->instance_ready prev h0 q ->
block_target prev bs (table_address q) ->
owns_kept(instance_segments q)prev s /\apart_from(scan_high_arrays (history_cut arr) next)q) ->
(forall targets,(forall q,List.In q targets ->List.In q prior /\table_bytes q=32 /\
instance_ready prev h0 q /\block_target prev bs (table_address q)) ->
exists hp old others,top_state s hp (fun b n=>region b n \/storage_iterator_segments targets b n) bs tx arr old others /\
(forall v,registered_storage_table sources v ->inner_member others v)) ->
storage_iterator_directory s tx hp0 outer sources ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
transaction_fields_after_record s tx ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h rows peers R,
R (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (history_cut arr) next c k ->R c k) /\
owns_kept R s z /\state_frame w=state_frame z /\top_state w h R bs tx arr rows peers.
Proof.
intros region M At Prev Prefix Limit Registry Field Dom Byte Outer Targets Group Directory Floor Fields Run.
destruct(prior_block_targets prev h0 oldOwn bs oldTx arr previous prior tx Prev Registry)
as(xs & Pr & Sub & Avoid & Pair).
destruct(Group xs Sub)as(hp & old & others & Top & Members).
pose proof Prev as(_ & _ & _ & _ & _ & Rows & _ & R & _ & _ & _ & _ & _ & _ & _ & OB & _).
destruct(source_forall2_left _ _ _ Rows (Build_record_table 32 20 24 32)
ltac:(cbn;tauto))as(br & I & (_ & Slot) & _).
change(gas_cell prev bs 32=panSem.Word(table_address br))in Slot.
pose proof(Outer br I Slot)as Keep.
pose proof Top as(_ & _ & _ & _ & _ & _ & _ & Fresh & _ & _ & _ & Bounds & _ & _ & _ & _ & OT).
destruct(Bounds tx 72 OT)as(_ & _ & End).
assert(Grow:w2n h0<=w2n hp)by lia.
refine(history_merge_prior_frame initial s z ret hp bs tx arr old others hp0 outer sources next prev h0 previous xs br
M At Top Directory Members Pr Slot Field I (R br I) _ Grow Dom Byte Keep _ Pair Floor Fields Run).
- intros r J Eq.
refine(reusable_address_unique s hp hp r br (fresh_instance_is_reusable s hp r(Fresh r J))
(fresh_instance_is_reusable s hp br _) Eq).
destruct(R br I)as(Base & Key & Stride & Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(table_contents_frame prev s h0 hp _ _ _ (table_lanes br) _ Contents Grow Key eq_refl Dom Byte Keep).
- intros q J;destruct(Sub q J)as(InQ & Width & Ready & Target).
destruct(Targets q InQ Width Ready Target)as(Same & High).
destruct(Avoid q J)as(Low & Gap).
refine(conj Ready(conj Same(conj _ Gap))).
intros b n c k [[(-> & ->)|(-> & ->)]|[(-> & ->)|Hi]] Seg.
+ exact(Low bs 80 c k OB Seg).
+ destruct Ready as(Base & Key & Stride & Contents).
destruct(table_contents_segments prev h0 _ _ _ _ Contents Base Stride c k Seg)as(_ & _ & Bound).
right;lia.
+ exact(Low _ _ c k Prefix Seg).
+ exact(High _ _ c k Hi Seg).
Qed.
End Qz3416.

Module Qz3417.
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
Import Qzd65 Qz26ec Qz6aa Qz8b7 Qz271a Qzd4 Qz3 Qz1edc Qzd62 Qz1665 Qz1466 Qz271d Qz2c1b Qz2b35 Qz177b Qzc0c Qzed2 Qz2c35 Qz1801 Qz16af Qz1783 Qze97 Qzf0d Qz5 Qz2ab1 Qzc08 Qz8f2 Qz17e7 Qz181a Qz2114 Qz1855 Qz1778 Qz159 Qz129f Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2c36.
Import Qz2c1f Qz3414 Qz3415 Qz3412 Qz2b35 Qz6a5 Qz670 Qzd4 Qzc08 Qz1855 Qz177b Qze97 Qz2114 Qz2b33 Qz1466 Qz10e4 Qzed2 Qz11bd Qz3262 Qz2697 Qz2c1b Qz18 Qz1e Qz81 Qz2766 Qz129f Qz54 Qzc06 Qz5 Qz3.
Import Qz3416 Qz1829.

(* A block row or cache segment either belonged to the old protected
   group or was allocated after its heap frontier. *)
Definition old_or_fresh (h:word 64) previous (oldOwn:word 64->N->Prop) b k:=
w2n h<=w2n b \/oldOwn b k \/exists r,List.In r previous /\instance_segments r b k.

Lemma old_or_fresh_apart {F}(prev:state 64 F)h oldOwn bs oldTx arr previous prior q:
top_state prev h oldOwn bs oldTx arr previous prior ->
List.In q prior ->instance_ready prev h q ->
apart_from(old_or_fresh h previous oldOwn)q.
Proof.
intros (_ & _ & _ & _ & _ & _ & _ & _ & Group & ND & _) J Ready b n c k [Late|[Own|(r & I & Seg)]] S.
- destruct Ready as(Base & Key & Stride & Contents).
destruct(table_contents_segments prev h _ _ _ _ Contents Base Stride c k S)as(_ & _ & End).
right;lia.
- exact(proj2(proj1 Group q(in_or_app _ _ _(or_intror J)))b n c k Own S).
- exact(proj2 Group q r (in_or_app _ _ _(or_intror J))(in_or_app _ _ _(or_introl I))
(fun Eq=>nodup_app_distinct previous prior r q ND I J(eq_sym Eq)) b n c k Seg S).
Qed.

Theorem history_registered_return {F}(initial start s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X next
(prev:state 64 F) h0 previous prior oldTx oldOwn:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
mapped initial ->reached Qz1e.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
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
storage_iterator_directory s tx hp0 outer sources ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
account_scan_workspace s bs tx buf arr msg owns X ->
history_stable_rows start s bs tx sources ->
builder_storage_peer_facts s bs bo buf(storage_iterator_segments sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
rows_at_base s bs arr ->transaction_fields_after_record s tx ->
storage_iterator_rows s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
runtime_tables_owning s bs tx msg fence first (scan_high_arrays (history_cut arr) next) ->
(forall r,List.In r sources ->table_bytes r=32 ->apart_from (scan_high_arrays (history_cut arr) next) r) ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h finalRows peers R,
R (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (history_cut arr) next c k ->R c k) /\
owns_kept R s z /\state_frame w=state_frame z /\top_state w h R bs tx arr finalRows peers.
Proof.
intros owns bytes M At Prev Prefix Limit Registry Field Dom Byte Outer Targets High Blocks Directory
Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep Run.
refine(history_merge_from_return initial s z ret bs tx arr hp0 outer sources next prev h0 previous prior oldTx oldOwn
M At Prev Prefix Limit Registry Field Dom Byte Outer _ _ Directory Floor Fields Run).
- intros q I W Ready Target;split;[exact(Targets q I W Ready Target)|].
exact(High q I Ready).
- intros targets Pick.
refine(history_registered_group start s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X
(scan_high_arrays (history_cut arr) next)(storage_iterator_segments targets)
Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep _ _).
+ intros b k(q & J & W & Seg).
destruct(Pick q J)as(_ & _ & (Base & Key & Stride & Contents) & _).
destruct(table_contents_segments prev h0 _ _ _ _ Contents Base Stride b k Seg)as(A & B & C);lia.
+ intros h old O D r I b k c l(q & J & W & Seg) S.
destruct(Pick q J)as(InQ & _ & Ready & _).
destruct(old_or_fresh_apart prev h0 oldOwn bs oldTx arr previous prior q Prev InQ Ready c l b k
(Blocks h old O D r I c l S) Seg)as[A|B];[now right|now left].
Qed.
End Qz3417.

Module Qz3418.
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
Import Qz6aa Qzd4 Qz2b35 Qzc0c Qz30be Qz2c35 Qz17e4 Qz5 Qz2ab1 Qzc08 Qz271e Qz6a5 Qz10e4.
Import Qz11bd Qz30c9 Qz30bf Qzed2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* A previous merge hands off all seven slots. Unchanged memory on
   its live tables suffices even when the heap has advanced. *)
Lemma saved_account_snapshot {F}(z sys:state 64 F)bs tx h rows:
List.Forall2(represents_block_row z bs)(block_rows++[account_index_table])rows ->
(forall r,List.In r rows ->instance_ready z h r) ->
(forall i,i<=72 ->gas_cell sys bs i=gas_cell z bs i) ->
(forall r,List.In r rows ->owns_kept(instance_segments r)z sys) ->
account_snapshot z sys bs tx.
Proof.
intros Rows Ready Slot Keep;split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slot;[exact Name|pose proof(block_row_offsets spec J);lia]|].
destruct(source_forall2_left _ _ _ Rows spec (in_or_app _ _ _(or_introl J)))
as(q & I & (_ & Field) & _).
rewrite Name in Field;injection Field as Addr.
assert(r=q).
{ symmetry;refine(unchanged_row_header_identity origin z hp h r q
(fresh_instance_is_reusable origin hp r R)
(fresh_instance_is_reusable z h q(Ready q I))(eq_sym Addr) _).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Keep q I b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(source_forall2_left _ _ _ Rows account_index_table ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Field) & _).
change(gas_cell z bs 72=panSem.Word(table_address q))in Field.
rewrite Slot,Field in Name by lia;injection Name as Addr.
assert(r=q).
{ refine(unchanged_row_header_identity z sys h hp q r
(fresh_instance_is_reusable z h q(Ready q I))
R (eq_sym Addr) _).
intros a C;exact(Keep q I _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exact(Prev h q (fresh_instance_is_reusable z h q(Ready q I)) Field b len Seg Early).
Qed.

Lemma account_snapshot_segments {F}(z t:state 64 F)bs tx h rows:
List.Forall2(represents_block_row z bs)(block_rows++[account_index_table])rows ->
(forall r,List.In r rows ->instance_ready z h r) ->
account_snapshot z t bs tx ->
forall hp old,List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready t hp r) ->forall r,List.In r old ->
forall b k,instance_segments r b k ->w2n b<w2n tx ->
exists r0,List.In r0 rows /\instance_segments r0 b k.
Proof.
intros Rows Ready (Snap & Mark) hp old Final End r I b k Seg Early.
destruct(forall2_in_right _ _ _ _ Final I)as(spec & J & (_ & Slot) & _).
destruct(source_forall2_left _ _ _ Rows spec J)as(q & Q & (_ & Name) & _).
apply in_app_or in J as[J|[<-|[]]].
- destruct(Snap spec J z h q (Ready q Q) Name (fun _ _ _ _ _=>eq_refl))as(Same & Keep).
rewrite Slot in Same;injection Same as E.
assert(r=q).
{ refine(unchanged_row_header_identity z t h hp q r(fresh_instance_is_reusable z h q(Ready q Q))
(fresh_instance_is_reusable t hp r(End r I)) E _).
intros a C;exact(Keep _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exists q;auto.
- refine(Mark (fun c len=>exists r0,List.In r0 rows /\instance_segments r0 c len)
_ hp r(fresh_instance_is_reusable t hp r(End r I))Slot b k Seg Early).
intros ht u U Bind c len Piece _.
change(gas_cell z bs 72=panSem.Word(table_address q))in Name.
rewrite Name in Bind;injection Bind as Addr.
assert(q=u)by exact(reusable_address_unique z h ht q u
(fresh_instance_is_reusable z h q(Ready q Q)) U Addr).
subst u;exists q;auto.
Qed.
End Qz3418.

Module Qz3419.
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

Import Qz1c09 Qz6aa Qz177b Qzc0c Qz3417 Qz2c25 Qz3418 Qz30c9 Qz5 Qzc08 Qzc06.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A prior inner is separate from the block rows even after read-mark
   relocation. A writer may use the snapshot at its own entry. *)
Definition target_clear (sys:S) bs tx arr q :=
(forall c len,instance_segments q c len ->
w2n bs+80<=w2n c /\24<=len /\w2n c+len<=w2n tx) /\
apart_from(merge_gap bs arr)q /\
(exists w prev,live_cache sys w prev /\apart_from(instance_segments prev)q) /\
(forall u,account_snapshot sys u bs tx ->
forall hp old,List.Forall2(represents_block_row u bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready u hp r) ->
forall r,List.In r old ->apart_from(instance_segments r)q).

Theorem saved_target_clear (z sys:S) h oldOwn bs oldTx arr previous prior tx w prev q:
top_state z h oldOwn bs oldTx arr previous prior ->
oldOwn (n2w 88:word 64)(w2n bs+80-88) ->
live_cache sys w prev ->(forall b k,upper_cache bs prev b k ->oldOwn b k) ->
w2n h<=w2n tx ->account_snapshot z sys bs tx ->
List.In q prior ->instance_ready z h q ->target_clear sys bs tx arr q.
Proof.
intros Top Prefix Live More End Seed I R.
pose proof Top as(_ & _ & _ & _ & _ & Rows & _ & Ready & _ & _ & Gap & _).
pose proof(old_or_fresh_apart z h oldOwn bs oldTx arr previous prior q Top I R)as Away.
assert(Span:forall c len,instance_segments q c len ->
w2n bs+80<=w2n c /\24<=len /\w2n c+len<=w2n tx).
{ intros c len Seg;destruct R as(Base & _ & Stride & Contents).
destruct(table_contents_segments z h _ _ _ _ Contents Base Stride c len Seg)as(Beg & Size & Fit).
destruct(Away _ _ c len (or_intror(or_introl Prefix)) Seg)as[A|B];
change(w2n(n2w 88:word 64))with 88 in *;lia. }
split;[exact Span|split;[exact(Gap q(in_or_app _ _ _(or_intror I)))|split]].
- exists w,prev;split;[exact Live|].
intros b k c len Piece Seg.
destruct(N.lt_ge_cases (w2n bs)(w2n b+k))as[High|Low].
+ exact(Away b k c len (or_intror(or_introl(More b k(conj Piece High)))) Seg).
+ left;pose proof(proj1(Span c len Seg));lia.
- intros u Step hp old O D r J b k c len Piece Seg.
apply(Away b k c len);[|exact Seg].
destruct(N.lt_ge_cases (w2n b)(w2n tx))as[Early|Late];[|left;lia].
right;right;exact(account_snapshot_segments z u bs tx h previous Rows Ready
(account_snapshot_trans z sys u bs tx Seed Step) hp old O D r J b k Piece Early).
Qed.
End Qz3419.

Module Qz341a.
Import Qz1684.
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
Import Qzd65 Qz1f0a Qz1c09 Qz20d6 Qz1833 Qz182f Qz184b Qz21ea Qz8b7 Qzd4 Qz46d Qz17c Qz18 Qz22f1 Qz306c Qz3068 Qz5 Qz670 Qzc08 Qz889 Qz159.
Import Qz322c Qz2769 Qz2766 Qz2114 Qz1321 Qz1569 Qz1bc Qz81 Qz54 Qz22e7 Qz1e6f Qz21ab Qze97.
Import Qz322d Qz3262 Qz2697.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Choose the protected segments before the account scan. Keep the
   actual iterator witnesses so that the later storage loop can use
   the same rows, without a second existential choice. *)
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
End Qz341a.

Module Qz341b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz273e Qz2697 Qz273f Qz17d3 Qz3221 Qz670 Qz159.
Open Scope N_scope.

(* Buffer allocation precedes the transaction. An inherited high array
   can be between those two allocations. Fresh arrays follow the packet. *)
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
End Qz341b.

Module Qz341c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz273e Qz2697 Qz273d Qz107e Qz8b7 Qz116d Qzd62 Qz271f Qz1819 Qz1801 Qz1783 Qzf0d Qz670 Qzc08 Qz159.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qz2bf5 Qz279e Qz26ec Qz17fc Qz2114 Qz2753 Qz170a Qz2756.

(* A history call can inherit arrays below its own message. Keep the
   physical message for the runtime group and use a separate cutoff
   for deciding which cache intervals require explicit ownership. *)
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
End Qz341c.

Module Qz341d.
Import Qz341b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz273e Qz2697 Qz273d Qz107e Qz8b7 Qz116d Qzd62 Qz271f Qz1819 Qz1801 Qz1783 Qzf0d Qz670 Qzc08 Qz159.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qz2bf7 Qz26ec Qz15c5 Qz17e4 Qz10e4 Qz17e7 Qz11bd Qz1812 Qze97 Qz2114.

Import Qz2c2c Qz341c Qz273f.

Import Qzed2.
(* A cache array below the transaction predates the storage loop.
   Use the initial header to identify its segment, even after growth. *)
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
End Qz341d.

Module Qz341e.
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
Import Qz1ef9 Qz2ab6 Qz1f30 Qz1750 Qzc62 Qzcb8 Qz1c5 Qz1c3 Qz1c2 Qzd4 Qz17c Qz1 Qz4ff Qz23 Qz31b Qz3b8 Qz18 Qz2ac Qz5d5 Qz362 Qz174f Qze1 Qz81 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Import extra.
Import Qz2ab7 Qz273e Qz1c09 Qz306c Qz10e4 Qzed2 Qz1f31.

(* The payload pointer belongs to the enclosing output initialization.
   A later system call can recover the same workspace through the globals. *)
Lemma history_world_floor input ctxt s0 k lower out pl p s ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->lower<=clock out ->has_word out(strlit "pl")pl ->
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
End Qz341e.

Module Qz341f.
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
Import Qz17e1 Qz17f9 Qz26fe Qz2ae2 Qz17e5 Qzd65 Qz2755 Qz1c3 Qz1049 Qz2ae1 Qz1051 Qz8b7 Qz1094 Qzd4 Qz3 Qz1 Qz450 Qzd62 Qz44f Qz4a Qz23 Qz170b Qz17e0 Qz1782 Qz1458 Qz1802 Qz1e3f Qz2753 Qz18 Qz107b Qz2756 Qz8e9 Qz17ec Qz2ac Qz5d5 Qzd5d Qz180f Qz2745 Qz274f ProtectedGlobal Qze1 Qz81 Qz8b8 Qz54 Qz30c2 Qz30c6 Qz30c5 Qz6f5 Qz177c Qz1801 Qz16af Qz1783 Qze3 Qz171c Qze97 Qz5 Qz180e Qzc08 Qz1e Qz8f2 Qz1803 Qz1778 Qz159 Qz2b1b.
Open Scope N_scope.
(* Keep the source rows and the storage-index reservation at the same
   intermediate state during account lookup and allocation. *)
Theorem window_miss_carry (reserve:word 64->N->Prop) input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret
(X:word 64->N->Prop) prefix (fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):
let Carry:=fun u=>source_carry b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
reached Qz1e.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x (function_body guestFn_idx_start_account) en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz341f.

Module Qz3420.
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
Import Qz2ad6 Qzd65 Qz1c3 Qz1051 Qz8b7 Qz1094 Qz10dd Qzd4 Qz3 Qz17c Qz1 Qzd62 Qz44f Qz23 Qz170b Qz178e Qz1782 Qz18 Qzdf7 Qz8e9 Qz17ec Qz5d5 Qze1 Qz81 Qz8b8 Qz54 Qz30c7 Qz1783 Qz64f Qze3 Qz5 Qz15b8 Qzc08 Qz1e Qz8f2 Qz17e7 Qz6a5 Qz140e Qz628 Qz5ff Qzd60 Qz8c5 Qz1189 Qz10d1 Qz1032 Qzf0.
Open Scope N_scope.
Local Abbreviation scan_loop:=(While outer_guard account_scan_body).
(* The same storage-index reservation holds at every loop head and
   at the exact transition to the storage scan. *)

Theorem window_loop (reserve:word 64->N->Prop) input ctxt s0 k out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words b u tx /\forall a,wanted a ->memory u a=memory b a in
let Inv2:=fun u=>Inv u /\Carry u in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached Qz1e.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock z ->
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
base_addr start=n2w sourceBase ->reached Qz1e.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock final ->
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
End Qz3420.

Module Qz3421.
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
Import Qz17e1 Qz15b7 Qzd65 Qzdef Qz1c3 Qz6aa Qz107e Qzd5a Qz1051 Qz8b7 Qz1094 Qz11e5 Qzd4 Qz3 Qz17c Qz17cc Qz17d3 Qz1 Qzd62 Qz44f Qz23 Qz170b Qz116c Qz18 Qzdf7 Qz1765 Qz2756 Qz8e9 Qz2ac Qz5d5 Qz673 Qz81 Qzed2 Qz30c2 Qz30c3 Qz30c7 Qz30c8 Qz6f5 Qz1801 Qz16af Qz1783 Qze3 Qze97 Qz1844 Qz5 Qz180e Qz15b8 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz1803 Qz6a5 Qz628 Qz5ff Qz159 Qzd60 Qz8c5 Qz10e4 Qz15ba Qz1189.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qz17c.entry_ok (builder_index_name true) vector_index_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
(* In a registered scan state the table at bs+72 is fresh-ready (a block row of the packet catalog). *)

(* The scan may replace the block read mark and the code mark.  Neither
   can be the outer storage table bound at tx+32. *)

Theorem window_scan_vector_message {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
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
reached Qz1e.entry_call start output_init out ->reached output_init out(function_body guestFn_get_code)u ->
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
reached Qz1e.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x(function_body guestFn_idx_start_account)u ->
FLOOKUP(globals u)builder_key=Some(ValWord buf) ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz3421.

Module Qz3422.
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
Import Qz15b7 Qzd65 Qz1c3 Qz107e Qz1051 Qz8b7 Qz1094 Qz2b0a Qz11e5 Qzd4 Qz3 Qz17c Qz2b05 Qz2b07 Qz1 Qz175f Qzd62 Qzd57 Qz44f Qz4a Qz23 Qz170b Qz1782 Qz116c Qz2ad4 Qz18 Qzdf7 Qz2756 Qz8e9 Qz2ac Qz5d5 Qz673 Qzd5d Qze1 Qz81 Qz54 Qz30c7 Qz177c Qz16af Qz1783 Qzd4f Qze3 Qz17e4 Qze97 Qzf0d Qz5 Qz15b8 Qz177d Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz1778 Qz628 Qz5ff Qz159 Qz10e4 Qz15ba Qz1189 Qz2b08 Qz2b15 Qz2b16.
Open Scope N_scope.
(* Step forms of the three account-scan callbacks: rows, the environment-gap words and the first 72 output bytes, relative to the caller. *)

Theorem window_ccode_rows_step (reserve:word 64->N->Prop) input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out account_scan_body x ->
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
rewrite(code_lookup_scan_word_x u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ltac:(unfold Qz175f.tx40_floor;lia)(bo+n2w off)%w ltac:(lia) ltac:(lia) ltac:(lia));reflexivity. }
intros y G Ly Ky.
assert(Y88:88<=w2n y)by(unfold contained_word in G;destruct Ord as(Ob & _);lia).
assert(YBuf:w2n y+24<=w2n buf)by(unfold contained_word in G;lia).
change(memory fin y=memory(state_frame caller)y).
rewrite(code_lookup_scan_word_x u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ltac:(unfold Qz175f.tx40_floor;lia) y Y88 YBuf Ky).
reflexivity.
Qed.

Theorem window_cv_rows_step (reserve:word 64->N->Prop)(start en b x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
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
reached Qz1e.entry_call start output_init out ->reached output_init out account_scan_body x ->
FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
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
End Qz3422.

Module Qz3423.
Import Qz30be.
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
Import Qz15b7 Qzd65 Qz2ab2 Qz1c3 Qz2b1f Qz2b23 Qz1051 Qz8b7 Qz1094 Qz11e5 Qz3 Qz2b1d Qzd62 Qz44f Qz2b0c Qz23 Qz1281 Qz170b Qz178e Qz1782 Qz2ad4 Qz18 Qzdf7 Qz1765 Qz2756 Qz8e9 Qz2ac Qz5d5 Qz81 Qz54 Qz341f Qz3420 Qz30c7 Qz3421 Qz30c9 Qz3422 Qz1783 Qze3 Qzf0d Qz15b8 Qz670 Qz1e Qz8f2 Qz17e7 Qz1803 Qz181a Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz26fa Qz2b1e Qz1032.
Open Scope N_scope.
(* The builder account handoff with S1-S3 carried to the storage-tail entry (P2). *)

(* The account scan keeps both the source tables and the transaction record
   at the same reached storage-tail entry. *)
(* A cache array inherited from an earlier system call can be below
   the current transaction. Carry any catalog-protected interval above
   the key buffer. Recover message order when the interval is the
   original message reservation. *)

Theorem window_handoff_interval (reserve:word 64->N->Prop) input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop) (slab:word 64)(len0:N)(sources:word 64->N->Prop):
let WarmAt:=fun u:state 64 HostMemory.HostMemory=>slab=fence ->w2n msg+176<=w2n fence+len0 ->message_warm_order u msg in
let Carry:=fun u=>source_carry b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached Qz1e.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock final ->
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
base_addr start=n2w sourceBase ->reached Qz1e.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock final ->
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
End Qz3423.

Module Qz3424.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz273e Qz2697 Qz273d Qz107e Qz8b7 Qz116d Qzd62 Qz271f Qz1819 Qz1801 Qz1783 Qzf0d Qz670 Qzc08 Qz159.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qz2bf5 Qz279e Qz26ec Qz17fc Qz2114 Qz2753 Qz170a Qz2756.

Import Qz341c Qz30c2.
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
End Qz3424.

Module Qz3425.
Import Qz8f2.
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
Import Qz1c3 Qz3 Qz44f Qz927 Qz8e9 Qz17ec Qz81 Qz11c8 Qz5 Qz1e Qzd65 Qzd5d Qz8b7 Qzd62 Qz178e Qz140e Qz670 Qz628 Qz159.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* Instantiate the low-word selector of the account and storage scans.
   The workspace bound follows from the same world pointer whose cache
   we carry. Track the block record in the same scan, before the key scratch area. *)
Definition history_cache_word (ws bs a:word 64):=
(w2n ws+24<=w2n a /\w2n a+8<=w2n bs) \/contained_word bs 72 a.

Theorem history_builder_words input ctxt s0 k out build ws bs pl rows n bo arr tx log buf
fence first packet stop nib (floor:N):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out builder_incorporation_call build ->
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
End Qz3425.

Module Qz3426.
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
Import Qz111f Qz107e Qz114a Qz118c Qzed2 Qz54 Qz1144 Qz5 Qz670 Qzc08 Qz159 Qz10e4.
Import Qz2c1c Qz2c26 Qz2bf8 Qz15b3 Qz2b15 Qz1783 Qz1180 Qz16ac Qz1c09 Qz16af Qz116d Qzc0d.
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
End Qz3426.

Module Qz3427.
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
Import Qz111f Qz1c09 Qz107e Qz114a Qz118c Qzed2 Qz54 Qz1144 Qz5 Qz670 Qzc08 Qz159 Qz10e4.
Import Qz2756 Qz2753 Qzd5a Qz1f0a Qz26ec Qz182f Qz21ab Qz2697 Qz3262 Qz22f1 Qz2c1c Qz1395 Qzf0d Qz11bd Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Include inherited arrays even when they lie below the current fence.
   For the account index use spatial separation at publication, since
   the current transaction's allocation order only covers new arrays. *)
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
End Qz3427.

Module Qz3428.
Import Base Classical.
Import words.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz13d0 Qz13d1 Qz1218 Qze78 Qz1094 Qz5ff Qz1010.
(* unique_marked_state with the separation check restricted to the root and its call closure. *)
Definition membc(f:mlstring)(l:list mlstring):=existsb(fun g=>bool_decide(g=f))l.
Lemma membc_in f l:membc f l=true ->In f l.
Proof. unfold membc;intros H;apply existsb_exists in H as(g & I & E);apply bool_decide_spec in E;subst;exact I. Qed.


Theorem unique_marked_closure mark outside(Closed:forallb(excluded_entry mark outside)(functions guestAst)=true){F} root(start:state 64 F)(C:list funname) p s t:
code start=guest_table ->
forallb(fun f=>membc f C)(Qz1218.callees root)=true ->forallb(fun g=>forallb(fun f=>membc f C)(Qz1218.callees(bodyof g)))C=true ->
forallb(separated mark outside)(subs root)=true ->forallb(fun g=>forallb(separated mark outside)(subs(bodyof g)))C=true ->
mark p=true ->reached root start p s ->reached root start p t ->s=t.
Proof.
intros Cst Cr Cc Sr Sc Mark A B.
assert(Croot:forall f,In f(Qz1218.callees root) ->In f C).
{ intros f I;rewrite forallb_forall in Cr;exact(membc_in _ _(Cr f I)). }
assert(Cclosed:forall g f,In g C ->In f(Qz1218.callees(bodyof g)) ->In f C).
{ intros g f Ig If;rewrite forallb_forall in Cc;pose proof(Cc g Ig)as H;rewrite forallb_forall in H;exact(membc_in _ _(H f If)). }
assert(All:forall a u,reached root start a u ->separated mark outside a=true).
{ intros a u V;destruct(reached_closure root start C Cst Croot Cclosed a u V)as[L|(g & Ig & Ia)].
- rewrite forallb_forall in Sr;exact(Sr a(Qz1218.lreach_sub _ _ _ _ L)).
- rewrite forallb_forall in Sc;pose proof(Sc g Ig)as H;rewrite forallb_forall in H;exact(H a Ia). }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Mark;reflexivity).
exact(proj2(focused_unique mark outside Closed _ _ _ _ (marked_focused mark outside Closed _ _ _ _ Cst All A Live) Mark Cst _ _ (marked_focused mark outside Closed _ _ _ _ Cst All B Live) Mark)).
Qed.
Definition outer_mark(p:prog 64):=match p with
|Dec k _ (panLang.Load One (Op asm.Add [Var Global g; Const c])) (Seq (Assign Local x _) _)=>
bool_decide(k=strlit "outer")&&bool_decide(g=strlit "ts")&&bool_decide(c=n2w 32)&&bool_decide(x=strlit "cap") |_=>false end.
Definition outside_incorp f:=negb(existsb(fun n=>bool_decide(f=n))(List.map strlit ["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block";"process_general_purpose_requests";"process_withdrawals";"process_transaction";"process_checked_system_transaction";"process_unchecked_system_transaction";"incorporate_tx_into_block";"update_builder_from_tx"])).
Definition incorporation_closure:=Eval vm_compute in call_closure 5000 [] (Qz1218.callees system_incorporate_call).
Example tail_unique_checks:
forallb(excluded_entry outer_mark outside_incorp)(functions guestAst)=true /\
forallb(fun f=>membc f incorporation_closure)(Qz1218.callees system_incorporate_call)=true /\
forallb(fun g=>forallb(fun f=>membc f incorporation_closure)(Qz1218.callees(bodyof g)))incorporation_closure=true /\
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

Import Qz876 Qz1c3d Qz32a.




(* Every htab_del caller reached in an incorporation passes through its (unique) builder storage tail. *)



Import Qz628 Qz1090 Qz62d Qze3 Qz54 Qz1.
(* The htab_del clause of output_merge_sites at one incorporation, from removal layouts at its storage tail. *)
End Qz3428.

Module Qz3429.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz2bf3 Qz2bf4 Qz111f Qz1801 Qz1783 Qz159 Qz116d Qz670 Qz114d Qz118b Qz16ac Qz1180.
Import Qzc08 Qzc06 Qz675.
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

(* Collect a separate catalog witness for each of the four table ranges.
   Only the ranges selected by the caller need a protection proof. *)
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
(join_scan_family _ _ (One (array_keys a)((cap+1)*Qzc08.table_stride item))
(join_scan_family _ _ (One (array_nodes a)((cap+1)*32)) (One (array_order a)((cap+1)*8))))) _).
intros p l R;destruct(Sub p l R)as[A|[A|[A|A]]];auto 6.
Qed.
End Joint.
End Qz3429.

Module Qz342a.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1321 Qz54 Qz159 Qz4f.
Open Scope N_scope.


Import Qzf0d Qz159.
Import Qz182e Qz1395 Qz1828.
Import Qz2756 Qz2bf5 Qz3429 Qz1801 Qz1783 Qz116d Qz26ec Qz8b7 Qzc08 Qz11bd Qz2753 Qzd65 Qzd62.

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
End Qz342a.

Module Qz342b.
Import Qz30c2.
Import Qz30c9.
Import Qz30be.
Import Qz341a.
Import Qz3229 Qz3226 Qz15bc.
Import Qz322a Qz2763 Qz1281 Qz15b8 Qz2b0c.
Import Qz341b Qz341d Qz1ef9 Qz17c.
Import Qz1 Qz670 Qz31b.
Import Qz341e Qz273e Qz21ab Qz1c7 Qz10ff.
Import HostMemory.
Import Qz55 Qz322d Qz2766 Qz1321 Qz1569 Qzc08.
Import Qz341c Qz2114.
Import Qz2c29 Qz3263 Qz3221 Qz54 Qz20f7 Qz16da.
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
Import Qzd65 Qz1c09 Qz26ec Qz2697 Qz1c3 Qz1051 Qz8b7 Qz1094 Qz116d Qz3 Qzd62 Qz44f Qz3423 Qz170b Qz30c7 Qz3424 Qzdf7 Qz1765 Qz2756 Qz8e9 Qz5d5 Qze1 Qz81 Qz11c8 Qzed2 Qz22f1 Qz3425 Qz3262 Qz2c1c Qz3426 Qz3427 Qz2c28 Qz306c Qz1783 Qze3 Qz5 Qz1e Qz8f2 Qz17e7 Qz11bd Qz181a Qz1778 Qz628 Qz5ff Qz159 Qz10e4 Qz3428.
Import Qz342a Qzf0d Qz1801.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Re-run the same deterministic account scan for each cache segment.
   Only the vector catalog needs a separate witness for each interval. *)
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
base_addr start=n2w sourceBase ->reached Qz1e.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock final ->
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
pose proof(Qz3426.history_scan_region b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns p k ws item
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
(reached_domain _ _ _ _ Site)(Qz10ff.reached_byte_order _ _ _ _ Site) _ _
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
End Qz342b.

Module Qz342c.
Import Qz2c0f.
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
Import Qzc09 Qz107e Qz1051 Qzd4 Qz3 Qz17c Qz1 Qz4a Qz197 Qz18 Qz177b Qz5d5 Qz81 Qz54 Qz2c1f Qz5 Qz670 Qzc08 Qz1e Qz11bd Qz2a7c Qz5fe Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2c25 Qz2c24 Qz21ab Qz1c09 Qz2697 Qz1f31.

Import Qz2c09 Qz2c05 Qz31f4 Qz2bf9 Qz1144.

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

(* Retain the prior merge witness and the exact exception to memory
   preservation. This lets a later scan recover all block slots. *)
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
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start system_mark_dec s ->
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
End Qz342c.

Module Qz342d.
Import Qz273f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz273e Qz2697 Qz107e Qz1052 Qz1 Qz18 Qz81 Qz171c Qzf0d Qz5 Qz670 Qzc08 Qz1e Qz178f Qz11bd Qz11c0 Qz159 Qzc06 Qz4f Qzc0d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Theorem scan_data_alloc_at {F}(initial s t:state 64 F)hp buf ret bs cut ix ws pl X item:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial (index_record_alloc true) s ->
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
End Qz342d.

Module Qz342e.
Import Qz116d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz1f0a Qz2736 Qz2724 Qz26f0 Qz272e Qz1f31 Qz107e Qz8b7 Qz1b0b Qzd62 Qz1819 Qz1783 Qz1659 Qz182e Qzf0d Qz670 Qzc08 Qz181a Qz11c0 Qz159 Qzc06.
Open Scope N_scope.
Import alignment.

Import Qz2737 Qz2697 Qz341c Qz341b Qz273e Qz273d Qzed2 Qz2114.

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
End Qz342e.

Module Qz342f.
Import Qz342e Qz341c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz273e Qz2697 Qz273d Qz107e Qz8b7 Qz116d Qzd62 Qz271f Qz1819 Qz1801 Qz1783 Qzf0d Qz670 Qzc08 Qz159.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qz2bf5 Qz279e Qz26ec Qz17fc Qz2114 Qz2753 Qz170a Qz2756.

Import Qz272e Qzed2 Qz10e4.

(* The loop proof already recovers the registry after the index call.
   Join it with the independently transported reservation. *)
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
End Qz342f.

Module Qz3430.
Import Qz11bd.
Import Qz342e Qz272f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz272e Qz272b Qz6aa Qz272a Qz1787 Qz8b7 Qzd4 Qz3 Qz17c Qz1 Qzd62 Qz4a Qz1458 Qz18 Qzd5d Qz670 Qzc08 Qzf79 Qz11be Qz6a5 Qz159 Qzc06.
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
End Qz3430.

Module Qz3431.
Import Qz11bd Qz272e.
Import Qz342e Qz3430.
Import Qz159.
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
Import Qzd65 Qz1c09 Qz2727 Qz8b7 Qz3 Qz17c Qz1 Qzd62 Qz2704 Qz18 Qz107b Qz2ac Qz1067 Qz81 Qz54 Qz177c Qz16af Qz670 Qz1010 Qz889 Qz1f26 Qzc0d.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Parameters.


Import Qz2728 Qz2729 Qz1049 Qz1051 Qzd5d Qz4a ProtectedGlobal Qz17de.

Import Qz272c Qz272d Qz2723 Qz8d5 Qzd60 Qz6aa Qzd4 Qzc08.
Import Qz272f Qz272e Qz2730 Qz1052 Qz1659 Qzf0d.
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
End Qz3431.

Module Qz3432.
Import Qz11bd Qz3431.
Import Qz342e Qz3430.
Import Qz159.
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
Import Qzd65 Qz1c09 Qz2727 Qz8b7 Qz3 Qz17c Qz1 Qzd62 Qz2704 Qz18 Qz107b Qz2ac Qz1067 Qz81 Qz54 Qz177c Qz16af Qz670 Qz1010 Qz889 Qz1f26 Qzc0d.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Parameters.


Import Qz2728 Qz2729 Qz1049 Qz1051 Qzd5d Qz4a ProtectedGlobal Qz17de.

Import Qz272c Qz272d Qz2723 Qz8d5 Qzd60 Qz6aa Qzd4 Qzc08.
Import Qz272f Qz272e Qz2730 Qz1052 Qz1659 Qzf0d.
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
End Qz3432.

Module Qz3433.
Import Qz342e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz2722 Qz1f31 Qz107e Qz8b7 Qz1180 Qz116d Qz114a Qzd62 Qzed2 Qz1783 Qz1659 Qz1395 Qze99 Qz670 Qzc08 Qz11bd Qz11c0 Qz159 Qz10e4.
Open Scope N_scope.
Import alignment.

Import Qz272e Qz2c46 Qz171c.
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
End Qz3433.

Module Qz3434.
Import Qz2697.
Import Qz1783.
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
Import Qz1c13 Qz1f31 Qz6aa Qz107e Qz8b7 Qzd4 Qz271f Qzed2 Qz1620 Qz1395 Qz1055 Qz1844 Qz670 Qzc08 Qz8f2 Qz26f1 Qz26fc Qz6a5.
Import Qz342e Qz341c Qz342f Qz341d Qz341b Qz159 Qzf0d.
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
Import Qzd65 Qz273e Qz27a2 Qz2725 Qz273d Qz273a Qz2737 Qz2738 Qz1051 Qz8b7 Qz271a Qz3 Qz17d3 Qz1 Qzd62 Qz44f Qz271d Qz1819 Qz2704 Qzdf7 Qz5d5 Qz81 Qzed2 Qz5 Qz1e Qz17e7 Qz181a Qz2114 Qz10e4 Qz1631 Qzc0d.
Import Qz3433 Qz26f0 Qz2722.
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
End Qz3434.

Module Qz3435.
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
Import Qz111f Qzd65 Qz2732 Qz2733 Qz273e Qz2721 Qz2697 Qz2724 Qz273f Qz2c43 Qz2722 Qz279f Qz27a0 Qz27a2 Qz27a3 Qz279e Qz2725 Qz2735 Qz2723 Qz27a1 Qz273d Qz273a Qz2bf7 Qz2734 Qz272e Qz2c4b Qz2737 Qz2c49 Qz2c48 Qz2731 Qz2c4a Qz272f Qz2bf2 Qz2738 Qz6aa Qz107e Qz1052 Qzd5a Qz1051 Qz8b7 Qz271a Qz1094 Qzd4 Qz3 Qz17c Qz17d3 Qz1 Qz270a Qz114a Qz450 Qzd62 Qz44f Qz23 Qz271d Qz271f Qz1819 Qz2704 Qz6ad Qze2e Qz18 Qz1076 Qzdf7 Qz8e9 Qz2ac Qz5d5 Qzad2 Qz1067 Qz81 Qz8b8 Qz11c8 Qz54 Qzed2 Qz342d Qz341b Qz342f Qz3432 Qz342e Qz3430 Qz341d Qz341c Qz1785 Qz16af Qz1783 Qz1055 Qze3 Qz171c Qz15c5 Qze99 Qze97 Qz1844 Qzf0d Qz5 Qz670 Qzc08 Qz1e Qz889 Qz8f2 Qz17e7 Qz1f29 Qz11d0 Qz11d2 Qz11bd Qz181a Qz11c0 Qz2114 Qz1077 Qz140e Qz159 Qzc06 Qzebc Qz10e4 Qz1631 Qz4f Qzc0d.
Import Qz3434 Qz3431 Qz3433 Qz273b.
Open Scope N_scope.
Import alignment.
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Local Opaque guest_table guestAst evaluate.
Theorem scan_inputs_at_cut (cut:word 64) input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz3435.

Module Qz3436.
Import Qz342e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz2722 Qz1f31 Qz107e Qz8b7 Qz1180 Qz116d Qz114a Qzd62 Qzed2 Qz1783 Qz1659 Qz1395 Qze99 Qz670 Qzc08 Qz11bd Qz11c0 Qz159 Qz10e4.
Open Scope N_scope.
Import alignment.

Import Qz272e Qz2c46 Qz171c.
Import Qz3433.

Definition watched_pieces (cut:word 64) st item (extra:word 64->N->Prop) p k :=
reserved_pieces cut st item p k \/extra p k.

(* Extra intervals are old block inners. They are read-only even when
   the cache or the storage index moves to a fresh allocation. *)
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
End Qz3436.

Module Qz3437.
Import Qz3436.
Import Qz342e Qz3433.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz273e Qz2697 Qz273d Qz107e Qz8b7 Qz116d Qzd62 Qz271f Qz1819 Qz1801 Qz1783 Qzf0d Qz670 Qzc08 Qz159.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qz2bf5 Qz279e Qz26ec Qz17fc Qz2114 Qz2753 Qz170a Qz2756.

Import Qz2c44 Qz2c45 Qz17a6 Qz114a Qz272e Qz11bd Qz171c Qz4f Qz18 Qz168a Qzc06 Qz10e4 Qzed2.
Import list.

Import Qz2c46 Qz2c47 Qz1689 Qz1052 Qz2ac Qz1 Qze3 Qzd5a Qz1e Qz81 Qz17c Qz1790 Qz17d3 Qzc0d.
Import SourceSemantics.
Open Scope N_scope.

Theorem watched_allocation {F}(cut:word 64)(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet
(stop:word 64) h ws st item ret extra:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial (index_record_alloc true) s ->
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
-- intros key In;pose proof Qz1790.storage_allocation_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (_,s)(proj1 Ms)AtKey _ _ Run).
-- intros p k [[Seg|J]|J];[|left;left;now right|left;now right].
destruct(Origin p k Seg)as[S|S];[left;left;now left|now right].
Qed.
End Qz3437.

Module Qz3438.
Import Qz3436.
Import Qz342e Qz3433.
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
Import Qzd65 Qz2732 Qz107e Qz1052 Qz8b7 Qz2f2 Qz3 Qz17c Qz450 Qzd62 Qz44f Qz23 Qz455 Qz18 Qz8e9 Qz2ac Qz5d5 Qz1067 Qz31e Qz81 Qz54 Qzc54 Qze3 Qz670 Qzc08 Qz1e Qz1073 Qz1ef6 Qz1077 Qz159 Qz4f.
Open Scope N_scope.

Import Qz1f29 Qz11c8 Qz11be Qz26ef Qz273e Qz2697 Qz20f6 Qz17d3 Qzc06 Qz1f31 Qzc0d.

Import Qz2c47 Qz2c46 Qz272e Qz273f Qz27a1 Qz2733 Qz11bd.

Theorem watched_miss (cut:word 64) input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret ws item X st extra:
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
* intros key In;pose proof ProofBatch0105.Qz2733.storage_witness_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|cbn in In|-*;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (_,s)(proj1 Ms)AtKey _ _ Run).
* intros p l [[J|J]|J];[left;left;now left| |left;now right].
destruct(Origin p l J)as[Old|(Q & W & From & To)];[left;left;now right|].
right;exact(conj Q(conj W(conj(From hp H)(To top P)))).
Qed.
End Qz3438.

Module Qz3439.
Import Qz3437 Qz3438 Qz3436 Qz11bd.
Import Qz3432 Qz3430 Qz342e Qz342d Qz2697.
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
Import Qz273e Qz273f Qz279f Qz27a0 Qz27a1 Qz272e Qz2731 Qz272f Qz1051 Qz3 Qz17c Qz17d3 Qz1 Qz450 Qz44f Qz23 Qz2704 Qze2e Qz18 Qz2ac Qz5d5 Qz1067 Qz81 Qz8b8 Qz11c8 Qz54 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz889 Qz11d0 Qz11c0 Qz159 Qz1631 Qzc0d.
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
Import Qz2bf2 Qz2c43 Qz2c48 Qz2c49.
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
reached Qz1e.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
Name' Size (Qz11c0.ready_frame mid u top st Exit Live') Floor Gap' Ev)as(Final & G).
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
End Qz3439.

Module Qz343a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz2bf3 Qz2bf4 Qz111f Qz1801 Qz1783 Qz159 Qz116d Qz670 Qz114d Qz118b Qz16ac Qz1180.
Open Scope N_scope.

(* Independent protections can use different directory witnesses.
   Intersect the live records and join the protected intervals. *)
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
End Qz343a.

Module Qz343b.
Import Qz342e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz2722 Qz1f31 Qz107e Qz8b7 Qz1180 Qz116d Qz114a Qzd62 Qzed2 Qz1783 Qz1659 Qz1395 Qze99 Qz670 Qzc08 Qz11bd Qz11c0 Qz159 Qz10e4.
Open Scope N_scope.
Import alignment.

Import Qz272e Qz2c46 Qz171c.
Import Qz3433.

Import Qz343a Qz3436 Qz26ec Qz1b0b Qzf0d.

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
End Qz343b.

Module Qz343c.
Import Qz342e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz2722 Qz1f31 Qz107e Qz8b7 Qz1180 Qz116d Qz114a Qzd62 Qzed2 Qz1783 Qz1659 Qz1395 Qze99 Qz670 Qzc08 Qz11bd Qz11c0 Qz159 Qz10e4.
Open Scope N_scope.
Import alignment.

Import Qz272e Qz2c46 Qz171c.
Import Qz3433.

Import Qz343a Qz3436 Qz26ec Qz1b0b Qzf0d.

Import Qz343b.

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
End Qz343c.

Module Qz343d.
Import Qz342e Qz341c Qz3439 Qz343b Qz343c Qz11bd Qz342f Qz341d Qz341b Qz159 Qzf0d.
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
Import Qzd65 Qz273e Qz27a2 Qz2725 Qz273d Qz273a Qz2737 Qz2738 Qz1051 Qz8b7 Qz271a Qz3 Qz17d3 Qz1 Qzd62 Qz44f Qz271d Qz1819 Qz2704 Qzdf7 Qz5d5 Qz81 Qzed2 Qz5 Qz1e Qz17e7 Qz181a Qz2114 Qz10e4 Qz1631 Qzc0d.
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
Import Qz2c4a Qz2c4b Qz27a3 Qz272e Qz279e Qz2697 Qz273f Qz2bf7.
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
reached Qz1e.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz343d.

Module Qz343e.
Import Qz2bf5 Qz343d Qz343b Qz341d.
Import Qz341b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz273e Qz2697 Qz273d Qz107e Qz8b7 Qz116d Qzd62 Qz271f Qz1819 Qz1801 Qz1783 Qzf0d Qz670 Qzc08 Qz159.
Open Scope N_scope.
Import alignment.

Import Parameters.

Import Qz2bf7 Qz26ec Qz15c5 Qz17e4 Qz10e4 Qz17e7 Qz11bd Qz1812 Qze97 Qz2114.




(* A cache array below the transaction predates the storage loop.
   Use the initial header to identify its segment, even after growth. *)
Import Qz2c2c Qz341c Qz273f Qzed2.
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
End Qz343e.

Module Qz343f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1398 Qz3ba Qz3b8 Qz1da Qz382 Qz4a2 Qz8b7 Qzddd Qzd66 Qzd62 Qzd65 Qz118e Qz107e Qzd4 Qz1 Qz54 Qz2ac Qz4a Qz18 Qz1e Qze1 Qz81.
Open Scope N_scope.


Import Qz15c1 Qz15bc Qz1394 Qzf0d Qz118d Qz159.
Import Qze99 Qz1144 Qz15be Qze97 Qzc08 Qz15c2 Qz107e.
Import Qz16af Qz16ac Qz1136 Qz15c3.
Import Qz177c Qz1783 Qz116d.

(* registered_scan_tables_frame carrying a family of protected segments on the identical catalog witness. *)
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

Import Qz343e Qz343d Qz343b.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qzd65 Qz273e Qz2697 Qz279e Qz2bf7 Qz2c2c Qz107e Qzd5a Qz8b7 Qz1144 Qz116d Qz118d Qz1136 Qz16ac Qzd4 Qz1 Qz11b7 Qzd62 Qz4a Qz15bc Qz271f Qz1819 Qz3b8 Qz18 Qz4a2 Qz3ba Qz1da Qz382 Qz2ac Qz11b3 Qze1 Qz81 Qz54 Qz15c3 Qz15be Qz1801 Qz16af Qz1783 Qz17b5 Qzd66 Qz15c1 Qze99 Qze97 Qzf0d Qz1394 Qzc08 Qz1e Qz17e7 Qz11bd Qz16da Qz159 Qzddd Qz17ff Qz118e Qz15c2 Qz1398.
Import Qz341d Qz2c2a.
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
End Qz343f.

Module Qz3440.
Import Qz343f Qz343d.
Import Qz30bf.
(* The history call can inherit arrays below its own message. Keep the
   actual message as the runtime owner throughout the storage loop. *)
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

Import Qzd65 Qz27a4 Qz273a Qz2c2b Qz6aa Qz107e Qz1051 Qz2aec Qz8b7 Qz6fe Qz11b9 Qz271a Qz1094 Qzd4 Qz3 Qz17c Qz17d3 Qz1 Qz450 Qzd62 Qz44f Qz4a Qz2b0c Qz23 Qz1281 Qz170b Qz178e Qz1782 Qz1458 Qz2af7 Qz2aed Qz2af8 Qz271d Qz271f Qz2af9 Qz1819 Qz2704 Qz18 Qz1765 Qzc0c Qz2b0e Qz5d5 Qz673 Qzd5d Qze1 Qz81 Qz8b8 Qz54 Qzed2 Qz343f Qz341d Qz1620 Qz1783 Qz1395 Qz1055 Qz64f Qz11d9 Qze3 Qze97 Qz5 Qz670 Qzc08 Qz1e Qz2c35 Qz8f2 Qz17e7 Qz2aff Qz11ba Qz11d2 Qz11bd Qz181a Qz271e Qz11c0 Qz2afa Qz2765 Qz2afc Qz2766 Qz2114 Qz2afb Qz2763 Qz2afd Qz2c31 Qz1093 Qz2c2f Qz2b11 Qz13ac Qz1778 Qz159 Qz10e4.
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
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial storage_outer_tail scan ->Inv scan ->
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
intros a Arg;unfold lookup_code in Look;destruct Qz11d2.storage_index_caller_checked as(_ & _ & _ & _ & _ & Decl).
rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(inner_storage_index_caller_address initial inner s a (proj1 M) InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as <-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct Qz11ba.add_decl as(ps & sh & Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(add_entry_caller initial scan s(proj1 M)Root R)as(caller & key & slot & idx & nv & _ & _ & _ & A & K & I & V & Shape & _).
pose proof(Keys inner x s X key slot Inner (Frames _ inner(eq_sym(Id inner))StartInner) Item (Frames _ x(eq_sym(Id x))InvX) InItem Live Ts Extra Work A K)as Qs.
pose proof(inner_add_entry_caller_address initial inner s key (proj1 M) InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as <-.
rename selected into key;destruct CurrentKey as(outer & SlotField & Indexed).
pose proof(indexed_storage_workspace_query s bs tx buf arr msg fence first owns X key outer (proj1(proj1 Ts)) Work SlotField Indexed)as Q.
assert(O:exists outer,gas_cell s tx 32=Word outer /\indexed_row_key s outer key)by(exists outer;auto).
destruct(indexed_storage_workspace_add initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(reached_trans _ _ _ _ _ _ Root R) Ts Sep Work Order A K I V Shape Q Qs O E)as((Post & Stable) & Wt & (Desc & Words) & Outer & Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct ProofBatch0112.Qz2af7.storage_add_keeps_true_index as(Checked & AtTrue).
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
destruct ProofBatch0112.Qz2af8.storage_remove_keeps_true_index as(Checked & AtTrue).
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
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial storage_outer_tail scan ->Inv scan ->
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

(* The directory-iterator storage tail carrying S1-S3 next to the iterator rows and peer facts. *)

(* The initialized storage tail carrying also the transaction record keep. *)
Theorem initialized_cut_tail (cut:word 64) input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (wanted:word 64->Prop) lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys storage_outer_tail scan ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz3440.

Module Qz3441.
Import Qz343b Qz26ec Qz11bd Qzc08.
Import Qz30bf.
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

Import Qzd65 Qz273a Qz273b Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz17c Qzd62 Qz44f Qz2b0c Qz23 Qz1281 Qz170b Qz178e Qz1819 Qz18 Qzdf7 Qz1765 Qz5d5 Qze1 Qz81 Qz3435 Qz343d Qz3440 Qz341d Qze3 Qz5 Qz670 Qz1e Qz2c35 Qz889 Qz8f2 Qz17e7 Qz11d2 Qz2766 Qz2114 Qz2763 Qz140e Qz1631.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Theorem storage_loop_watched (cut:word 64) input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys storage_outer_tail scan ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys storage_outer_tail scan ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz3441.

Module Qz3442.
Import Qz30bf.
Import Qz54.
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

Import Qzd65 Qz273a Qz273b Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz17c Qzd62 Qz44f Qz2b0c Qz23 Qz1281 Qz170b Qz178e Qz1819 Qz18 Qzdf7 Qz1765 Qz5d5 Qze1 Qz81 Qz3435 Qz3440 Qz341d Qze3 Qz5 Qz670 Qz1e Qz2c35 Qz889 Qz8f2 Qz17e7 Qz11d2 Qz2766 Qz2114 Qz2763 Qz140e Qz1631.
Import Qz3441 Qz3262 Qz341b Qz273e Qz273f Qz1f31.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Return the actual post-lookup instance. The base used by the merge
   callback covers all payload cells above byte 88. *)
Theorem history_storage_loop input ctxt s0 k sys scan last final ws baseline(bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys storage_outer_tail scan ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz3442.

Module Qz3443.
Import Qz30bf.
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

Import Qzd65 Qz273e Qz27a4 Qz273a Qz1051 Qz8b7 Qz2b32 Qz271a Qz1094 Qz3 Qzd62 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qzdf7 Qz1765 Qz5d5 Qz81 Qz54 Qz3262 Qz2c35 Qz3442 Qz341d Qzf0d Qz5 Qz670 Qz1e Qz8f2 Qz17e7 Qz2766 Qz2114 Qz2763 Qz140e Qz1631.
Import Qz30c2 Qz30c7 Qz17fc Qz6aa Qzd60 Qzed2 Qzc08 Qzd4 Qz6a5 Qze97 Qz1 Qz159.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The inherited index can be above the key buffer. Every segment
   is below tx, while the source rows start at or beyond fence. *)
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

(* At the storage loop the account scan has finished. Use that exact state
   as the baseline for the descriptor and early output words. *)
Theorem history_storage_from_accounts input ctxt s0 k sys scan last final ws (bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys storage_outer_tail scan ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz3443.

Module Qz3444.
Import Qz30c9.
Import Qz30bf.
Import Qz30be.
Import Qz2697.
Import Qzd4 Qz4a Qz670.
Import Qz341a.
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
Import Qzd65 Qz1ef9 Qz1c09 Qz273e Qz2697 Qz1c3 Qz1051 Qz8b7 Qz1094 Qz3 Qz17c Qz1 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz30c7 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qze1 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz342b Qz3221 Qz3226 Qz3262 Qz322d Qz3229 Qz2c35 Qz3443 Qz322a Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz181a Qz2766 Qz2114 Qz140e Qz1778 Qz628 Qz5ff Qz159 Qz1631 Qz170a.
Import Qz10d1 Qz1819 Qz271a.
Import Qz2763 Qz341d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The account and storage loops share the same reached state and the
   very same directory witnesses. No empty-directory hypothesis. *)
Theorem history_builder_storage input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state (scan_high_arrays (history_cut arr) item) u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached Qz1e.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock final ->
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
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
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
End Qz3444.

Module Qz3445.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzd65 Qz8b7 Qzd62 Qz1569 Qz15bc Qz1321 Qz1765 Qz2756 Qz275a Qz139d Qz54 Qz3226 Qz3228 Qzf0d Qzc08 Qz2114 Qz16da Qz159 Qz2b2c Qz170a.
Open Scope N_scope.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3229 Qz341a Qz3221 Qz3262 Qz306c Qz1c09 Qz670 Qz10e4.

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
End Qz3445.

Module Qz3446.
Import Qz670 Qz11b3 Qz17e7.
Import Qz1684.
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
Import Qz341a Qz2c1c Qz3226 Qz1c09 Qz306c Qz1149 Qz118c Qz114a Qz11b8 Qz17a8 Qz17a3 Qz11b7 Qz11b4 Qzc08 Qz159 Qz81 Qz54.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The two parts of the seed use different facts. Cache arrays are
   separated by the read layout. Inner storage tables start above the
   packet, beyond the directory's read ceiling. *)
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
End Qz3446.

Module Qz3447.
Import Qz670 Qz11b3 Qz17e7.
Import Qz1684.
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
Import Qz341a Qz2c1c Qz3226 Qz1c09 Qz306c Qz1149 Qz118c Qz114a Qz11b8 Qz17a8 Qz17a3 Qz11b7 Qz11b4 Qzc08 Qz159 Qz81 Qz54.
Import Qz3445 Qz3446 Qz3229 Qz3221 Qz1801 Qz1783 Qz17ff Qz17a4 Qz107e Qz180e Qz1812 Qz6f5.
Import Qz30c2 Qz30c7 Qz3262 Qz2697 Qz2b57 Qz129f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The private lists and slot tables are the only builder objects whose
   separation is not supplied by the history read and cache bounds. *)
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
End Qz3447.

Module Qz3448.
Import Base.
Import words.
Import panSem.
Import Qz17fc Qz1807 Qz6f5 Qzf0d Qzd4 Qzc08 Qzd60 Qzed2 Qz10e4 Qzd5d Qz6a5 Qz8c5 Qz8f2 Qzc0c Qz670 Qz159 Qz184 Qz6aa Qz129f Qz1812 Qz1801 Qz17fb Qz17d6 Qz180d Qz1783.
Open Scope N_scope.

Import finite_map.
Import Qze97 Qz30c2 Qz181a Qz180e Qz107e Qz1803 Qzc06 Qz1edc Qz1806.

(* At entry the block read-mark table belongs to the protected group.
   Project its separation and that of the key buffer together. *)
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

(* Recover the upper bound from the earlier heap. Newly allocated cache
   arrays cannot overlap it, so only inherited arrays require evidence. *)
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
End Qz3448.

Module Qz3449.
Import Qz670 Qz11b3 Qz17e7.
Import Qz1684.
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
Import Qz341a Qz2c1c Qz3226 Qz1c09 Qz306c Qz1149 Qz118c Qz114a Qz11b8 Qz17a8 Qz17a3 Qz11b7 Qz11b4 Qzc08 Qz159 Qz81 Qz54.
Import Qz3445 Qz3446 Qz3229 Qz3221 Qz1801 Qz1783 Qz17ff Qz17a4 Qz107e Qz180e Qz1812 Qz6f5.
Import Qz30c2 Qz30c7 Qz3262 Qz2697 Qz2b57 Qz129f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3447 Qz3448 Qz181a Qz1803 Qzc06 Qz180d Qz2114 Qz10e4.

(* The inherited builder data are below the new transaction. Only the
   old cache matters here. Its relocations are handled by publication. *)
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
End Qz3449.

Module Qz344a.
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
Import Qz273e Qz11b3 Qz3449 Qz306c Qz670 Qzc08.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

(* At the preceding storage scan the low cache lies inside the protected
   prefix. Higher cache segments are individually reserved in X. *)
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
End Qz344a.

Module Qz344b.
Import Qz342b.
Import Qz30c9.
Import Qz30bf.
Import Qz30be.
Import Qz2697.
Import Qzd4 Qz4a Qz670.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Open Scope N_scope.

(* Instantiate the account scan after publication, choosing its reserve
   from the published iterator. The registry includes the new packet. *)
Local Opaque guest_table guestAst evaluate.
Theorem history_builder_from_publication input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state (scan_high_arrays (history_cut arr) item) u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached Qz1e.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock final ->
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
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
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
End Qz344b.

Module Qz344c.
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
Import Qzd65 Qz26ec Qz6aa Qz8b7 Qz271a Qzd4 Qz3 Qz1edc Qzd62 Qz1665 Qz1466 Qz271d Qz2c1b Qz2b35 Qz177b Qzc0c Qzed2 Qz2c35 Qz1801 Qz16af Qz1783 Qze97 Qzf0d Qz5 Qz2ab1 Qzc08 Qz8f2 Qz17e7 Qz181a Qz2114 Qz1855 Qz1778 Qz159 Qz129f Qz10e4.
Open Scope N_scope.
Import Qz2c1f Qz3414 Qz3415 Qz3412 Qz2b35 Qz6a5 Qz670 Qzd4 Qzc08 Qz1855 Qz177b Qze97 Qz2114 Qz2b33 Qz1466 Qz10e4 Qzed2 Qz11bd Qz3262 Qz2697 Qz2c1b Qz18 Qz1e Qz81 Qz2766 Qz129f Qz54 Qzc06 Qz5 Qz3.
Import Qz3416 Qz1829.

Import HostMemory.
Import Qz3417 Qz1819 Qz2763 Qz2aec Qz16da Qz4a Qz341d Qz341c Qz273e Qz2b0c Qz341b.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Read the cache and the merge witnesses from one and the same last
   iteration of the builder. The returned descriptor can differ from
   the one at builder entry. *)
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
reached Qz1e.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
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
End Qz344c.

Module Qz344d.
Import Qz342b.
Import Qz30bf.
Import Qz30be.
Import Qz2c35 Qz1094.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Theorem history_published_merge input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached Qz1e.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock final ->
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
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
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
End Qz344d.

Module Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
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







Import Qz2c25 Qz2c24 Qz21ab Qz1c7 Qz7ca.

(* Before incorporation the driver may grow the read mark. At merge
   we also need the live inner tables selected by the old storage row. *)
Definition prior_targets_via (sys:S) bs (tx arr:word 64) (Post:table_instance -> Prop) :=
forall z h0 previous prior oldTx oldOwn,
top_state z h0 oldOwn bs oldTx arr previous prior ->
w2n h0<=w2n tx ->(merge_target_floor z bs arr /\prior_boundary z sys bs h0 /\prior_block_inners z h0 bs tx previous prior) ->
gas_cell sys bs 32=gas_cell z bs 32 ->memaddrs sys=memaddrs z ->be sys=be z ->
(forall q,List.In q (previous++prior) ->instance_ready z h0 q ->owns_kept(instance_segments q)z sys) ->
(forall q,List.In q prior ->table_bytes q=32 ->instance_ready z h0 q ->
block_target z bs (table_address q) ->target_clear sys bs tx arr q ->Post q).
End Qz344e.

Module Qz344f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b3 Qz1b4 Qzf46 Qzf Qz1da Qz2e5 Qz10 Qz81 Qz54 Qz5 Qzc Qz895.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz234d Qz30c9.

(* The last enabled iteration runs the root epilogue separately.
   Only continuing iterations need opcode and child-return reasoning. *)
Definition continuing_accounts {F}(Live:state 64 F->Prop)head bs tx lower :=
forall x y,live_history Live head x ->Qzf46.driver_prefix head x ->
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
End Qz344f.

Module Qz3450.
Import Qz3395 Qz30bb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz1 Qz1a9 Qz1b3 Qz18 Qz1da Qz2ac Qz15af Qz81 Qz2348 Qz15bf Qz15c3 Qz5 Qz159 Qzddd Qz22e7 Qz1576.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz234e Qz344f Qz30c9 Qz30ca Qz189a Qzc08 Qze97 Qze99 Qz4a Qz670 Qzd4.

Import Qz1b9.

Definition cleanup_accounts {F}(Live:state 64 F->Prop)head bs tx lower :=
forall x y,live_history Live head x ->Qzf46.driver_prefix head x ->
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
End Qz3450.

Module Qz3451.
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
Import Qz182f Qz8b7 Qz1d10 Qz450 Qz189f Qz1a9 Qz1b3 Qz1b4 Qz1b0 Qz3d1 Qz127b Qz23 Qz189a Qzf46 Qz18 Qz1da Qz1374 Qz1b65 Qz5d5 Qz5f7 Qz81 Qz22f1 Qz3061 Qz24bc Qz248c Qz30b8 Qz3174 Qz306b Qz3068 Qz306a Qz308e Qz30c9 Qz1981 Qze3 Qzf0d Qz5 Qz1e Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma launch_account_pin input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop) x pc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=frame_call_state(before_selection(dec_clock x))pc in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->
reached Qz1e.entry_call start frame_dispatch_call a ->lower<=clock x ->Live x ->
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->
reached Qz1e.entry_call start frame_dispatch_call a ->lower<=clock x ->Live x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->runtime_tables_owning u bs tx msg fence first owns ->
Qz30c9.account_snapshot a u bs tx.
Proof.
intros D start a U P At Past Site Time Lx Head Store Fetch Call Low Kind Rt.
destruct(launch_account_pin input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live x pc
D U P At Past Site Time Lx Head Store)as(ev & rec & root & stack & tail & l & ws & kb & X & stamp & C & N & Inv & Buf & Arena & Key & Pin).
exact(proj2(quiet_dispatch_storage stamp input ctxt s0 k lower x u u pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns
D U P Site Fetch Call Low Kind eq_refl Rt (proj2(proj2(proj2 Head)) Past Lx (dec_clock x) eq_refl)
Store C N Inv Buf Arena Key Pin)).
Qed.
End Qz3451.

Module Qz3452.
Import Qze3 Qz3185 Qz207e Qz2f46 Qz248c Qz2ef1 Qz182f Qz24bc.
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
Import Qz208f Qz22eb Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qzf46 Qzf Qz1da Qz1374 Qz46f Qz5d5 Qz10 Qz15af Qz81 Qz3451 Qz3061 Qz2f7a Qz3192 Qz2fa5 Qz306b Qz2faa Qz2fac Qz30c9 Qzf0d Qz5 Qz2f7e Qz1e Qzc Qz12c1.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma paid_account_snapshot input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop) x pc u (op:word 8) owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=frame_call_state(before_selection(dec_clock x))pc in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->
reached Qz1e.entry_call start frame_dispatch_call a ->lower<=clock x ->Live x ->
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
Qz30c9.account_snapshot a u bs tx.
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
End Qz3452.

Module Qz3453.
Import Qz1b9 Qz10 Qzc.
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
Import Qz1ab1 Qz2171 Qz2172 Qz2176 Qz1682 Qz2170 Qz1736 Qz2090 Qz8b7 Qz46c Qz46d Qz17c Qz1 Qz1386 Qz1a9 Qz1b3 Qz1b4 Qz1b0 Qz152c Qz1aac Qz1aad Qzd52 Qzf46 Qz1321 Qzf Qz18 Qz1da Qz2ac Qz15af Qz81 Qz54 Qz30bc Qz234d Qz30bd Qz1726 Qze3 Qz5 Qzd2a Qz1e Qz8f2 Qz6ac Qzc49 Qz159 Qz1b71.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Simple.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Lemma history_floor_blockhash (start s t:S):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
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
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->read_arithmetic op ->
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
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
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

(* Use the same state and continuation for each class of opcodes. *)
Context (head:S)(lower:N)(Live:S->Prop).
Definition history_floor_handlers (pending:word 8->Prop) :=
forall x y,live_history Live head x ->Qzf46.driver_prefix head x ->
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
mapped start ->reached Qz1e.entry_call start driver head ->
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
End Qz3453.

Module Qz3454.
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
Import Qz1682 Qz2178 Qz2170 Qz1736 Qz20c4 Qz208f Qz8b7 Qz44f Qz1b4 Qzd52 Qzf Qz18 Qz1da Qz2ac Qz5d5 Qz81 Qz54 Qz3453 Qz2f9d Qz3061 Qz234d Qz305b Qze3 Qz5 Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Simple.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Definition history_floor_writer (op:word 8):Prop:=List.In(w2n op)packet_writers.

(* Consume the metered range evidence from the same iteration as the
   dispatch. Only the writer cases need further storage-specific facts. *)
Theorem history_floor_memory input ctxt s0 k head lower (Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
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
End Qz3454.

Module Qz3455.
Import Qz30ca Qz30c9 Qz4a Qzd4 Qz670 Qz11bd.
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
Import Qz2f01 BBCopy Qz1682 Qz1736 Qz20ae Qz20b3 Qz20ad Qz20b4 Qz182f Qz1f4d Qz8b7 Qz450 Qz189f Qz44f Qz1f4a Qzd7b Qz1a9 Qz1b4 Qz3d1 Qz127b Qz189a Qzd52 Qzf Qz18 Qz1da Qz2ac Qz1b65 Qz5d5 Qz5f7 Qz81 Qz54 Qz55 Qz322b Qz3454 Qz3453 Qz2f9d Qz3061 Qz234d Qz3060 Qz248c Qz3067 Qz306b Qz3068 Qz1981 Qz1377 Qze3 Qz5 Qzc08 Qz1e Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Simple.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Definition history_floor_nonlog (op:word 8):Prop:=
history_floor_writer op /\ ~List.In(w2n op)log_bytes.

(* Restrict the registry to the shared transaction directory before
   using the separation of packet buffers from the live rows. *)
Lemma history_floor_log_step (start x a u:S)(op:word 8):
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
List.In(w2n op)log_bytes ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
state_frame a=state_frame x ->
banked_buffer_head start x ->payment_packet start bs tx msg fence first x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
guest_arenas x ->copy_ready a ->w2n log+journal_bytes<=w2n tx ->
evaluate(frame_dispatch_call,a)=(None,u) ->P a ->P u /\Qz30c9.account_snapshot a u bs tx.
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
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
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
End Qz3455.

Module Qz3456.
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
Import HostMemory.
Import Qz22e9 Qz1736 Qz22eb Qz8b7 Qz1d10 Qz188a Qz44f Qz1a9 Qz1b4 Qz3d1 Qzd52 Qzf Qz1da Qz1374 Qz5d5 Qz81 Qz54 Qz22f1 Qz3455 Qz3453 Qz3061 Qz234d Qz2fd9 Qz2fa5 Qz3118 Qz306b Qz3068 Qz2faa Qz2fac Qze3 Qzf0d Qz5 Qz1e Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz313f Qz18.
Section Self.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Lemma history_floor_self_step input ctxt s0 k lower (head x s t:S) owns (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->
caller_table_links x ->payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
P s ->P t /\Qz30c9.account_snapshot s t bs tx.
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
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
End Qz3456.

Module Qz3457.
Import Qz30c9.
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
Import BBCopy Qz1736 Qz182f Qz8b7 Qz1d10 Qz189f Qz44f Qz1a9 Qz1b4 Qz3d1 Qz8b1 Qz127b Qz23 Qzd52 Qzf46 Qzf Qz18 Qz1da Qz248f Qz5d5 Qz81 Qz54 Qz55 Qz30ff Qz22f1 Qz3456 Qz3453 Qz2f9d Qz3061 Qz234d Qz248c Qz306b Qz3068 Qz30bd Qz1981 Qz1377 Qze3 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Simple.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Definition account_read (op:N):Prop:=((op=49 \/op=63 \/op=59) \/op=60).

Lemma history_floor_account_step input ctxt s0 k lower (head x a t:S) op (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->state_frame a=state_frame x ->
account_read op ->(op=60 ->copy_ready a) ->w2n sponge_frontier<=w2n bs ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Qzf46.driver_prefix head x ->Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,t) ->
P a ->P t /\(Qz30c9.account_snapshot a t bs tx).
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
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
End Qz3457.

Module Qz3458.
Import Qz6a5 Qz30d3 Qz30c9 Qz30cb Qzd65 Qz30ca Qz1577.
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
Import Qz1736 Qz21ab Qz22eb Qz8b7 Qz1d10 Qz189f Qz156b Qz44f Qz1a9 Qz1b4 Qz3d1 Qz8b1 Qz127b Qz23 Qzd52 Qzf46 Qzf Qz18 Qz1da Qz1374 Qz5d5 Qz81 Qz54 Qz55 Qz22f1 Qz3457 Qz322b Qz3453 Qz3061 Qz234d Qz3113 Qz3067 Qz2fa5 Qz306b Qz306c Qz3068 Qz2faa Qz2fac Qz30bd Qze3 Qzf0d Qz5 Qzc08 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Section LoadRows.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Lemma history_floor_load_step input ctxt s0 k lower (head x s t:S) owns (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->

payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Qzf46.driver_prefix head x ->Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
P s ->P t /\Qz30c9.account_snapshot s t bs tx.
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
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
End Qz3458.

Module Qz3459.
Import Qz473.
Import Qz2c Qzec Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Import Qz17c.
Import Ast.
Import Qz5 Qz3.
Import Qz3c8.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1671 Qz1680 Qzd52 Qz1ba Qze68 Qze6c Qz8b7 Qzdde.
Import Qz1681 Qze71 Qz2b5 Qz479 Qz1af Qz1bd Qzd4 Qz1 Qze1.
Import Qz1701 Qz157a Qz74d ProtectedGlobal.
Import Qz1702 Qz1706 Qz1704 Qz167d Qz1703 Qz1705 Qz46c Qz46d Qz167c Qzf46 Qz1b4 Qzf Qz1b0 Qz1da Qz1b3 Qzed.
Import panLang.
Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qze93 Qz1576 Qz1578 Qz157b Qz4f Qz159 Qze68.
Import Qz1580 Qz1582 Qz1585 Qz1594.
Import Qze70 Qz8c Qz157d Qz1595 Qz159f Qz15a0.
Import Qz15ac.
Import Qz15ae Qz15ad Qz15aa Qzf2e Qzf0a Qzf3a Qz3b9.
Import finite_map alist.
Import extra.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qz35 Qzd4.
Import Qz324 Qzef Qz173.
Import Qz325 Qz8c.
Import Qz318.
Import Qz1af Qz326 Qz1b3 Qz1b0 Qz1bd Qz1b4 Qz469 Qz44a Qze3.
Import Qz10 Qz1b2 Qz46a Qz54 Qz1a9 Qzc Qz2ea Qz55.
Import Qz46b.
Import Qz17a Qz16f Qz46c Qz466 Qz31b Qz3e4 Qz17c Qz8f.
Import Qz464 Qz1c Qz64 Qz150 Qz46d Qz40 Qz2e4.
Import Qz1726 Qz1728 Qz1bc Qzf03 Qz15af Qz46e.
Import Qz1725 Qz1727 Qz1705.
Import Qz1010 Qz4f Qz1.
Import panSem.
Import Qz318 Qz3ad Qz319 Qz3ae Qz2db Qz5be Qz7c1 Qz31e Qz3ab Qz81 Qze1 Qz5 Qz3 Qz3b7.
Import lemmas.
Import Qz14df Qz1269 Qz1a09 Qz1268 Qz19eb Qz101e Qz1218 Qz100d Qz3ed Qz16a Qz123d Qz2ac Qzfd Qz18.
Import Qz197 Qz2db Qz2f0 Qz1e.
Import Qz2f1 Qz2f2 Qz17b.
Import Qz31b Qz3ac Qz333 Qz3ad Qz31c Qz31e Qz332 Qz318 Qz63.
Import Qz319 Qz2ef Qz4f.
Import Qz5 Qz3 Qz81 Qze1.
Import list.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import Qz17c Qz2f2.
Import Qz3ae Qz318 Qz319 Qz1269 Qz922.

(* Observer marking the call sites of set_storage. *)
Definition set_storage_site(p:prog 64):bool:=Qz922.invokes_name(strlit "set_storage")p.

Local Example driver_storage_heap_checks:
check_marks [] driver=true /\writes_other_heap driver=true /\
excludes_site mem_init_mark after_memory_init driver=true /\
List.forallb(excluded_entry set_storage_site writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* From the driver head, every reached set_storage call site keeps the heap pointer at or above the head floor. *)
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
End Qz3459.

Module Qz345a.
Import Qz30c9 Qz30cb Qzd65.
Import Qz3458 Qz3453 Qz3395 Qz234d Qz1388 Qz2f7a Qzf Qz1b4 Qz54 Qz30bc Qz46f.
Import Qz31e Qz1010 Qz159 Qz3459 Qze3.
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
Import Qz1736 Qz22eb Qz182f Qz8b7 Qz3459 Qz188a Qz189f Qz44f Qz1f4a Qz1a9 Qzde Qz3d1 Qz8b1 Qz127b Qz23 Qzd52 Qzf46 Qz18 Qz1da Qz1374 Qz5d5 Qz1b42 Qz81 Qz54 Qz55 Qz3061 Qz248c Qz2fa5 Qz306b Qz3068 Qz313b Qz2faa Qz2fac Qz30bd Qz3ab Qze97 Qzf0d Qz5 Qz1e Qz2332.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Section StoreRows.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Lemma history_floor_store_step input ctxt s0 k lower (head x s t:S) owns (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->

payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Qzf46.driver_prefix head x ->Live x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
lower<=clock t ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
code head=guest_table ->allocated_through lo(globals head) ->
reached driver head frame_dispatch_call s ->
(forall p r,executing_stack_state s p r ->frame_record p ->w2n r+104<=w2n p ->store_memory lower s p r) ->
runtime_message_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
P s ->P t /\Qz30c9.account_snapshot s t bs tx.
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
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
End Qz345a.

Module Qz345b.
Import Qz3140 Qz30c9.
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
Import Qz2f01 Qz1736 Qz20b3 Qz208f Qz22eb Qz182f Qz8b7 Qz1d10 Qz1899 Qz188a Qz189f Qz44f Qz1f4a Qz1a9 Qz1b4 Qzde Qz3d1 Qz8b1 Qz127b Qz23 Qzd52 Qz24e7 Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2ac Qz1b65 Qz248f Qz5d5 Qz1b42 Qz81 Qz54 Qz55 Qz22f1 Qz3155 Qz30de Qz3395 Qz3457 Qz3454 Qz3453 Qz345a Qz312f Qz3061 Qz234d Qz2f7a Qz248c Qz2fa5 Qz306b Qz3068 Qz308e Qz2faa Qz2fac Qze3 Qzf0d Qz5 Qz1e Qz2e95.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Section DestroyRows.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Lemma history_floor_destruct_step input ctxt s0 k lower (head x s t:S) owns (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->

payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
Qzf46.driver_prefix head x ->Live x ->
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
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
End Qz345b.

Module Qz345c.
Import Qz3395 Qz30bb.
Import Qz1b9 Qz10 Qzc.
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
Import Qz1ab1 Qz2171 Qz2172 Qz2176 Qz1682 Qz2170 Qz1736 Qz2090 Qz8b7 Qz46c Qz46d Qz17c Qz1 Qz1386 Qz1a9 Qz1b3 Qz1b4 Qz1b0 Qz152c Qz1aac Qz1aad Qzd52 Qzf46 Qz1321 Qzf Qz18 Qz1da Qz2ac Qz15af Qz81 Qz54 Qz30bc Qz234d Qz30bd Qz1726 Qze3 Qz5 Qzd2a Qz1e Qz8f2 Qz6ac Qzc49 Qz159 Qz1b71.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz22e9 Qz1 Qz1a9 Qz1b3 Qz18 Qz1da Qz2ac Qz15af Qz81 Qz2348 Qz15bf Qz15c3 Qz5 Qz159 Qzddd Qz22e7 Qz1576.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Open Scope N_scope.

Import Qz234e Qz344f Qz30c9 Qz30ca Qz189a Qzc08 Qze97 Qze99 Qz4a Qz670 Qzd4.

Import Qzd65 Qz3450 Qz30cb Qz2170.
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
mapped start ->reached Qz1e.entry_call start driver head ->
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
End Qz345c.

Module Qz345d.
Import Qz3450.
Import Qz3395 Qz30bb.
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
Import Qz1682 Qz2178 Qz2170 Qz1736 Qz20c4 Qz208f Qz8b7 Qz44f Qz1b4 Qzd52 Qzf Qz18 Qz1da Qz2ac Qz5d5 Qz81 Qz54 Qz3453 Qz2f9d Qz3061 Qz234d Qz305b Qze3 Qz5 Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz345c Qz234e Qz30c9 Qz30cb Qz15bf Qz22e7 Qz22e9 Qz15af Qz2090 Qz1a9 Qz1b3 Qze1 Qzd65 Qzd4 Qz15c3 Qz1.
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
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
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
End Qz345d.

Module Qz345e.
Import Qz3450.
Import Qz3452 Qz316a.
Import Qz3451 Qz1b0 Qz1b9.
Import Qz345b.
Import Qz345a Qz3395 Qz2f7a Qz3ab Qze97 Qz8b7.
Import Qz3458.
Import Qz3457 Qze93 BBCopy.
Import Qz3456 Qz2faa.
Import Qz30f5 Qz3067.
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
Import Qz2f01 BBCopy Qz20ae Qz20b3 Qz20ad Qz20b4 Qz182f Qz1f4d Qz450 Qz189f Qz1f4a Qzd7b Qz3d1 Qz127b Qz189a Qz1b65 Qz5f7 Qz55 Qz322b Qz3454 Qz3060 Qz248c Qz3067 Qz306b Qz3068 Qz1981 Qz1377 Qzc08 Qz63.
Import Qz1682 Qz2178 Qz2170 Qz1736 Qz20c4 Qz208f Qz8b7 Qz44f Qz1b4 Qzd52 Qzf Qz18 Qz1da Qz2ac Qz5d5 Qz81 Qz54 Qz3453 Qz2f9d Qz3061 Qz234d Qz305b Qze3 Qz5 Qz1e Qz159.
Import Qz345c Qz234e Qz30c9 Qz30cb Qz15bf Qz22e7 Qz22e9 Qz15af Qz2090 Qz1a9 Qz1b3 Qze1 Qzd65 Qzd4 Qz15c3 Qz1.
Import Qz345d Qz3455 Qz1684.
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
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->w2n log+journal_bytes<=w2n tx ->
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
End Qz345e.

Module Qz345f.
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
Import Qz30b8 Qz308e Qz312f Qz1736 Qzc08 Qz8b7.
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
End Qz345f.

Module Qz3460.
Import Qz1b9 Qz10 Qzc.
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
Import Qz2f01 Qz1af9 BBCopy BBPc Qz21bc Qz208f Qz8b7 Qz1e6f Qz450 Qz189f Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz127b Qz23 Qz189a Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2e5 Qz2ac Qz5d5 Qz5f7 Qz10 Qz15af Qz1b42 Qz81 Qz54 Qz55 Qz3100 Qz3061 Qz234d Qz2f7a Qz3114 Qz3116 Qz303c Qz248c Qz3119 Qz306b Qz3068 Qz311a Qz311f Qz30e9 Qz313c Qz313d Qz2faa Qz313f Qz3045 Qze3 Qze97 Qzf0d Qz5 Qz1e Qzc Qz8f2 Qz22e7.
Import Qz3156 Qz24bc Qz2489 Qz20b3 Qz207c Qz248f Qz2e95 Qz1b65 Qz133c Qz24f3 Qz2fa5 Qz22eb Qz234c Qz2fb9.
Import Qz3158 Qz316a Qz2ffe Qz308e Qz304b Qz2fac Qz1f4a Qz1bef.
Import Qz1981 Qz3174.
Import Qz2f46 Qz3185 Qz3192 Qz2f7e Qz12c1.

Import Qz30b8 Qz30b7.
Import Qz3193 Qz345f Qz3453 Qz345b Qz30bc Qz1736 Qz3395.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Section Launch.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation P:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).
Definition history_floor_cleanup (head:S)(lower:N)(Live:S->Prop):=
forall x y,live_history Live head x ->Qzf46.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,cleanup_step(dec_clock x)y j ->P y).

Theorem history_floor_calls input ctxt s0 k head high owns (Live Base:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->w2n tx<=lo ->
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
End Qz3460.

Module Qz3461.
Import Qz3450 Qz30c9.
Import Qze1.
Import Qz1b9 Qz10 Qzc.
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
Import Qz2f01 BBCopy BBPc Qz21bc Qz208f Qz8b7 Qz1e6f Qz450 Qz189f Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz127b Qz23 Qz189a Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2e5 Qz2ac Qz5d5 Qz5f7 Qz10 Qz15af Qz1b42 Qz81 Qz54 Qz55 Qz3100 Qz3061 Qz234d Qz2f7a Qz3114 Qz3116 Qz303c Qz248c Qz3119 Qz306b Qz3068 Qz311a Qz311f Qz30e9 Qz313c Qz313d Qz2faa Qz313f Qz3045 Qze3 Qze97 Qzf0d Qz5 Qz1e Qzc Qz8f2 Qz22e7.
Import Qz3156 Qz24bc Qz2489 Qz20b3 Qz207c Qz248f Qz2e95 Qz1b65 Qz133c Qz24f3 Qz2fa5 Qz22eb Qz234c Qz2fb9.
Import Qz3158 Qz316a Qz2ffe Qz308e Qz304b Qz2fac Qz1f4a Qz1bef.
Import Qz1981 Qz3174.
Import Qz2f46 Qz3185 Qz3192 Qz2f7e Qz12c1.

Import Qz30b8 Qz30b7.
Import Qz3193 Qz345f Qz3453 Qz345b Qz30bc Qz1736 Qz3395.
Import Qz3460 Qz31a8 Qz319c Qz1684 Qz46f Qz1af9.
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
End Qz3461.

Module Qz3462.
Import Qz15af.
Import Qz322d.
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
Import Qzd65 Qz1c09 Qz1f4f Qz1c3 Qz8b7 Qz3 Qz1 Qz1393 Qz1898 Qz1b4 Qz8b1 Qzd52 Qzf46 Qzf Qz1da Qz2e5 Qz5d5 Qzd78 Qz81 Qz8b8 Qz54 Qz2fba Qz22f1 Qz3220 Qz3237 Qz234d Qz303c Qz306b Qz325e Qz321 Qz3b4 Qz60b Qze3 Qz5 Qz1700 Qz1e Qz8f2 Qz22e7.
Import Qz182f.
Import Qz30bc Qz142d Qze64 Qz1736 Qz18 Qz55 Qzd66.
Import Qz23 Qz2ac Qze1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Instantiate the address bound at the last enabled head, before replay.
   The quiet system launch starts with an empty storage registry. *)
Theorem history_floor_iterator input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first x (packet:word 64) (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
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
assert(U1:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x0 f args b ls sh C0 S B E L;exact(U p x0 f args b ls sh C0 S B E ltac:(lia))).
assert(P1:saved_pair_words Qz1e.entry_call start(lower+1))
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
End Qz3462.

Module Qz3463.
Import Qz2c23.
Import Qz342c.
Import Qz2c25.
Import Qz2c1e.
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
Import Qz111f Qz1c09 Qz107e Qz114a Qz118c Qzed2 Qz54 Qz1144 Qz5 Qz670 Qzc08 Qz159 Qz10e4.
Open Scope N_scope.
Import Qz2c29 Qz1051 Qzc0d.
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
End Qz3463.

Module Qz3464.
Import Qz2bf9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz4e8 Qze17 Qze48 Qz1695 Qz16ab Qz18 Qz1da Qz36d Qz8af Qzdbd Qz2ac Qz10 Qz3d2 Qz621 Qz81 Qz55 Qze3 Qzc.
Import Qz54.
Import Qzc08 Qz7ca Qz2c04 Qz118d Qz114a Qz118c Qz114b Qzc06 Qz670 Qz107e Qz159 Qze1 Qz5 Qzd4.
Import Qz2c05.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma history_limit_keys {F}(s t:state 64 F)dir ceiling:
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall hp,heap_ptr_at s hp ->forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
history_reads_within s dir ceiling ->history_reads_within t dir ceiling.
Proof.
intros M D B G Ac Ix Frame (hp & parts & records & zones & Dir & Pieces & Idx & Lists).
pose proof(proj1 Dir)as H.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
assert(Keep:forall b len,directory_read_piece s hp dir parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len P a (L & R);destruct(directory_piece_bounds _ _ _ _ _ _ Dir b len P)as(_ & _ & End).
apply(Frame hp H);lia. }
exists hp,parts,records,zones;split.
- exact(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M D B Top
(N.le_refl _)(or_introl eq_refl) Ac Keep).
- split.
+ intros b len P;exact(Pieces b len(directory_read_piece_origin s t hp hp dir parts parts records zones Dir Keep b len P)).
+ split;[|exact(resident_reads_frame s t hp dir parts records zones ceiling Lists Keep)].
intros item Name (Lo & Width & Wide & Content) b len P;rewrite Ix in Name.
refine(Idx item Name (conj Lo(conj Width(conj Wide _))) b len P).
refine(table_contents_frame t s hp hp _ _ _ (table_lanes item) _ Content (N.le_refl _) Width eq_refl (eq_sym D)(eq_sym B) _).
intros x n a S (L & R);destruct(table_contents_segments _ _ _ _ _ _ Content Lo Wide x n S)as(_ & _ & End).
symmetry;apply(Frame hp H);lia.
Qed.

Lemma history_limit_prepared {F}(s t:state 64 F) child msg te area:
mapped s ->opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
evaluate(preparation,s)=(None,t) ->
(forall dir,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->history_reads_within s dir area) ->
(forall depth dispatch ended v,reached preparation s depth_prepare depth ->
memory_globals depth=memory_globals s ->reached depth_prepare depth dispatch_body dispatch ->
state_frame dispatch=state_frame depth ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return v),ended) ->
forall dir,FLOOKUP(globals ended)(strlit "bal_accounts")=Some(ValWord dir) ->history_reads_within ended dir area) ->
forall dir,FLOOKUP(globals t)(strlit "bal_accounts")=Some(ValWord dir) ->history_reads_within t dir area.
Proof.
intros M (Rec & Ev & _) Link (Size & _ & Env & Zero) Run Seed Keep dir Account.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(source_work_total statement_steps preparation s)as(k & Work).
destruct(normal_preparation_mapped_trace s t k (proj1 M) Run Work)
as[(MG & _)|(depth & finish & rv & j & Code & InData & Body & _ & OutData & _ & _ & At)].
{ injection MG as Mem Gl;rewrite Gl in Account.
exact(history_limit_keys s t dir _ M D B ltac:(now rewrite Gl) ltac:(now rewrite Gl) ltac:(now rewrite Gl) (fun _ _ a _=>f_equal(fun m=>m a)Mem)(Seed dir Account)). }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:gas_cell depth child 112=Word msg)by(unfold gas_cell;now rewrite Mem).
assert(E:gas_cell depth msg 8=Word te)by(unfold gas_cell;now rewrite Mem).
assert(Z:gas_cell depth te 152=Word(n2w 0))by(unfold gas_cell;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch false depth finish child msg te rv Code Ed Dom L E Z Body)
as(en & last & v & Site & Init & Call & End).
specialize(Keep depth en last v At ltac:(unfold memory_globals;now rewrite Mem,Gl) Site Init Call).
pose proof(path_mapped _ _ _ _ Md Site)as Me.
pose proof(mapped_preserved _ _ _ _ Call Me)as Ml.
assert(G:globals t=globals last)by(rewrite Names;exact(f_equal (@globals _ _) End)).
rewrite G in Account.
refine(history_limit_keys last t dir _ Ml _ _ ltac:(now rewrite G) ltac:(now rewrite G) ltac:(now rewrite G) _ (Keep dir Account)).
- rewrite D.
exact(eq_trans (proj2 M) (eq_sym(proj2 Ml))).
- destruct(evaluate_invariants _ _ _ _ Call)as(_ & _ & Byte & _).
rewrite B,Byte,(f_equal (@be _ _) Init:be en=be depth).
symmetry;exact(Qz7ca.reached_byte_order _ _ _ _ At).
- intros hp H a L0;rewrite Back;exact(f_equal(fun x=>memory x a)End).
Qed.
End Qz3464.

Module Qz3465.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1c3 Qzdfe Qz8b7 Qzd4 Qz3 Qze11 Qz1 Qz1393 Qz158 Qz19ac Qz19a6 Qz44f Qz4a Qz184 Qz1da Qzdf7 Qz1765 Qz8af Qzdbd Qz5d5 Qz19a2 Qze1 Qz26ea Qz81 Qz3b4 Qze3 Qz5 Qz1e Qz159 Qzddd Qz13d3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Theorem history_prepared_order input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x post child m te0 transaction lg buffer edge top:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail x ->
opened_child_layout x child ->gas_cell x child 112=Word m ->empty_message x m te0 ->
system_recipient_inputs x m bs ->message_warm_handle x child m ->
active_message_tables x bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)m edge top ->
storage_key_order bs transaction ->w2n sponge_frontier<=w2n bs ->
evaluate(preparation,x)=(None,post) ->
has_word x(strlit "msg")m /\message_warm_order post m.
Proof.
intros D start Out Site U P Cut Run S CellFit Hit Lay MsgSlot Empty Inputs Handle Group Order Floor Prep.
destruct(system_process_warm input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(process & mid & frame & msg & te & wrapper & tx & log & buf & address & fence & first & ak & hpP &
Wr & Pr & Body & Time & Msg & Env & Active & W & Fields & S152 & S160 & E1 & E2 & Hp & L1 & L2 & L3).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Wr Pr)))as Root.
assert(U1:unpaired_releases_from Qz1e.entry_call start(lower+1))by(intros p x0 f args b ls sh Pairs At Call Ent Enough;exact(U p x0 f args b ls sh Pairs At Call Ent ltac:(lia))).
assert(P1:saved_pair_words Qz1e.entry_call start(lower+1))by(intros tag x0 sp fp A B;exact(P tag x0 sp fp A ltac:(lia))).
destruct(active_process_open_rollback_fields input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)address
D U1 P1 Root Msg Env Active Fields Body Time)
as(after & last & Visit & RunTail & _ & (rec & Cur & Rs & Rd) & (_ & Name) & Layout & _ & Link & _ & _ & hp & Post & Fr & _ & _).
pose proof(frame_message_tables process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp W Fr)as ActiveAfter.
destruct Fr as[Hb Ha _ _ _ _ Dom _ Keep].
assert(Eh:hp=hpP)by(unfold heap_ptr_at in *;rewrite Hp in Hb;injection Hb as E0;exact(eq_sym E0));subst hp.
assert(Slot:forall off t,off+8<=176 ->leaf_table_slot process msg off t ->leaf_table_slot after msg off t).
{ intros off t Lo0(Dm & Cm);split;[rewrite Dom;exact Dm|unfold gas_cell in *;rewrite Keep;[exact Cm|]].
rewrite frame_slot_offset by(pose proof(w2n_lt hpP);lia);lia. }
assert(Root0:forall t,w2n t+88<=w2n hpP ->root_known_empty process t ->root_known_empty after t).
{ intros t Fit0 E0;unfold root_known_empty,gas_cell in *;rewrite Keep;[exact E0|].
rewrite frame_slot_offset by(pose proof(w2n_lt hpP);lia);lia. }
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Sys.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Sys)as C.
assert(x=after).
{ apply(unique_system_preparation sys x after C).
- exact(reached_trans _ _ _ _ _ _ Hit(child_tail_preparation_site x)).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Wr (reached_trans _ _ _ _ _ _ Pr Visit))(child_tail_preparation_site after)). }
subst x.
pose proof(proj1(proj2 Lay))as E;rewrite (proj1(proj2 Layout)) in E;injection E as <-.
rewrite Link in MsgSlot;injection MsgSlot as <-.
split;[exact Name|].
pose proof(proj2(Slot 152 first ltac:(lia)S152))as Wa.
pose proof(proj2(Slot 160 ak ltac:(lia)S160))as Wz.
destruct(aa_truncate_at after bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)msg edge top first Group Wa (Root0 first ltac:(lia)E1))
as(h1 & a & H1 & Ta & A & Small).
destruct(ak_truncate_at after bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)msg edge top ak Group Wz (Root0 ak ltac:(lia)E2))
as(h2 & z & H2 & Tz & Z).
assert(T:lower<=clock(snd(evaluate(body,sys))))by(rewrite Run;exact Cut).
destruct(prep_prefix_access_tables 152 (or_introl eq_refl) input ctxt s0 k sys after post lower frame msg te0 bs pl rows n bo arr transaction lg (BuilderKeyBuffer buffer) edge top h1 a D Sys Hit U P T Lay Link Empty Inputs Group Order Floor Handle Ta ltac:(rewrite A;exact Wa) H1 (fun _=>Small) Prep)
as(_ & _ & _ & _ & _ & _ & _ & KeepA & _).
destruct(prep_prefix_access_tables 160 (or_intror eq_refl) input ctxt s0 k sys after post lower frame msg te0 bs pl rows n bo arr transaction lg (BuilderKeyBuffer buffer) edge top h2 z D Sys Hit U P T Lay Link Empty Inputs Group Order Floor Handle Tz ltac:(rewrite Z;exact Wz) H2 ltac:(intros F;discriminate F) Prep)
as(_ & _ & _ & _ & _ & _ & _ & KeepZ & _).
change(w2n msg+176<=w2n(theWord(gas_cell post msg 152)) /\w2n(theWord(gas_cell post msg 152))+88<=w2n(theWord(gas_cell post msg 160))).
rewrite KeepA,KeepZ,A,Z;exact(conj L1 L2).
Qed.
End Qz3465.

Module Qz3466.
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
Import Qz1c6 Qz4e8 Qz16b3 Qz1733 Qz2c2 Qz23 Qz1735 Qze5c Qz3de Qz18 Qz2ac Qz3d2 Qz3242 Qz679 Qz173 Qz1c7 Qz142d.
Import Qzd65 Qz2b68 Qz1c3 Qzdfe Qz8b7 Qzd4 Qz3 Qz17c Qze11 Qz1393 Qz156d Qz19a6 Qz44f Qz8b1 Qz16ab Qz325a Qz26e9 Qz1da Qzdf7 Qz8af Qzdbd Qz5d5 Qz621 Qz2797 Qzd78 Qze1 Qz26ea Qz81 Qz8b8 Qz55 Qz325d Qz321 Qz3b4 Qze3 Qz5 Qz1700 Qz1e Qz13d3.
Import Qz54 Qz36d.
Import Qz4a Qz36e Qz3464 Qz3236 Qz3237 Qz2c04 Qz1734 Qz107e Qz4f Qz159.
Import Qz3465 Qz1765 Qz1.
Import Qz2c05 Qz2c39.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Local Example child_tail_ts:keeps_key (strlit "ts") no_fresh_tx process_child_tail=true.
Proof. vm_compute;reflexivity. Qed.

Local Example catalog_start_keys:
start_key_check(strlit "bal_accounts")=true /\ start_key_check(builder_index_name false)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem history_head_region input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch launched head child tx log dir area:
history_read_seed sys (bounded_reads area) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail after ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->
reached process_launch_tail launch driver head ->
(forall hp,heap_ptr_at launch hp ->w2n hp<=scratchStart) ->
FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->
history_reads_within head dir(bounded_reads area tx) /\
(forall m,has_word after(strlit "msg")m ->message_warm_order head m).
Proof.
intros SeedArea D start Out To U P Cut Run Prior Cell Tail J At Call Active Quiet T Head Cap Account.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
assert(M:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ M _ _ Sys)as C.
pose proof(path_code _ _ C _ _ Tail)as A.
destruct(initialized_system_open_rollback_fields input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out To U P Cut Run Prior Cell)
as(process & other & last & frame & msg & te & tx0 & log0 & buf & address & fence & first & En & Child & Ret &
Layout & Link & Empty & Tables & Inputs & Handle & Fields & OldFloor & Order).
assert(other=after).
{ apply(unique_system_preparation sys other after C).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ En Child)(child_tail_preparation_site other)).
- exact(reached_trans _ _ _ _ _ _ Tail(child_tail_preparation_site after)). }
subst other.
destruct(proj2(proj2 Layout))as(rec & Cur & Gap).
destruct(child_tail_launch after last _ rec A Cur Ret)as[(r & failed & Fail)|(post & u & z & Prep & Launch & Body & Words & Gl & Dom & Byte)].
{ destruct(driver_requires_prepared after head A (reached_trans _ _ _ _ _ _ At Head))as(q & Hit).
destruct(reached_prepared_normal after q A Hit)as(mid & Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(unique_system_launch sys u launch C (reached_trans _ _ _ _ _ _ Tail Launch) Site)as Same;subst u.
rewrite Call in Body;injection Body as FrameEq _;subst frame.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(proj1(forallb_forall _ _)miss_layout_keys (strlit "ts") ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ A child_tail_ts At)),Ts in T;injection T as ->.
pose proof Fields as(_ & _ & _ & J0 & _).
rewrite(proj1(fixed_journal_pair start out after sys _ _ M Out(reached_trans _ _ _ _ _ _ To Tail) To)),J in J0.
injection J0 as <-.
assert(Time:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Site)as B;rewrite Run,Call in B;cbn[snd]in B.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
assert(Map:mapped start)by exact(conj M(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys Tail)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(path_mapped _ _ _ _ Map Entry)as Ms.
destruct(initialized_launch_record input ctxt s0 k lower launch child D U1 P1 Entry Time Active)as(r & Fr & Cr & Floor & Bound).
pose proof(normal_preparation_keys after post A Prep (strlit "cur_cont")(or_intror eq_refl))as K.
rewrite Gl,K,Cur in Cr;injection Cr as <-.
assert(Lim:forall d,FLOOKUP(globals post)(strlit "bal_accounts")=Some(ValWord d) ->history_reads_within post d(bounded_reads area tx)).
{ refine(history_limit_prepared after post child msg te (bounded_reads area tx) Ma Layout Link Empty Prep _ _).
- intros d Name;exact(history_open_region input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx d (bounded_reads area) SeedArea
D Out To U P Cut Run Prior Cell Tail Ts Name).
- intros depth dispatch ended v Depth Data Hit SameFrame Eval.
exact(proj2(history_header_and_area_at_open input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx depth dispatch ended v area SeedArea
D Out To U P Cut Run Prior Cell Tail Ts Depth Data Hit SameFrame Eval)). }
assert(Ready:forall d,FLOOKUP(globals launch)(strlit "bal_accounts")=Some(ValWord d) ->history_reads_within launch d(bounded_reads area tx)).
{ intros d Name;rewrite Gl in Name.
refine(history_limit_keys post launch d _ (mapped_preserved _ _ _ _ Prep Ma) Dom Byte
ltac:(now rewrite Gl) ltac:(now rewrite Gl) ltac:(now rewrite Gl) _ (Lim d Name)).
intros hp H a L;assert(Hi:w2n hp<=scratchStart)by(apply Cap;unfold heap_ptr_at;now rewrite Gl).
apply Words;intro E;subst a;rewrite frame_slot_offset in L by(pose proof(w2n_lt child);lia);lia. }
destruct(launch_tail_start _ _ _ Call)as(next & Start & Rest).
assert(Step:reached process_launch_tail launch driver_tail next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Start]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(returning_sequence drive (panLang.Return(Var Local(strlit "child")))next launched _ eq_refl Rest)as(back & Drive & ReturnLast).
destruct(returning_local_call next back None _ _ Drive)as(q & ds & rt & retvalue & drvlast & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP guest_table(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mn) Fd Look)as ->.
set(actual:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached process_launch_tail launch driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(EmptyL:empty_word launch)by exact(installed_frame_words input ctxt s0 k _ _ launch(strlit "evm_empty")D Entry ltac:(cbn;auto)).
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite<-(proj2 Ms);apply(scalar_frame_access launch child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
assert(Eq:head=actual).
{ exact(unique_system_driver sys head actual C (reached_trans _ _ _ _ _ _ Site Head)(reached_trans _ _ _ _ _ _ Site Rhead)). }
subst head.
assert(CurL:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl,K,Cur.
destruct(launch_start_low launch next child rec Ms Active CurL Floor Bound Cells EmptyL (or_introl Quiet) Start)as(Low & Heap & _ & Domain & OrderB).
pose proof(launch_start_key launch next child rec _ Ms Active CurL Floor Bound Cells EmptyL Quiet (proj1 catalog_start_keys) Start)as Ac.
pose proof(launch_start_key launch next child rec _ Ms Active CurL Floor Bound Cells EmptyL Quiet (proj2 catalog_start_keys) Start)as Ix.
change(FLOOKUP(globals next)(strlit "bal_accounts")=Some(ValWord dir))in Account;rewrite Ac in Account.
split.
{ refine(history_limit_keys launch actual dir _ Ms Domain OrderB Heap Ac Ix _ (Ready dir Account)).
intros hp H a L;apply Low;specialize(Cap hp H);lia. }
intros m LocalMsg.
destruct(history_prepared_order input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after post child msg te _ _ buf fence first
D Out To U P Cut Run Prior Cell Tail Layout Link Empty Inputs Handle Tables Order OldFloor Prep)as(Name & Warm).
unfold has_word in Name,LocalMsg;rewrite Name in LocalMsg;injection LocalMsg as <-.
destruct Tables as(hp & os & fs & warms & _ & _ & Hi & _ & _ & _ & Fit & Top & _).
change(w2n heap_limit)with scratchStart in Hi.
refine(message_warm_order_frame post actual msg ltac:(pose proof(w2n_lt hp);lia) _ Warm).
intros a [_ End];change(memory next a=memory post a).
rewrite Low by lia;apply Words;intro E;subst a.
rewrite frame_slot_offset in End by(pose proof(w2n_lt child);lia);lia.
Qed.
End Qz3466.

Module Qz3467.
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
Import Qz2f01 Qz22e9 Qz208f Qz2090 Qz8b7 Qz1 Qz1e6f Qz114a Qz188a Qz189f Qz1a9 Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qz15aa Qzf Qz1da Qz1374 Qz248f Qz5d5 Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz3394 Qz2c04 Qz3076 Qz339b Qz234e Qz3061 Qz234d Qz248c Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz3b9 Qz159 Qz22e7 Qz4f.
Import Qz1aac Qz8f2.
Import Qz2f9d BBCopy Qz127b.
Import Qz339d Qz31db Qz3068.
Import Qz339e Qz2332 Qz22eb Qz2fa5 Qz2faa Qz2fac Qzd65 Qzf0d Qzd52 Qz2fd9 Qz30bd Qz23 Qz26ec.
Import Qz339f Qz46d Qz46c Qz464 Qz2ac Qz18.
Import Qzde Qz3395 Qz2f7a.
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

Definition history_other_dispatch (s:state 64 HostMemory.HostMemory) lower:=
(forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->
w2n op<>93 ->w2n op<>71 ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->w2n op<>84 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->
w2n op<>85 ->Keep a b).

Definition history_after_account (s:state 64 HostMemory.HostMemory) lower:=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->
L a ->L b ->Limit a ->
forall ep,evaluate(Qz46d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
contained_word base len p ->memory b p=memory ep p) /\
history_other_dispatch s lower.

Theorem history_account_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
panSem.code start=guest_table ->payment_meter_origin head lower L ->payment_light_sites start (lower+1) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
(forall c len,sel c len ->24<=len /\w2n c+len<=w2n tx) ->
(forall a,payment_origin L head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall a,payment_origin L head a (lower+1) ->cache_clear_of sel a) ->
history_after_account head lower ->
history_after_self bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Bounds Query Sub CodeStart Fuel Lights Heads Incl Sizes Stored ClearCache (Fin & Sites).
split.
{ intros a b At Done Run Time Origin Live Next LimitA.
assert(Here:payment_origin L head a lower).
{ destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a Here)as(frames & Storage).
exact(history_finish_words bs pl rows n bo arr tx log buf msg fence first dir floor sel a b frames
(path_mapped _ _ _ _ (conj CodeStart (Qz23.declaration_domain _ _ _ D)) (reached_trans _ _ _ _ _ _ Root At))
(proj2(proj1 Live)) Bounds Storage Done Run (Fin a b At Done Run Time Origin Live Next LimitA)
(fun p len S=>proj1(Sizes p len S)) LimitA). }
destruct Bounds as(_ & JL & BO & _).
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
assert(Cases:((((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84) \/
(w2n op=85 /\forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->store_memory (lower+1) a ev rec)) \/ Keep a b).
{ destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84))as[Kind|Else];[left;now left|].
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
- left;right;split;[exact Yes|].
destruct Lights as(_ & _ & _ & _ & _ & Ready & _).
exact(history_dispatch_ready start head a b L lower op 85 _ Root
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) Ready Edge0 At Fetch No Writer E Yes).
- right;exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self
ltac:(tauto) ltac:(tauto) ltac:(tauto) ltac:(tauto) ltac:(tauto) Operands Diff No85). }
destruct Cases as[Kind|Done];[|exact Done].
pose proof(ClearCache a Origin)as Away.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->copy_ready a).
{ intro Code;exact(proj1(payment_dispatch_ranges start a pre CodeStart
(reached_trans _ _ _ _ _ _ Root At) Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_intror(or_introl Code))))). }
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
destruct Bound as(hp & parts & records & zones & index & H & Frozen & Span).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own & Lo & Hi).
pose proof WordIn as(Low & High);change(w2n heap_limit)with scratchStart in Max.
destruct Kind as[Kind|(Byte85 & Memory)].
2:{ rewrite Byte85 in Fetch.
assert(Here:payment_origin L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames & Storage).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
refine(history_store_dispatch input ctxt s0 k (lower+1) a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel
D (reached_trans _ _ _ _ _ _ Root At) Fetch E Xa Fr Space (proj2 Links) _ _ (proj2(proj1 Live))
(readable_target_frame bs tx msg fence first pre a ev Eq Target) ltac:(lia) (Memory ev rec Entry Fr Space) BufA Bl _ End Storage
(runtime_subset a bs tx msg fence first sel owns R Incl) Away (fun p len0 Q=>proj2(Sizes p len0 Q)) Sponge
(runtime_subset b bs tx msg fence first _ owns (proj1(proj1(proj1 Next))) Sub)
c len addr Own ltac:(lia) WordIn).
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(dispatch_key_gap input ctxt s0 k a bs tx log D (conj CodeStart (Qz23.declaration_domain _ _ _ D))
(reached_trans _ _ _ _ _ _ Root At) Bs Ts Jname Fit). }
destruct Kind as[Kind|Byte].
2:{ rewrite Byte in Fetch.
assert(Here:payment_origin L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames & Owner & _).
exact(history_sload input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first tail l aa ak
D (reached_trans _ _ _ _ _ _ Root At) Fetch E Xa Fr Space (proj2 Links) U P ltac:(lia) BufA Owner sel Away Sizes
owns R c len addr (Incl c len Own) Own ltac:(lia) WordIn). }
refine(history_account_cell input ctxt s0 k a b (w2n op) lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D Kind Copy BufA (reached_trans _ _ _ _ _ _ Root At) U P Sponge Nest Xa Res Handles (proj2 Links) Fetch E ltac:(lia) Order addr ltac:(lia) ltac:(lia) _).
split;[reflexivity|exists owns;split;[exact R|split;[lia|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End Qz3467.

Module Qz3468.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz107e Qz3 Qz2b5 Qz1 Qz89 Qzde Qz7 Qz41a Qz18 Qz1e8d Qze1 Qz81 Qz6e3 Qz54 Qz679 Qz5 Qz1e85 Qz159 Qz8f Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import lemmas.
Import extra.
Local Definition deposit_hash_statement:=
discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key (preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Theorem protected_code_hash {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qz54.state_frame t=Qz54.state_frame fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Al & At & Tail & ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 32) val (proj1 M) eq_refl Al)as(p & P & Grow & Limit & -> & Mem & G)end.
change(heap_ptr_at s p)in P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
specialize(Grow Fit);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in *;destruct(seq_return_after q rest c last ret (frame_statement_exit q eq_refl) Tail)as(u & Hash & Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:has_word c(strlit "h")hp)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "code_len")n)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:keccak_scratch_layout c st pad frontier).
{ destruct Scratch as(St & Pd & Rest);unfold keccak_scratch_layout;unfold c;cbn [set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
destruct(returning_local_call c u None _ _ Hash)as(hbody & hls & hsh & hval & hfin & Hen & Hrun & Hframe & Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs & pc & ls & sh & v & mid & fin & _ & L & _ & Eq & Hit & Updates & ->).
pose proof(path_code _ _ (proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls sh L (set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(V:forall k w,k<>strlit "eq" ->has_word c k w ->has_word en k w).
{ intros k w Ne H;unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm & _ & Bm & _).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(full_globals_sound k _ (@preserves_key_sound F k 6)deposit_hash_statement (All k K) c u None (path_code _ _ (proj1 M)_ _ At) Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du & _ & Bu & _).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V (strlit "h")hp ltac:(discriminate) D)|split;[exact(V (strlit "code_len")n ltac:(discriminate) Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold heap_ptr_at;rewrite Ge,(Keys _ (or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+ intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+ split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St & Pad & Ast & Ap & Sp & Pf).
eapply(keccak_preserves_separate_cell c u (Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h")) st pad hp n a (path_code _ _ (proj1 M)_ _ At) St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt heap_limit);lia.
Qed.
End Qz3468.

Module Qz3469.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import lemmas.
Import extra.
Import Qzd4 Qz3 Qz1e82 Qz1e87 Qz2b5 Qz1 Qz4a Qzde Qzc14 Qz2dd Qz18 Qz2ac Qz1e8a Qz64 Qze1 Qz81 Qz6e3 Qz54 Qz679 Qze3 Qz5 Qz1e88 Qz1e85 Qz159 Qzddd Qz12a8 Qz8f Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key (preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem protected_code_account {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin /\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold set_code_account_tail in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest s _ _ (frame_statement_exit q eq_refl)Run)as(u & Copy & Tail);
pose proof(reached_child set_code_account_tail s _ _ _ _ (reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(local_account_copy_globals s u (strlit "a")hp M H Al Fit Copy)as(Au & End & _ & Fm & HighCopy).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound (strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest u _ _ (frame_statement_exit q eq_refl) Tail)as(v & Put & Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(increment_eval u _ _ _ Au)).
destruct(ProofBatch0088.Qz1e82.scalar_descriptor_store u v (increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc & G & W).
destruct(evaluate_invariants _ _ _ _ Put)as(D & _ & Bt & _).
assert(Updated:table_heap_frame s v hp(heap_next hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold heap_ptr_at;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt heap_limit);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest v _ _ (frame_statement_exit q eq_refl) Next)as(z & Commit & Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(returning_local_call v z None _ _ Commit)as(p & ls & sh & value & fin & Ent & Body & Last & Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args & Get & Look & Tick).
assert(Fs:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(function_body guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:has_word v(strlit "a")hp)by(unfold has_word;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as <-|discriminate Get].
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(return_zero_state _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _ (conj Body (conj Last _))))))).
- intros key Key;unfold has_word in Key;rewrite Loc,(frame_slot_sound (strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as <-;reflexivity.
- eapply(table_heap_frame_exit s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(full_globals_sound key _ (preserves_key_sound key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(heap_next hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import extra.
Import Parameters.
(* placed_code_updates whose Transfer callback also receives the high-memory frame (cells at or above scratchStart kept). *)
Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=set_code_updates.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->state_frame y=state_frame x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,List.In k [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->P x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem protected_code_updates t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")ptr ->has_word s(strlit "code_len")n ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If code_cache_guard code_slice_install panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]code_account_updates).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall (u v:state 64 F) w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(seq_return_after g q s t ret Exit Run)as(u & Test & Rest).
pose proof(reached_root set_code_updates s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & V & NZ & Install)| ->];[|exact Ps].
assert(Site:reached root s code_slice_install s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run code_cache_guard code_slice_install panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp & H & Al & Max).
destruct(placed_code_slice_high s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x & fin & v & tab & Visit & T & K & Val & Slot & Fm & G & Ev & Back & Hi).
assert(HS:w2n heap_limit<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(mapped_preserved _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp (reached_trans _ _ _ _ _ _ Site Visit) T K Val Slot
(Transfer s x _ _ M Fm ltac:(intros k L;apply G;cbn in L;intuition congruence)(fun a0 A0=>Hi a0 ltac:(lia)) Ps) Ev). }
assert(Address:forall key,has_word s(strlit "addr")key ->has_word u(strlit "addr")key)
by(intros key K;unfold has_word;rewrite(frame_slot_sound(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound(strlit "h") g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args & p & ls & sh & val & z & last & A & Look & Site & Ev & Body & E & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in * end.
assert(Key:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as <-;reflexivity. }
pose proof(Account _ en z val (or_introl eq_refl) Site Key (Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:has_word c(strlit "h")hash)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,has_word s(strlit "addr")key ->has_word c(strlit "addr")key)
by(intros key K;unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp & Ptr & Al & Max).
destruct(protected_code_account c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x & fin & v & Visit & Addr & Fresh & Frame & Keys & Exec & Back & Hi).
eapply(Same fin);[exact(mapped_preserved _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v (or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _ (path_mapped _ _ _ _ M Body) Frame Keys Hi Pc) Exec).
Qed.
End UpdatesHigh.
End Qz3469.

Module Qz346a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz22e9 Qz1c0c Qz8b7 Qz3 Qz1 Qz1e6f Qzd62 Qz19d2 Qz18 Qz2ac Qz673 Qz81 Qz8b8 Qz31ce Qz3469 Qz2348 Qz31cb Qz2e1a Qz15bf Qz15c3 Qz1659 Qze3 Qzf0d Qz5 Qz1e85 Qz159 Qz8c5 Qz22e7 Qz4f.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate guest_table guestAst.

Lemma history_order_step {F}(x y:state 64 F) w:history_keys x y ->history_order x w ->history_order y w.
Proof.
intros Keys (fp & sp & Fp & Sp & Rest);exists fp,sp;split;[rewrite Keys;[exact Fp|cbn;tauto]|].
split;[rewrite Keys;[exact Sp|cbn;tauto]|exact Rest].
Qed.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition history_high_sites (watch:word 64):=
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
history_order site watch ->history_keys site fin /\memory fin watch=memory site watch.

End Hash.
Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes /\caller_table_links s).

Lemma history_updates_high:
mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->w2n msg+176<=w2n packet ->
scratchStart<=w2n watch ->
history_protected_accounts root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
history_high_sites root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room High Accounts.
intros call site fin hash ptr len value At (key & Address & OwnedKey) Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links Order.
set(wide:=add_interval owns hash top).
set(reg:=fun st:state 64 F=>registered_heap st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x /\caller_table_links x) /\history_keys site x /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:owned_query 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:has_word site(strlit "addr")key)by(unfold has_word;rewrite Addr;exact Address).
refine(proj2(protected_code_updates site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec (conj (conj Init Links) (conj (fun _ _=>eq_refl) eq_refl)))).
- intros x y My E ((R & W) & K0 & Prev);split;[|split;[intros k I;rewrite (f_equal globals E:globals y=globals x);exact(K0 k I)|now rewrite (f_equal memory E:memory y=memory x)]];split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y E W).
- intros x ((((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys Hi ((R & W) & K0 & Prev);split.
2:{ split;[intros k I;rewrite Keys;[exact(K0 k I)|right;right;exact I]|now rewrite Hi]. }
split.
+ refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(payment_runtime_frame x y bs tx msg fence first wide hp next (proj1 R) Frame W).
- intros x out v tab desc Visit Tab Key Val Slot ((R & Prev) & K0 & Word0) Run.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as To.
assert(Q:owned_query 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(query_in_segment hash top hash 32 Al (aligned_heap_next _ _) (N.le_refl _) Fit a W). }
pose proof(creation_journal_reached root entry _ x log (proj1 M) Stable To J)as Names.
destruct(payment_mutable_jset x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide code_row_spec tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B)) Names Geo ltac:(unfold tx_rows,code_row_spec;cbn[List.In];tauto)
ltac:(unfold code_row_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate) Q Tab Key Val R Run Prev)as(Rt & L & Cells).
split;[exact(conj Rt L)|].
split.
+ intros k I;rewrite (commit_journal_keys _ x out v (or_intror eq_refl) (proj1(path_mapped _ _ _ _ M To)) Run k I);exact(K0 k I).
+ pose proof(runtime_tables_with_packet x bs pl rows count bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop
(runtime_table_restriction x bs tx msg fence first wide _ (fun b n B=>or_introl(Base b n B)) (proj1 R)))as Layout.
destruct Geo as(Lo & Hi & Arr & Tx & _).
exact(eq_trans(tx_jset_high root entry x out bs pl rows count bo arr tx log (BuilderKeyBuffer buf) msg fence first
code_row_spec tab hash v desc M Layout Lo ltac:(lia) (proj1 Names)(proj2 Names)
ltac:(unfold tx_rows,code_row_spec;cbn[List.In];tauto) Slot Tab Key Val To Run watch High)Word0).
- intros body x out v Kind Visit K (R & K0 & Word0) Run;pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide (fun b n O=>or_introl O) body x out v key Kind
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit)) Name Query R Run ltac:(lia) (history_order_step site x watch K0 Order))as(New & Keys & Keep).
exact(conj New(conj (fun k I=>eq_trans(Keys k I)(K0 k I))(eq_trans Keep Word0))).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End Updates.
End Qz346a.

Module Qz346b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz1 Qzd62 Qz19d2 Qz44f Qz18 Qz2ac Qz673 Qz81 Qz8b8 Qz1e8e Qz31ce Qz3468 Qz346a Qz2347 Qz15bf Qz2e10 Qze3 Qz1e Qz22e7 Qz4f.
Open Scope N_scope.

Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Theorem history_hash_high start (watch:word 64):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
scratchStart<=w2n watch ->history_high_sites root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->
forall call fin ptr len value,reached root entry (function_body guestFn_set_code)call ->
(exists key,has_word call(strlit "addr")key /\owned_query 20 owns key) ->
has_word call(strlit "code")ptr ->has_word call(strlit "code_len")len ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,call)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg call owns /\caller_table_links call ->history_order call watch ->history_keys call fin /\memory fin watch=memory call watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Low Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut (Init & Links) Order.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & Fm & Mf & TopFit & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(protected_code_hash call fin hp len _ _ _ value Mc Ptr Max Len (reached_set_code_workspace start call M Base To)Run)
as(site & last & Visit & Hash & Size & Names & H & Room & Keys & Dom & Byte & Mem & Exec & Last).
set(top:=heap_next hp(n2w 32))in *.
assert(Group:reg site(add_interval owns hp top)).
{ refine(reserve_hashed_buffer call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n sponge_frontier) Mc Init Prefix Ptr H (aligned_heap_next _ _) ltac:(lia) Room Bfloor Floor Ifloor _ Dom Byte (fun a A B=>Mem a A (or_introl B)));intros k K;apply Keys;cbn[List.In] in K |- *;tauto. }
assert(Cut':lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:caller_table_links site).
{ refine(payment_links_window call site bs tx msg fence first hp top owns hp 0 (w2n sponge_frontier)
(proj1 Init) Ptr H ltac:(lia) ltac:(left;lia) (or_intror eq_refl) _ _ Dom Byte Bfloor (or_intror Prefix) _ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a LBound High _;exact(Mem a LBound (or_introl High)). }
assert(Ks:history_keys call site)by(intros k I;apply Keys;right;right;right;right;exact I).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold has_word;rewrite Names by discriminate;exact Code) Size (Names (strlit "addr") ltac:(discriminate) ltac:(discriminate))
Small Range (proj1 Room) H Exec Cut' Group L (history_order_step _ _ _ Ks Order))as(Kf & Keep).
split.
- intros k I;rewrite(f_equal globals Last:globals fin=globals last);exact(eq_trans(Kf k I)(Ks k I)).
- rewrite (f_equal memory Last:memory fin=memory last),Keep.
destruct Room as(R1 & R2);change(w2n heap_limit<=w2n watch)in Low.
apply Mem;[|right;lia].
assert(w2n sponge_frontier<=w2n heap_limit)by(apply N.leb_le;vm_compute;reflexivity);lia.
Qed.
End Hash.
End Qz346b.

Module Qz346c.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd65 Qz8b7 Qz1b0b Qz1e6f Qz450 Qzd62 Qz44f Qz23 Qz18 Qz5d5 Qz673 Qz81 Qz2349 Qz33d3 Qz33cf Qz304c Qz5 Qz1e Qz8f2 Qz1631.
Import Qz33d4 Qz33d5 Qz31d1 Qz31d0 Qz31cf Qz15bf Qzf0d Qz670 Qz1 Qz182f Qz1659.
Import Qz3 Qz22e7.
Import Qz159 Qz4f Qz2ac.
Open Scope N_scope.

Import SourceSemantics Parameters.
Import panProps.

Import Qz346b Qz346a Qz31ce.
Local Opaque evaluate guest_table guestAst.

Theorem history_publication_high input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->protected b size) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->
journal_code root ->under_output start root en ->
reached Qz1e.entry_call start root en ->w2n msg+176<=w2n packet ->
forall x y hp len rv,reached root en(function_body guestFn_set_code)x ->
payment_code_target bs tx msg fence first x ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->
registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) ->
caller_table_links x ->
forall watch,scratchStart<=w2n watch ->history_order x watch ->
history_keys x y /\memory y watch=memory x watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Stable Origin Root Room
x fin hp len v Path (key & region & Address & Tgt & Size & Cover) Code Len Small Range Exec Cut (Rx & Catalog) Prev watch High Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(combine_runtime_regions x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:owned_query 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b l ->wide b l)
by(intros b l H;apply Sub,Protect;exact H).
refine(history_hash_high root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) wide start watch M (Qz450.declaration_base _ _ _ D) Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) High _
x fin hp len v Path (ex_intro _ key(conj Address Query)) Code Len Small Range Exec Cut (conj(conj Tables Catalog)Prev) Order).
refine(history_updates_high root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch
Me Broad Geo Names Stable Room High _).
exact(history_accounts_high input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Broad KeyEnd Geo Names Stable Origin Root Room watch High).
Qed.
End Qz346c.

Module Qz346d.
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
Import Qz1cfc Qz22eb Qz1f47 Qz8b7 Qzf0c Qz1d10 Qz1899 Qz189f Qz1a9 Qz3d1 Qz127b Qz23 Qzd52 Qz24e7 Qz24f3 Qz18 Qz1374 Qz2ac Qz5d5 Qz81 Qz22f1 Qz31db Qz335b Qz335c Qz334a Qz248c Qz2488 Qz3068 Qz306a Qz308e Qz30b5 Qz1981 Qzf0d Qz5 Qz670 Qz12ab Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem history_destruct_head (sel:word 64->N->Prop) base len watch input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev msg ->readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruct_fields s ev rec ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->heap_ptr_at s hp ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
runtime_tables_owning s bs tx msg fence first sel ->cache_clear_of sel s ->
(forall p size,sel p size ->(w2n p+size<=w2n tx \/ (p=msg /\size=176))) ->
sel base len ->contained_word base len watch ->w2n log+journal_bytes<=w2n base ->
memory t watch=memory s watch.
Proof.
intros D start builder frames U P Site Fetch Run Time (Floor & Order & Handles) Links Target Journal
(rt & sk & rest & ll & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & a & b &
(_ & _ & (Startup & _ & Access & _) & _) &
_ & (R0 & Reads & Fields & Linked) & _) Before After Chain Nest X Hp Buf C Log Stack Owner Head RT Clean Ends Reg Cell LowBase.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bs in Bs0;injection Bs0 as <-.
rewrite Ts in Ts0;injection Ts0 as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links))) Handles))). }
assert(Init:indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Head) Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/chain_regions s frames p size).
set(Inv:=fun q:S=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(history_chain_bundle_region s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Head _ RT Clean Ends C ltac:(lia) Cache).
destruct Owner as(owns & Rt & Full).
exists owns;split;[exact Rt|].
intros p r I d sz Item;exact(conj(Full ev rec tail Chain p r I d sz Item)(Stack ev rec tail Chain p r I d sz Item)). }
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(EndWatch:(w2n watch+8<=w2n tx \/ w2n watch+8<=w2n msg+176))by(unfold contained_word in Cell;destruct(Ends _ _ Reg)as[PrevBand|[-> ->]];lia).
assert(Below:w2n watch+8<=scratchStart).
{ destruct Tables as(hh & _ & _ & _ & _ & _ & Max & _ & TF & FM & MF & FH & _).
change(w2n hh<=scratchStart)in Max;lia. }
refine(history_destruction_return s watch Inv Below
(fun x y=>store_operand x y bs pl rows n bo arr tx log buf msg fence first ws kb O Before After)
frame_dispatch_call s t lower ev rec Ms (proj1(proj1 X)) (reached_root _ _) Fetch Fr Gap (executing_stack_floor s ev rec (proj1 X))
Cut (conj Seed eq_refl) _ Run).
refine(history_destruction_cases input ctxt s0 k kb ws O base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work (or_introl Reg) Cell LowBase Log (proj1 Seed) _ EndWatch Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
intros p size Rel;right;exists ev,rec;split;[now left|exact Rel].
Qed.
End Qz346d.

Module Qz346e.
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
Import Qz2f01 Qz208f Qz1f4d Qz114a Qz188a Qz1a9 Qz1b4 Qzde Qz8b1 Qz15aa Qz24e7 Qzf Qz1da Qz15af Qz81 Qz55 Qz3467 Qz2c04 Qz3395 Qz3076 Qz234e Qz234d Qz2f7a Qz15bf Qz5 Qz670 Qzc08 Qz1e Qz3b9 Qz159 Qz22e7 Qz4f.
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

Definition history_launch_words (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->
reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->List.In(w2n op)launch_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->
lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->Keep a b.

Definition history_destruct_words (s:state 64 HostMemory.HostMemory) lower:=
forall a b,reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->
(forall ev,active_child a ev ->0<cell_nat a ev 16) ->
(forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->destruct_fields a ev rec) ->
Keep a b.

Lemma history_last_writers start head lower:
reached Qz1e.entry_call start driver head ->payment_light_sites start (lower+1) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->banked_buffer_head start x) ->
history_launch_words head lower ->history_destruct_words head lower ->
history_other_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros Site (_ & _ & Ready & _) Heads Launch Destroy a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound
N93 N71 N49 N63 N59 N60 N84 Operands Diff N85.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(history_dispatch_ready start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound (fun ev A=>proj2(Operands ev A)) Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
unfold packet_writers in Writer;unfold log_bytes in NotLog;unfold launch_bytes.
cbn[List.In]in Writer,NotLog|-*.
repeat (destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End History.
End Qz346e.

Module Qz346f.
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
Import Qzd65 Qz22e9 Qz20b3 Qz22eb Qz26ec Qz8b7 Qz1e6f Qz114a Qz188a Qz189f Qz1b4 Qz3d1 Qz8b1 Qz127b Qz1aac Qzf Qz1da Qz1374 Qz1b65 Qz248f Qz5d5 Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz31db Qz2c04 Qz346d Qz346e Qz3076 Qz234e Qz3061 Qz234d Qz24bc Qz248c Qz2fa5 Qz306b Qz3068 Qz2faa Qz2fac Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz159 Qz2e95 Qz22e7 Qz4f.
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

Theorem history_destruct_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->

(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
(forall c len,sel c len ->24<=len /\w2n c+len<=w2n tx) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,payment_origin L head a (lower+1) ->cache_clear_of sel a) ->
history_destruct_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Bounds Query Sub Heads Incl Sizes Every ClearCache.
destruct Bounds as(_ & JL & BO & _).
intros a b At Fetch E Time Origin Live Next Bound Positive Fields.
pose proof(ClearCache a Origin)as Away.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
destruct Bound as(hp & parts & records & zones & index & H & Frozen & Span).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own & Lo & Hi).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Every pre History On Cut ev rec tail Chain))as Storage.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
refine(history_destruct_head sel c len addr input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp
D U P Site Fetch E ltac:(lia) Layout (proj2(proj2(proj2 Links))) (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Jname (Fields ev rec Entry Fr Space) Bl End Ca Nest Xa H BufA Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned) Storage
(runtime_subset a bs tx msg fence first sel owns R Incl) Away (fun p len0 Q=>or_introl(proj2(Sizes p len0 Q))) Own WordIn ltac:(lia)).
Qed.
End History.
End Qz346f.

Module Qz3470.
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
Import Qz27e2 Qz28e7 Qzd4 Qz3 Qz1 Qz2ee Qz1899 Qz189f Qz1a9 Qz4a Qz2c2 Qzde Qz1376 Qz3d1 Qz8b1 Qz480 Qz18 Qz2c Qz136c Qz188c Qz10 Qz1894 Qz81 Qz54 Qz2ffd Qz248c Qz474 Qz1377 Qz165f Qz5 Qz1c5c Qzc Qze63 Qz159 Qz4f Qz68.
Import Qz1576 Qz186f.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A call or creation can return locally, install a child, or raise EvmErr.
   In the last case the dispatch catch writes only above the watched word. *)
Theorem launch_handler_word op (a out:S) ev rec lower watch:
List.In op [240;241;242;244;245;250] ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n watch+8<=scratchStart ->
evaluate(frame_dispatch_call,a)=(None,out) ->lower<=clock out ->
(forall x y r,reached frame_dispatch_call a (function_body(opcode_decl op))x ->
state_frame x=state_frame a ->evaluate(function_body(opcode_decl op),x)=(Some(panSem.Return r),y) ->
lower<=clock y ->memory y watch=memory a watch) ->
(forall x y exn,reached frame_dispatch_call a (function_body(opcode_decl op))x ->
state_frame x=state_frame a ->evaluate(function_body(opcode_decl op),x)=(Some(Exception(strlit "EvmErr")exn),y) ->
lower<=clock y ->active_child y ev /\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\
empty_word y /\memory y watch=memory a watch) ->
memory out watch=memory a watch.
Proof.
intros Kind Fetch M Fe Gap Low Below Call Cut Success Failed.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry frame_dispatch_call a a out _(proj1 M)(reached_root _ _) Fetch Call)as Dispatch.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:activation_opcode op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(opcode_installed op Valid))as Fn.
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(handler_return_gen frame_dispatch_call a en z op _ _ rv (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & val & Visit & Eq & Eval & Fin).
change(memory(state_frame z)watch=memory a watch).
rewrite Fin;apply(Success x y val Visit Eq Eval).
exact(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Eval)).
- destruct(handler_exception_gen frame_dispatch_call a en z op _ _ exn (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Both:active_child (state_frame z) ev /\
FLOOKUP(globals(state_frame z))(strlit "cur_cont")=Some(ValWord rec) /\
empty_word(state_frame z) /\memory(state_frame z)watch=memory a watch).
{ rewrite Fin;apply(Failed x y exn Visit Eq Eval).
exact(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Eval)). }
destruct Both as(Ez & Cz & Bz & Keep).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(_ & Words).
rewrite(f_equal (@memory 64 _) End:memory out=memory u).
exact(eq_trans(Words watch ltac:(lia))Keep).
Qed.
End Qz3470.

Module Qz3471.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz21bf Qz2226 Qz165e Qzd4 Qz3 Qz1197 Qz3c9 Qzf98 Qz4a Qzde Qz2c8 Qz127b Qz1abc Qz473 Qz1aff Qz477 Qz18 Qz872 Qz1b1e Qz2ac Qz31e Qz81 Qz479 Qz54 Qz55 Qz3000 Qz1cc Qz5 Qz1e Qz12c1 Qz173 Qz63.
Import Qz3004 Qz1862 Qz2a43 Qz2a46 Qz235a Qz21c0 Qz21c1 Qz269e Qz68 Qz188a.
Import Qz32cb Qz222c Qz2238 Qz159 Qz1.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma launch_expand_low q (start x t:S) ev rec site args p ls rt r:
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz81.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
w2n q+8<=scratchStart ->memory t q=memory x q.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
exact(Low q).
Qed.

Lemma setup_history_watch (start s h pre:S) f0 ev rec r bs tx msg fence first q:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped start ->reached Qz1e.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->guest_arenas s ->
w2n q+8<=scratchStart ->read_watch s bs tx msg fence first q s ->
let Layout:=read_watch s bs tx msg fence first q in
(forall site name args,member_name setup_writers name=true ->name<>strlit "extend_memory" ->calls_here site name args ->
forall x p ls rt out z,reached(started_prefix(function_body f0))h site x ->
scratch_watch s ev rec (ev+n2w 112)%w x ->Layout x ->
Qz81.entry_call x name args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->finish_or_error out ->
scratch_watch s ev rec (ev+n2w 112)%w z /\Layout z) ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->Layout pre.
Proof.
intros Kind M Site Eq Fr Gap Stack Buf Arena Below Init Layout Writers Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
assert(MG:memory_globals h=memory_globals s)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ah:guest_arenas h).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals s);exact Arena. }
assert(Empty:forall y:S,Qz21bc.preserves_regions s y ev ev ev ev ev).
{ intros y owns (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro EqAddr;apply Qz68.offset_equal in EqAddr;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(watch_operand s bs tx msg fence first q x z Below (proj1 D0) Lx). }
refine(proj2(proj1(setup_prefix_watch s ev ev ev ev ev ev rec a Fr Gap Cls Hand
Layout Shift h pre f0 r Kind Mh _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At (((_ & Watch) & Lx) & B & A) Enter Eval Good.
assert(Keep:scratch_watch s ev rec a z /\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Site At Here)as(site' & Root & H).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
split;[exact(expand_scratch_watch start x z s site' ev rec args p ls rt out a (proj1 M)Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
destruct Lx as(Prev & O & R & Tr).
split.
+ exact(eq_trans(launch_expand_low q start x z ev rec site' args p ls rt out
(proj1 M)Root H Mx Fr Gap (proj1 Watch) B A Enter Eval Good Below)Prev).
+ exists O;exact(conj(proj1(launch_expand_packet O start x z ev rec site' args p ls rt out bs tx msg fence first
(proj1 M)Root H Mx Fr Gap (proj1 Watch) B A Enter Eval Good O R)) Tr).
- exact(Writers site name args W Ne Here x p ls rt out z At
(conj Watch(conj B A))Lx Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty h)(cellP_data s h ev rec a _ MG Cell))
(watch_frame s bs tx msg fence first q s h Eq Init))
(conj(buffer_data_transfer s h ev MG Buf)Ah)).
Qed.
End Qz3471.

Module Qz3472.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf0c Qz3 Qze05 Qz2e96 Qz188a Qz1a9 Qzde Qz12fd Qz127b Qz23 Qz2e97 Qz24f3 Qz1f22 Qz18 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qz22b8 Qz2f8b Qz1cc Qze3 Qze97 Qz5 Qz1e Qz173 Qz2072 Qz207b Qz1345 Qz63.
Import Qz32cb Qz32d2 Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qzd4 Qz24f0 Qz473 Qz2e99 Qz2e77 Qz2f67 Qz480 Qz1b56 Qz223b Qz2c8 Qz872 Qz31e Qz1bee.
Lemma external_site_watch (o:S) watch input ctxt s0 k lower (x z:S) bs pl rows n bo arr tx log builder msg fence first args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first ->
w2n(block_key_address bs)+64<=w2n watch ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl (key & Floor & Order & (R & C & Idx) & Addr & Lookup) Above Old.
destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(history_ext_lookup input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key
D Rp U P Lz Floor R C Idx Order Addr Lookup Run o watch Above (watch_frame o bs tx msg fence first watch x en eq_refl Old)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Run).
Qed.
End Qz3472.

Module Qz3473.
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
Import Qz223e Qzf90 Qz18 Qz81 Qz5 Qz159 Qz63.
Import Qz32cb Qz220d Qz1c51 Qzddd Qz1c58.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table guestAst.

(* Delegation pricing writes only fresh bytes after its code lookup. *)
Lemma price_watch {F}(s t o:state 64 F) ret bs tx msg fence first q:
mapped s ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,Qz81.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
guest_arenas z /\read_watch o bs tx msg fence first q z) ->
read_watch o bs tx msg fence first q t.
Proof.
intros M Run Code.
set(P:=fun z:state 64 F=>guest_arenas z /\read_watch o bs tx msg fence first q z).
refine(proj2(price_suffix s t ret P M Run _ (fun x H=>proj1 H) _ Code)).
- intros x y G D B (A & Eq & owns & R & Tr).
split.
+ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd G:globals y=globals x);exact A.
+ split;[now rewrite(f_equal fst G:memory y=memory x)|].
exists owns;exact(conj(owning_data_same x y bs tx msg fence first owns R G D B) Tr).
- intros x y (hp & stop & Frame & Keys & _)
((p & fp & sp & (Ptr & Fp & Sp) & L & _ & A & B & C & _ & Align) & Eq & owns & R & Tr).
pose proof(tracked_below x bs tx msg fence first owns hp q R (table_heap_before _ _ _ _ Frame) Tr)as Fit.
pose proof(owning_heap_frame x y bs tx msg fence first owns hp stop R Frame)as Post.
destruct Frame as[H T Al [Lo Hi] _ _ _ _ Keep].
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
split.
+ exists stop,fp,sp;split.
* unfold arena_pointers;rewrite (Keys(strlit "frame_mem_ptr")), (Keys(strlit "scratch_ptr")) by discriminate;exact(conj T(conj Fp Sp)).
* change(w2n stop<=scratchStart)in Hi.
exact(conj(N.le_trans _ _ _ L Lo)(conj Hi(conj A(conj B(conj C(conj Al Align)))))).
+ split;[exact(eq_trans(Keep q Fit)Eq)|exists owns;auto].
Qed.
End Qz3473.

Module Qz3474.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235b Qzf0c Qzd4 Qz3 Qzf6f Qz1 Qz1197 Qzf90 Qz318 Qz188a Qz1a9 Qz4a Qzde Qz12fd Qz127b Qz23 Qz12bc Qz2e73 Qz2e97 Qz473 Qz24f3 Qz24f2 Qz24ed Qz1bee Qz1f22 Qz18 Qz186f Qz2ac Qz5d5 Qz1c63 Qz31e Qz81 Qz54 Qz55 Qz22b8 Qz2f8a Qz2f88 Qz1cc Qze3 Qze97 Qz5 Qz1e Qzf73 Qz173 Qz2072 Qz207b Qz1345 Qz63 Qz4f.
Import Qz32cb Qz338b Qz3473 Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz2c8 Qz872 Qzfc Qz1b56 Qz480 Qz2386 Qz2e77 Qz2f89 Qz2f67.
Lemma launch_delegation_watch (o:S) watch mark input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(((op=244 \/op=250) /\launch_fn op=f0 /\mark=started_mark) \/
((op=241 \/op=242) /\opcode_decl op=f0 /\mark=funds_mark)) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
forall site x args p ls rt r z,reached(before_mark mark(function_body f0))e site x ->
calls_here site(strlit "calculate_delegation_cost")args ->
Qz81.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
w2n(block_key_address bs)+64<=w2n watch ->
read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U Saved Site Rd DRun Low Kind M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 site x args p ls rt r z At Here Enter Run Flow Above Old.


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
refine(price_watch en z o rv bs tx msg fence first watch Mx Run _).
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
pose proof(inner_ext_setup input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D
(reached_trans _ _ _ _ _ _ Site Rx) U Saved ltac:(lia) Floor Fe ltac:(lia)
(message_setup_same x inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
(lookup_indexes_data x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl) Order Arg0 (proj1 Range)(proj2 Range) Body)
as(Arena & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & _ & _ & Fit & Top & _) & _).
split;[exact Arena|].
exact(history_ext_watch input ctxt s0 k inner y v lower bs pl rows n bo arr tx log builder msg fence first orig
D (reached_trans _ _ _ _ _ _ Site Rx) U Saved ltac:(lia) Floor Rm Cache Idx Order Arg0 (proj1 Range)(proj2 Range) Body o watch Above
(watch_frame o bs tx msg fence first watch x inner eq_refl Old)).
Qed.
End Qz3474.

Module Qz3475.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz1862 Qzf0c Qzd4 Qz3 Qz1197 Qz2e96 Qz188a Qz1a9 Qz4a Qzde Qz12fd Qz480 Qz127b Qz23 Qzd52 Qz2e97 Qz477 Qz24f3 Qz1bee Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qz302d Qz302e Qz3031 Qz3033 Qz1cc Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz2072 Qz207b Qz1345 Qz63.
Import Qz1f22 Qz3172 Qz3471 Qz32e8 Qz32cb Qz3472 Qz3474.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma quiet_setup_watch watch input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
w2n watch+8<=scratchStart ->w2n(block_key_address bs)+64<=w2n watch ->
read_watch a bs tx msg fence first watch a ->
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
forall pre r,evaluate(started_prefix(function_body(opcode_decl op)),h)=(r,pre) ->
launch_flow r ->read_watch a bs tx msg fence first watch pre.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Below Above Init h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:launch_fn op=opcode_decl op)by(destruct Lop as[->| ->];reflexivity).
pose proof(inner_dispatch_read input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(setup_history_watch start a h pre _ ev rec r bs tx msg fence first watch Kind M Root Eq Fr Gap Ex Pb Arena Below Init _ Run Flow).
intros site f args W Ne Here x p ls rt out z At ((Sx & Bank & Cell) & Bx & Ax) Lx Enter Eval Good.
assert(SlotAbove:w2n rec<=w2n(ev+n2w 112)%w).
{ destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(early_record_writer input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)
as(((Sz & _) & Bz & Az) & Keep).
split.
{ split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep _ SlotAbove)Cell)]].
assert(B:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply Keep.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
}
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(quiet_warm_origin a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Lop Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as(Setup & Key).
exact(launch_warm_watch a x z watch ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt out
(path_mapped _ _ _ _ Mh At) Fr Setup Key Enter Eval Good Lx). }
destruct(handler_setup_writer f W Ne Nw)as[->| ->].
2:{ exact(launch_delegation_watch a watch started_mark input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low (or_introl(conj Lop(conj Lf eq_refl))) Mh Eq Fr Gap Ex Arena Lay Links W1 W2
site x args p ls rt out z At Here Enter Eval Good Above Lx). }
destruct(cut_invocation_anchor a u h x z started_mark _ site _ args p ls rt out lower Hit Body Low At Here Enter Eval)as(Lz & Rp).
destruct Lay as(Floor & Order & Ind & Handles).
refine(external_site_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt out
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ Mh At) Enter Eval Good _ Above Lx).
assert(J:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
rewrite <-Lf in At,Root,Cbk.
refine(fixed_early_handler_seed input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site (strlit "ext_code_of") args p ls rt
D U P Lop Mh Fr Floor Order J Cbk Root At _ (or_introl eq_refl) Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia.
Qed.
End Qz3475.

Module Qz3476.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf0c Qzd4 Qz3 Qzf6f Qz2e96 Qz2e76 Qz1a9 Qz4a Qzde Qz2c8 Qz206d Qz24f3 Qz24ee Qz1f22 Qz18 Qz872 Qz5d5 Qz31e Qz81 Qz479 Qz54 Qz1cc Qze97 Qz5 Qz1e Qzf73 Qz2072 Qz1345 Qz2f26 Qz63.
Import Qz3ab Qz4f.
Import Qz55 Qz1899 Qz3470 Qz3475 Qz32cb Qz2f84 Qz8f2 Qz188a Qz1c58 Qz159 Qz480.
Import lemmas.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz1bee Qz473 Qz2f3b Qz1ef4 Qzf0d Qz2f85 Qz2f86 Qz2f7b Qz2ac Qz127b Qz23 Qz2ef7 Qz2e97 Qz186f Qz2c Qz12c1 Qze3.

Lemma history_quiet_dispatch watch input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
w2n(block_key_address bs)+64<=w2n watch ->
read_watch a bs tx msg fence first watch a ->memory u watch=memory a watch.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above Init.
pose proof Init as(_ & owns & R & Tr).
pose proof Tr as(Min & _).
pose proof R as(hp & _ & _ & _ & Ptr & _ & Max & _).
pose proof(tracked_below a bs tx msg fence first owns hp watch R Ptr Tr)as End.
assert(Below:w2n watch+8<=scratchStart)by(change(w2n hp<=scratchStart)in Max;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call a(function_body f0)e ->
reached Qz1e.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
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
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Loc:launch_location ev watch 0)by(right;now rewrite(proj1 WORD_ADD_0)).
assert(Handler:forall h y r,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(r,y) ->
finish_or_error r ->memory y watch=memory a watch).
{ intros h y r At Eq Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(f_equal(@memory_globals HostMemory.HostMemory)Eq:memory_globals h=memory_globals a)as MG.
pose proof(executing_stack_data a h ev rec MG Ex)as Sh.
pose proof(buffer_data_transfer a h ev MG Pb)as Bh.
assert(Ah:guest_arenas h)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals a);exact Arena).
assert(Keep:gas_cell y watch 0=gas_cell h watch 0).
{ refine(quiet_handler_after_prefix watch 0 start h y _ ev rec r Kind (proj1 M) Root Mh Fr Gap Loc _ Sh Bh Ah Run Flow _).
- intros pre rr Pre Good;split.
+ exact(light_launch_prefix_keep start h pre h _ ev rec rr Kind (proj1 M) Root Mh Fr Gap
(WWcb h _ Kind At Root Eq) (conj(conj Sh(fun _ _=>eq_refl))(conj Bh Ah)) Pre Good).
+ unfold gas_cell;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a).
exact(proj1(quiet_setup_watch watch input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Below Above Init h At Eq pre rr Pre Good)).
- intros en mid flag Inner Live Quiet Generic Good.
pose proof(reached_trans _ _ _ _ _ _ At Inner)as Hit.
pose proof(path_mapped _ _ _ _ Ma Hit)as Me.
apply(generic_exit_pointer_at watch 0 en mid h ev rec flag Me Fr Loc Gap Live Generic Good).
intros ->.
destruct(generic_publication_records input ctxt s0 k lower en mid ev rec D
(reached_trans _ _ _ _ _ _ Site Hit)Me (proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet) U P
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Body Generic))Generic)
as(_ & child & cr & cm & _ & _ & _ & _ & _ & _ & _ & Words & _).
unfold gas_cell;rewrite(proj1 WORD_ADD_0).
exact(Words Quiet a (proj1 Ma) Site (ex_intro _ _ (ex_intro _ h(conj Kind(conj At Inner))))
bs tx msg fence first owns R watch Min (ex_intro _ hp(conj Ptr(conj End Max)))). }
unfold gas_cell in Keep;now rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a)in Keep. }
refine(launch_handler_word op a u ev rec lower watch _ Fa Ma Fr Gap (executing_stack_floor a ev rec Ex) Below Body Low _ _).
- destruct Lop as[->| ->];cbn[List.In];auto 8.
- intros h y r At Eq Run _;exact(Handler h y _ At Eq Run Logic.I).
- intros h y exn At Eq Run _.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(f_equal(@memory_globals HostMemory.HostMemory)Eq:memory_globals h=memory_globals a)as MG.
assert(Ah:guest_arenas h)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals a);exact Arena).
destruct(launch_throw_light start h y _ ev rec exn Kind (proj1 M) Root (path_mapped _ _ _ _ M Root) Fr Gap
(WWcb h _ Kind At Root Eq) (executing_stack_data a h ev rec MG Ex)(buffer_data_transfer a h ev MG Pb) Ah Run)
as((((Ev & Cur & Empty & _) & _) & _) & _).
exact(conj Ev(conj Cur(conj Empty(Handler h y _ At Eq Run eq_refl)))).
Qed.
End Qz3476.

Module Qz3477.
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
Import Qzd65 Qz22e9 Qz20b3 Qz22eb Qz26ec Qz8b7 Qz1e6f Qz114a Qz188a Qz189f Qz1b4 Qz3d1 Qz8b1 Qz127b Qz1aac Qzf Qz1da Qz1374 Qz1b65 Qz248f Qz5d5 Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz31db Qz2c04 Qz346d Qz346e Qz3076 Qz234e Qz3061 Qz234d Qz24bc Qz248c Qz2fa5 Qz306b Qz3068 Qz2faa Qz2fac Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz159 Qz2e95 Qz22e7 Qz4f.
Import Qz2f01 Qz15aa Qz1a9 Qz18 Qz3395 Qz207c Qz1cea Qz450 Qz23 Qz3476 Qz2ac.
Import Qz3b9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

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

Definition history_paid_creation_words (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->
reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(frame_dispatch_call,a)=(None,b) ->
lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->Keep a b.

Theorem history_quiet_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
history_paid_creation_words head lower ->
history_launch_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold launch_bytes in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
destruct Bound as(hp & parts & records & zones & index & H & Frozen & Span).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own & Lo & Hi).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl & Rows) & Child).
destruct(warm_links_from_rows a fl ev aa ak msg Rows Child)as(W1 & W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(cut_dispatch_arenas start a lower M (Qz450.declaration_base _ _ _ D) U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low & High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b (w2n op) ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Site E ltac:(lia) Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia) _).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[lia|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End Qz3477.

Module Qz3478.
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
Import Qz1c5b Qz4f5 Qz2a49 Qz2a50 Qz2a43 Qz21c0 Qz1 Qz44f Qz23 Qz12bc.
Import Qz2377 Qz223b Qz1862 Qz22eb Qz2240 Qz1b56 Qzf0c Qz3 Qzf6f Qz1197 Qze05 Qz2e76 Qz188a Qz1a9 Qz4a Qzde Qz2c8 Qz12fd Qz480 Qz127b Qz473 Qz24eb Qz24f3 Qz1bee Qz1f22 Qz18 Qz186f Qz872 Qz2ac Qz2ea0 Qz2e77 Qz5d5 Qze1 Qz31e Qz81 Qz54 Qz55 Qz315b Qz315d Qz315c Qze3 Qze97 Qz5 Qz1e Qz173 Qz207b Qz1345 Qz63 Qz4f.
Import Qz32ef Qz32cb Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_alive_read (o:S) watch input ctxt s0 k (en z:S) ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->
w2n watch+8<=scratchStart ->read_watch o bs tx msg fence first watch en ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start Visit U P Time Sponge Ix Addr Mode Run Below Old.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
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
assert(At:reached Qz1e.entry_call start(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
destruct(watch_frame o bs tx msg fence first watch en x eq_refl Old)as(Eq & X & Rx & Track).
destruct(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D At U P B (N.le_trans _ _ _ Time Ck) Sponge target (or_introl(conj Kp Kb)) eq_refl (proj1 I) X Rx)as(Next & Keep).
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(watch_frame o bs tx msg fence first watch last _ _ _);[reflexivity|].
refine(watch_operand o bs tx msg fence first watch y last Below _ _).
- refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal (fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
- split;[exact(eq_trans(Keep watch Track)Eq)|exists X;exact(conj Next Track)].
Qed.

Lemma paid_alive_watch (o:S) watch input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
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
forall x p ls rt res fin,reached(funds_setup 241)e site x ->
Qz81.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->finish_or_error res ->
w2n watch+8<=scratchStart ->read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch fin.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl.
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
intros Below Old.
exact(history_alive_read o watch input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _
D (reached_trans _ _ _ _ _ _ Site Rp) U Saved Lz Floor Ien Arg Range Run Below
(watch_frame o bs tx msg fence first watch x inner eq_refl Old)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End Qz3478.

Module Qz3479.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz223b Qz1b56 Qzf0c Qz3 Qz188a Qz1a9 Qzde Qz2c8 Qz12fd Qz480 Qz127b Qz23 Qz473 Qz24f3 Qz1f22 Qz18 Qz872 Qz2ac Qz2e77 Qz2e99 Qz5d5 Qz31e Qz81 Qz54 Qz55 Qz32cb Qz3472 Qz32e8 Qz3474 Qz3186 Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz207b Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma paid_setup_read_watch watch input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
w2n(block_key_address bs)+64<=w2n watch ->
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
forall x p ls rt out z,reached(funds_setup op)h site x ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->finish_or_error out ->
read_watch a bs tx msg fence first watch x ->read_watch a bs tx msg fence first watch z.
Proof.
intros D start U P Site Body Low Lop Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above h Hit Eq site f args W Ne Here x p ls rt out z At Enter Eval Good Lx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(paid_dispatch_read input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
pose proof Lay as(Floor & Order & Ind & Handles).
assert(J:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(paid_bundle_warm_origin a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Lop eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as(Setup & Key).
exact(launch_warm_watch a x z watch ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt out
(path_mapped _ _ _ _ Mh At) Fr Setup Key Enter Eval Good Lx). }
destruct(handler_setup_writer f W Ne Nw)as[->| ->].
2:{ exact(launch_delegation_watch a watch funds_mark input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low (or_intror(conj Lop(conj eq_refl eq_refl))) Mh Eq Fr Gap Ex Arena Lay Links W1 W2
site x args p ls rt out z At Here Enter Eval Good Above Lx). }
destruct(cut_invocation_anchor a u h x z funds_mark _ site _ args p ls rt out lower Hit Body Low At Here Enter Eval)as(Lz & Rp).
refine(external_site_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt out
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ Mh At) Enter Eval Good _ Above Lx).
refine(fixed_paid_handler_seed input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site (strlit "ext_code_of") args p ls rt
D U P Lop Mh Fr Floor Order J Cbk Root At _ (or_introl eq_refl) Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia.
Qed.
End Qz3479.

Module Qz347a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz2377 Qz21bf Qz223b Qz2227 Qz2a46 Qz2a43 Qz235a Qz1862 Qz22eb Qz21c0 Qz21c1 Qz1b56 Qzf0c Qz3 Qz1197 Qz318 Qz188a Qz1a9 Qzde Qz2c8 Qz12fd Qz480 Qz127b Qz1aff Qz477 Qz24f3 Qz1bee Qz18 Qz872 Qz2ac Qz2e77 Qz2ea6 Qz5d5 Qz31e Qz81 Qz54 Qz55 Qz315e Qz315f Qz3160 Qz2f67 Qz3004 Qze3 Qze97 Qz5 Qz1e Qz12c1 Qz207b Qz1345 Qz63 Qz68.
Import Qz3335 Qz3478 Qz3479 Qz32cb Qz3471 Qz8f2.
Import Qz2240.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma paid_setup_watch watch input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
w2n watch+8<=scratchStart ->w2n(block_key_address bs)+64<=w2n watch ->
read_watch a bs tx msg fence first watch a ->
forall pre r,evaluate(funds_setup op,e)=(r,pre) ->launch_flow r ->
read_watch a bs tx msg fence first watch pre.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Below Above Init pre r Run Flow.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:state_frame e=state_frame a)by exact Fe.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
set(Layout:=fun y=>read_watch a bs tx msg fence first watch y).
assert(MG:memory_globals e=memory_globals a)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ah:guest_arenas e).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,Qz21bc.preserves_regions a y ev ev ev ev ev).
{ intros y owns (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct(creation_site a ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
set(q:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec q).
{ refine(conj K(conj Unt(conj Lev _)));unfold q;split;intro EqAddr;apply Qz68.offset_equal in EqAddr;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(watch_operand a bs tx msg fence first watch x z Below (proj1 D0) Lx). }
refine(proj2(proj1(funds_prefix_watch a ev ev ev ev ev ev rec q Fr Gap Cls Hand
Layout Shift e pre _ r Kind Me _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At (((_ & Watch) & Lx) & B & A) Enter Eval Good.
assert(Keep:scratch_watch a ev rec q z /\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ SiteE At Here)as(site' & Root & H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(expand_scratch_watch start x z a site' ev rec args p ls rt out q CodeStart Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
destruct Lx as(Prev & O & R & Tr).
split.
+ exact(eq_trans(launch_expand_low watch start x z ev rec site' args p ls rt out
CodeStart Root H Mx Fr Gap (proj1 Watch) B A Enter Eval Good Below)Prev).
+ exists O;exact(conj(proj1(launch_expand_packet O start x z ev rec site' args p ls rt out bs tx msg fence first
CodeStart Root H Mx Fr Gap (proj1 Watch) B A Enter Eval Good O R)) Tr).
- assert(Wm:member_name setup_writers name=true \/name=strlit "get_account" \/op=241 /\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
split.
+ destruct(paid_target_writers x ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here
(or_introl(conj eq_refl eq_refl)) x p ls rt out z At (conj Ix eq_refl) Enter Eval Good)as(((Sz & _) & Bz & Az) & Slot).
destruct(creation_site z ev rec 112 Fr Gap Sz eq_refl)as(_ & _ & _ & _ & _ & Apart & _).
exact(conj(conj Sz(conj Apart(eq_trans Slot(proj2(proj2 Watch)))))(conj Bz Az)).
+ destruct Wm as[Wr|[->|[-> ->]]].
* exact(paid_setup_read_watch watch input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above e Rl Fe site name args Wr Ne Here x p ls rt out z At Enter Eval Good Lx).
* destruct(sender_site site)eqn:Yes.
-- exact(paid_sender_site_packet_watch a watch input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt out z At Enter Eval Good Lx).
-- exact(paid_nested_packet_watch a watch input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At Enter out z Eval Good Lx).
* exact(paid_alive_watch a watch input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here x p ls rt out z At Enter Eval Good Below Lx). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))
(watch_frame a bs tx msg fence first watch a e Eq Init))
(conj(buffer_data_transfer a e ev MG Pb)Ah)).
Qed.
End Qz347a.

Module Qz347b.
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
Import Qz32e2 Qz24c5 Qz22eb.
Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

Theorem history_switch_word (X:word 64->N->Prop) base len watch builder input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start prologue en ->
runtime_tables_owning en bs tx anchor fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n watch+8<=w2n anchor+176 ->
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
runtime_tables_owning t bs tx anchor fence first X /\memory t watch=memory s watch.
Proof.
intros D start U P Pro RX Region Cell LogEnd EndWatch Whole Cut Ev Fr Msg Live Journal From To SR RR.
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
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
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
destruct(history_transfer_word_region X base len watch input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient
D At (Preserve X RX) Region Cell LogEnd ltac:(lia) (or_intror EndWatch) Initial U P Run Time Sponge Sender Recipient
(readable_key_keep en m _ _ _ _ _ sender Preserve SR)
(readable_key_keep en m _ _ _ _ _ recipient Preserve RR)
Order ltac:(rewrite G;exact Buf) Before BeforeTx ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0))
as(_ & Own & Word).
exact(conj(Own X(Preserve X RX)) Word).
Qed.
End Qz347b.

Module Qz347c.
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



Import Qz21b8 Qz21b6 Qzd54 Qzd4 Qz12a0 Qz6ad Qz1ebf Qz170f Qz1828 Qz86c Qz8c5.
Import Qz23e4 Qz23e5 Qz182f Qz5d5 Qze50.
Import Qz21fc Qz21fe Qz2b5 Qz1c51 Qz1350 Qzddd.
Import Qze89.
Import Qz23ea Qz23eb Qz1956 Qz616 Qz2f2 Qz319 Qz450 Qz455 Qz8eb Qzad2.
Import Qz26ad Qz23e9 Qze68 Qz1218 Qz150a Qz172e Qz172f Qz23 Qz2ac Qz123e Qz18bd Qz60d Qz197f Qze1 Qz31e Qz479 Qz55 Qz1b5b Qze3 Qz1e Qz8b3.
Import Qz26ba Qz2617 Qz2618 Qzd52.
Import Qz23e7 Qz23ec.
Import Qz2373 Qz23e6 Qz23e8 Qz2680 Qz8b7 Qz3 Qz17c Qz2ee Qz3c9 Qz3c8 Qz3e4 Qz4a Qz2c2 Qzde Qz8b1 Qz3de Qz473 Qz18 Qz3dc Qz81 Qz54 Qz5 Qz12ab Qz18a1 Qz18ac Qz3db Qze63 Qz4f.
Import Qz220e Qz670 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Context (watch:word 64).
Hypothesis WatchLow:w2n bs<=w2n watch.
Hypothesis WatchHigh:w2n watch+8<=w2n msg+176.
Local Abbreviation Both:=(fun x:S=>Ready x /\memory x watch=memory pre watch).
Lemma history_paid_growth (x y:S) hp stop:
Both x ->table_heap_frame x y hp stop ->Both y.
Proof.
intros (R & K) H;split;[exact(paid_heap_growth pre bs pl rows n bo arr tx log builder msg fence first x y hp stop R H)|].
pose proof(proj1(proj1 R))as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & Top & FH & _).
pose proof(table_heap_before _ _ _ _ H)as Eq.
unfold heap_ptr_at in Ptr,Eq;rewrite Ptr in Eq;injection Eq as <-.
exact(eq_trans(table_older_words _ _ _ _ H watch ltac:(lia)) K).
Qed.
Lemma history_paid_emit input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
Both x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Both y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(history_paid_growth x y hp top Init _).
constructor;first[assumption|idtac].
- exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
- exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
- intros a Low.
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
Lemma history_paid_dispatch input ctxt s0 k (p:S) child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->active_child p child ->frame_record child ->
sourceBase<=w2n bs ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Both site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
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
pose proof(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x _ ls rt r y At (proj1 Init) Enter Run Flow)as Post.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
split;[exact Post|].
exact(eq_trans(paid_dispatch_word input ctxt s0 k p en child bs hp watch r y D Root Visit A Fr Bs Ptr Lim WatchLow ltac:(lia) Run Flow)(proj2 Init)).
Qed.
Lemma history_paid_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B (Init & Old);split.
- exact(paid_heap_data pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- exact(eq_trans(f_equal(fun m=>fst m watch)E) Old).
Qed.
Lemma history_paid_prologue input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Both s ->Both t) ->
(forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
assert(Check:checked_effects prologue_mutates prologue=true)by(vm_compute;reflexivity).
refine(checked_effects_sound prologue p Both history_paid_data prologue_mutates _ Mp _ Check p r z (reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(mutates_names f Name)as[->|[->| ->]].
- intros x b ls rt v y At Was Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good Was).
- exact(Precompile site args Here).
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
assert(B:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

exact(history_paid_emit input ctxt s0 k (set_locals ls(dec_clock x)) y child floor rv D M
(reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F (history_paid_data x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev) Body).
Qed.
Lemma history_paid_both_frame (x y:S):state_frame y=state_frame x ->Both x ->Both y.
Proof.
intros E (R & W);split.
- exact(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x y E R).
- exact(eq_trans(f_equal(fun u=>memory u watch)E) W).
Qed.
Lemma history_paid_scratch (x y:S) ev rec:
Both x ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k startup_table_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,handler_outside ev rec a ->memory y a=memory x a) ->Both y.
Proof.
intros (R & Old) Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & MF & FH & _).
pose proof(paid_scratch_post pre bs pl rows n bo arr tx log builder msg fence first x y ev rec R Fr Lo Gap Dom Byte Keys Keep)as Post.
split;[exact Post|].
transitivity(memory x watch);[|exact Old].
assert(Bound:w2n watch+8<=w2n hp)by lia.
apply Keep;destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
change(w2n heap_limit)with scratchStart in Lim;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
rewrite Eq,frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;rewrite Eq,frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma history_paid_start (s t:S) ev rec ret:
mapped s ->empty_word s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->Both z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Both t.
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
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Both before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(history_paid_both_frame z before S0 (Keep en z _ Site Entry B Logic.I)).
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
apply(history_paid_both_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
exact(history_paid_scratch st u ev rec (history_paid_both_frame z st Hst
(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R & Prev).
apply(history_paid_both_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
refine(history_paid_scratch before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qz347c.

Module Qz347d.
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
Import Qz2458 Qz23ec Qz23e9 Qz23e8 Qz2521 Qz2520 Qz172e Qz4a Qze50 Qz3de Qz8b8.
Import Qz2528 Qz2a56 Qz2a57 Qz220e Qz1862 Qz26bb.
Import Qz2373 Qz24c5 Qz21b6 Qz2a59 Qz23e6 Qz2527 Qz182f Qz8b7 Qzd4 Qz3 Qz1a9 Qzde Qz8b1 Qz23 Qz473 Qz18 Qz2ac Qz5d5 Qz3dc Qz31e Qz81 Qz11c8 Qz54 Qz55 Qz317f Qz308e Qz170f Qze3 Qzf0d Qz5 Qz12ab Qz1e Qz86c.
Import Qz2a5a Qz347b Qz347c Qzd52 Qz670 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).



Lemma history_paid_packet (X:word 64->N->Prop) base len watch input ctxt s0 k lower (en t:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start begin_generic en ->
memory_globals en=memory_globals pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(begin_generic,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys pre en bs tx msg fence first ->paid_packet_entry en t ->
runtime_tables_owning pre bs tx msg fence first X ->X base len ->contained_word base len watch ->
w2n log+journal_bytes<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->
memory t watch=memory en watch.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
Ptr & Mode & Args & Keys & Older) Owners Region Cell LogEnd WL WH.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
enough(Out:Ready final /\memory final watch=memory pre watch).
{ rewrite(f_equal fst End:memory t=memory final),(f_equal fst Data:memory en=memory pre).
exact(proj2 Out). }
refine(history_paid_start pre bs pl rows n bo arr tx log builder msg fence first watch WL WH entry final child cr out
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
rewrite Body in TimeP;cbn[snd]in TimeP.
assert(Word:memory p watch=memory pre watch).
{ destruct(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & BT & TF & FM & Top & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
rewrite(f_equal memory E:memory p=memory entry),Older by lia.
now rewrite(f_equal fst Data:memory en=memory pre). }
refine(history_paid_prologue pre bs pl rows n bo arr tx log builder msg fence first watch WL WH input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ (conj Seed Word) Body Flow TimeP _
(history_paid_dispatch pre bs pl rows n bo arr tx log builder msg fence first watch WL WH input ctxt s0 k p child D Visit A Fr Low)).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good Prev.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
destruct(readable_paid_entry_tables pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
Me Data (eq_trans Di Dom) (eq_trans Bi Byte) At Keys Older Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & K1 & K2).
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
refine(eq_trans _ (proj2 Prev)).
exact(proj2(history_switch_word X base len watch builder input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Visit (proj1(proj2 Seed) X Owners) Region Cell LogEnd WH Body TimeP A Fr (eq_trans(Cells _ _)Ptr)
(proj1 Seed) ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) K1)
(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) K2)
site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End Qz347d.

Module Qz347e.
Import Qze50 Qz2ac Qz186f.
Import Qz8b1 Qz86c Qz2a5a Qz2527 Qz2517 Qz12ab Qz2ef7 Qz3162 Qze3 Qz8b8 Qz55 Qz1862 Qz31e.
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
Import Qz1f3c Qz251e Qz1b56 Qzde Qz473 Qz1bee Qze0 Qz55 Qz3161 Qz2f3b Qz1377 Qz670 Qz4f.
Import Qz223b Qz2517 Qz22eb Qz1623 Qzf0c Qzd4 Qz3 Qz188a Qz189f Qz1a9 Qz2ef7 Qz8b1 Qz480 Qz127b Qz477 Qz24f3 Qz18 Qz186f Qz1374 Qz2c Qz2ac Qz2f2c Qz5d5 Qz81 Qz54 Qz2ffe Qz3159 Qz315a Qz3164 Qz2f7c Qz2f67 Qz1061 Qz3000 Qz2fff Qz2f69 Qz1981 Qze3 Qze97 Qz5 Qz12ab Qz1e Qz1345 Qz63.
Import Qz2f7d Qz347a Qz347d Qz32cb Qzf0d Qzd52 Qz8f2 Qz44f Qz23.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma history_paid_dispatch_word (owns:word 64->N->Prop) b len q input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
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
runtime_tables_owning a bs tx msg fence first owns ->owns b len ->contained_word b len q ->
w2n log+journal_bytes<=w2n b ->w2n(block_key_address bs)+64<=w2n b ->w2n q+8<=w2n msg+176 ->
memory u q=memory a q.
Proof.
intros D start U P Site Body Low Op Fetch Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields R Own InQ JL BL WH.
assert(Base0:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
pose proof(N.le_trans _ _ _ Base0(proj1 Lay))as Base.
pose proof InQ as(Lo & Hi).
pose proof RM as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
pose proof(proj1(proj1(proj2 Lay)))as KeyFloor.
assert(WL:w2n bs<=w2n q)by lia.
assert(Below:w2n q+8<=scratchStart)by lia.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ready:forall e,reached frame_dispatch_call a(function_body(opcode_decl op))e ->
state_frame e=state_frame a ->Qz2f2c.paid_ready e(opcode_decl op)).
{ intros e Rl Fe pre v tgt Prefix Path Data.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:active_child e ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & L).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(receipt_sender_tables input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables & Journal & Key).
exact(readable_input_rows e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key). }
enough(Keep:gas_cell u q 0=gas_cell a q 0)by(unfold gas_cell in Keep;now rewrite(proj1 WORD_ADD_0)in Keep).
refine(paid_dispatch_at q 0 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fetch Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Ready _ _ _).
- right;now rewrite(proj1 WORD_ADD_0).
- intros e Rl Fe pre rr Pre Good.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
split;[exact(proj1(paid_setup_pointer input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Good))|].
unfold gas_cell;rewrite(proj1 WORD_ADD_0).
refine(proj1(paid_setup_watch q input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Below ltac:(lia) _ pre rr Pre Good)).
split;[reflexivity|exists owns;split;[exact R|split;[exact WL|exists b,len;auto]]].
- intros e Rl Fe en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
unfold gas_cell;rewrite(proj1 WORD_ADD_0).
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:active_child e ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & L).
unfold funds_setup in Pre;rewrite Pre in RunW;injection RunW as <-;lia. }
destruct(receipt_sender_tables input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Pre Time)as(Tables & Journal & Key).
pose proof(paid_keys_from_path e pre v en ev _ tgt bs tx msg fence first Kind Me Fr Ev Path E1 Addr Key)as Keys.
pose proof(path_mapped _ _ _ _ Me Hit)as Men.
pose proof(reached_trans _ _ _ _ _ _ Rl Hit)as At.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Call))as TimeEnd.
pose proof(proj1(generic_publication_packet input ctxt s0 k lower en mid ev rec D Root Men (proj2(proj2 Bank))
Fr Gap (proj1(proj1 Bank))(or_intror Rows) U P TimeEnd Call)Rows)as Entry.
destruct(evaluate_invariants _ _ _ _ Pre)as(Dp & _ & Bp & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Me)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Hit)).
pose proof(eq_trans E2(eq_sym E1))as Same.
pose proof(proj1(paid_setup_reservations (fun _ _=>True) input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre None Pre Logic.I owns R))as Rp.
refine(history_paid_packet pre bs pl rows n bo arr tx log builder msg fence first owns b len q input ctxt s0 k lower en mid
D U P Root Same De Be _ Base Tables Journal Keys Entry Rp Own InQ JL WL WH).
unfold begin_generic;rewrite Call;exact TimeEnd.
Qed.
End Qz347e.

Module Qz347f.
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
Import Qz22e9 Qz207c Qz223b Qz208f Qz22eb Qz1f4d Qz8b7 Qz3 Qz1e6f Qz1cea Qz114a Qz450 Qz188a Qz1a9 Qz1b3 Qz1b4 Qzde Qz3d1 Qz8b1 Qz480 Qz127b Qz23 Qz15aa Qzf Qz18 Qz1da Qz1374 Qz46f Qz248f Qz5d5 Qz10 Qz15af Qze93 Qz81 Qz54 Qz55 Qz2c04 Qz3395 Qz347e Qz3477 Qz3076 Qz234e Qz3061 Qz234d Qz2f7a Qz2fa5 Qz31b3 Qz2faa Qz2fac Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qz2f7e Qz12ab Qzc08 Qz1e Qzc Qz3b9 Qz8f2 Qz159 Qz2e95 Qz22e7 Qz63 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma history_paid_fields (start head a b:state 64 HostMemory.HostMemory) Live lower (op:word 8):
reached Qz1e.entry_call start driver head ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->banked_buffer_head start x) ->
selected_transfer_targets start (lower+1) ->
history_dispatch_edge Live head a b lower ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->(w2n op=241 \/w2n op=242) ->evaluate(frame_dispatch_call,a)=(None,b) ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
placed_frame_buffer a ev ->guest_arenas a ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl (w2n op)))h ->
state_frame h=state_frame(dispatch_entry a(n2w (w2n op))) ->
forall pre,evaluate(funds_setup (w2n op),h)=(None,pre) ->lower+1<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
indexed_transfer_tables pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0).
Proof.
intros Root Heads Paid (x & pc & Prefix & Past & On & Run & Again & Time & -> & Pc & NC) Site Fetch No Op Body ev rec Ex Fr Gap Buf Arena h AtH En pre Exec Cut.
assert(Writer:List.In(w2n op)packet_writers)by(destruct Op as[->| ->];unfold packet_writers;cbn[List.In];auto 20).
set(y:=leave_dispatch(dec_clock x)b pc)in *.
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & W).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(Paid head x y j Root Prefix On Run Again ltac:(lia) (Heads x Past On ltac:(lia)) W pc b op AS (NC j)
N1 N2 ltac:(intros[I _];contradiction) NK Pc (reached_trans _ _ _ _ _ _ Root Site) Body eq_refl Fetch Op ev rec Ex Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & _ & _ & _ & Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buf Arena h pre AtH En Exec Cut))).
Qed.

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

Definition history_creation_words (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->
reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->(w2n op=240 \/w2n op=245) ->evaluate(frame_dispatch_call,a)=(None,b) ->
lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->Limit a ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->Keep a b.

Theorem history_paid_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start (lower+1) ->saved_pair_words Qz1e.entry_call start (lower+1) ->
reached Qz1e.entry_call start driver head ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
history_creation_words head lower ->
history_paid_creation_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
tauto. }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
destruct Bound as(hp & parts & records & zones & index & H & Frozen & Span).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own & Lo & Hi).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl & Rows) & Child).
destruct(warm_links_from_rows a fl ev aa ak msg Rows Child)as(W1 & W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(cut_dispatch_arenas start a (lower+1) M (Qz450.declaration_base _ _ _ D) U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low & High).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & _ & Launch & _).
pose proof(proj1(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query))))as Paid.
pose proof(history_paid_fields start head a b L lower op Root (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_ & JL & BO & _).
exact(history_paid_dispatch_word owns c len addr input ctxt s0 k (lower+1) a b (w2n op) ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Site E ltac:(lia) Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T
(readable_target_frame bs tx msg fence first pre a ev Eq Target) Jname Fields R (Incl c len Own) WordIn ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
End History.
End Qz347f.
