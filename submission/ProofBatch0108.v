From Candidate Require Import ProofBatch0094 ProofBatch0098 ProofBatch0096 ProofBatch0107 ProofBatch0099 ProofBatch0097 ProofBatch0095 ProofBatch0089 ProofBatch0044 ProofBatch0006 ProofBatch0000 ProofBatch0083 ProofBatch0076 ProofBatch0034 ProofBatch0002 ProofBatch0053 ProofBatch0054 ProofBatch0021 ProofBatch0038 ProofBatch0004 ProofBatch0007 ProofBatch0057 ProofBatch0029 ProofBatch0030 ProofBatch0003 ProofBatch0014 ProofBatch0106 ProofBatch0082 ProofBatch0022 ProofBatch0081 ProofBatch0056 ProofBatch0036 ProofBatch0001 ProofBatch0100 ProofBatch0101 ProofBatch0075 ProofBatch0013 ProofBatch0084 ProofBatch0064 ProofBatch0023 ProofBatch0080 ProofBatch0039 ProofBatch0055 ProofBatch0031 ProofBatch0058 ProofBatch0065 ProofBatch0090 ProofBatch0035 ProofBatch0040 ProofBatch0066 ProofBatch0032 ProofBatch0043 ProofBatch0011 ProofBatch0062 ProofBatch0059 ProofBatch0063 ProofBatch0071 ProofBatch0010 ProofBatch0012 ProofBatch0067 ProofBatch0077 ProofBatch0070 ProofBatch0024 ProofBatch0092 ProofBatch0073 ProofBatch0091 ProofBatch0104 ProofBatch0069 ProofBatch0051 ProofBatch0068 ProofBatch0085 ProofBatch0102 ProofBatch0093 ProofBatch0088 ProofBatch0072 ProofBatch0045 ProofBatch0103 ProofBatch0078 ProofBatch0041 ProofBatch0105 ProofBatch0025.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.

Module Qz2880.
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
Import Qz21bf Qz238f Qz2299 Qz287f Qz240c Qz2414 Qz240d Qz2407 Qz235a Qz2243 Qz2362 Qz2418 Qz1f39 Qz241b Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz188a Qz44f Qz4a Qzde Qzd52 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1e Qz3b9 Qz3c3 Qz68.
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

Theorem creation_collision_budget input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
forall w fin gas,
reached after_sender post deploy_site w ->has_word w(strlit "contract_address")ca ->
Live ev rec (ev+n2w 112)%w w ->creation_frame post w ev rec ->
(exists owns,runtime_tables_owning w bs tx msg fence first owns /\owns ca 24) ->
has_word w(strlit "create_gas")gas ->spendable w ev+w2n gas<=spendable post ev ->
evaluate(deploy_site,w)=(o,fin) ->state_frame last=state_frame fin ->
exists v final,reached after_sender post gc_t2 v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\creation_frame post v ev rec /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
has_word v(strlit "create_gas")gas /\spendable v ev+w2n gas<=spendable post ev /\
evaluate(gc_t2,v)=(o,final) /\state_frame last=state_frame final.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
w fin gas At Key L Rec (owns & R & Own) ArgGas Budget Run Exit.
destruct(run_deployable w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(deploy_account input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & FirstKeep & Rest & Done).
destruct Held as(group & Group & Field).
assert(Path:reached after_sender post deploy_checks x)by
exact(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Visit SiteX)).
set(C:=Live ev rec (ev+n2w 112)%w).
set(Hold:=fun u:S=>runtime_tables_owning u bs tx msg fence first group).
set(Ok:=fun u:S=>C u /\Hold u /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,state_frame b=state_frame a ->Ok a ->Ok b).
{ intros a b E (I & H & Keep).
refine(conj (paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal (@memory_globals HostMemory.HostMemory)E)(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)I)
(conj (owning_state_frame a b _ _ _ _ _ _ E H)_)).
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj Lx(conj Group(fun _ _=>eq_refl))).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
assert(Result:Ok exit).
{ destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Mx) KeyX Rest)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & RootRead & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries m bs tx msg fence first ca (ex_intro _ group(conj Rm Field)) Al (proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark) Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
assert(Oy:Ok y)by exact(conj Ly(conj(Res group Rm)(fun c Q=>eq_trans(Hy c Q)(High c Q)))).
destruct(Move y a Ea Oy)as(La & Ra & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path Root)) U P Time Floor Before After Fr Gap Cls Layout La RootRead)
as(Held & Hb & Lb).
exact(Move b exit Eb(conj Lb(conj(Held group Ra)(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))). }
destruct(Move exit v Done Result)as(Lv & Rv & HighV).
assert(High:forall q,w2n rec<=w2n q ->memory v q=memory w q)by
exact(fun q Q=>eq_trans(HighV q Q)(FirstKeep q Q)).
exists v,final.
refine(conj (reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj Lv(conj _(conj (ex_intro _ group(conj Rv Field))(conj _(conj _(conj Eval(eq_trans Exit End))))))))).
- intros q Q Away;rewrite High by exact Q;exact(Rec q Q Away).
- unfold has_word,v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact ArgGas.
- destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
unfold spendable,cell_nat,gas_cell;rewrite !High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);exact Budget.
Qed.
End Loss.
End Qz2880.

Module Qz2881.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c6 Qz2426 Qz27f9 Qz23c5 Qz2421 Qz1bf3 Qz2819 Qz281a Qz2832 Qzd4 Qz1ca Qz188a Qzde Qz50 Qz2c8 Qz8c Qz1b47 Qz18 Qze89 Qz48c Qz5 Qz3b9 Qz3c3 Qz1b4e Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example collision_shape:nonce_tail true=
Seq(refund_slot 184 "create_gas")(Seq refund_if_charged reject_push_tail).
Proof. reflexivity. Qed.

Local Example credit_safe:evm_free evm_quiet_fn refund_if_charged=true.
Proof. vm_compute;reflexivity. Qed.

Theorem collision_credit (s t:S) ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(nonce_tail true,s)=(r,t) ->gas_cell t ev 32=gas_cell s ev 32 /\spendable t ev<=spendable s ev.
Proof.
intros M Fr Gap St Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(refund_slot 184 "create_gas",s)=(None,u) /\
evaluate(refund_if_charged,u)=(None,v) /\evaluate(reject_push_tail,v)=(r,t)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(returning_sequence (refund_slot 184 "create_gas") _ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl Rest)as(w & B & C);exists u,w;auto.
- destruct(quiet_before_throw (refund_slot 184 "create_gas") _ s t ex(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw _ _ u t ex(proj1(mapped_preserved _ _ _ _ A M)) credit_safe Rest)as(w & B & C);exists u,w;auto. }
destruct Split as(u & v & A & B & C).
pose proof(mapped_preserved _ _ _ _ A M)as Mu.
pose proof(collision_store s u ev rec Fr Gap St A)as X.
pose proof(refund_optional_step ev rec Fr Gap u v Mu (proj1(proj1 X)) B)as Y.
pose proof(mapped_preserved _ _ _ _ B Mu)as Mv.
assert(Keep:forall i,i<>184 ->i<=192 ->gas_cell u ev i=gas_cell s ev i).
{ intros i Ne Small.
pose proof(proj1(proj1 St))as Ev.
pose proof A as E;unfold refund_slot in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:Addr;try discriminate E.
destruct(eval s (Op asm.Add[gas_load(strlit "ev")184;Var Local(strlit "create_gas")]))as[w|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:Write in E;try discriminate E.
destruct(checked_slot_word [184] (gas_addr(strlit "ev")184)
(Op asm.Add[gas_load(strlit "ev")184;Var Local(strlit "create_gas")]) s ev ptr w eq_refl Ev Addr V)
as(j & scalar & [<-|[]] & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ Addr V A))).
intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
split.
- refine(eq_trans (phrase_length reject_push_tail v t ev rec 2 r reject_push_effect Mv Fr Gap (proj1(proj1 Y)) C _) _).
+ destruct Flow as[(val & ->)|(ex & ->)];[exact Logic.I|reflexivity].
+ rewrite(optional_refund_length u v ev Mu Fr (proj1(proj1(proj1(proj1 X)))) B);apply Keep;lia.
- assert(Push:spendable t ev=spendable v ev).
{ destruct Flow as[(val & ->)|(ex & ->)].
- exact(reject_push_credit v t ev rec val Mv Fr (proj1(proj1(proj1 Y))) C).
- exact(reject_push_throw_credit v t ev rec ex Mv Fr (proj1(proj1(proj1 Y))) C). }
rewrite Push.
refine(N.le_trans _ _ _ (conditional_refund_meter u v ev Mu Fr (proj1(proj1(proj1(proj1 X)))) B) _).
unfold spendable,cell_nat;rewrite !Keep by lia;reflexivity.
Qed.
End Qz2881.

Module Qz2882.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2406 Qz2407 Qz2421 Qzd4 Qz1c1f Qz51 Qz50 Qz8c Qz8b1 Qz1b26 Qz18 Qz2c Qz81 Qz54 Qz5 Qz3b9 Qz3c3 Qz68.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.
Lemma nonce_budget_route (s t:S) ev r:
mapped s ->active_child s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(gc_t2,s)=(r,t) ->
exists hit u last,reached gc_t2 s (nonce_arm hit)u /\gas_step s u ev /\gas_locals s u /\
FLOOKUP(locals u)(strlit "create_gas")=FLOOKUP(locals s)(strlit "create_gas") /\
spendable u ev=spendable s ev /\
evaluate(nonce_arm hit,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M A F E.
destruct(nonce_split _ _ _ F E)as[(Site & Done)|(Site & Run)].
{ exists true,s,t;refine(conj Site(conj _(conj _(conj eq_refl(conj eq_refl(conj Done eq_refl))))));repeat split;intros;reflexivity. }
set(slot:=match gc_rest2 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end).
set(store:=match gc_rest2 with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot (Seq store(nonce_arm false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(nonce_arm false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached gc_t2 s (Seq store(nonce_arm false))x).
{ eapply reached_child;[exact Site|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:gas_phrase ev store)by(apply gas_write;vm_compute;reflexivity).
assert(L:gas_locals s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u & Write & Tail)|(Bad & Write)].
- destruct(G x u None M A (or_introl eq_refl)Write)as(Step & Loc).
exists false,u,last;refine(conj (reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(conj _(conj _(conj Tail eq_refl)))))).
+ intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
+ change(evaluate(panLang.Store (gas_addr(strlit "ev")72)(panLang.Const(n2w 0)),x)=(None,u))in Write.
rewrite(proj1(store_keeps_bindings _ _ _ _ Write));unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(stored_word _ _ _ _ _ _ (gas_address_eval x _ ev 72 A)
(eq_refl:eval x (panLang.Const(n2w 0))=Some(ValWord(n2w 0))) Write)as(_ & _ & Keep).
unfold spendable,cell_nat,gas_cell;rewrite !Keep by(intro Bad;apply offset_equal in Bad;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity.
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try (destruct F as[(v0 & ->)|(v0 & ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0 & ->)|(v0 & ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.
End Qz2882.

Module Qz2883.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21de Qz2373 Qz2420 Qz2406 Qz238f Qz287f Qz2882 Qz24c5 Qz2421 Qz2243 Qz2531 Qz22eb Qz182f Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz188a Qz44f Qz1a9 Qz4a Qzde Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1cf9 Qz12ab Qz1e Qz3b9 Qz3c3.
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

Definition nonce_credit_entry (post last:S) ev rec ca o gas:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\readable_key bs tx msg fence first en addr /\
Live ev rec (ev+n2w 112)%w en /\
creation_frame post en ev rec /\
has_word after(strlit "create_gas")gas /\spendable en ev+w2n gas<=spendable post ev /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_nonce_credit (x z last:S) ls rt val addr ev rec ca o gas:
code x=guest_table ->
Qz81.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists p final,reached after_sender post gc_t2 p /\has_word p(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w p /\creation_frame post p ev rec /\
(exists owns,runtime_tables_owning p bs tx msg fence first owns /\owns ca 24) /\
has_word p(strlit "create_gas")gas /\spendable p ev+w2n gas<=spendable post ev /\
evaluate(gc_t2,p)=(o,final) /\state_frame last=state_frame final) ->
nonce_credit_entry post last ev rec ca o gas.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & final & At & CA & L & Frame & (owns & R & Own) & Gas & Budget & Run & End).
pose proof(collision_sender x z p ls rt val addr C Ent A (proj1 M) At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_budget_route p final ev o Mp (proj1(proj1 St)) F Run)as(hit & u & stop & To & Step & Loc & GLoc & Paid & Arm & Exit).
assert(K:has_word u(strlit "sender_address")addr)by(unfold has_word;rewrite Loc by(right;reflexivity);exact Sender).
destruct(nonce_run u stop hit addr o (path_mapped _ _ _ _ Mp To) K F Arm)
as(en & fin & rv & after & Site & Init & Arg & Body & Out & Names & Next & Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G & D & B & W).
refine(conj(eq_trans(f_equal (@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal (@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal (@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le & _ & Hold).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj (readable_key_regions bs tx msg fence first s en addr (proj1(proj1(proj1 Le))) Key)(conj Le(conj _(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros q Q Away;exact(eq_trans(proj2(proj2(proj2 G))q Away)(Frame q Q Away)).
- unfold has_word;rewrite Names,GLoc;exact Gas.
- change(spendable(state_frame en)ev+w2n gas<=spendable post ev);rewrite Init;change(spendable u ev+w2n gas<=spendable post ev);now rewrite Paid.
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
Definition nonce_credit_exit (post last:S) ev rec ca o gas (hit:bool):Prop:=
exists u after stop addr,
Live ev rec (ev+n2w 112)%w u /\creation_frame post u ev rec /\
has_word after(strlit "create_gas")gas /\spendable after ev+w2n gas<=spendable post ev /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_nonce_credit_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
nonce_credit_entry post last ev rec ca o gas ->
exists hit,nonce_credit_exit post last ev rec ca o gas hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Frame & Gas & Budget & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(readable_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key L R Run)
as(u & t & v & At & A & KeyU & Lu & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(readable_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After Layout
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal (@memory_globals _) E:memory_globals after=memory_globals t)as Data.
pose proof(preserve_reservations_trans u t after bs tx msg fence first Keep
(preserve_reservations_frame t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros q Q Away;exact(eq_trans(Hi q Q)(Frame q Q Away)).
- split;[exact Gas|split].
+ assert(W:forall q,w2n rec<=w2n q ->memory after q=memory en q).
{ destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Q;rewrite(f_equal memory E:memory after=memory t).
exact(eq_trans(High q ltac:(lia))(Hi q Q)). }
destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
unfold spendable,cell_nat,gas_cell;rewrite !W by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);exact Budget.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(indexed_transfer_tables_same_data t after _ _ _ _ _ _ _ _ _ _ _ _ Data (f_equal memaddrs E)(f_equal be E) Tables)|].
split;[exact(executing_stack_data t after ev rec Data St)|].
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End Qz2883.

Module Qz2884.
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
Import Qz2426 Qz2405 Qz238f Qz287f Qz2880 Qz2881 Qz2883 Qz2243 Qz22eb Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz2ec Qz1893 Qz188b Qz189e Qz188a Qz44f Qz1a9 Qz4a Qzde Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz3c3 Qz68.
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

Definition creation_rejected (post last:S) ev rec:Prop:=
bank_words post last ev rec /\gas_cell last ev 32=gas_cell post ev 32 /\
spendable last ev<=spendable post ev.

Lemma creation_frame_view (post u:S) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->creation_frame post u ev rec ->
observed_equal post u ev rec /\gas_cell u ev 32=gas_cell post ev 32.
Proof.
intros (_ & Roof & _) Gap Keep.
assert(Top:w2n ev+280<=dimword 64)by(change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
split.
- intros q (Watch & _);apply Keep.
+ destruct Watch as[(i & I & ->)|Hi];[rewrite frame_slot_offset by lia|];lia.
+ intros i I;apply separated_live_slot;[exact(observation_outside ev rec q Gap Watch)|exact Top|cbn in I;lia].
- apply Keep;[rewrite frame_slot_offset by lia;lia|].
intros i I Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
Qed.

Theorem creation_collision_exit post last ev rec ca o gas:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
nonce_credit_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas true ->
creation_rejected post last ev rec.
Proof.
intros M Fr Gap Flow (u & after & stop & addr & _ & Keep & _ & Bound & _ & _ & St & Hi & _ & _ & _ & _ & Next & Run & End).
pose proof(path_mapped _ _ _ _ M Next)as Ma.
destruct(collision_credit after stop ev rec o Ma Fr Gap St Flow Run)as(Len & Debit).
pose proof(proj1(collision_refund after stop ev rec o Ma Fr Gap St Flow Run))as Bank.
destruct(creation_frame_view post after ev rec Fr Gap (fun q Q Away=>eq_trans(Hi q Q)(Keep q Q Away)))as(Obs & Size).
change(creation_rejected post (state_frame last) ev rec);rewrite End.
split.
- split;[exact(proj1 Bank)|intros q W;exact(eq_trans(proj2 Bank q W)(Obs q W))].
- split;[exact(eq_trans Len Size)|change(spendable stop ev<=spendable post ev);lia].
Qed.

Theorem creation_after_alive input ctxt s0 k sys lower kb ev rec (x z last d:S) ca o ls rt val addr:
code x=guest_table ->
Qz81.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
creation_rejected post last ev rec \/
exists gas,nonce_credit_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false.
Proof.
intros C Ent A Key post D start main Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow Alive.
destruct(creation_budget_site s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap Before After Flow Alive)as[(L & Keep & Bound)|(w & fin & gas & Site & CA & LiveW & Frame & Own & Arg & Bound & Run & End)].
- left;destruct(creation_frame_view post last ev rec Fr Gap Keep)as(Obs & Size).
exact(conj(conj(proj1(proj2(proj1(proj1 L)))) Obs)(conj Size Bound)).
- pose proof(creation_collision_budget s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb post last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Dispatch Body) U P Time Floor Order Before After Layout M Fr Gap St Al Flow
w fin gas Site CA LiveW Frame Own Arg Bound Run End)as Account.
pose proof(reach_nonce_credit s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls rt val addr ev rec ca o gas
C Ent A Key M Fr Gap Before After Flow Account)as Entry.
destruct(reach_nonce_credit_exit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec post last d ca o gas
D Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Entry)as[[] Case].
+ left;exact(creation_collision_exit post last ev rec ca o gas M Fr Gap Flow Case).
+ right;exists gas;exact Case.
Qed.
End Loss.
End Qz2884.

Module Qz2885.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz229a Qz2431 Qz2436 Qz2437 Qz242e Qz242c Qz242a Qz242b Qz2447 Qz2534 Qz182f Qz2449 Qz1f39 Qzd54 Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz1a9 Qz1c23 Qz1aad Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qze3 Qz5 Qz670 Qz12ab Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

(* Kind two startup only needs the post-message tables and the created
   address. Keep the actual caller and callee states for the gas proof. *)
Theorem creation_guard_debit input ctxt s0 k d kb (entry result:S) m ca o lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (function_body guestFn_start_child)entry ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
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
intros D start Site Route U P Time Floor Eq Layout SK Before After M T K0 Cm Kind Cell Ptr Flow EntryRun.
destruct(creation_trace_run entry result m ca o (proj1 M) Cm Kind Cell Flow EntryRun)
as(z & last & Loc & (a & b & c & mid & e & f & A & (Del & _ & rv & Done) & B &
(MarkSite & AddrC & markval & Mark) & E & (VisitE & Arg & ret & Run) & F) & Guard & Tail & Exit).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first entry a ca A T K0)as(Ta & Ka).
destruct(creation_destroy input ctxt s0 k d s a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca rv
D Site (reached_trans _ _ _ _ _ _ Route Del) Eq Layout (path_mapped _ _ _ _ M Del) Ta Ka SK Before After Done)
as(Tb & Kb & Step & HighB & MsgB).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kc0).
pose proof(path_mapped _ _ _ _ M MarkSite)as Mc.
destruct(resident_mark_created c mid bs pl rows n bo arr tx log builder msg fence first ca markval Mc Tc AddrC Kc0 Mark)
as(Tv & KeepV & HiV & WordsV).
pose proof(created_key_keep c mid bs tx msg fence first ca KeepV Kc0)as Kv.
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first mid e ca E Tv Kv)as(Te & Ke).
pose proof(reached_trans _ _ _ _ _ _ Route VisitE)as At.
pose proof(path_mapped _ _ _ _ M VisitE)as Me.
assert(Keys:creation_keys entry e).
{ intros k0 Mem;rewrite(f_equal globals E:globals e=globals mid),
(creation_writer_keys c mid guestFn_mark_account_created markval (proj1 Mc) (or_intror(or_introl eq_refl)) Mark k0 Mem),
(f_equal globals B:globals c=globals b),<-(f_equal globals A:globals a=globals entry).
exact(creation_writer_keys a b guestFn_destroy_storage rv (proj1(path_mapped _ _ _ _ M Del)) (or_introl eq_refl) Done k0 Mem). }
assert(Pass:preserves_reservations entry e bs tx msg fence first).
{ intros X H;exact(preserve_reservations_frame mid e _ _ _ _ _ E X(KeepV X
(preserve_reservations_frame b c _ _ _ _ _ B X (proj1(proj2 Step X (preserve_reservations_frame entry a _ _ _ _ _ A X H)))))). }
assert(High:forall q,scratchStart<=w2n q ->memory e q=memory entry q).
{ intros q H;rewrite(f_equal memory E:memory e=memory mid),HiV,(f_equal memory B:memory c=memory b),HighB,(f_equal memory A:memory a=memory entry);auto. }
assert(Msg:forall q,contained_word msg 176 q ->memory e q=memory entry q).
{ intros q H;rewrite(f_equal memory E:memory e=memory mid),WordsV,(f_equal memory B:memory c=memory b),MsgB,(f_equal memory A:memory a=memory entry);auto. }
pose proof(reached_return_time _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(creation_commit_entry input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D (reached_trans _ _ _ _ _ _ Site At) U P Me Te Arg Ke Floor Run (N.le_trans _ _ _ Time Bound))
as(en & fin & v & Visit & Addr & (R & Ix & Order & Links) & Kc & Own & Message & Scratch & Body & End).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(heap & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & BlockKey & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite BlockKey in BG;injection BG as <-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj1 journal_globals_fixed)) in J.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj2 journal_globals_fixed)) in Cap.
destruct(creation_commit en fin bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Me Visit) R Ix Order Links SK K Before After J Cap Addr Kc Body)
as(New & Idx & Fields & All & Keep & Hi & Words).
pose proof(eq_trans F End)as Final.
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first fin z ca Final
(conj New(conj Idx(conj Fields All))) (created_key_keep en fin _ _ _ _ _ _ Keep Kc))as(Tz & Kz).
exists z,last;split;[exact Exit|split;[exact Loc|]].
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Keys;[exact Ptr|cbn[frame_keys List.map List.In];auto 8]).
split.
{ intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(creation_writer_keys en fin guestFn_modify_state_commit v (proj1(path_mapped _ _ _ _ Me Visit))
(or_intror(or_intror eq_refl)) Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
{ intros q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch m Gm)q Low Above);exact(High q Low). }
refine(conj Tz(conj Kz(conj _(conj _(conj Guard Tail))))).
- intros X H;exact(preserve_reservations_frame fin z _ _ _ _ _ Final X(Keep X(Own X(Pass X H)))).
- intros q In;rewrite(f_equal memory Final:memory z=memory fin),Words,Message,Msg;assumption || reflexivity.
Qed.
End Entry.
End Qz2885.

Module Qz2886.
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
Import Qz21b5 Qz283b Qz242a Qz243b Qz2421 Qze4d Qze4b Qze49 Qzd4 Qz3 Qz1 Qz18 Qz67 Qz2c Qz2ac Qz81 Qz54 Qze3 Qz5 Qze4a.
Open Scope N_scope.

Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Theorem creation_gas_marks (s t:S) sp fp ca sender r gas:
mapped s ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
has_word s(strlit "contract_address")ca ->has_word s(strlit "sender_address")sender ->
has_word s(strlit "create_gas")gas ->create_flow r ->evaluate(nonce_tail false,s)=(r,t) ->
exists x z,reached(nonce_tail false)s creation_message x /\state_frame x=state_frame s /\
has_word x(strlit "contract_address")ca /\has_word x(strlit "sender_address")sender /\
has_word x(strlit "child_mark")sp /\has_word x(strlit "child_mem_mark")fp /\
has_word x(strlit "create_gas")gas /\evaluate(creation_message,x)=(r,z) /\state_frame t=state_frame z.
Proof.
intros M Sp Fp Ca Sender Gas Flow Run.
rewrite creation_tail_shape in Run|-*.
destruct(marker_binding s t (strlit "child_mark") (strlit "scratch_mark") (strlit "scratch_ptr") _ _ (proj1 M)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Flow Run)
as(a & u & last & At & Read & -> & Body & End).
rewrite Sp in Read;injection Read as <-.
destruct(marker_binding _ last (strlit "child_mem_mark") (strlit "frame_mem_mark") (strlit "frame_mem_ptr") _ _ (proj1(path_mapped _ _ _ _ M At))
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Flow Body)
as(b & x & z & Next & Get & -> & Tail & Exit).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some b)in Get;rewrite Fp in Get;injection Get as <-.
eexists;exists z;split;[exact(reached_trans _ _ _ _ _ _ At Next)|].
split;[reflexivity|];split;[|split;[|split;[|split;[|split;[|exact(conj Tail(eq_trans End Exit))]]]]].
all:unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
Lemma creation_argument_gas {F}(s:state 64 F) vs ls rt gas:
has_word s(strlit "create_gas")gas ->
extra.OPT_MMAP(eval s)creation_actuals=Some vs ->
lookup_code guest_table(strlit "child_message")vs=Some(function_body guestFn_child_message,(ls,rt)) ->
has_word(set_locals ls(dec_clock s))(strlit "gas")gas.
Proof.
intros Arg Args Look.
cbn [creation_actuals extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.

Theorem creation_message_gas (x z:S) ev sp fp ca sender r forwarded:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->
has_word x(strlit "contract_address")ca ->has_word x(strlit "sender_address")sender ->
has_word x(strlit "child_mark")sp ->has_word x(strlit "child_mem_mark")fp ->
has_word x(strlit "create_gas")forwarded ->create_flow r ->evaluate(creation_message,x)=(r,z) ->
exists m site last bank,reached creation_message x creation_begin site /\
has_word site(strlit "cm")m /\has_word site(strlit "contract_address")ca /\
has_word site(strlit "child_mark")sp /\has_word site(strlit "child_mem_mark")fp /\
memaddrs x m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals site=globals x |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 16=panSem.Word sender /\gas_cell site m 32=panSem.Word ca /\
gas_cell site m 152=gas_cell x ev 168 /\gas_cell site m 160=gas_cell x ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory x a) /\
gas_cell site m 40=panSem.Word forwarded /\gas_cell site m 48=panSem.Word bank /\
evaluate(creation_begin,site)=(r,last) /\state_frame z=state_frame last.
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark Arg Flow Run.
destruct(quiet_binding_run x z _ _ (strlit "child_message") creation_actuals creation_begin r (proj1 M)
ltac:(vm_compute;reflexivity) Flow Run)as(b & ls & rt & t & val & last & Entry & Body & Shape & Ty & Tail & End).
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(child_entry_arguments(dec_clock x) vs b ls rt Fn)as(-> & gas & bank & Typed).
destruct(creation_formals x vs ls rt sender ca Args Fn Sender Ca)as(Caller & To).
set(en:=set_locals ls(dec_clock x))in *.
destruct(child_message_inherits_access en t ev fp sp gas bank val (proj1 M) E Sp Fp Ord Parent Roof Typed Body)
as(m & -> & Valid & Low & High & A & B).
pose proof(creation_argument_gas x vs ls rt forwarded Arg Args Fn)as Input.
pose proof(proj1(proj2 Typed))as Value.
fold en in Input;unfold has_word in Input,Value;rewrite Input in Value;injection Value as <-.
destruct(constructed_child_endowment en t fp sp forwarded bank (ValWord m)
(proj1 M) Sp Fp Ord Typed Body)as(m' & [= <-] & Debit & Bank).
destruct(constructed_child_addresses en t fp sp forwarded bank sender ca (ValWord m)
(proj1 M) Sp Fp Ord Typed Caller To Body)as(m' & [= <-] & From & Dest).
destruct(child_message_globals en t fp sp (ValWord m) (proj1 M) Sp Fp Ord Body)as(m' & [= <-] & _ & _ & Globals).
destruct(constructed_child_message_footprint en t fp sp forwarded bank (ValWord m)
(proj1 M) Sp Fp Ord Typed Body)as(region & Above & Limit & Outside).
exists m,(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)),last,bank.
split;[exact(reached_child _ _ _ _ _ _ (reached_root _ _)(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Body Shape Ty))|].
split;[|split;[|split;[|split]]].
1-4:unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B(conj _(conj Debit(conj Bank(conj Tail End)))))))))))).
intros a H;apply Outside;unfold outside_allocation;lia.
Qed.
End Qz2886.

Module Qz2887.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz238f Qz2884 Qz242a Qz2886 Qz2883 Qz2421 Qz2243 Qz22eb Qz8b7 Qzd4 Qz1 Qz1893 Qz188a Qz4a Qzde Qz18 Qz2ac Qz81 Qz54 Qze3 Qzf0d Qz5 Qz1cf9 Qz12ab Qz3b9 Qz3c3.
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

Theorem creation_launch_site post last ev rec ca o gas:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->create_flow o ->
nonce_credit_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->
exists a site final m sp fp sender bank,
reached after_sender post (nonce_tail false) a /\
reached (nonce_tail false) a creation_begin site /\evaluate(creation_begin,site)=(o,final) /\
state_frame last=state_frame final /\executing_stack_state a ev rec /\
indexed_transfer_tables a bs pl rows n bo arr tx log builder msg fence first /\
readable_key bs tx msg fence first a sender /\
(exists owns,runtime_tables_owning a bs tx msg fence first owns /\owns ca 24) /\
has_word site(strlit "cm")m /\has_word site(strlit "contract_address")ca /\
has_word site(strlit "child_mark")sp /\has_word site(strlit "child_mem_mark")fp /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
globals site=globals a |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 16=panSem.Word sender /\gas_cell site m 32=panSem.Word ca /\
gas_cell site m 152=gas_cell a ev 168 /\gas_cell site m 160=gas_cell a ev 176 /\
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) /\
gas_cell site m 40=panSem.Word gas /\gas_cell site m 48=panSem.Word bank /\
observed_equal post site ev rec /\gas_cell site ev 32=gas_cell post ev 32 /\
spendable site ev+w2n gas<=spendable post ev.
Proof.
intros M Fr Gap Flow (u & a & stop & sender & _ & Keep & Arg & Bound & Held & Tables & Stack & Hi & _ & Ca & Sender & Key & Path & Run & Result).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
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
Cx Sx Mark Mem Gx Flow Body)as(m & site & final & bank & Visit & Cm & Cs & Ms & Fs & _ & Fits & Room & Gl & From & To & A & B & Outside & Gas & Bank & Tail & Exit).
rewrite G in Gl;unfold gas_cell in A,B;rewrite W in A,B,Outside.
exists a,site,final,m,sp,fp,sender,bank.
split;[exact Path|split;[exact(reached_trans _ _ _ _ _ _ At Visit)|split;[exact Tail|]]].
split;[exact(eq_trans Result(eq_trans End Exit))|].
refine(conj Stack(conj Tables(conj Key(conj Held(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Fits(conj Room(conj Cap(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Gas(conj Bank _))).
destruct(creation_frame_view post site ev rec Fr Gap
(fun q Q Away=>eq_trans(Outside q(or_intror (N.le_trans _ _ _ Cap Q)))(eq_trans(Hi q Q)(Keep q Q Away))))as(Obs & Size).
split;[exact Obs|split;[exact Size|]].
unfold spendable,cell_nat,gas_cell;rewrite !Outside by(right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);exact Bound.
Qed.
End Loss.
End Qz2887.

Module Qz2888.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz238f Qz2884 Qz242a Qz2886 Qz2883 Qz2421 Qz2243 Qz22eb Qz8b7 Qzd4 Qz1 Qz1893 Qz188a Qz4a Qzde Qz18 Qz2ac Qz81 Qz54 Qze3 Qzf0d Qz5 Qz1cf9 Qz12ab Qz3b9 Qz3c3.
Import Qz2887 Qz243d Qz3 Qz3e5 Qz2c5.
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

Theorem creation_start_gas post last ev rec ca o gas:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->create_flow o ->
nonce_credit_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->
exists a site final m sp fp sender bank r,
reached after_sender post (nonce_tail false) a /\
reached (nonce_tail false) a (function_body guestFn_start_child) site /\
evaluate(function_body guestFn_start_child,site)=(r,final) /\
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
has_word site(strlit "kind")(n2w 2) /\scalar_locals site resume_args /\
has_word site(strlit "out_start")(n2w 0) /\has_word site(strlit "out_size")(n2w 0) /\
state_frame last=state_frame final /\executing_stack_state a ev rec /\
indexed_transfer_tables a bs pl rows n bo arr tx log builder msg fence first /\
readable_key bs tx msg fence first a sender /\
(exists owns,runtime_tables_owning a bs tx msg fence first owns /\owns ca 24) /\
has_word site(strlit "cm")m /\has_word site(strlit "contract_address")ca /\
has_word site(strlit "child_mark")sp /\has_word site(strlit "child_mem_mark")fp /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
globals site=globals a |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 16=panSem.Word sender /\gas_cell site m 32=panSem.Word ca /\
gas_cell site m 152=gas_cell a ev 168 /\gas_cell site m 160=gas_cell a ev 176 /\
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) /\
gas_cell site m 40=panSem.Word gas /\gas_cell site m 48=panSem.Word bank /\
observed_equal post site ev rec /\gas_cell site ev 32=gas_cell post ev 32 /\
spendable site ev+w2n gas<=spendable post ev.
Proof.
intros M Fr Gap Flow Nonce.
destruct(creation_launch_site s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas M Fr Gap Flow Nonce)
as(a & caller & stop & m & sp & fp & sender & bank & Path & Next & Run & Exit & St & Tables & Key & Held &
Cm & Ca & Ms & Fs & Low & Fits & Room & Cap & G & From & To & A & B & Outside & Gas & Bank & Obs & Len & Budget).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Path) Next)as Mc.
destruct(creation_kind caller stop m sp fp ca o (proj1 Mc) Cm Ms Fs Ca Flow Run)
as(site & final & r & At & Eq & Msg & Kind & Mark & Mem & Start & Size & Contract & Scalar & Body & End & Result).
exists a,site,final,m,sp,fp,sender,bank,r.
refine(conj Path(conj(reached_trans _ _ _ _ _ _ Next At)(conj Body(conj Result(conj Kind(conj Scalar(conj Start(conj Size _)))))))).
refine(conj(eq_trans Exit End)(conj St(conj Tables(conj Key(conj Held _))))).
refine(conj Msg(conj Contract(conj Mark(conj Mem(conj Low(conj Fits(conj Room(conj Cap _)))))))).
rewrite (f_equal globals Eq:globals site=globals caller).
unfold observed_equal,spendable,cell_nat,gas_cell;rewrite (f_equal memory Eq:memory site=memory caller).
exact(conj G(conj From(conj To(conj A(conj B(conj Outside(conj Gas(conj Bank(conj Obs(conj Len Budget)))))))))).
Qed.
End Loss.
End Qz2888.

Module Qz2889.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz238f Qz229a Qz242d Qz2885 Qz242a Qz2883 Qz2888 Qz243f Qz24c5 Qz27e2 Qz22eb Qz1f39 Qz8b7 Qzd4 Qz2c5 Qz1 Qz1893 Qz44f Qzfb0 Qz1a9 Qz4a Qz2c2 Qzde Qze50 Qz1c23 Qz8b1 Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qzf5e Qz81 Qz54 Qze3 Qz1828 Qz5 Qz12ab Qz1e Qz3b9 Qz3c3 Qz1c7.
Import Qz182f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Theorem creation_depth_gas input ctxt s0 k d kb post last ev rec ca o gas lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->len_aligned post ev ->
aligned 3 ca ->w2n msg+176<=w2n ca ->create_flow o ->
nonce_credit_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault post last ev rec) \/
exists z final m bank rv sender sp,
o=Some(panSem.Return(ValWord(n2w 1))) /\
reached frame_dispatch_call d open_target z /\evaluate(open_target,z)=(Some(panSem.Return rv),final) /\
state_frame last=state_frame final /\Tables z /\Key z ca /\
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
empty_word z /\observed_equal post z ev rec /\len_aligned z ev /\
spendable z ev+w2n gas<=spendable post ev.
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce.
destruct(creation_start_gas s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas M Fr Gap Flow Nonce)
as(a & entry & result & m & sp & fp & sender & bank & r & Path & Next & Run & Outcome & Kind & Scalars & Start & Size & Back &
St & T & KeyA & Held & Cm & Ca & Ms & Fs & Low & Fits & Room & Cap & Gl & From & To & A & B & Outside & Gas & Bank & Obs & Length & Budget).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as At.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(creation_tables a entry _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
assert(Pass:preserves_reservations a entry bs tx msg fence first).
{ intros owns R.
refine(runtime_tables_heap_frame a entry bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
pose proof(created_key_keep a entry bs tx msg fence first ca Pass (conj Al(conj CaLow Held)))as K.
assert(Ptr:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Rflow:create_flow r)by(destruct Outcome as[(_ & Ret)|(ex & -> & ->)];[now left|right;exists ex;reflexivity]).
pose proof(reached_trans _ _ _ _ _ _ Route At)as Dispatch.
destruct(creation_guard_debit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb entry result m ca r lower
D Site Dispatch U P Time Floor Eq Layout SK Before After Me Te K Cm Kind To Ptr Rflow Run)
as(z & final & Exit & Loc & Keys & Hi & Tz & Kz & Hold & Words & Guard & Tail).
assert(High:forall q,w2n m<=w2n q ->memory z q=memory entry q)by(intros;apply Hi;lia).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Fields:forall i,i<280 ->gas_cell z ev i=gas_cell entry ev i)by(intros;apply High;rewrite frame_slot_offset by lia;lia).
pose proof(proj1 St)as(Ev & Cur & (w & Empty) & _).
assert(Active:active_child z ev)by(unfold active_child;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Ev|cbn[frame_keys List.map List.In];auto 8]).
assert(Current:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Cur|cbn[frame_keys List.map List.In];auto 8]).
assert(Em:empty_word z)by(exists w;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Empty|cbn[frame_keys List.map List.In];auto 8]).
assert(Seen:observed_equal post z ev rec).
{ intros q I;rewrite High;[exact(Obs q I)|].
destruct I as([(i & Small & ->)|Big] & _);[rewrite frame_slot_offset by lia|];lia. }
assert(Le:len_aligned z ev)by(exact(len_aligned_keep post z ev Len(eq_trans(Fields 32 ltac:(lia))Length))).
assert(Paid:spendable z ev+w2n gas<=spendable post ev)by(unfold spendable,cell_nat;rewrite !Fields by lia;exact Budget).
destruct(creation_depth entry z final m r (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm Rflow Tail)
as[(ex & Err & Same)|(rv & dep & Ret & Cell & Depth & Open & Body)].
- left;exists ex.
destruct Outcome as[(_ & val & V)|(_ & _ & V)];[rewrite Err in V;discriminate V|].
split;[now rewrite <-V|].
change(launch_fault post (state_frame last) ev rec);rewrite Back,Exit,Same.
exact(conj Active(conj Current(conj Em(conj Seen(conj Le (N.le_trans _ _ _ (N.le_add_r _ _) Paid)))))).
- right;exists z,final,m,bank,rv,sender,sp.
destruct Outcome as[(One & _)|(ex & Err & V)];[|rewrite V,Err in Ret;discriminate Ret].
rewrite Ret in Body.
refine(conj One(conj(reached_trans _ _ _ _ _ _ Dispatch(reached_trans _ _ _ _ _ _ Guard Open))(conj Body(conj(eq_trans Back Exit)(conj Tz(conj Kz _)))))).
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
End Qz2889.

Module Qz288a.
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
Import Qzd4 Qz3 Qz1 Qzd7b Qzf2 Qz4a Qz132e Qz2c2 Qzde Qz18 Qz3da Qz2c4 Qze91 Qze86 Qz49e Qze43 Qz5 Qz3b9 Qz3c3 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_open_gas (s opened entry:S) m ca ev rec child cr gas bank:
mapped s ->guest_arenas s ->empty_word s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->w2n m<=w2n ev ->gas_cell s m 32=panSem.Word ca ->
has_word s(strlit "msg")m ->has_word s(strlit "kind")(n2w 2) ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) ->
gas_cell s m 40=panSem.Word gas ->gas_cell s m 48=panSem.Word bank ->
gas_cell entry child 32=panSem.Word(n2w 0) /\spendable entry child=w2n gas.
Proof.
intros M A Em Fr Ev Prev Ptr Room Before Target Msg Kind Open G C Keep Gas Bank.
pose proof A as(hp & fp & sp & (Hp & Fp & Sp) & Ord).
rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & Floor & Low & _).
assert(P:arena_pointers s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:continuation_word s)by(exists rec;exact Prev).
pose proof(returned_frame_open_length s opened ev m fp m _ _ M Ev Msg Fp Ptr Low (or_intror(N.le_refl _)) Room (load_cell_word s m 120) Open)as CodeRoom.
destruct(frame_open_empty_buffer s opened ev(n2w 2)m _ M A Ev Cont Kind Msg Open)
as(ch & [= <-] & _ & Fc & Zero & _).
destruct(frame_open_message_memory s opened ev(n2w 2)m fp m _ gas bank _ M Ev Cont Kind Msg Fp Ptr Low(N.le_refl _)Room
(load_cell_word s m 120)CodeRoom Gas Bank Open)as(ch & _ & [= <-] & _ & Cut & _ & Charge & _).
destruct(frame_open_marks_and_spill s opened ev(n2w 2)m fp m _ gas bank _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room
(load_cell_word s m 120)CodeRoom Gas Bank Open)as(ch & [= <-] & _ & _ & _ & Spill).
pose proof(open_preserves_arenas s opened _ M A Open Logic.I)as Post.
destruct(opened_placed_stack s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(load_cell_word s m 120)CodeRoom Open Post)
as(cc & rc & [= <-] & _ & Cur & Bottom & Gap & _).
rewrite G,Cur in C;injection C as <-.
assert(Fields:forall i,i<280 ->gas_cell entry child i=gas_cell opened child i).
{ intros i I;apply Keep;intros(j & Small & Eq);apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
split;[rewrite Fields by lia;exact Zero|].
unfold spendable,cell_nat;rewrite !Fields by lia;rewrite Charge,Spill;change(w2n gas+0=w2n gas);lia.
Qed.
End Qz288a.

Module Qz288b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz27e1 Qzd4 Qz3c9 Qz1893 Qzfb0 Qzf2 Qz4a Qzde Qz8b1 Qz1fe8 Qz55 Qz5 Qz3b9 Qz3c3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma opened_launch_result (s en head last fin:S) ev rec m c r kind:
frame_record ev ->w2n rec+104<=w2n ev ->w2n m+176<=w2n rec ->
frame_record c ->w2n r+104<=w2n c ->w2n c+280<=w2n m ->
kind<>n2w 0 ->frame_link head r ev rec kind m ->
gas_cell head c 32=panSem.Word(n2w 0) ->
(forall a,w2n m<=w2n a ->memory head a=memory en a) ->
memory_globals fin=memory_globals last ->
observed_equal s en ev rec ->len_aligned en ev ->
spendable en ev+spendable head c+2<=spendable s ev ->
(active_child last c /\FLOOKUP(globals last)(strlit "cur_cont")=Some(ValWord r) /\
spendable last c<=spendable head c /\
(forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c<=w2n a) ->precompile_observed_cell_bf c a ->handler_outside c r a ->memory last a=memory head a)) ->
launch_result s fin ev rec.
Proof.
intros Fr Gap Below Fc Sep EndC Kind Link Zero High End Obs Len Credit (Al & Cl & Paid & Protect).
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
right;exists c,r,kind,m.
unfold active_child;rewrite(f_equal snd End:globals fin=globals last).
split;[exact Al|split;[exact Cl|split;[exact Fc|split;[exact Sep|split;[lia|split;[exact Kind|]]]]]].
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
lia.
Qed.
End Qz288b.

Module Qz288c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz238f Qz229a Qz2889 Qz2437 Qz2450 Qz242a Qz2883 Qz2451 Qz288a Qz2452 Qz244f Qz24c5 Qz27e2 Qz27e1 Qz288b Qz284b Qz2534 Qz2520 Qz22eb Qz182f Qz1f39 Qzd54 Qz8b7 Qzd4 Qz1893 Qz44f Qzfb0 Qz1a9 Qz4a Qz2c2 Qzde Qze50 Qz23 Qzd52 Qz3de Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz3c3 Qz1c7 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Theorem creation_start_result input ctxt s0 k d kb post last ev rec ca o gas lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->len_aligned post ev ->
aligned 3 ca ->w2n msg+176<=w2n ca ->create_flow o ->
nonce_credit_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->
observed_equal s post ev rec ->spendable post ev+2<=spendable s ev ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault s last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result s last ev rec).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce Prior Credit.
destruct(creation_depth_gas s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb post last ev rec ca o gas lower
D Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce)
as[(ex & Err & Ev & Cur & Em & Obs & Length & Debit)|
(z & done & m & bank & rv & sender & sp & Ret & Reach & Eval & Back & Tbl & K & Cm & Kind & Sc & Sp & Room & Cap &
Off & Size & Ca & Target & From & Sender & Ptr & Low & Below & Gas & Bank & Ez & Cz & Empty & Obs & Length & Budget)].
{ left;exists ex;refine(conj Err(conj Ev(conj Cur(conj Em(conj _(conj Length _)))))).
- intros q Q;exact(eq_trans(Obs q Q)(Prior q Q)).
- lia. }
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
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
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
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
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
refine(opened_launch_result s z entry final last ev rec m child cr (n2w 2) Fr Gap Below Fc Sep Cut ltac:(discriminate)
Record Zero Upper (eq_trans(f_equal (@memory_globals _) Back)End) _ Length _ Paid).
- intros q Q;exact(eq_trans(Obs q Q)(Prior q Q)).
- rewrite Total;lia.
Qed.
End Entry.
End Qz288c.

Module Qz288d.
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
Import Qz2405 Qz23f4 Qz238f Qz23f9 Qz2884 Qz288c Qz27e2 Qz27e1 Qz23c5 Qz2243 Qz1bf3 Qz22eb Qz2819 Qz1f39 Qz2832 Qz8b7 Qzd4 Qz3 Qz1 Qz1893 Qz188a Qz44f Qzfb0 Qz1a9 Qzde Qz1b47 Qzd52 Qz477 Qz18 Qzdf7 Qz5d5 Qz81 Qz8b8 Qz54 Qz6f5 Qzf86 Qze3 Qzf0d Qz5 Qz1e Qz3c3.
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

Lemma insufficient_credit (initial t:S) ev rec r:
mapped initial ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state initial ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,initial)=(r,t) -> creation_rejected initial t ev rec \/creation_warming initial t r.
Proof.
intros M Fr Gap St Flow Run.
destruct(split_comparison _ _ _ M Flow Run)as[(u & last & Eq & Rej & Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code initial),
(f_equal (@memaddrs 64 _) Eq:memaddrs u=memaddrs initial);exact M).
pose proof(refund_equal ev rec initial u Eq St)as A.
change(evaluate(reject_push_tail,u)=(r,last))in Rej.
assert(Fl:launch_flow r)by(destruct Flow as[(v & ->)|(v & ->)];[exact Logic.I|reflexivity]).
pose proof(refund_phrase_step ev rec Fr Gap _ u last 2 _ reject_push_effect Mu(proj1(proj1 A)) Rej Fl)as B.
pose proof(phrase_length _ u last ev rec 2 r reject_push_effect Mu Fr Gap (proj1(proj1 A)) Rej Fl)as Len.
split;[exact(proj1(refund_join ev rec initial u t A(refund_join ev rec u last t B
(refund_equal ev rec last t Exit(proj1(proj1 B))))))|].
change(gas_cell(state_frame t)ev 32=gas_cell(state_frame initial)ev 32 /\spendable(state_frame t)ev<=spendable(state_frame initial)ev).
rewrite Exit,<-Eq;split;[exact Len|].
change(spendable last ev<=spendable u ev).
destruct Flow as[(v & ->)|(ex & ->)].
- rewrite(reject_push_credit u last ev rec v Mu Fr (proj1(proj1(proj1 A))) Rej);reflexivity.
- rewrite(reject_push_throw_credit u last ev rec ex Mu Fr (proj1(proj1(proj1 A))) Rej);reflexivity.
Qed.

Theorem creation_sender_result input ctxt s0 k sys lower kb ev rec (x z last d:S) ca o ls rt val addr:
code x=guest_table ->
Qz81.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
state_frame d=state_frame s ->w2n msg+176<=w2n ca ->
has_word post(strlit "contract_address")ca ->warm_relative_key post(load_table(memory post)ev 168)ca ->
Live ev rec (ev+n2w 112)%w post ->
(exists owns,runtime_tables_owning post bs tx msg fence first owns /\owns ca 24) ->
len_aligned post ev ->observed_equal s post ev rec ->spendable post ev+2<=spendable s ev ->
evaluate(after_sender,post)=(o,last) ->
creation_rejected post last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault s last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\launch_result s last ev rec).
Proof.
intros C Ent A Key post D start main Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow
Eq CaLow LocalKey Safe L Held Len Prior Credit Run.
destruct(insufficient_credit post last ev rec o M Fr Gap (proj1(proj2(proj1(proj1 L)))) Flow Run)as[Bad|Warm];[now left|].
pose proof(reach_alive s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb post last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Dispatch Body) U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(reach_warm s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o M Fr Gap St
Before After LocalKey Safe L Flow Held Warm))as Alive.
destruct(creation_after_alive s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec x z last d ca o ls rt val addr
C Ent A Key D Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow Alive)as[Bad|(gas & Nonce)];[now left|].
right;exact(creation_start_result s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb post last ev rec ca o gas lower
D (reached_trans _ _ _ _ _ _ Sys Dispatch) Body U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Dispatch))
Floor Eq Layout Order Before After M Fr Gap Len Al CaLow Flow Nonce Prior Credit).
Qed.
End Loss.
End Qz288d.

Module Qz288e.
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
Import Qz2884 Qz2438 Qz242a Qz27e2 Qz27e1 Qz1bf3 Qz281a Qz2869 Qze68 Qz1 Qz1893 Qzfb0 Qzde Qz1b4b Qz477 Qz18 Qz1aee Qze6a Qz54 Qz5 Qz3c3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_stopped (s post last:S) ev rec r:
create_flow r ->observed_equal s post ev rec ->len_aligned post ev ->spendable post ev<=spendable s ev ->
creation_rejected post last ev rec ->value_exit s last ev rec r.
Proof.
intros Flow Prior Len Credit ((Stack & Obs) & Size & Debit).
pose proof(proj1 Stack)as(Ev & Cur & Em & _).
assert(Seen:observed_equal s last ev rec)by exact(fun q Q=>eq_trans(Obs q Q)(Prior q Q)).
pose proof(len_aligned_keep post last ev Len Size)as Align.
destruct Flow as[(v & ->)|(ex & ->)].
- change(launch_result s last ev rec);split;[exact Seen|split;[exact Align|left;split;[exact Ev|split;[exact Cur|lia]]]].
- change(launch_fault s last ev rec);refine(conj Ev(conj Cur(conj Em(conj Seen(conj Align _)))));lia.
Qed.

Lemma creation_tail_result (s post last u mid t:S) ev rec v r:
mapped mid ->frame_record ev ->w2n rec+104<=w2n ev ->create_flow r ->
observed_equal s post ev rec ->len_aligned post ev ->spendable post ev<=spendable s ev ->
state_frame mid=state_frame last ->
evaluate(Qz1b4b.after_started,set_var(strlit "started")v(set_locals(locals u)mid))=(r,t) ->
(creation_rejected post last ev rec \/
(v=ValWord(n2w 1) /\launch_result s last ev rec)) ->
value_exit s t ev rec r.
Proof.
intros M Fr Gap Flow Prior Len Credit Frame Tail [Reject|[-> Success]].
- apply(creation_stopped s post t ev rec r Flow Prior Len Credit).
set(x:=set_var(strlit "started")v(set_locals(locals u)mid))in *.
assert(Mx:mapped x)by exact M.
assert(Fl:launch_flow r)by(destruct Flow as[(w & ->)|(ex & ->)];[exact Logic.I|reflexivity]).
assert(Rx:creation_rejected post x ev rec)by(change(creation_rejected post (state_frame mid) ev rec);rewrite Frame;exact Reject).
destruct Rx as(B & Size & Bound).
split;[exact(started_bank_keep x t post ev rec r Mx Fr Gap B Tail Fl)|].
split;[exact(eq_trans(phrase_length _ _ _ _ _ _ _ started_tail_checked Mx Fr Gap (proj1 B) Tail Fl)Size)|].
assert(Static:checked_effects(effect_function neutral_stack_call 1)Qz1b4b.after_started=true)by reflexivity.
rewrite(proj2(neutral_stack_phrase _ _ _ ev rec _ _ Static Mx Fr (proj1(proj1 B)) Tail Fl));exact Bound.
- destruct(started_exit (set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)mid)) t r ltac:(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Tail)
as(Exit & w & ->).
change(launch_result s (state_frame t) ev rec);rewrite Exit.
change(launch_result s (state_frame mid) ev rec);rewrite Frame;exact Success.
Qed.
End Qz288e.

Module Qz288f.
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
Import Qz23f3 Qz2375 Qz241f Qz2376 Qz23f8 Qz229a Qz287c Qz242a Qz288d Qz288e Qz2243 Qz252a Qz2530 Qz251a Qz2515 Qz22eb Qz1f39 Qz2869 Qz8b7 Qzd4 Qz3 Qz1c1f Qz450 Qz1893 Qz188a Qz1386 Qz44f Qzfb0 Qz1a9 Qz8b1 Qz23 Qzd52 Qz1be1 Qz41a Qz1c1d Qze0 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qzf0d Qz5 Qz1e Qz3c3.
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

Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).

Theorem creation_generic_result input ctxt s0 k sys lower kb (d h pre u mid t:S) second r ls rt o ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d (creation_body second)h ->state_frame d=state_frame s ->state_frame h=state_frame s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Launch s ->executing_stack_state s ev rec ->create_flow r ->
let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid t r ->
Ready s h pre second ->evaluate(gc_body,en)=(o,mid) ->create_flow o ->
readable_sender_getter en mid ev bs tx msg fence first o ->
observed_equal s pre ev rec ->len_aligned pre ev ->spendable pre ev+2<=spendable s ev ->
value_exit s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl
en Exec Eq Origin Entry At Out Setup Body Flow Get Prior Len Budget.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Via)as Handler.
destruct Setup as(ev0 & rec0 & Fr & Gap & Stack0 & PreStack & Slot & _ & _ & _ & (Current & _) & _ & _ & LivePre & Early & _).
pose proof(proj1 Stack0)as(E0 & C0 & _);pose proof(proj1 Stack)as(Ev & Cur & _).
unfold active_child in E0,Ev;rewrite Ev in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
destruct Get as(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & (Key & pm & Ptr & MsgAt) & Read & Post & Tail & Exit).
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ destruct(proj1 Initial ev (proj1(proj1 Stack)))as(pm0 & addr0 & P0 & A0 & K0 & _).
destruct Current as(pm1 & addr1 & P1 & _ & A1 & B1 & _).
unfold gas_cell in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
rewrite(f_equal memory E:memory h=memory s)in P1,A1.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
rewrite P0 in P1;injection P1 as <-.
rewrite A0 in A1;injection A1 as <-.
rewrite B1 in MsgAt;now injection MsgAt as <-. }
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L & Record & Fields & Zero & Preserve & Transfer).

destruct(creation_getter_credit s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(Obs & Size & Debit).
set(post:=set_var(strlit "sender")val(set_locals(locals x)z))in *.
assert(Seen:observed_equal s post ev rec)by exact(fun q Q=>eq_trans(Obs q Q)(Prior q Q)).
pose proof(len_aligned_keep pre post ev Len Size)as AlignPost.
assert(Credit:spendable post ev+2<=spendable s ev)by(rewrite Debit;exact Budget).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
destruct(contract_allocation h u x z second ls rt val Mh Origin Entry Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(heap_fold prior ca q Hp Q)as Equal;subst q.
pose proof BeforeAlloc as((_ & _ & (((RM & _) & _) & _) & _) & _).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys Dispatch))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(reserve_address h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first
Mh ScratchH Origin Cut Exec Hp (Room Bound) Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(creation_key_ready h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak
Mh ScratchH Origin Cut Exec Hp (Room Bound) Fr Floor Link Handle)as(Allocated & Safe).

pose proof(ex_intro _ more(conj Rp(Ext ca 24 Own)):exists owns,runtime_tables_owning post bs tx msg fence first owns /\owns ca 24)as Held.
pose proof(created_key_allocated prior post bs tx msg fence first ca pl rows n bo arr log builder RM Hp Align Held)as Known.
pose proof(path_mapped _ _ _ _ Me Xsite)as Mx.
pose proof(creation_sender_result s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec x z last d ca o ls' rt' val addr
(proj1 Mx) Xentry A OriginKey D Sys Dispatch (reached_trans _ _ _ _ _ _ Via (reached_trans _ _ _ _ _ _ At Post))
U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow State (proj1(proj2 Known)) LocalKey (Transfer ca Safe)
L Held AlignPost Seen Credit Tail)as Result.
destruct Out as[(ex & -> & Err & Back)|(v & w & Return & Started & Back)].
- rewrite Body in Err;injection Err as ->.
change(value_exit s (state_frame t) ev rec (Some(Exception(strlit "EvmErr")ex)));rewrite Back,Exit.
destruct Result as[Reject|[(ex0 & _ & Fault)|(Bad & _)]];[|exact Fault|discriminate Bad].
exact(creation_stopped s post last ev rec _ Flow Seen AlignPost ltac:(lia) Reject).
- rewrite Body in Return;injection Return as ->.
change(value_exit s (state_frame t) ev rec r);rewrite Back.
refine(creation_tail_result s post last u mid w ev rec v r (mapped_preserved _ _ _ _ Body Me) Fr Gap Fl Seen AlignPost ltac:(lia) Exit Started _).
destruct Result as[Reject|[(ex & Bad & _)|(Ok & Good)]];[now left|discriminate Bad|].
injection Ok as ->;now right.
Qed.
End Loss.
End Qz288f.

Module Qz2890.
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
Import Qz238a Qz2375 Qz2376 Qz288f Qz242a Qz27e2 Qz2243 Qz252a Qz251a Qz2515 Qz1f39 Qz2869 Qz8b7 Qz3 Qz1c1f Qz1893 Qz188a Qz44f Qzfb0 Qz1a9 Qz2c2 Qz8b1 Qz23 Qzd52 Qz1c1d Qze0 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz3c3.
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

Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).

Theorem creation_guard_result input ctxt s0 k sys lower kb (d h pre u mid t:S) second r ls rt ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d (creation_body second)h ->state_frame d=state_frame s ->state_frame h=state_frame s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Launch s ->executing_stack_state s ev rec ->create_flow r ->
let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid t r ->
Ready s h pre second ->
observed_equal s pre ev rec ->len_aligned pre ev ->spendable pre ev+2<=spendable s ev ->
value_exit s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl
en Exec Eq Origin Entry At Out Setup Prior Len Budget.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Dispatch Via)))as M.
pose proof Setup as(ev0 & rec0 & Fr & _ & Stack0 & ((Ev & Cur & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail & root & stack & _ & _ & hp & _ & _ & Room & Cap & _) & _).
pose proof(proj1 Stack0)as(E0 & C0 & _);pose proof(proj1 Stack)as(Ev0 & Cur0 & _).
unfold active_child in E0,Ev0;rewrite Ev0 in E0;injection E0 as <-;rewrite Cur0 in C0;injection C0 as <-.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Good)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame t=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Run].
- pose proof(eq_trans (eq_trans (Throw ex Fail)Back)(eq_sym Eq))as Same.
assert(R: r=Some(Exception(strlit "EvmErr")ex)).
{ destruct Out as[(e & -> & Err & _)|(v & w & Ok & _)];rewrite Fail in Body;[rewrite Body in Err;injection Err as Equal;now rewrite Equal|rewrite Body in Ok;discriminate Ok]. }
subst r;change(launch_fault s (state_frame t) ev rec);rewrite Same.
refine(conj Ev(conj Cur(conj Emp(conj Prior(conj Len _))))). exact(N.le_trans _ _ _ (N.le_add_r _ _) Budget).
- exact(creation_generic_result s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb d h pre u mid t second r ls rt o ev rec
D Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl Exec Eq Origin Entry At Out Setup Body Flow
(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Run)
Prior Len Budget). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.

End Loss.
End Qz2890.

Module Qz2891.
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

Definition initial_bnd f:=arithmetic_reader 5 f ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "stack_pop").
Lemma initial_credit {F}(h t:state 64 F) stmt ev r:
checked_extra_effects (fun _=>false)(effect_function initial_bnd 5)stmt=true ->
mapped h ->frame_record ev ->active_child h ev ->
evaluate(stmt,h)=(r,t) ->launch_flow r ->spendable t ev<=spendable h ev.
Proof.
intros Kind M Fr Ev Run Flow.
set(Q:=fun x:state 64 F=>active_child x ev /\spendable x ev<=spendable h ev).
assert(Same:forall x y,memory_globals y=memory_globals x ->Q x ->Q y).
{ intros x y E;unfold Q,active_child,spendable,cell_nat,gas_cell;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x);auto. }
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(Same x z E)).
refine(proj2(checked_extra_effects_sound _ h Q T _(checked_function_invocation _ _ Q T initial_bnd _ M 5)M (fun _=>false) _ _
Kind h r t(reached_root _ _)(conj Ev(N.le_refl _))Run Flow)).
- intros site f args B Here x p ls rt rr z At (E & I) Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(reached_child _ _ _ _ _ _ At(call_child site x f args p ls rt Here Enter))as Hit.
unfold initial_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+ exact(reader_invocation _ h Q f Ar T M site args Here x p ls rt rr z At (conj E I) Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
* destruct(charge_credit_call ev _ h M Fr x args p ls rt z v Enter Hit Body E)as(V & J).
exact(conj V(N.le_trans _ _ _ J I)).
* assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Enter Fn)as ->.
exact(Same x z (charge_exception_unchanged (set_locals ls(dec_clock x)) z tag ex (proj1 Mx) Body)(conj E I)).
+ apply bool_decide_spec in Pop;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
* destruct(operand_credit _ h ev (strlit "stack_pop") M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V & J).
exact(conj V(N.le_trans _ _ _ J I)).
* pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Enter Qz1387.pop_lookup)as ->.
exact(Same x z (pop_exception_memory (set_locals ls(dec_clock x)) z tag ex (proj1 Mx) Body)(conj E I)).
- intros;discriminate.
Qed.
Lemma initial_view_keep {F} stmt (e y o:state 64 F) ev rec r:
checked_extra_effects (fun _=>false)(effect_function initial_bnd 5)stmt=true ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
access_view o ev rec e ->evaluate(stmt,e)=(r,y) ->launch_flow r ->access_view o ev rec y.
Proof.
intros Check M Fe Gap Ie Run Flow.
set(Q:=access_view o ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E _ _ (I & L);split;[exact(rjbL_data o x z ev rec E I)|].
apply(len_aligned_keep x z ev L);now rewrite(f_equal fst E:memory z=memory x). }
refine(checked_extra_effects_sound _ e Q T _(checked_function_invocation _ _ Q T initial_bnd _ M 5)M (fun _=>false) _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix & Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold initial_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+ exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At (conj Ix Len) Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(aligned_writer _ e ev rec M Fe Gap site (strlit "charge_gas") args eq_refl Here x p ls rt r0 z At(conj Sx Len) Enter Body Fl)).
+ apply bool_decide_spec in Pop;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(aligned_writer _ e ev rec M Fe Gap site (strlit "stack_pop") args eq_refl Here x p ls rt r0 z At(conj Sx Len) Enter Body Fl)).
- intros;discriminate.
Qed.
End Qz2891.

Module Qz2892.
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

Import Qz2891 Qz2375 Qz287b Qz2376 Qz1c1d Qz2389 Qze3 Qz23f3 Qz2ac.

Import Qz287a Qz1649.
Definition after_cost second:=before_mark create_mark(price_tail second).
Definition initial_part second:=before_mark after_cost_mark(creation_prefix second).
Lemma initial_cut second:prefix_target after_cost_mark [] (creation_prefix second)=Some(after_cost second).
Proof. destruct second;reflexivity. Qed.
Lemma initial_checked second:
checked_extra_effects (fun _=>false)(effect_function initial_bnd 5)(initial_part second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.
Lemma after_cost_quiet second:evm_free evm_quiet_fn(after_cost second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.

Theorem creation_early_fault {F}(s h t:state 64 F) second ev rec err:
state_frame h=state_frame s ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
access_view s ev rec s ->evaluate(creation_prefix second,h)=(Some(Exception evm_tag err),t) ->
launch_fault s t ev rec.
Proof.
intros H M Fr Gap View Run.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
pose proof(access_view_data s s h ev rec (f_equal (@memory_globals _)H) View)as Start.
destruct(throwing_prefix_path _ _ _ (initial_cut second) _ _ _ _ _ _ (reached_root _ h) Run)as[Early|(v & last & Init & Site & Body)].
- pose proof(initial_view_keep _ h t s ev rec _ (initial_checked second) Mh Fr Gap Start Early eq_refl)as
(((((Ez & Cz & Em & _) & _) & Obs) & _) & Al).
pose proof(initial_credit h t _ ev _ (initial_checked second) Mh Fr (proj1(proj1(proj1(proj1(proj1 Start))))) Early eq_refl)as Pay.
change(spendable t ev<=spendable(state_frame h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))).
- exfalso;exact(evm_free_sound(after_cost second,v)(proj1(path_mapped _ _ _ _ Mh Site))(after_cost_quiet second)_ _ Body err eq_refl).
Qed.

Lemma creation_initial_normal {F}(s h next:state 64 F) second ev rec:
state_frame h=state_frame s ->mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
access_view s ev rec s ->
caller_path after_cost_mark(price_tail second)next(creation_body second)h ->
access_view s ev rec next.
Proof.
intros H M Fr Gap View To.
destruct(before_mark_frame _ _ _ _ _ To)as(z & Exec & Same).
assert(Id:before_mark after_cost_mark(creation_body second)=initial_part second)
by(destruct second;reflexivity).
rewrite Id in Exec.
pose proof(access_view_data s s h ev rec (f_equal (@memory_globals _)H) View)as Start.
exact(access_view_data s z next ev rec (f_equal (@memory_globals _)(eq_sym Same))
(initial_view_keep _ h z s ev rec None (initial_checked second) M Fr Gap Start Exec Logic.I)).
Qed.
End Qz2892.

Module Qz2893.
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
Import Qz2824 Qz23b0 Qz235a Qzd4 Qzfb0 Qzde Qz55 Qz5 Qz3b9 Qz3c3.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fresh_creation_view (s x z:S) hp stop ev rec:
fresh_output x z hp stop ->frame_record ev ->w2n rec+104<=w2n ev ->
access_view s ev rec x ->access_view s ev rec z /\spendable z ev=spendable x ev.
Proof.
intros Out Fr Gap (((St & Obs) & Buf & Arena) & Len).
destruct(creation_site x ev rec 112 Fr Gap St eq_refl)as(_ & _ & _ & Level & Cell).
destruct(fresh_stack x z hp stop ev rec Out Fr Gap x _ Level Cell Buf Arena)as((Sz & _) & Bz & Az & Rec).
pose proof(fresh_slots x z hp stop ev rec Out Fr Gap)as Slots.
split.
2:{ unfold spendable,Qz3b9.cell_nat;rewrite !Slots by lia;reflexivity. }
refine(conj(conj(conj Sz _)(conj Bz Az))(len_aligned_keep x z ev Len(Slots 32 ltac:(lia)))).
intros a W;rewrite <-(Obs a W);destruct W as[[(i & I & ->)|Hi] _].
- exact(Rec i ltac:(lia)).
- apply(fresh_high _ _ _ _ Out);destruct Fr as(L & _);change(scratchStart<=w2n ev)in L;lia.
Qed.
End Qz2893.

Module Qz2894.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qz281e Qz3 Qz1 Qz281d Qz1c1d Qze0 Qz18 Qz2ac Qz81 Qz55 Qz5 Qz159 Qz8f Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table.
Lemma creation_pair_path (x u:S) mark target k size f args tail:
mapped x ->fills_output k size f args=true ->
mark(output_pair k size f args tail)=false ->
mark(Seq(panLang.Call(Some(None,None))f args)tail)=false ->
caller_path mark target u(output_pair k size f args tail)x ->
exists hp en b ls rt val z mid,
heap_ptr_at x hp /\w2n(heap_next hp size)<=w2n heap_limit /\
(w2n hp<=w2n heap_limit ->w2n hp+w2n size<=w2n(heap_next hp size)) /\
memory en=memory x /\globals en=globals x |+(strlit "heap_ptr",ValWord(heap_next hp size)) /\
memaddrs en=memaddrs x /\be en=be x /\has_word en k hp /\
mapped en /\Qz81.entry_call en f args b ls rt /\
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) /\
memory_globals mid=memory_globals z /\
reached(output_pair k size f args tail)x(panLang.Call(Some(None,None))f args)en /\
reached(output_pair k size f args tail)x tail mid /\
caller_path mark target u tail mid.
Proof.
intros M Fill Off1 Off2 Path.
destruct(reserve_binding_path mark target u x k One(strlit "alloc")[panLang.Const size] _ Off1 Path)
as(b & ls & rt & v & y & (vs & A & L & _) & B & More & Visit).
injection A as <-.
assert(Fd:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fd in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st y size v(proj1 M)eq_refl B)as(hp & Ptr & Room & Limit & -> & Mem & G) end.
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & Byte & _).
set(en:=set_var k(ValWord hp)(set_locals(locals x)y))in *.
destruct(caller_path_seq_inv _ _ _ _ _ _ More Off2)as(mid & Write & Rest).
destruct(ordinary_call_exit _ _ _ _ _ Write Logic.I)as(ws & p & l & sh & val & z & Args & Look & Run & _ & End).
assert(Tick:clock en<>0).
{ intro Z;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Args,Look,Z in Write;discriminate Write. }
exists hp,en,p,l,sh,val,z,mid.
refine(conj Ptr(conj Limit(conj Room(conj Mem(conj G(conj D(conj Byte(conj _ (conj (path_mapped _ _ _ _ M Visit)(conj _ (conj Run(conj _ (conj _ (conj _ Rest)))))))))))))).
- unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- exists ws;auto.
- rewrite End;reflexivity.
- exact(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _)).
- exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Write)).
Qed.
End Qz2894.

Module Qz2895.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2824 Qz23be Qz23bd Qz2388 Qz2893 Qz2894 Qz23b0 Qz23b2 Qzd4 Qz1386 Qz44f Qzde Qz41a Qz1c1d Qze0 Qz18 Qz81 Qz5 Qz3b9 Qz3c3 Qz159 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table.
Import alignment.
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Lemma creation_pair_view (s x u:S) mark target k size f args tail ev rec:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->access_view s ev rec x ->
fills_output k size f args=true ->
(size=n2w 24 -> Scratch x /\forall hp,heap_ptr_at x hp ->w2n sponge_frontier<=w2n hp) ->
mark(output_pair k size f args tail)=false ->
mark(Seq(panLang.Call(Some(None,None))f args)tail)=false ->
caller_path mark target u(output_pair k size f args tail)x ->
exists mid,reached(output_pair k size f args tail)x tail mid /\
caller_path mark target u tail mid /\access_view s ev rec mid /\spendable mid ev=spendable x ev.
Proof.
intros M Fr Gap View Fill Floor Off1 Off2 Path.
destruct(creation_pair_path x u mark target k size f args tail M Fill Off1 Off2 Path)
as(hp & en & b & ls & rt & val & z & mid & P & Cap & Fit & Mem & Gl & D & B & Key & Me & Enter & Run & Same & At & Visit & Rest).

destruct(proj2(proj2(proj1 View)))as(q & fp & sp & (H & _) & _ & Top & _).
pose proof(heap_fold x hp q P H)as Eq;subst q.
pose proof(Fit Top)as Room.
assert(Out:fresh_output x z hp(heap_next hp size)).
{ destruct(writer_destination en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(e:=set_locals ls(dec_clock en))in *.
refine(writer_fresh x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:heap_ptr_at e(heap_next hp size)).
{ change(heap_ptr_at en(heap_next hp size));unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(salt_cells e z hp val (proj1 Me) Dest _ Run).
change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
change(w2n heap_limit)with scratchStart in Cap;lia.
- destruct(Floor eq_refl)as(Scr & Low).
refine(create_address_frame e z hp (heap_next hp(n2w 24)) val Me _ Ptr ltac:(unfold heap_next;apply aligned_align) (Low hp P) Room Cap Dest Run).
change(Scratch en);unfold keccak_scratch_layout;rewrite Gl,!FLOOKUP_UPDATE;exact Scr.
- destruct(Floor eq_refl)as(Scr & Low).
refine(create2_address_frame e z hp (heap_next hp(n2w 24)) val Me _ Ptr ltac:(unfold heap_next;apply aligned_align) (Low hp P) Room Cap Dest Run).
change(Scratch en);unfold keccak_scratch_layout;rewrite Gl,!FLOOKUP_UPDATE;exact Scr. }
destruct(fresh_creation_view s x z hp _ ev rec Out Fr Gap View)as(V & Debit).
exists mid;refine(conj Visit(conj Rest(conj(access_view_data s z mid ev rec Same V)_))).
unfold spendable,Qz3b9.cell_nat,gas_cell;rewrite(f_equal fst Same:memory mid=memory z);exact Debit.
Qed.
End Qz2895.

Module Qz2896.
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

Import Qz2895 Qz282c Qz287b Qz2388 Qz2376 Qz23f3 Qz2389 Qz1c1d Qze3 Qz281d.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition expansion_rest (second:bool) :prog 64:=
match price_tail second with
|DecCall _ _ _ _ (Seq _ (Seq _ tail))=>tail
|Seq _ tail=>tail
|_=>panLang.Skip end.
Definition creation_expand second:=
Seq(discard "extend_memory"[RField 1(Var Local(strlit "x"))])(expansion_rest second).
Definition salt_args:list(exp 64):=[Var Local(strlit "saltv");Var Local(strlit "salt")].
Lemma creation_salt_path (s x u:S) second ev rec:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->access_view s ev rec x ->
caller_path ca_mark(ca_node second)u(price_tail second)x ->
exists mid,reached(price_tail second)x(creation_expand second)mid /\
caller_path ca_mark(ca_node second)u(creation_expand second)mid /\
access_view s ev rec mid /\spendable mid ev=spendable x ev.
Proof.
intros M Fr Gap View Path;destruct second.
- exact(creation_pair_view s x u ca_mark (ca_node true)(strlit "salt")(n2w 32)(strlit "u256_to_be32")
salt_args (creation_expand true) ev rec M Fr Gap View eq_refl ltac:(discriminate) eq_refl eq_refl Path).
- exists x;exact(conj(reached_root _ _)(conj Path(conj View eq_refl))).
Qed.

Theorem creation_expansion (start s x u:S) second ev rec:
mapped start ->reached Qz1e.entry_call start(price_tail second)x ->
frame_record ev ->w2n rec+104<=w2n ev ->access_view s ev rec x ->
caller_path ca_mark(ca_node second)u(price_tail second)x ->
exists mid,reached(price_tail second)x(expansion_rest second)mid /\
caller_path ca_mark(ca_node second)u(expansion_rest second)mid /\
access_view s ev rec mid /\spendable mid ev<=spendable x ev.
Proof.
intros M At Fr Gap View Path.
destruct(creation_salt_path s x u second ev rec (path_mapped _ _ _ _ M At) Fr Gap View Path)
as(y & Visit & Tail & V & Pay).
destruct(caller_path_seq_inv _ _ _ _ _ _ Tail eq_refl)as(mid & Expand & Rest).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Hit.
destruct(expansion_view start y mid s ev rec _ M (reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _)) Fr Gap V Expand)
as(_ & W & Low).
rewrite Pay in Low.
exists mid;exact(conj(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Expand))(conj Rest(conj W Low))).
Qed.
End Qz2896.

Module Qz2897.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2824 Qz23be Qz23bd Qz2388 Qz2893 Qz2894 Qz23b0 Qz23b2 Qzd4 Qz1386 Qz44f Qzde Qz41a Qz1c1d Qze0 Qz18 Qz81 Qz5 Qz3b9 Qz3c3 Qz159 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qz55.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table.
Import alignment.
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Import Qz2895 Qz23f3 Qz2376 Qz2ac Qz142c Qz4f5 Qz281e Qz1c1d.

Definition sat_start (q:prog 64):=DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "mstart")]q.
Lemma sat_start_path (x y:S) mark tail:
mapped x ->mark(sat_start tail)=false ->mark tail=true ->
caller_path mark tail y(sat_start tail)x ->memory_globals y=memory_globals x.
Proof.
intros M Off Stop Path.
destruct(reserve_binding_path mark tail y x (strlit "s")One(strlit "sat_word")[Var Local(strlit "mstart")]tail Off Path)
as(b & ls & rt & val & mid & (vs & Args & Look & _) & Run & More & Visit).
pose proof(caller_path_deterministic _ _ _ _ _ _ More(at_mark _ _ _ Stop))as ->.
rewrite(proj1 M)in Look.
exact(arithmetic_reader_sound 5(strlit "sat_word")eq_refl _ _ _ _ Look (set_locals ls(dec_clock x)) mid _ (proj1 M) Run).
Qed.

Definition address_args second:=match ca_node second with
|DecCall _ _ _ _ (Seq(panLang.Call _ _ args)_)=>args|_=>[]end.
Definition address_tail second:=if second:bool then creation_binding true else sat_start(creation_binding false).
Definition address_name(second:bool):=if second then strlit "compute_create2_contract_address" else strlit "compute_contract_address".

Theorem creation_address_view (s x u:S) second ev rec:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->access_view s ev rec x ->
Scratch x ->(forall hp,heap_ptr_at x hp ->w2n sponge_frontier<=w2n hp) ->
caller_path create_mark(creation_binding second)u(ca_node second)x ->
access_view s ev rec u /\spendable u ev=spendable x ev.
Proof.
intros M Fr Gap View Layout Floor Path.
assert(Shape:ca_node second=output_pair(strlit "ca")(n2w 24)(address_name second)(address_args second)(address_tail second))
by(destruct second;reflexivity).
rewrite Shape in Path.
destruct(creation_pair_view s x u create_mark (creation_binding second)(strlit "ca")(n2w 24)
(address_name second)(address_args second)(address_tail second)ev rec M Fr Gap View
ltac:(destruct second;reflexivity)(fun _=>conj Layout Floor)eq_refl eq_refl Path)as(mid & Visit & Tail & V & Pay).
assert(Same:memory_globals u=memory_globals mid).
{ destruct second.
- pose proof(caller_path_deterministic _ _ _ _ _ _ Tail(at_mark create_mark (creation_binding true) mid eq_refl))as ->;reflexivity.
- exact(sat_start_path mid u create_mark (creation_binding false)
(path_mapped _ _ _ _ M Visit)eq_refl eq_refl Tail). }
split;[exact(access_view_data s mid u ev rec Same V)|].
unfold spendable,Qz3b9.cell_nat,gas_cell;rewrite(f_equal fst Same:memory u=memory mid);exact Pay.
Qed.
End Qz2897.

Module Qz2898.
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
Import Qz238a Qz2375 Qz2376 Qz288f Qz242a Qz27e2 Qz2243 Qz252a Qz251a Qz2515 Qz1f39 Qz2869 Qz8b7 Qz3 Qz1c1f Qz1893 Qz188a Qz44f Qzfb0 Qz1a9 Qz2c2 Qz8b1 Qz23 Qzd52 Qz1c1d Qze0 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz3c3.
Import Qz2890 Qz2892 Qz2824 Qz287b Qzde Qz1649 Qz1c22 Qz1c20.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qz287a Qz2896 Qz2897 Qz23f3 Qz2389 Qz2820 Qz142c Qz1941 Qzfc Qz44e Qz17c Qz41a Qz4f Qz159 Qz23b6 Qz1386 Qz1321 Qz1323 Qz23b8 Qz2893.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Definition after_expansion_meter (s h:S) second ev rec:Prop:=
forall next x,caller_path after_cost_mark(price_tail second)next(creation_body second)h ->
caller_path ca_mark(ca_node second)x(creation_body second)h ->
caller_path ca_mark(ca_node second)x(price_tail second)next ->
access_view s ev rec next ->access_view s ev rec x /\spendable x ev<=spendable next ev.

Import Qz1b3c Qz55 Qzd4.
Lemma create2_middle (start s h:S) ev rec:
mapped start ->reached Qz1e.entry_call start(creation_body true)h ->
frame_record ev ->w2n rec+104<=w2n ev ->after_expansion_meter s h true ev rec.
Proof.
intros M At Fr Gap next x Early To More View.
pose proof(cut_path_reaches _ _ _ _ _ Early)as First.
destruct(creation_expansion start s next x true ev rec M (reached_trans _ _ _ _ _ _ At First) Fr Gap View More)
as(mid & Visit & Tail & Vm & Paid).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ First Visit)))as Mm.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Tail eq_refl)as(v & Val & Path).
pose proof(sat_start_path (set_var(strlit "msg")v mid)x ca_mark(ca_node true) Mm eq_refl eq_refl Path)as E.
change(memory_globals x=memory_globals mid)in E.
split;[exact(access_view_data s mid x ev rec E Vm)|].
unfold spendable,Qz3b9.cell_nat,gas_cell;rewrite(f_equal fst E:memory x=memory mid);exact Paid.
Qed.

Theorem creation_post_charge (start s h u next pre:S) second ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
mapped start ->reached Qz1e.entry_call start(creation_body second)h ->
Scratch h ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
caller_path after_cost_mark(price_tail second)next(creation_body second)h ->
access_view s ev rec next ->
evaluate(creation_prefix second,h)=(None,pre) ->
readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->
after_expansion_meter s h second ev rec ->
observed_equal s pre ev rec /\len_aligned pre ev /\spendable pre ev<=spendable next ev.
Proof.
intros M At ScratchH Floor Fr Gap Stack Path Early View Exec Ready Middle.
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

destruct(before_mark_frame _ _ _ _ _ To)as(prior & Prior & Same).
assert(Id:before_mark ca_mark(creation_body second)=creation_cut true second)by(destruct second;reflexivity).
rewrite Id in Prior.
destruct Ready as(ev0 & rec0 & _ & _ & Stack0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & PriorLive & _).
pose proof(proj1 Stack0)as(E0 & C0 & _);pose proof(proj1 Stack)as(Ev & Cur & _).
unfold active_child in E0,Ev;rewrite Ev in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
assert(Low:forall hp,heap_ptr_at x hp ->w2n sponge_frontier<=w2n hp).
{ intros hp P.
pose proof(PriorLive prior Prior)as((_ & _ & (Ix & _) & _) & _).
destruct(lookup_layout_exists prior _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(q & old & fresh & warm & (H & _ & _ & T & F & A & Top & FH & _) & _).
unfold heap_ptr_at in H;rewrite(f_equal globals Same:globals prior=globals x)in H.
pose proof(heap_fold x hp q P H)as Eq;subst q;clear - Floor T F A Top FH;lia. }
destruct(creation_address_view s x u second ev rec (path_mapped _ _ _ _ Mh Site) Fr Gap Vx Layout Low Rest)
as((((_ & Obs) & _) & Al) & Cost).
destruct(before_mark_frame _ _ _ _ _ Path)as(z & Normal & End).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as <-.
change(observed_equal s (state_frame pre) ev rec /\len_aligned (state_frame pre) ev /\
spendable(state_frame pre) ev<=spendable next ev).
rewrite End;refine(conj Obs(conj Al _));change(spendable u ev<=spendable next ev);lia.
Qed.
End Qz2898.

Module Qz2899.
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
Import Qz2878 Qz287b Qz287a Qz2898 Qz2820 Qz282c Qz142c Qz281e Qz281d Qz2824 Qzfb0 Qz7 Qzd4 Qz3b9 Qz3c3 Qz1b3c.
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem creation_account_meter input ctxt s0 k sys h ev rec lower kb:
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
after_expansion_meter s h false ev rec.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack
Buffer Arena Init next x Early To More View.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as At.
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
pose proof(creation_getter_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb
D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack Buffer Arena Init y p ls rt val out ToY Entry Run)as(LiveOut & Keep).
assert(High:forall q,w2n rec<=w2n q ->memory x q=memory mid q)by(intros q Bound;rewrite End;change(memory out q=memory mid q);rewrite(Keep q Bound),Eq;reflexivity).
pose proof Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Slots:forall i,i<=192 ->gas_cell x ev i=gas_cell mid ev i).
{ intros i Bound;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ unfold spendable,Qz3b9.cell_nat;rewrite !Slots by lia;exact Paid. }
destruct Vm as(((St & Obs) & Bf & Ga) & Len).
refine(conj(conj(conj _ _) _)(len_aligned_keep mid x ev Len(Slots 32 ltac:(lia)))).
- rewrite End;exact(proj1(proj2(proj1(proj1 LiveOut)))).
- intros q W;rewrite <-(Obs q W);apply High;destruct W as[[(i & I & ->)|Hi] _];[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- rewrite End;exact(proj2 LiveOut).
Qed.
End Loss.
End Qz2899.

Module Qz289a.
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
Import Qz238a Qz2375 Qz2376 Qz288f Qz242a Qz27e2 Qz2243 Qz252a Qz251a Qz2515 Qz1f39 Qz2869 Qz8b7 Qz3 Qz1c1f Qz1893 Qz188a Qz44f Qzfb0 Qz1a9 Qz2c2 Qz8b1 Qz23 Qzd52 Qz1c1d Qze0 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz3c3.
Import Qz2890 Qz2892 Qz2824 Qz287b Qzde Qz1649 Qz1c22 Qz1c20 Qz2898 Qz41a Qz1be1 Qz450.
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

Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).

Theorem creation_outcome_meter input ctxt s0 k sys lower kb (d h t:S) second r ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d (creation_body second)h ->state_frame d=state_frame s ->state_frame h=state_frame s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Launch s ->executing_stack_state s ev rec ->create_flow r ->
frame_record ev ->w2n rec+104<=w2n ev ->access_view s ev rec s ->
(forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Ready s h pre second) ->
(second=false ->after_expansion_meter s h false ev rec) ->
evaluate(creation_body second,h)=(r,t) ->value_exit s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl
Fr Gap View Setup Suffix Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Dispatch Via)))as M.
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
destruct(creation_charge_site h u second ev M Fr Path Act)as(next & Tail & Early & Visit & V & Pay).
pose proof(Setup pre Exec)as Ready0.
pose proof(creation_initial_normal s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys Dispatch))as Scratch.
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Via))as AtH.
assert(Middle:after_expansion_meter s h second ev rec).
{ destruct second;[exact(create2_middle start s h ev rec M0 AtH Fr Gap)|exact(Suffix eq_refl)]. }
destruct(creation_post_charge start s h u next pre second ev rec bs pl rows n bo arr tx log buf address msg fence first lo
M0 AtH ScratchH Floor Fr Gap Stack Path Early Start Exec Ready0 Middle)as(Seen & Len & Cost).
change(spendable next ev+12000<=spendable(state_frame h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Budget:spendable pre ev+2<=spendable s ev)by lia.
exact(creation_guard_result s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb d h pre u mid t second r ls rt ev rec
D Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl Exec Eq Path Entry At Out Ready0 Seen Len Budget).
Qed.
End Loss.
End Qz289a.

Module Qz289b.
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

Import Qz27e3 Qz2093 Qz20b0 Qz27e7 Qz27dd Qz27e2 Qz2815 Qz27e1 Qz1736 Qz21ad Qz20f8 Qz2092 Qz21bb Qz182c Qz2854 Qz2875 Qz2515 Qz1f39 Qz1f4d Qz8b7 Qz3 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz189a Qzd52 Qz133e Qzf46 Qzf45 Qzf Qz18 Qz1da Qzdf7 Qz2e5 Qz2ac Qz5d5 Qz10 Qz15af Qz81 Qz54 Qze3 Qz5 Qz15ac Qz1e Qzc Qz8f2 Qz63.
Import Qz2899 Qz289a Qz251a Qz21a8 Qz242a Qz2869 Qz2376 Qz2898 Qz2824 Qz480 Qz205f.
Import Qz188a Qz127b Qzfb0 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem launch_outcome lower input ctxt s0 k sys x kb en ev rec (b:word 8) h z r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
G x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
guest_arenas x ->List.In(w2n b)[240;241;242;244;245;250] ->
reached frame_iteration (dec_clock x) frame_dispatch_call en ->
placed_frame_buffer x ev ->state_frame en=state_frame x ->
executing_stack_state x ev rec ->len_aligned x ev ->
reached frame_dispatch_call en (function_body(opcode_decl(w2n b))) h ->
state_frame h=state_frame en ->evaluate(function_body(opcode_decl(w2n b)),h)=(r,z) ->
match r with
| Some(panSem.Return _) =>launch_result en z ev rec
| Some(Exception tag _) =>tag=strlit "EvmErr" ->launch_fault en z ev rec
| _ =>True
end.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Old Layout Arena Bytes Inside Buffer Frame Live Aligned Hit H Body.
destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(reached_trans _ _ _ _ _ _ Path (buffer_prefix_reached head x Pr))as Visit.
assert(Iter:reached main sys frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).

destruct(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) x eq_refl Joint)as(Ix & (child & cur & aa & ak & Fr & Small & Gap & (E' & R' & _) & L) & _).
pose proof(proj1 Live)as(E & R & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj(proj2(proj1(proj2 Gx)))(proj1(proj2 Read))):
paid_tables bs pl rows n bo arr tx log buf msg fence first x)as Seed.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in Sys,U,P,Layout.
destruct(List.in_dec N.eq_dec (w2n b)[241;242;244;250])as[Kind|Other].
2:{ assert(Cre:exists second,opcode_decl(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ cbn[List.In]in Bytes,Other.
assert(Two:w2n b=240 \/w2n b=245)by intuition congruence.
destruct Two as[->| ->].
- exists false;reflexivity.
- exists true;reflexivity. }
destruct Cre as(second & Op).
rewrite Op in Hit,Body.
rewrite Equal in Sep,Bank.
pose proof(readable_same bs tx msg fence first x (dec_clock x) eq_refl Read)as TickRead.
pose proof(storage_layout_frame _ x (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(reached_readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia) KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx))) TickRead (proj1(proj1 Old)))as Setup.
pose proof(reached_trans _ _ _ _ _ _ Iter Inside)as Disp.
assert(Out:create_flow r ->value_exit (dec_clock x) z ev rec r).
{ intro Flow.
refine(creation_outcome_meter (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower kb en h z second r ev rec D Sys Disp Hit Frame (eq_trans H Frame) U P Time ltac:(lia)
Order Before After TickLayout TickRead Live Flow Fr Gap
(conj(conj(conj Live(fun _ _=>eq_refl))(conj Buffer Arena))Aligned)
(fun pre Exec=>Setup en second h pre None Inside Frame Hit(eq_trans H Frame)Exec Logic.I) _ Body).
intro Is;subst second.
exact(creation_account_meter x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys h ev rec lower kb D Sys (reached_trans _ _ _ _ _ _ Disp Hit) U P Time ltac:(lia)
Order Before After Layout (path_mapped _ _ _ _ (Mx:mapped(dec_clock x)) (reached_trans _ _ _ _ _ _ Inside Hit))
(eq_trans H Frame) Seed (proj1 Read ev E) Fr Gap Live Buffer Arena Init). }
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(launch_result (state_frame en) z ev rec);rewrite Frame;exact(Out(or_introl(ex_intro _ value eq_refl))).
- intro Tag;subst tag;change(launch_fault (state_frame en) z ev rec);rewrite Frame;exact(Out(or_intror(ex_intro _ err eq_refl))). }
cbn[List.In]in Kind.
destruct(List.in_dec N.eq_dec (w2n b)[241;242])as[Value|Quiet].
{ cbn[List.In]in Value.
pose proof(value_launch x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower h (w2n b) ev rec kb z r D Sys
(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Inside Hit)) U P Time ltac:(lia) Order
ltac:(intuition congruence) (eq_trans H Frame) Before After Buffer Arena Fr Gap Live Layout Init Seed
(proj1 Read ev E) KeyGap Aligned Body)as Out.
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(launch_result (state_frame en) z ev rec);rewrite Frame;exact(Out(or_introl(ex_intro _ value eq_refl))).
- intro Tag;subst tag;change(launch_fault (state_frame en) z ev rec);rewrite Frame;exact(Out(or_intror(ex_intro _ err eq_refl))). }
cbn[List.In]in Quiet.
pose proof(priced_outcome x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower h (w2n b) z r ev rec kb D Sys
(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Inside Hit)) U P Time ltac:(lia) KeyGap Order
ltac:(intuition congruence) (eq_trans H Frame) Body Before After Buffer Arena Mx Fr Gap Live Layout Init Seed Aligned)as Out.
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(launch_result (state_frame en) z ev rec);rewrite Frame;exact Out.
- intro Tag;change(launch_fault (state_frame en) z ev rec);rewrite Frame;exact(Out Tag).
Qed.
End Cleanup.
End Qz289b.

Module Qz289c.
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

Import Qz27e3 Qz2093 Qz20b0 Qz27e7 Qz27dd Qz27e2 Qz2815 Qz27e1 Qz1736 Qz21ad Qz20f8 Qz2092 Qz21bb Qz182c Qz2854 Qz2875 Qz2515 Qz1f39 Qz1f4d Qz8b7 Qz3 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz189a Qzd52 Qz133e Qzf46 Qzf45 Qzf Qz18 Qz1da Qzdf7 Qz2e5 Qz2ac Qz5d5 Qz10 Qz15af Qz81 Qz54 Qze3 Qz5 Qz15ac Qz1e Qzc Qz8f2 Qz63.
Import Qz2899 Qz289a Qz251a Qz21a8 Qz242a Qz2869 Qz2376 Qz2898 Qz2824 Qz480 Qz205f.
Import Qz289b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Definition paid_funded_steps (Extra:state 64 HostMemory.HostMemory->Prop) lower:Prop:=
forall cut,lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) cut ->past_meter head cut ->
cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) /\
funded_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first head cut).

Theorem paid_funding_sound (Extra:S->Prop) lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->
(forall x,Extra x ->G x /\readable_launcher bs tx msg fence first x /\
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) /\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb) ->
paid_funded_steps Extra lower ->
launch_funded_steps start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads & Next);split;[exact Heads|].
intros Seen;pose proof(Next Seen)as Rest;split;[|exact Rest].
intros prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS Bytes.
destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
destruct(Earlier x Pr On Above)as(Sep & _ & Joint).
destruct(Extract x (proj1(Heads x Pr On Above)))as(Gx & Read & Old & kb & Layout).
pose proof(reached_trans _ _ _ _ _ _ Path (buffer_prefix_reached head x Pr))as Visit.
refine(activation_meter_event start x y base credit j pc b M (reached_trans _ _ _ _ _ _ Sys Visit) On Run Bank Arena Meter Limit Work NC Pc Fetch Bytes _).
intros en u root stack ev rec tail Caller Inside Buffer Frame TimeU Nest Cs Live Aligned Fe Call h z r Hit H Body TimeZ.
exact(launch_outcome start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x kb en ev rec b h z r D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order
Pr On Sep Bank Joint Gx Read Old Layout Arena Bytes Inside Buffer Frame Live Aligned Hit H Body).
Qed.
End Cleanup.
End Qz289c.

Module Qz289d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz27dd Qz20b3 Qz21ae Qz21ac Qz21ad Qz20d1 Qz20c4 Qz2092 Qz205f Qz205d Qz27d3 Qz20cb Qz1f4d Qzd4 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qzf46 Qzf Qz2e5 Qz2c Qz1b65 Qz10 Qz15af Qz1377 Qz5 Qz670 Qz15ac Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(separated_head start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition log_conflict (s:S):Prop:=
exists ev rec tail,current_chain s ev rec tail /\exists l data cap p r b len,
gas_cell s ev 88=panSem.Word l /\gas_cell s l 0=panSem.Word data /\
gas_cell s l 16=panSem.Word(n2w cap) /\cap<dimword 64 /\w2n data<scratchStart /\
List.In(p,r)tail /\relocated_segment s p b len /\~segment_apart data (8*cap) b len.

Definition packet_cases (s t:S) j:Prop:=
log_pending s t j bs tx \/
(~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\~short_stack_at s b /\160<=w2n b<=164 /\log_conflict s).

Lemma packet_pending_cases (s t:S) j:
Good s ->Head s ->funded_pending s t j ->
~handled_log_step s t j bs pl rows n bo arr tx log buf address msg fence first lo ->
~handled_account_step s t j bs tx ->
packet_cases s t j.
Proof.
intros Logs (_ & _ & Tail) [Done|(NC & pc & b & Pc & Fetch & NE & NS & W)] NoLog NoAct.
{ left;now left. }
destruct(classical_dec(160<=w2n b<=164))as[Range|Off].
- right;refine(conj NC(ex_intro _ pc(ex_intro _ b(conj Pc(conj Fetch(conj NE(conj NS(conj Range _)))))))).
destruct(classical_dec(log_conflict s))as[C|C];[exact C|].
exfalso;apply NoLog;split;[exact NC|exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact Range|right]]]].
set(en:=frame_call_state(before_selection s)pc).
apply(active_packet_prepared en bs pl rows n bo arr tx log buf address msg fence first lo
(proj1(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Logs))).
intros ev rec tail (E & K & Ch).
assert(Chain:current_chain s ev rec tail)by
exact(conj E(conj K(spill_chain_memory en s _ _ _ eq_refl Ch))).
split.
+ change(log_tail_apart s ev tail).
intros l data cap Slot Data Cap Small Low p r base len In Rel.
destruct(classical_dec(segment_apart data (8*cap) base len))as[A|A];[exact A|].
exfalso;apply C;exists ev,rec,tail;split;[exact Chain|].
exists l,data,cap,p,r,base,len;exact(conj Slot(conj Data(conj Cap(conj Small(conj Low(conj In(conj Rel A))))))).
+ exact(tail_separated_frame s en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Tail ev rec tail Chain)).
- left;right;split;[exact NC|exists pc,b].
refine(conj Pc(conj Fetch(conj NE(conj NS _)))).
assert(Reject:~((w2n b=49 \/w2n b=63 \/w2n b=59) \/w2n b=60 \/
(w2n b=71 /\selfbalance_ready (frame_call_state(before_selection s)pc) bs tx))).
{ intro H;apply NoAct;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch H))]. }
split.
+ apply log_partition;[apply funded_writer_byte;[exact W|..];tauto|exact Off].
+ intros Eq Ready;apply Reject;right;right;split;[exact Eq|intros ev Act;exact(Ready ev Act)].
Qed.

Definition packet_at_cut:Prop:=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut ->
metered_head x ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->
packet_cases (dec_clock x)y j ->Head y /\banked_buffer_head start y.

Lemma packet_at_cut_sound:
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->Good x) ->
packet_at_cut ->funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Earlier Step x y j Pr On Run Next Time Meter Sep Bank Work Pending ExLog ExAct.
apply(Step x y j Pr On Run Next Time Meter Sep Bank Work).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
exact(packet_pending_cases _ _ _ (log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo
x (dec_clock x) eq_refl (Earlier x Pr On ltac:(lia))) Sep Pending ExLog ExAct).
Qed.
End Boundary.
End Qz289d.

Module Qz289e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz20b0 Qz27dd Qz27de Qz21ae Qz21ad Qz20c4 Qz20f8 Qz289c Qz182c Qz2090 Qz2064 Qz2515 Qz1f39 Qz8b7 Qz1 Qz138d Qz1a9 Qz1b3 Qz1b4 Qz8b1 Qz130e Qzf46 Qzf Qz1da Qz2c Qz12fe Qz15af Qz81 Qz1742 Qz5 Qz3b9.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Import Qz289d Qz20d1.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (read_head (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first).
Definition pending_reads (head:state 64 HostMemory.HostMemory) lower:Prop:=
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->clock b=lower ->read_origin head a b ->~simple_root_finish a ->
~has_word b(strlit "go")(n2w 0) ->RH a ->RH b) /\
(forall a b(op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->clock b=lower ->read_origin head a b ->RH a ->~read_memory_code a(w2n op) ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->(w2n op=71 ->~selfbalance_ready a bs tx) ->
(~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~indexed_opcode_case a op ->~priced_stack_at a op ->List.In(w2n op)after_logs ->
(forall ev,active_child a ev ->cell_nat a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\
(Ix b ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~warm_dispatch_case a op ->~priced_stack_at a op ->List.In(w2n op)after_logs ->W b)).

End Residual.

Section Snapshot.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(bs pl rows n bo arr tx log buf msg fence first packet address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Earlier:=(earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo).

Definition snapshot_steps (Extra:S->Prop) lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->past_meter head cut ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->Extra x) /\
((forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->Extra x) ->
packet_at_cut start head cut bs pl rows n bo arr tx log buf address msg fence first lo /\
pending_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first head cut).

Theorem snapshot_funding (Extra:S->Prop) lower cell dir floor stop:
(forall x,Extra x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo /\
exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
snapshot_steps Extra lower ->
paid_funded_steps start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros Extract Steps cut Le Prior Past.
destruct(Steps cut Le Prior Past)as(Snap & Next).
split.
- intros x Pr On Time.
pose proof(Snap x Pr On Time)as X.
destruct(Extract x X)as(G & Targets & _ & kb & _ & Key & Layout).
exact(conj X(conj(conj(proj2(proj1(proj2 G)))(proj1 Targets))
(layout_head_cache start x bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout))).
- intros _;destruct(Next Snap)as(Packet & Finish & Dispatch).
refine(conj (packet_at_cut_sound start head cut bs pl rows n bo arr tx log buf address msg fence first lo _ Packet)(conj Finish _)).
{ intros x Pr On Time;exact(proj1(proj2(proj2(Extract x(Snap x Pr On Time))))). }
intros a b op Hit Fetch Run Time Origin Read Mem Ne49 Ne63 Ne59 Ne60 Self NoLog.
assert(Off:~(160<=w2n op<=164)).
{ intro Range;apply(NoLog Range).
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Extract x(Snap x Pr On ltac:(lia)))as(_ & _ & Good & _).
exact(proj1(proj1(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x a Frame Good))). }
destruct(Dispatch a b op Hit Fetch Run Time Origin Read Mem Ne49 Ne63 Ne59 Ne60 Self)as(Ix & Warm).
split.
+ intros A B C D E I;exact(Ix A B C D E(log_partition _ I Off)).
+ intros I A B C D E In;exact(Warm I A B C D E(log_partition _ In Off)).
Qed.
End Snapshot.
End Qz289e.

Module Qz289f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz20b0 Qz269b Qz20c4 Qz20f8 Qz2090 Qz2064 Qz2515 Qz27d0 Qz289e Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz1a9 Qz1b3 Qz1b4 Qz8b1 Qz130e Qzf46 Qzf Qz1da Qzdf7 Qz2c Qz12fe Qz5d5 Qz15af Qz81 Qz1742 Qz5 Qz1e Qz3b9 Qz129f.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (read_head (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first).
Definition boundary_reads (codes:list N) (head:state 64 HostMemory.HostMemory) lower:Prop:=
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->clock b=lower ->read_origin head a b ->~simple_root_finish a ->
~has_word b(strlit "go")(n2w 0) ->RH a ->RH b) /\
(forall a b(op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->clock b=lower ->read_origin head a b ->RH a ->~read_memory_code a(w2n op) ->List.In(w2n op)codes ->
(~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~indexed_opcode_case a op ->~priced_stack_at a op ->
(forall ev,active_child a ev ->cell_nat a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\
(Ix b ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~warm_dispatch_case a op ->~priced_stack_at a op ->W b)).

End Residual.

Definition after_self_reads:list N:=[84;85;93;240;241;242;244;245;250;255].

Theorem boundary_reads_self input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=edge ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->edge<clock x ->
transaction_fields_after_record x tx /\readable_launcher bs tx msg fence first x) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_self_reads head edge ->
pending_reads bs pl rows n bo arr tx log builder msg fence first head edge.
Proof.
intros D start main builder Sys Path U P Time Floor Order Le Prior Credit Snap (Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem _ _ _ _ _.
assert(Act:w2n op=71 ->read_head bs pl rows n bo arr tx log builder msg fence first b).
{ intro Code.
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le (N.eq_le_incl _ _ (eq_sym End)) Origin Prior Credit)as Funding.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Fields & Targets).
unfold w2w in Fetch;rewrite Code in Fetch.
refine(self_read_site input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Path Hit U P Time Floor Order _ (readable_same bs tx msg fence first x a Frame Targets) Funding Read Fetch Run).
apply(transaction_field_floor_frame x a tx Fields);intros spec I;unfold gas_cell;now rewrite(f_equal (@memory 64 _) Frame:memory a=memory x). }
split.
- intros A B C E F0 [Eq|Rest] Stack;[exact(proj1(Act(eq_sym Eq)))|].
exact(proj1(Dispatch a b op Hit Fetch Run End Origin Read Mem Rest) A B C E F0 Stack).
- intros Ix A B C E F0 [Eq|Rest];[exact(proj2(Act(eq_sym Eq)))|].
exact(proj2(Dispatch a b op Hit Fetch Run End Origin Read Mem Rest) Ix A B C E F0).
Qed.
End Qz289f.

Module Qz28a0.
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
Import Qz221a Qz22b4 Qz3 Qz1 Qz2ee Qz3c9 Qz1a9 Qzde Qz8b1 Qz473 Qz1aff Qz18 Qz2c Qz10 Qz81 Qz54 Qz55 Qz1576 Qz165f Qz5 Qz1c5c Qzc Qze63.
Import Qz24dc Qz24dd.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Lemma simple_peers_cell_dispatch {F} main(start a out:state 64 F)ev rec op addr bs pl rows n bo arr tx log builder msg fence first:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
handler_outside ev rec addr ->
let Q:=peers_effect bs pl rows n bo arr tx log builder msg fence first a in
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
Q y /\cellP y ev rec addr(memory a addr)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->Q out /\active_child out ev /\memory out addr=memory a addr.
Proof.
intros Byte Site Fetch M Fe Gap Low Hand Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x /\cellP x ev rec addr(memory a addr) ->Q y /\cellP y ev rec addr(memory a addr)).
{ intros x y SF (I & St);split;[exact(peers_restore bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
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
exact(conj(peers_restore bs pl rows n bo arr tx log builder msg fence first a z (set_locals(locals a)z) eq_refl I)(conj E Same)).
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
apply(peers_restore bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(peers_low bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+ intros key I;apply Keys;apply in_or_app;now left.
+ intros loc Hi;apply Words;lia.
Qed.
End Qz28a0.

Module Qz28a1.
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
Import Qzd65 Qz21de Qzd4 Qz3 Qz1 Qz1665 Qz4a Qzd52 Qzdcd Qz18 Qzed2 Qze9a Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz185a Qz6a5 Qz159 Qzd60 Qz8c5.
Import Qz24dc Qzdef Qz9d Qz8f2 Qzc0c Qz54 Qz6aa Qzebc Qzeed.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Lemma read_peers_region {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp reg len:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
message_table_regions bs pl rows n bo arr tx log builder fence first reg len ->
w2n bs+80<=w2n reg ->w2n reg+len<=w2n tx ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n reg \/w2n reg+len<=w2n a) ->memory t a=memory s a) ->
read_peers s t bs tx msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & W & Group & _)
H D B Own Before After Keep base off P.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold gas_cell;apply Keep;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(truncate_row_segments s t h r Tr D B).
pose proof(peer_location s bs tx msg old fresh warm base off h r hp _ Bl Tx W Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b size Seg)as(_ & _ & End).
pose proof(proj2(proj1 Group r I)reg len b size Own Seg)as Apart.
unfold contained_word in Cell;unfold segment_apart in Apart;apply Keep;lia.
Qed.

Lemma read_peers_key {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
unchanged_around_bytes s t (w2n buf)52 ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
read_peers s t bs tx msg.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp & old & fresh & warm & H & _).
refine(read_peers_region s t bs pl rows n bo arr tx log builder msg fence first hp buf 64 RM H D B _ Low High _).
- left;apply active_key_region.
- intros a End Away;apply W;lia.
Qed.
End Qz28a1.

Module Qz28a2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz21de Qz22b7 Qz21df Qz22d7 Qz8b7 Qzd4 Qz3 Qz1 Qz184e Qzd52 Qz18 Qz2ac Qz81 Qzf19 Qz1c36 Qzdd3 Qze97 Qz5 Qz1e Qz8f2 Qz6a5.
Import Qz24dc Qz27bc Qz28a1 Qzdcd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem transient_journal_peers {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->floored_rows s bs pl rows n bo arr tx rowfloor log kbuf address (BuilderKeyBuffer buf) msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 64=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->
((exists value,has_word s(strlit "value")value /\reached Qz1e.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached Qz1e.entry_call start(function_body guestFn_jdel)s /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
runtime_message_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
read_peers s t bs tx msg.
Proof.
intros Ms (prior & (rn & N & _ & D & _ & R & O & _) & _) Before After Slot T K Cases Post.
set(owns:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
assert(Own:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz1e.entry_call start s t hp log tab (block_key_address bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(read_peers_trans s en t bs tx msg
(read_peers_region s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp log journal_bytes R H De Be Own Before After (fun a E Gap=>Jf a (or_introl E) ltac:(lia))) _).
refine(read_peers_trans en fin t bs tx msg _ (read_peers_frame fin t bs tx msg Ft)).
refine(transient_mutation_peers en fin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(Build_record_table 64 52 56 8) tab rv Pen (runtime_msg_state_frame t fin _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Ft) Post)
ltac:(cbn;auto 10) eq_refl Se (path_mapped _ _ _ _ Ms AtE) Te _).
left;exists (block_key_address bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jdel_writer_frame Qz1e.entry_call start s t hp log tab (block_key_address bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(read_peers_same s t bs tx msg (f_equal fst Same) Dom Byte).
+ destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(read_peers_trans s en t bs tx msg
(read_peers_region s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp log journal_bytes R H De Be Own Before After (fun a E Gap=>Jf a (or_introl E) ltac:(lia))) _).
refine(read_peers_trans en fin t bs tx msg _ (read_peers_frame fin t bs tx msg Ft)).
refine(transient_mutation_peers en fin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(Build_record_table 64 52 56 8) tab rv Pen (runtime_msg_state_frame t fin _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Ft) Post)
ltac:(cbn;auto 10) eq_refl Se (path_mapped _ _ _ _ Ms AtE) Te _).
now right.
Qed.
End Qz28a2.

Module Qz28a3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz24dc Qz1c32 Qz28a2 Qz1c44 Qz8b7 Qz1 Qz1384 Qz1531 Qz184e Qz11ff Qzd52 Qz18 Qz1024 Qze1 Qz31e Qz1c3b Qz81 Qzf19 Qze97 Qz5 Qz1e Qz8f2 Qz8f Qz14fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Theorem transient_tail_peers {F}(start u t:state 64 F) f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz1e.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word u(strlit "k")(block_key_address bs) ->
floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->read_peers u t bs tx msg.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz81.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(rows_frame_step u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(read_peers_trans u en _ bs tx msg (read_peers_frame u en bs tx msg eq_refl) _).
refine(read_peers_trans en z _ bs tx msg _ (read_peers_frame z (empty_locals(set_locals(locals u)z)) bs tx msg eq_refl)).
refine(transient_journal_peers start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _ (runtime_msg_state_frame (empty_locals(set_locals(locals u)z)) z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qz1024.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
right;exact(conj Visit Body).
Qed.
End Qz28a3.

Module Qz28a4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2ef Qz4f5 Qz1c6 Qz24dc Qz28a1 Qzd65 Qz1c32 Qz1c46 Qz1c25 Qz1c0f Qz28a3 Qz101e Qz8b7 Qz3 Qz1 Qz1262 Qz16a Qz1386 Qz184e Qz1270 Qz11ff Qzd52 Qz18 Qzdf7 Qz67 Qz2ac Qz102a Qz1024 Qz81 Qzf19 Qze3 Qze97 Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1530 Qz159 Qz4f.
Import Qz137b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Theorem transient_peers {F}(start e t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->read_peers e t bs tx msg.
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
assert(R2:P x2).
{ exact(key_buffer_rows e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W Rows). }
pose proof(read_peers_key e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia)
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W R)as Pair2.
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with |-read_peers _ ?last _ _ _=>
pose proof(runtime_msg_state_frame last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;
refine(read_peers_trans e t2 last bs tx msg _ (read_peers_frame t2 last bs tx msg eq_refl)) end.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(read_peers_trans e x2 t2 bs tx msg Pair2 _).
exact(transient_tail_peers start x2 t2 (strlit "jdel") [] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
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
lazymatch goal with |-read_peers _ ?last _ _ _=>
pose proof(runtime_msg_state_frame last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;
refine(read_peers_trans e t4 last bs tx msg _ (read_peers_frame t4 last bs tx msg eq_refl)) end.
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
refine(read_peers_trans e x2 t4 bs tx msg Pair2 _).
refine(read_peers_trans x2 x5 t4 bs tx msg _ _).
+ pose proof R2 as(_ & (_ & _ & _ & _ & _ & RM2 & _) & _).
pose proof R5 as(_ & (_ & _ & _ & _ & _ & RM5 & _) & _).
refine(read_peers_region x2 x5 bs pl rows n bo arr tx log builder msg fence first h log journal_bytes RM2 _ (eq_trans D5 D4') (eq_trans B5 B4) ltac:(left;left;right;right;right;left;right;split;reflexivity) Before After (fun a E _=>Keep a E)).
unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ exact(transient_tail_peers start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qz28a4.

Module Qz28a5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qze71 Qze6b Qz4f5 Qz221a Qz1d06 Qz21de Qz1f13 Qz1bf8 Qz1cfe Qz1c48 Qz22b4 Qz1c32 Qz1c24 Qz28a4 Qz1c47 Qz1c27 Qz1f2c Qz1c26 Qz8b7 Qzd4 Qz3 Qz2b5 Qz1387 Qz184e Qz4a Qzde Qz1c23 Qz11ff Qzd52 Qz473 Qz1aff Qz1019 Qz18 Qzdf7 Qz1aee Qze89 Qz2ac Qz123e Qz1024 Qz81 Qz55 Qz1483 Qz1701 Qze3 Qz5 Qz670 Qz1238 Qz1010 Qz1e Qz1577 Qz1895 Qz8f2 Qz6ac Qz159 Qz4f.
Import Qz24dc Qz24dd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem tstore_peers {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
(forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
scratchStart<=w2n rec ->(kept_class ev rec addr /\w2n rec<=w2n addr) ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
peers_effect bs pl rows n bo arr tx log builder msg fence first h t /\cellP t ev rec addr(memory h addr).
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
set(P:=fun x=>Q x /\peers_effect bs pl rows n bo arr tx log builder msg fence first h x /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B (Rx & PairX & Slot & Current).
split;[|split].
2:{ exact(peers_operand bs pl rows n bo arr tx log builder msg fence first h x y
(conj(f_equal snd E)(conj D(conj B (fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory y=memory x))))) PairX). }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(operand_rows x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM0 & _) & _).
pose proof(peers_frame bs pl rows n bo arr tx log builder msg fence first h h RM0 eq_refl)as Id.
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
2:{ refine(peers_low bs pl rows n bo arr tx log builder msg fence first h x z PairX D B _ LowW).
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
refine(peers_trans bs pl rows n bo arr tx log builder msg fence first h x z PairX
(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z top (proj1 PairX) RMz Ptr D B _)).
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
pose proof(Qz1238.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1024.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
refine(peers_trans bs pl rows n bo arr tx log builder msg fence first h x z PairX (conj RMz _)).
refine(read_peers_trans x en z bs tx msg (read_peers_frame x en bs tx msg eq_refl) _).
exact(transient_peers start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1024.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body RMz).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qz28a5.

Module Qz28a6.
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
Import Qzd65 Qz21de Qzd4 Qz3 Qz1 Qz1665 Qz4a Qzd52 Qzdcd Qz18 Qzed2 Qze9a Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz185a Qz6a5 Qz159 Qzd60 Qz8c5.
Import Qzc0c Qz54 Qz6aa Qzebc Qzeed.
Import Qz24dc Qz24dd Qz12fe Qz184 Qz6f5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Lemma peer_handles {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
peers_effect bs pl rows n bo arr tx log builder msg fence first s t ->
memaddrs t=memaddrs s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R & P) Dom ((_ & (hc & c & _ & Sc & Rc & Wc) &
(ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & O).
pose proof R as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Group & _).
assert(Move:forall base off h r,read_peer bs tx msg base off ->
leaf_table_slot s base off(table_address r) ->truncate_row s h r ->
leaf_table_slot t base off(table_address r) /\truncate_row t hp r).
{ intros base off h r Kind (Addr & Slot) Tr.
destruct(P base off Kind)as(E & Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite <-E in Slot.
pose proof(peer_location t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
split;[split;[now rewrite Dom|exact Slot]|exact(conj(proj1(proj1 Group r I))(proj2 Post))]. }
split.
- split;[exact R|];split;[|split].
+ destruct(Move tx 40 hc c ltac:(unfold read_peer;auto 6) Sc Rc)as(S & T).
exists hp,c;exact(conj H(conj S(conj T Wc))).
+ destruct(Move tx 8 ha a ltac:(unfold read_peer;auto 6) Sa Ra)as(S & T).
exists hp,a;exact(conj H(conj S(conj T Wa))).
+ destruct(Move bs 72 hb b ltac:(unfold read_peer;auto 6) Sb Rb)as(S & T).
exists hp,b;exact(conj H(conj S(conj T Wb))).
- destruct(P msg 152 ltac:(unfold read_peer;auto 6))as(A & _).
destruct(P msg 160 ltac:(unfold read_peer;auto 6))as(B & _).
unfold gas_cell in A,B;unfold Qz12cd.ordered_message_handles,load_table in *;now rewrite A,B.
Qed.
End Qz28a6.

Module Qz28a7.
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
Import Qzd65 Qz21de Qzd4 Qz3 Qz1 Qz1665 Qz4a Qzd52 Qzdcd Qz18 Qzed2 Qze9a Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz185a Qz6a5 Qz159 Qzd60 Qz8c5.
Import Qzc0c Qz54 Qz6aa Qzebc Qzeed.
Import Qz24dc Qz24dd Qz12fe Qz184 Qz6f5.
Import Qzf0c Qzef6 Qzf21.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.



Lemma peer_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
peers_effect bs pl rows n bo arr tx log builder msg fence first s t ->
(forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i) ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros(R & P) Keep (RM & (hp & A & B & Sa & Sb & Ta & Tb & Sep) & La & Lb).
destruct(P msg 152 ltac:(unfold read_peer;auto 6))as(Ma & Ha).
destruct(P msg 160 ltac:(unfold read_peer;auto 6))as(Mb & Hb).
pose proof(Keep 168 (or_introl eq_refl))as Ea.
pose proof(Keep 176 (or_intror eq_refl))as Eb.
unfold gas_cell in Ma,Mb,Ea,Eb.
split;[exact R|];split.
2:{ unfold child_message_links,load_table in *;rewrite Ea,Eb,Ma,Mb;auto. }
exists hp;split;[unfold load_table;rewrite Ea;exact A|].
split;[unfold load_table;rewrite Eb;exact B|].
split;[exact Sa|split;[exact Sb|]].
pose proof RM as(_ & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & _).
assert(WordAt:forall spec,List.In spec message_access_rows ->
gas_cell s msg(record_offset spec)=Word(load_table(memory s)msg(record_offset spec))).
{ intros spec I;destruct(row_binding_member _ _ _ _ spec W I)as(pre & q & rest & E & ((_ & Slot) & _)).
unfold gas_cell in *;unfold load_table;now rewrite Slot. }
split.
- apply Ha;[rewrite A,La;exact(WordAt (Build_record_table 152 20 24 4) ltac:(now left))|exact Ta].
- split;[|exact Sep].
apply Hb;[rewrite B,Lb;exact(WordAt (Build_record_table 160 52 56 4) ltac:(right;now left))|exact Tb].
Qed.
End Qz28a7.

Module Qz28a8.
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
Import Qz221a Qz28a0 Qz1c32 Qz28a5 Qz8b7 Qzd4 Qz3 Qz17c Qz138d Qz3c9 Qz1889 Qz138b Qz152d Qz1529 Qz1527 Qz1387 Qz1528 Qz184e Qz1a9 Qz4a Qzde Qz8b1 Qz152c Qz1aac Qzd52 Qz138f Qz1aff Qz18 Qz2c Qz2ac Qz5d5 Qze93 Qze1 Qz8c7 Qz81 Qz55 Qze3 Qz138e Qz5 Qz1e Qz1895 Qz6a5 Qz129f.
Import Qz24dc Qz24dd.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem tstore_dispatch_peers input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(kept_class ev rec addr /\w2n rec<=w2n addr) ->handler_outside ev rec addr ->cellP s ev rec addr(memory s addr) ->
peers_effect bs pl rows n bo arr tx log builder msg fence first s t /\active_child t ev /\memory t addr=memory s addr.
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
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
rename Key into Kbuf.
refine(simple_peers_cell_dispatch main sys s t ev rec 93 addr bs pl rows n bo arr tx log builder msg fence first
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
destruct(tstore_peers start h y bs pl rows n bo arr tx first log (n2w 0) address buf msg fence first lo items ev rec kb r addr
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Kbuf) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Lo Clear Ch H Body Good)
as(Reg & Cy).
split;[|now rewrite Mem in Cy].
exact(peers_trans bs pl rows n bo arr tx log builder msg fence first s h y
(peers_frame bs pl rows n bo arr tx log builder msg fence first s h R Eq) Reg).
Qed.

Theorem tstore_access_peers input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->executing_stack_words s ev rec ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
forall i,i=168 \/i=176 ->
peers_effect bs pl rows n bo arr tx log builder msg fence first s t /\active_child t ev /\gas_cell t ev i=gas_cell s ev i.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call slot Where.
set(x:=(ev+n2w slot)%w).
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+slot)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>slot ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(tstore_dispatch_peers input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items x
D M Base Sys Path Time U P After Fr Gap Lo (proj1 Sx) Fields Rows Fetch Call (conj Cls RxBound) Hd Cell).
Qed.
End Qz28a8.

Module Qz28a9.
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
Import Qz221a Qz28a0 Qz1c32 Qz28a5 Qz8b7 Qzd4 Qz3 Qz17c Qz138d Qz3c9 Qz1889 Qz138b Qz152d Qz1529 Qz1527 Qz1387 Qz1528 Qz184e Qz1a9 Qz4a Qzde Qz8b1 Qz152c Qz1aac Qzd52 Qz138f Qz1aff Qz18 Qz2c Qz2ac Qz5d5 Qze93 Qze1 Qz8c7 Qz81 Qz55 Qze3 Qz138e Qz5 Qz1e Qz1895 Qz6a5 Qz129f.
Import Qz24dc Qz24dd.
Import Qz2064 Qz28a6 Qz28a7 Qz28a8 Qz2470.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem tstore_read_site input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->executing_stack_words s ev rec ->
transaction_fields_after_record s tx ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->
read_head bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->

read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows
(Ix & child & r & a & b & _ & _ & _ & (St & L)) Fetch Call.
pose proof(proj1 Sx)as(E & R & _).
destruct St as(E' & R' & _);unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(tstore_access_peers input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call)as Access.
pose proof(proj1(Access 168 (or_introl eq_refl)))as Post.
split.
- destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _).
exact(peer_handles s t bs pl rows n bo arr tx log builder msg fence first Post Dom Ix).
- exists ev,rec,a,b;split;[exact Fr|split;[exact Lo|split;[exact Gap|split]]].
+ assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
destruct(tstore_dispatch_rows input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower first (n2w 0) address lo items
D M Base Sys Path Time U P After Fr Gap Lo (proj1 Sx) Floor Rows Fetch Call)as(_ & _ & _ & _ & Live).
exact Live.
+ exact(peer_links s t bs pl rows n bo arr tx log builder msg fence first ev a b Post
(fun i I=>proj2(proj2(Access i I))) L).
Qed.
End Qz28a9.

Module Qz28aa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz20b0 Qz269b Qz20c4 Qz20f8 Qz2090 Qz27d0 Qz289e Qz1 Qz1b3 Qz1b4 Qz130e Qzf46 Qzf Qz12fe Qz15af Qz1742 Qz3b9.
Import Qz20fa Qz2064 Qz2515 Qz27cf Qz20ba Qz8b7 Qzd4 Qz3 Qz1c1f Qz450 Qz44f Qz1a9 Qz8b1 Qz23 Qz1b51 Qz18 Qz1da Qzdf7 Qz1374 Qz2c Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz129f.
Import Qz127b Qz54.
Import Qz289f Qz28a9 Qz1c32 Qz1f39 Qzd52.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Definition after_transient:list N:=[84;85;240;241;242;244;245;250;255].
Lemma transient_partition i:List.In i after_self_reads ->i<>93 ->List.In i after_transient.
Proof. unfold after_self_reads,after_transient;cbn[List.In];intros H Ne;assert(93<>i)by congruence;tauto. Qed.

Theorem boundary_reads_transient input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lower<=edge ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->edge<clock x ->
transaction_fields_after_record x tx /\exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_transient head edge ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_self_reads head edge.
Proof.
intros D start main builder Sys Path U P Time Before After Le Prior Credit Snap (Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec (w2n op) 93)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem (transient_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le (N.eq_le_incl _ _ (eq_sym End)) Origin Prior Credit)as Funding.
pose proof(Qz450.declaration_base guestAst _ s0 D)as Base.
destruct(layout_funded_frame start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path Hit Time Funding)
as(_ & _ & root & stack & ev & rec & tail & l & N & X & C & Buf).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Read as(_ & child & r & aa & ak & _ & Low & _ & ((_ & R & _) & _)).
pose proof(proj1(proj1 X))as(_ & Cur & _);rewrite Cur in R;injection R as <-.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Fields & kb & ws & item & items & _ & _ & _ & _ & _ & _ & Rows).
unfold w2w in Fetch;rewrite Code in Fetch.
assert(Fa:transaction_fields_after_record a tx).
{ apply(transaction_field_floor_frame x a tx Fields);intros spec J;unfold gas_cell;now rewrite(f_equal (@memory 64 _) Frame:memory a=memory x). }
pose proof(tstore_read_site input ctxt s0 k sys a b ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Sys (reached_trans _ _ _ _ _ _ Path Hit) ltac:(destruct(evaluate(main,sys))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);cbn in Time;lia)
U P After Fr Gap Low (proj1 X) Fa
(rows_frame_step x a bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Frame Rows)
Read Fetch Run)as(Ix & Warm).
split;intros;assumption.
Qed.
End Qz28aa.

Module Qz28ab.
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
Import Qzd65 Qz1f1a Qz1f0a Qz1f0d Qz1c13 Qz21de Qz2219 Qz1453 Qz227c Qz2284 Qz1cfe Qz22ec Qz1c14 Qz1d0d Qz1c15 Qz1c24 Qz8b7 Qz1343 Qzef6 Qzf0c Qzd4 Qz3 Qz1385 Qz2b5 Qzf18 Qz1218 Qz16a Qz1388 Qz1383 Qz1531 Qz1387 Qz138a Qz4a Qzde Qz11ff Qzf20 Qz1454 Qzf21 Qz18 Qzdf7 Qzdf2 Qz1765 Qz9d Qz67 Qz2ac Qz18e Qz40 Qz31e Qz81 Qz54 Qz6f5 Qzefe Qze97 Qz5 Qz670 Qzc08 Qz1010 Qz8f2 Qz6ac Qz1530 Qz6a5 Qzf83 Qzc06 Qz129f Qz8c5 Qz8f Qz4f.
Import Qz137b.
Import Qz27ae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz1848 Qz184a Qz27ad Qz28a1 Qz27c1 Qz25d1.
Lemma runtime_warm_reads {F}(origin c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order c msg ->pinned_reads origin c bs tx msg ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
pinned_reads origin t bs tx msg.
Proof.
intros M Fr Ev Sk Car Links Order Rx Warm0 Reads Run.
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
pose proof Layout as(_ & _ & _ & _ & TF & FM & MF & FH & _).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Order)as Gap.
assert(WarmOrder:message_warm_order e msg).
{ apply(message_warm_order_frame c e msg ltac:(lia));[intros ptr Cptr;apply U1;right;unfold contained_word in Cptr;lia|exact Warm0]. }
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
apply(pinned_frame origin u2 _ bs tx msg Final).
refine(resident_set_reads origin e u2 bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b
(block_key_address bs) _ v2 Layout _ Tb2 _ Me T K V Run2 _).
- apply in_or_app;right;rewrite Warm;right;now left.
- apply(older_row_query e hp b _ Tb2).
destruct WarmOrder as(A & B).
unfold load_table in B;unfold gas_cell in Field;rewrite Field in B.
change(w2n(load_table(memory e)msg 152)+88<=w2n(table_address b))in B.
rewrite Wb0;lia.
- apply(pinned_frame origin z1 e bs tx msg eq_refl).
exact(pinned_peers origin c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1 Rz1
(read_peers_key c1 z1 bs pl rows n bo arr tx log builder msg fence first (proj1 Order) (proj2 Order) G1 D1 B1 U1 Rc1)
D1 (pinned_frame origin c c1 bs tx msg eq_refl Reads)).
Qed.

Lemma storage_warm_reads {F}(origin c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order c msg ->pinned_reads origin c bs tx msg ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
pinned_reads origin t bs tx msg.
Proof.
intros M Fr Ev Sk Car Links Order Prefix.
refine(runtime_warm_reads origin c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v M Fr Ev Sk Car Links Order _).
destruct Prefix as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay.
Qed.
End Qz28ab.

Module Qz28ac.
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
Import Qzd65 Qz1f1a Qz1f0a Qz1f0d Qz1c13 Qz21de Qz2219 Qz1453 Qz227c Qz2284 Qz1cfe Qz22ec Qz1c14 Qz1d0d Qz1c15 Qz1c24 Qz8b7 Qz1343 Qzef6 Qzf0c Qzd4 Qz3 Qz1385 Qz2b5 Qzf18 Qz1218 Qz16a Qz1388 Qz1383 Qz1531 Qz1387 Qz138a Qz4a Qzde Qz11ff Qzf20 Qz1454 Qzf21 Qz18 Qzdf7 Qzdf2 Qz1765 Qz9d Qz67 Qz2ac Qz18e Qz40 Qz31e Qz81 Qz54 Qz6f5 Qzefe Qze97 Qz5 Qz670 Qzc08 Qz1010 Qz8f2 Qz6ac Qz1530 Qz6a5 Qzf83 Qzc06 Qz129f Qz8c5 Qz8f Qz4f.
Import Qz137b.
Import Qz27ae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz1848 Qz28ab Qz184a Qz24dd Qz28a1 Qz27ad.
Section Prelude.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64) (a b:table_instance).
Variables ws:word 64.
Variable cache:table_instance.
Hypothesis M:mapped h.
Hypothesis Links:linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b.
Hypothesis Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:frame_record ev.
Hypothesis Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb).
Hypothesis K88:88<=w2n kb.
Hypothesis Kpl:w2n kb+128<=w2n pl.
Hypothesis Sk:FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)).
Hypothesis Order:storage_key_order bs tx.
Hypothesis PL:w2n pl+64<=w2n bs.

Local Abbreviation Cx:=(fun x:state 64 F=>cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Lemma sload_before_reads (origin x y:state 64 F)site f args body ls rt v:
lreach (function_body guestFn_op_sload) h site x ->calls_here site f args ->before_storage_calls f=true ->
Qz81.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Cx x ->message_warm_order x msg ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first ->
pinned_reads origin x bs tx msg ->pinned_reads origin y bs tx msg.
Proof.
intros At Here Allow En Run Ex Sx Cache Warm Ry Reads.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold before_storage_calls in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
exact(storage_warm_reads origin c y bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb
Mx Fr Ex Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L Order
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Warm
(pinned_frame origin x c bs tx msg eq_refl Reads) Run). }
assert(Foot:globals y=globals x /\
((forall u,w2n u+8<=w2n heap_limit ->memory y u=memory x u) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(binding_heap x ev (strlit "stack_pop") args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A & _ & _ & W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A & W).
split;[exact A|right;now left].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame c y v(block_key_address bs)C Sx ltac:(destruct Order;pose proof(w2n_lt tx);lia) Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Qz1387.charge_lookup)as ->.
destruct(charge_gas_frame c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with (w2n heap_limit) in Start.
intros u H;apply W;intros ->;rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W).
assert(Rx:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_ & _ & _ & top & o & f' & w & Lay & _);exists top,o,f',w;exact Lay. }
pose proof Rx as(hp & _ & _ & _ & H & _ & Lim & _).
refine(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first Rx Ry _ D Reads).
destruct W as[W|[W|W]].
- refine(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rx Ry H D B _));intros;apply W;lia.
- refine(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rx Ry H D B _));intros;apply W;right;lia.
- exact(read_peers_key x y bs pl rows n bo arr tx log builder msg fence first (proj1 Order)(proj2 Order) Gl D B W Rx).
Qed.
End Prelude.
End Qz28ac.

Module Qz28ad.
Import Qz137b.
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
Import Qz8c3 Qz2131 Qzef6 Qzf0c Qzd4 Qz3 Qz1385 Qz1 Qzf18 Qz16a Qz1388 Qz1531 Qz138a Qzde Qzf20 Qz18 Qzdf7 Qzdf2 Qz67 Qz40 Qz12b1 Qz129a Qzf19 Qz54 Qz6f5 Qze97 Qz5 Qzc08 Qz8f2 Qz6ac Qz1530 Qz6a5 Qzd60 Qz8c5 Qz8f.
Import Qz24dc Qz27bc Qz27ad Qz1848 Qz28a1.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* On a storage access the selected table is the second warm row.
   The 52-byte temporary key lies below the journal and the message. *)
Lemma transaction_storage_peers {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->has_word s(strlit "k")key ->
evaluate(mark_read_call 24 "k",s)=(None,t) ->read_peers s t bs tx msg.
Proof.
intros G M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) "k" tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).

assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).

refine(read_peers_trans s en t bs tx msg (read_peers_frame s en bs tx msg Entry) _).
refine(read_peers_trans en fin t bs tx msg _ (read_peers_frame fin t bs tx msg Exit)).
refine(nonread_mutation_peers en fin bs pl rows n bo arr tx log builder msg fence first row (table_address item) rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G) Member ltac:(discriminate) ltac:(discriminate)
SlotE Me T _).
left;exists key,(n2w 1);exact(conj K(conj V Body)).
Qed.
End Qz28ad.

Module Qz28ae.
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
Import Qz182c Qz1848 Qz1ef7 Qz1ef5 Qz6aa Qz8b7 Qz3 Qz450 Qz1c05 Qz1850 Qz16b5 Qz44f Qz184e Qz23 Qzd52 Qz18 Qz8e9 Qz2ac Qz5d5 Qz1067 Qz81 Qz129a Qzc54 Qze3 Qz5 Qz670 Qz1e Qz1ef6 Qz1077 Qz6a5 Qz159.
Import Qzd4 Qz4a Qz27ae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem storage_witness_reads origin input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
storage_cache_sites s X ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time (Idx & Pins).
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(J:24<=journal_bytes)by(vm_compute;discriminate).
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(W:forall b len a,X b len ->contained_word b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(Keep:forall a,storage_live_cell s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a).
{ intros a I.
assert(Fp:wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r & b & len & Rw & Sg & C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(rollback_footprint_above_block s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia) Fp)as B.
destruct I as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]].
+ apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+ apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W log journal_bytes a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+ destruct(live_row_bounds s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data) Sg)as(Lb & Sz & Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
}
pose proof RM as(h & os & fs & ws & Lay).
pose proof(proj1 Lay)as H';pose proof(eq_trans(eq_sym H)H')as Eq;injection Eq as <-.
assert(Frame:forall a,undo_read_cell s bs tx msg os fs ws a ->memory t a=memory s a).
{ intros a I;apply Keep;destruct I as[C|[C|[C|(r & b & len & Ir & _ & Sg & C)]]];[now left|right;now left|right;right;now left|].
do 4 right;exists r,b,len;split;[|auto];exists hp,os,fs,ws;split;[exact Lay|split;[exact Ext|apply List.in_or_app;now right]]. }

split.
- exact(beacon_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws Lay P (proj1 Span) D Byte Idx Frame).
- intros off I;rewrite <-(Pins off I);unfold gas_cell;apply Frame;right;right;left.
unfold contained_word;destruct I as[->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz28ae.

Module Qz28af.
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
Import Qz1f1a Qz1f0d Qz1c13 Qz21de Qz1f12 Qz229a Qz1f38 Qz227b Qz1f11 Qz20f7 Qz182c Qz22ec Qz24a2 Qz24a5 Qz256c Qz24a4 Qz2494 Qz2304 Qz2565 Qz184b Qz1f31 Qz212c Qz212d Qz2134 Qz1c32 Qz1f1e Qz1f20 Qz2132 Qz1c46 Qz1861 Qz1c11 Qz1f24 Qz2135 Qz1f3a Qz1c0f Qz105f Qz12af Qz8b7 Qzd4 Qz3 Qz1385 Qz1 Qz150 Qz16a Qz1388 Qz1531 Qz44f Qz184e Qzde Qz11ff Qzd52 Qze2e Qzf21 Qz18 Qzdf7 Qz2ac Qz5d5 Qz1067 Qz630 Qz31e Qz81 Qz11c8 Qz12b1 Qz129a Qz54 Qze3 Qz5 Qz1010 Qz1e Qz8f2 Qz1f29 Qz6ac Qz1530 Qz129f Qz1631 Qz8f Qz4f.
Import Qz1848 Qz184a Qz28a1 Qz27ad Qz28ad Qz27be Qz28ae.
Import Qz27ae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem readable_storage_read_handles {F}(origin head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->pinned_reads origin c bs tx msg ->
(forall before last,reached read_storage_body c after_storage_mark before ->has_word before(strlit "addr")addr ->
cache_prefix before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->pinned_reads origin before bs tx msg ->pinned_reads origin last bs tx msg) ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->pinned_reads origin t bs tx msg.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Idx Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Prefix:exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\(G mid /\R mid) /\pinned_reads origin mid bs tx msg).
{ pose proof(proj1 M)as C;pose proof(proj1 Order)as BL.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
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
- split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(buffer_readable_block c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(readable_block_frame c c1 bs addr eq_refl Key))as Kz.
exact(transaction_readable_block x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(readable_block_frame z1 x1 bs addr eq_refl Kz) (mapped_preserved _ _ _ _ Run1 M) (bind_same _ _ _) Mark). }
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
split.
+ pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
+ assert(Post:G mid /\R mid).
{ refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _ (bind_same _ _ _) Mark).
apply(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
split;[exact Post|].
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x1 Gx)as Rx.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mid (proj1 Post))as Ry.
refine(pinned_peers origin x1 mid bs pl rows n bo arr tx log builder msg fence first Rx Ry
(transaction_storage_peers x1 mid bs pl rows n bo arr tx log builder msg fence first (block_key_address bs)
Rx Mx (bind_same _ _ _) Mark) (proj1(evaluate_invariants _ _ _ _ Mark)) _).
apply(pinned_frame origin z1 x1 bs tx msg eq_refl).
exact(pinned_peers origin c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1
(rt_same x1 z1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)
(read_peers_key c1 z1 bs pl rows n bo arr tx log builder msg fence first BL (proj2 Order) G1 D1 B1 U1 Rc1)
D1 (pinned_frame origin c c1 bs tx msg eq_refl Idx)).
}
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct Prefix as(mid & last & L & End & Close & A & Km & Cm & (Gm & Rm) & Im).
apply(pinned_frame origin last t bs tx msg Close).
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(storage_read_split read_storage_body c mid last addr v Visit (proj1(path_mapped _ _ _ _ M Visit)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(pinned_frame origin mid last bs tx msg Frame Im).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame mid mark bs addr Entry Km) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(pinned_frame origin done_ last bs tx msg Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:pinned_reads origin marked bs tx msg).
{ exact(block_mark_reads origin mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head marked (proj1 W))
(readable_block_frame mid mark bs addr Entry Km) Mk K Write (pinned_frame origin mid mark bs tx msg Entry Im)). }
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(cache_frame_eq mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(readable_block_frame mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
apply(Witness before done_ AtWitness Ab (cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gb Rb Read);[|exact(pinned_frame origin marked before bs tx msg Next Ik)].
assert(Bound:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.

Theorem readable_beacon_get_storage_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys read_storage_body c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->pinned_reads origin c bs tx msg ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(readable_storage_read_handles origin head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root) Addr Sk KeyOrd PL Gap After O BA Low Cache Key Idx _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut Ib.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(storage_witness_reads origin input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) _ Read End Ib).
- destruct KeyOrd;lia.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qz28af.

Module Qz28b0.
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
Import Qze71 Qze6b Qz4f5 Qz1d09 Qz1f08 Qz1f0d Qz1c13 Qz1f12 Qz227b Qz1bf8 Qz1bf4 Qz1cfe Qz1c48 Qz182c Qz1822 Qz22ec Qz24a3 Qz2565 Qz182f Qz184b Qz1f0e Qz1d0d Qz1eea Qz1c28 Qz2561 Qz1f1d Qz1c32 Qz1f1e Qz1c24 Qz1f2c Qz1ee9 Qz1d25 Qz1d26 Qz1d24 Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz2b5 Qz1 Qz138d Qz189e Qz1899 Qz138b Qz1529 Qz1527 Qz44f Qz184e Qz1a9 Qzde Qz1aac Qzd52 Qz138f Qz473 Qzf21 Qz18 Qz186f Qzdf7 Qz1aee Qze89 Qz1c51 Qz2ac Qz5d5 Qz123e Qze93 Qze1 Qz8c7 Qz31e Qz81 Qz8b8 Qz11c8 Qz55 Qz1701 Qze3 Qz138e Qz1828 Qz5 Qz1010 Qzdde Qz1e Qz1577 Qz8f2 Qz6ac Qz159 Qz1631 Qz4f.
Import Qz27ae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz1848 Qz184a Qz28af.
Theorem readable_sload_get_reads origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
G h ->R h ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->pinned_reads origin x bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep Gh Rh At Here En Run Time Reads.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(readable_sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx & Rx & Cx & Keys & Shape & Slab).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(T:has_word x(strlit "target")target).
{ destruct Slot as[Safe|(Top & Away)].
- exact(sload_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(sload_target h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(sload_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
exact(readable_beacon_get_storage_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(pinned_frame origin x c bs tx msg eq_refl Reads) Run Time).
Qed.
End Qz28b0.

Module Qz28b1.
Import Qz8e9 Qz927 Qzc08 Qz1ef7.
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
Import Qze71 Qze6b Qz4f5 Qz1d09 Qz1f08 Qz1f0d Qz1c13 Qz1f12 Qz227b Qz1bf8 Qz1bf4 Qz1cfe Qz1c48 Qz182c Qz1822 Qz22ec Qz24a3 Qz2565 Qz182f Qz184b Qz1f0e Qz1d0d Qz1eea Qz1c28 Qz2561 Qz1f1d Qz1c32 Qz1f1e Qz1c24 Qz1f2c Qz1ee9 Qz1d25 Qz1d26 Qz1d24 Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz2b5 Qz1 Qz138d Qz189e Qz1899 Qz138b Qz1529 Qz1527 Qz44f Qz184e Qz1a9 Qzde Qz1aac Qzd52 Qz138f Qz473 Qzf21 Qz18 Qz186f Qzdf7 Qz1aee Qze89 Qz1c51 Qz2ac Qz5d5 Qz123e Qze93 Qze1 Qz8c7 Qz31e Qz81 Qz8b8 Qz11c8 Qz55 Qz1701 Qze3 Qz138e Qz1828 Qz5 Qz1010 Qzdde Qz1e Qz1577 Qz8f2 Qz6ac Qz159 Qz1631 Qz4f.
Import Qz27ae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz1765 Qz2566 Qz129f Qz1848 Qz24dd Qz27ad Qz1f11 Qz28ac Qz28b0 Qz22ee.
Theorem readable_sload_reads_exit origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->aligned_stack h ev rec ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
message_warm_order h msg ->transaction_fields_after_record h tx ->
pinned_reads origin h bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time Warm Fields Reads.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia) All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y:state 64 HostMemory=>pinned_reads origin y bs tx msg).
set(Q:=fun y=>LiveCache y /\G y /\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte (Hx & Gx & Rx).
assert(Op:operand_heap x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
split;[|exact(conj Gy (operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx))].
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head y Gy)as B.
pose proof A as(top & _ & _ & _ & H & _).
refine(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first A B
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y top A B H Dom Byte _)) Dom Hx).
intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Post:Q t).
2:{ exact(proj1 Post). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move sload_allowed _ M sload_checked r t
(conj Reads (conj Gh Rh)) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit (LiveX & Gx & Rx) En Body Flow.
pose proof(lreach_reached _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
assert(Gz:G z).
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)as B.
pose proof A as(hp & _ & _ & _ & H & _ & Lim & _).
refine(pinned_peers origin x z bs pl rows n bo arr tx log builder msg fence first A B
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z hp A B H Dom Byte _)) Dom LiveX).
intros loc L E;apply LowW;exact(N.le_trans _ _ _ E Lim). }
split;[exact Gz|].
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Hp & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+ constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx (arithmetic_reader_sound 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Dom Byte (conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl & Words).
destruct(readable_sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _ & Cp).
split;[|exact(conj Gz Rz)].
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)as B.
pose proof A as(top & _ & _ & _ & H & _).
refine(pinned_peers origin x z bs pl rows n bo arr tx log builder msg fence first A B
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z top A B H Dom Byte _)) Dom LiveX).
intros;apply Words;right;lia.
- apply bool_decide_spec in Ch.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(readable_sload_get_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia))as(Keep & Rest).
split;[|exact Rest].
exact(readable_sload_get_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Slot Ptr Cell Key Cache Sep Gh Rh Visit Here En Body ltac:(lia) LiveX).
+ assert(Allowed:before_storage_calls f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(readable_sload_prelude_call head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx)as(_ & Gz & Rz & W & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct(readable_sload_early_records h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl (All _ _ (reached_root _ _)) Order PL x site f args
(fun q u L=>All q u(lreach_reached _ _ _ _ L)) Cache Warm Fields Visit Here (or_introl Allowed))as(_ & Wx & _ & Cx & _).
exact(sload_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl (All _ _ (reached_root _ _)) Order PL origin x z site f args body ls rt v
Visit Here Allowed En Body (proj1 Current) (All _ _ At) Cx Wx
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz) LiveX).
Qed.
End Qz28b1.

Module Qz28b2.
Import Qz1ef8 Qz1f31 Qze2e.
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
Import Qze71 Qze6b Qz4f5 Qz1d09 Qz1f08 Qz1f0d Qz1c13 Qz1f12 Qz227b Qz1bf8 Qz1bf4 Qz1cfe Qz1c48 Qz182c Qz1822 Qz22ec Qz24a3 Qz2565 Qz182f Qz184b Qz1f0e Qz1d0d Qz1eea Qz1c28 Qz2561 Qz1f1d Qz1c32 Qz1f1e Qz1c24 Qz1f2c Qz1ee9 Qz1d25 Qz1d26 Qz1d24 Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qz2b5 Qz1 Qz138d Qz189e Qz1899 Qz138b Qz1529 Qz1527 Qz44f Qz184e Qz1a9 Qzde Qz1aac Qzd52 Qz138f Qz473 Qzf21 Qz18 Qz186f Qzdf7 Qz1aee Qze89 Qz1c51 Qz2ac Qz5d5 Qz123e Qze93 Qze1 Qz8c7 Qz31e Qz81 Qz8b8 Qz11c8 Qz55 Qz1701 Qze3 Qz138e Qz1828 Qz5 Qz1010 Qzdde Qz1e Qz1577 Qz8f2 Qz6ac Qz159 Qz1631 Qz4f.
Import Qz27ae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz1848 Qz184a Qz24dd Qz27ad Qz28b1 Qz1765 Qz129f Qz2566.
Theorem sload_dispatch_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->(installed_key_before start pl \/w2n kb+128<=w2n pl) ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->readable_block s bs target ->
witness_cache_after_workspaces start ws ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->cache_locations pl bs msg cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
message_warm_order s msg ->transaction_fields_after_record s tx ->beacon_reads s bs tx msg ->pinned_reads s t bs tx msg.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Rows Gs Fetch Run Warm Fields Reads.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as <-.
destruct HeadPath as(phead & AtHead).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
pose proof(cache_input_gap pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia) ltac:(lia) Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=pinned_reads s t bs tx msg).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(Rt & Qt & St);exact(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl)). }
refine(placed_rows_dispatch Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sload)h)in Body.
change(evaluate(function_body guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
assert(Entry:sload_get_entry start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(readable_sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After O BA LowFloor (fun q u L=>Sk q u(lreach_reached _ _ _ _ L))
Gh Rh Ch Visit Here)as(_ & _ & Cx & _).
split;[exact(Sk _ _ (lreach_reached _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(cache_prefix_reads _ ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq x (set_locals ls(dec_clock x)) ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(cache_at_sload_from_get input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(sload_writers_from_cache start _ rec lower M Base
(reached_trans _ _ _ _ _ _ Sys Body) U P Cache)as Writers.
pose proof(world_sites_from_writers start _ rec lower M Base (reached_trans _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time (reached_return_time _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>world_read_writers input ctxt s0 k x (w2n rec) D
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Body)At)
(executing_stack_floor s ev rec(proj1 Live))(world_state_reads_from_trie input ctxt s0 k sys x z sp lower v bs (w2n rec)
D M Base Sys (reached_trans _ _ _ _ _ _ Body At) U P Bs0 ltac:(lia) Ptr T End
(executing_stack_floor s ev rec(proj1 Live)) Bound (Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(initialized_read_frames input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia) Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
destruct(readable_sload_reservations_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End)
as(Reserve & Ry & Bank).
assert(Wh:message_warm_order h msg).
{ apply(message_warm_order_frame s h msg ltac:(pose proof(w2n_lt hp);lia));[|exact Warm].
intros;now rewrite(f_equal (@memory 64 _) Eq:memory h=memory s). }
assert(Fh:transaction_fields_after_record h tx).
{ apply(transaction_field_floor_frame s h tx Fields);intros;unfold gas_cell;now rewrite(f_equal (@memory 64 _) Eq:memory h=memory s). }
pose proof(readable_sload_reads_exit s input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End Wh Fh (pinned_frame s s h bs tx msg Eq (conj Reads(fun _ _=>eq_refl))))as ReadY.
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words.
pose proof Ry as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof(peers_low bs pl rows n bo arr tx log builder msg fence first y y t
(peers_frame bs pl rows n bo arr tx log builder msg fence first y y RM eq_refl) Dm Byte
ltac:(intros name I;apply Keys;cbn in I;cbn;tauto) Words)as(Rt & Peers).
exact(pinned_peers s y t bs pl rows n bo arr tx log builder msg fence first RM Rt Peers Dm ReadY).
Qed.
End Qz28b2.

Module Qz28b3.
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
Import Qz21de Qz1bf4 Qz21c2 Qz20c8 Qz22a6 Qz22a7 Qz22ab Qz1f39 Qz1f3a Qz8b7 Qzd4 Qz3 Qz138d Qz3c9 Qz1899 Qz44f Qz1a9 Qz4a Qzde Qz8b1 Qz12bc Qz1aff Qzf21 Qz18 Qz1765 Qz5d5 Qz81 Qz5 Qz1e Qz1895 Qz129f Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem sload_access_cells input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R K Layout Fetch Call i I.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
unfold gas_cell;set(x:=(ev+n2w i)%w).
pose proof(proj1 Live)as Sx.
pose proof(executing_stack_floor s ev rec Sx)as Lo.
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->j<>i ->x<>(ev+n2w j)%w)
by(intros j J Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros j J;apply Ne;cbn in J;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros j J;apply Ne;cbn in J;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(initialized_sload_cell input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Cls RxBound Hd Cell).
Qed.
End Qz28b3.

Module Qz28b4.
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
Import Qzd65 Qz21de Qz2113 Qz211b Qz2290 Qz2121 Qz2120 Qz211c Qz2f2 Qzd4 Qz1 Qz156e Qz1669 Qz1665 Qz184e Qz4a Qzd52 Qz1521 Qz18 Qzed2 Qz12cb Qze97 Qz5 Qz670 Qzc08 Qz146c Qz185a Qz6a5 Qz159 Qzd60 Qz129d Qz8c5 Qzeed Qz4f.
Import Qz24dc Qz229a Qz229b Qzebc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem selected_read_peers {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(created_key s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
read_peers s t bs tx msg.
Proof.
intros M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _ & _ & Block & Tx & Warm & G & ND & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Finish:forall stop,heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) ->
(forall q b len a,List.In q active ->table_address q<>table_address outer ->
instance_segments q b len ->contained_word b len a ->memory t a=memory s a) ->
read_peers s t bs tx msg).
{ intros stop Pt Align Grow Keep Peer.
unfold active in *.
rename G into Group.
set(sp:=Build_record_table 32 20 24 8).
assert(Sp:List.In sp tx_rows)by(unfold sp;cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ sp Tx Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
assert(Id0:table_address outer=table_address item).
{ pose proof(proj2 Slot)as So;pose proof(proj2 Sl)as Sq;change(gas_cell s tx 32=Word(table_address item))in Sq;congruence. }
intros base off P;split.
- unfold gas_cell;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
+ apply(Keep bs 80);[left;left;left;auto|left;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep tx 72);[left;right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep tx 72);[left;right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h r ReadSlot Tr;apply(truncate_row_segments s t h r Tr D B).
pose proof(peer_location s bs tx msg old fresh warm base off h r hp _ Block Tx Warm Group P ReadSlot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
assert(Distinct:table_address item<>table_address r).
{ destruct Loc as[Old|[(Fresh & spec & Member & E & ->)|Hot]].
- rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist.
rewrite Eq0,app_assoc,map_app in Dist;cbn[map]in Dist.
intro Same;apply(List.NoDup_remove_2 (map table_address(old++pre0))(map table_address rest0)(table_address item) Dist).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(Diff:record_offset sp<>record_offset spec).
{ change(record_offset sp)with 32;destruct P as[(Q & _)|[(_ & [A|A])|(Q & _)]];try rewrite Q in *;lia. }
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist;rewrite map_app in Dist.
apply(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))sp spec _ _ Sp Member Diff Sl).
split;[exact(proj1(proj1 Binding))|now rewrite E].
- assert(Cut:(old++fresh)++warm=(old++pre0)++item::(rest0++warm))by(rewrite Eq0;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2 (map table_address(old++pre0))(map table_address(rest0++warm))(table_address item) ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto. }
intros b len a Seg Cell;refine(Peer r b len a I _ Seg Cell);rewrite Id0;exact(not_eq_sym Distinct). }
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
assert(Width:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell s tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique s hp hp outer q (proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
destruct Query as[Created|[Early|[High End]]].
+ destruct(miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro (created_outer_query s bs tx msg fence first hp outer target Created (proj2 Slot) H Ro)
Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia) Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply remove_spec;auto.
+ destruct(miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro (storage_early_query s tx hp log kb outer registry target Live Early)
Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia) Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply remove_spec;auto.
+ destruct(scratch_miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro High ltac:(lia) Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia) Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply remove_spec;auto.
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=remove_address r items).
assert(Group:reusable_instance_group s hp owns(r::(rest++active))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(remove_spec _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->table_address r<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret owns (rest++active) M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & Aln & Grow & Id & _ & _ & Gt & Keep & Peer).
apply(Finish stop Pt Aln Grow Keep);intros q b len a I0 _;apply Peer;apply List.in_or_app;auto.
Qed.
End Qz28b4.

Module Qz28b5.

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
Import list.
Import pan_commonProps.
Import Qz2105 Qz214c Qz2154 Qz2156 Qz1f1e Qz159.
Import Qz1f0d Qz1c13 Qz1f38 Qz2128 Qz2155 Qz20f7 Qz182c Qz184b Qz211c Qz1c32 Qz210a Qz8b7 Qz3 Qz1 Qz44f Qz184e Qzd52 Qz18 Qz186f Qz185f Qz185e Qz1c4f Qz2ac Qz5d5 Qz81 Qz11c8 Qz54 Qze3 Qz5 Qz1e Qz146c Qz1631.
Import Qz182f Qz237c Qz1f11 Qz257a Qzc08 Qz670.
Import Qzf0d Qz229d Qz27bf Qz27ae Qz28b4 Qz260c Qz227b Qz1ebf Qz129a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem sstore_read_selection origin input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx target ->account_block_key s bs target ->pinned_reads origin s bs tx msg ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\pinned_reads origin en bs tx msg /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Pins Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map (Qze3.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
destruct(beacon_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qze3.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:pinned_reads origin after bs tx msg).
{ exact(located_optional_reads origin input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ (Qze3.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target (account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))
(pinned_frame origin s account bs tx msg Entry Pins)). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(sstore_selection head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me (MoveG after en Frame Ga) (MoveR after en Frame Ra) B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(pinned_frame origin after x bs tx msg E Save)|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem located_set_reads origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->separated_block_account_key bs target ->pinned_reads origin y bs tx msg ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\pinned_reads origin z bs tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Marks Addr Arg Older Above Body Bound.
assert(Keys:account_key_phase true y tx target /\account_block_key y bs target).
{ destruct Position as[Early|Hi].
- exact(located_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(sstore_read_selection origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Marks Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Rec & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(located_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
pose proof(selected_read_peers en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v
Me We Selected Before ltac:(lia) After Older A K T ltac:(right;destruct Position;[left;lia|now right]) Update)as Peers.
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exact(pinned_frame origin fin z bs tx msg Frame
(pinned_peers origin en fin bs pl rows n bo arr tx log builder msg fence first (RM en Ge) (RM fin Gf) Peers
(proj1(evaluate_invariants _ _ _ _ Update)) Rec)).
Qed.
End Qz28b5.

Module Qz28b6.
Import SourceSemantics.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1f0d Qz1c13 Qz227b Qz1f11 Qz20d7 Qz182c Qz22ec Qz24a2 Qz24a4 Qz2494 Qz2304 Qz184b Qz2134 Qz1c32 Qz1f1e Qz2135 Qz105f Qz12af Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz184e Qzde Qz1281 Qzd52 Qze2e Qzf21 Qz18 Qzdf7 Qz2ac Qz5d5 Qz1067 Qz630 Qz31e Qz81 Qz11c8 Qz129a Qz54 Qz203d Qze3 Qze97 Qz5 Qz1010 Qz1e Qz8f2 Qz1f29 Qz6ac Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qz27ae Qz27be Qz28ae.
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem readable_beacon_original_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->pinned_reads origin c bs tx msg ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 KeyOrd);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(pinned_frame origin c t bs tx msg Frame Idx).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(pinned_frame origin done_ t bs tx msg Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:pinned_reads origin marked bs tx msg).
{ exact(block_mark_reads origin mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head marked (proj1 W))
(readable_block_frame c mark bs addr Entry Key) Mk K Write (pinned_frame origin c mark bs tx msg Entry Idx)). }
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock done_)by lia.
refine(storage_witness_reads origin input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) _ Read End (pinned_frame origin marked before bs tx msg Next Ik)).
apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qz28b6.

Module Qz28b7.
Import Qz1ef8.
Import Qz8e9 Qz927 Qzc08 Qz1ef7.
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
Import Qz1f1a Qz1f0d Qz1c13 Qz21de Qz1f12 Qz229a Qz1f38 Qz227b Qz1f11 Qz20f7 Qz182c Qz22ec Qz24a2 Qz24a5 Qz256c Qz24a4 Qz2494 Qz2304 Qz2565 Qz184b Qz1f31 Qz212c Qz212d Qz2134 Qz1c32 Qz1f1e Qz1f20 Qz2132 Qz1c46 Qz1861 Qz1c11 Qz1f24 Qz2135 Qz1f3a Qz1c0f Qz105f Qz12af Qz8b7 Qzd4 Qz3 Qz1385 Qz1 Qz150 Qz16a Qz1388 Qz1531 Qz44f Qz184e Qzde Qz11ff Qzd52 Qze2e Qzf21 Qz18 Qzdf7 Qz2ac Qz5d5 Qz1067 Qz630 Qz31e Qz81 Qz11c8 Qz12b1 Qz129a Qz54 Qze3 Qz5 Qz1010 Qz1e Qz8f2 Qz1f29 Qz6ac Qz1530 Qz129f Qz1631 Qz8f Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz27ae Qz28b6 Qz28af.
Theorem store_original_reads origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
Qz81.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(pinned_reads origin x bs tx msg ->pinned_reads origin t bs tx msg).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(readable_sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_ & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(readable_beacon_get_storage_original input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep HeadNib InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
- intros Ix.
exact(readable_beacon_original_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(pinned_frame origin x c bs tx msg eq_refl Ix) Run Time).
Qed.
Theorem store_current_reads origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
readable_block x bs target ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
pinned_reads origin x bs tx msg ->(G t /\R t) /\pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(readable_sstore_prelude head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b original_phrase read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(sstore_address_entry u target read_args op ol ort (lreach_code _ _ _ _ (proj1 M)Visit) Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0 & _ & _ & _ & _ & _ & Lim0 & BT0 & TF0 & FM0 & MF0 & FH0 & _).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
destruct(readable_beacon_get_storage_original input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr (All _ _ Visit) Order PL Gap After O BA Low
(readable_block_frame u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep OriginHead InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Gz & Rz).
pose proof(cache_placed_slab h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pe.
destruct(readable_original_placed input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(readable_block_frame u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep K88 ltac:(lia) PW Pe Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & First).
pose proof(readable_block_frame x z bs target (eq_sym Close) Position)as Kz.
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
split.
{ exact(readable_beacon_get_storage input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ OriginHead (cache_input_gap pl bs msg next ltac:(lia) ltac:(lia) LocZ)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time). }
{
exact(readable_beacon_get_storage_reads origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
(pinned_frame origin x c bs tx msg eq_refl Ix) Run Time). }
Qed.
End Qz28b7.

Module Qz28b8.
Import Qz1ef8.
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
Import list.
Import pan_commonProps.
Import Qz2145 Qz1f0d Qz1c13 Qz21de Qz2568 Qz229a Qz256b Qz256f Qz1f38 Qz227b Qz1bf4 Qz1f11 Qz20f7 Qz182c Qz22ec Qz24a5 Qz256c Qz24a4 Qz182f Qz184b Qz256e Qz2570 Qz2571 Qz1f31 Qz212c Qz212d Qz212f Qz2144 Qz2130 Qz228a Qz215b Qz1c32 Qz1f1e Qz1f39 Qz2560 Qz1f3a Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qzf18 Qz138d Qz1899 Qz3e4 Qz138b Qz1531 Qz1529 Qz1527 Qz44f Qz184e Qz1a9 Qzde Qz8b1 Qz1aac Qz11ff Qzd52 Qz12bc Qz138f Qz473 Qz1b3d Qzf21 Qz18 Qzdf7 Qz2ac Qz5d5 Qze1 Qz8c7 Qz81 Qz8b8 Qz11c8 Qz129a Qz54 Qz55 Qze3 Qz138e Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1631 Qz4f.
Import Qz31e Qz1f15 Qz1f12 Qz27ae Qz24dd Qz28a1 Qz28b7 Qz28ab Qz260d Qz257e Qz2289 Qz1ebf Qz1cfe Qze97.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem store_body_reads origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
(created_key h bs tx msg fence first target \/separated_block_account_key bs target) ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->

G h ->R h items ->
let Live:=fun u=>G u /\pinned_reads origin u bs tx msg /\pending_reservations h u bs pl rows n bo arr tx log builder msg fence first in
pinned_reads origin h bs tx msg ->
(forall site args x p ls rt v z,lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
Live x ->Qz81.entry_call x(strlit "set_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->G t /\pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
assert(Done:Live t);[|exact(conj(proj1 Done)(proj1(proj2 Done)))].
refine(sstore_flow h t ev Live r lower M Ev Fr _ _ (conj Gh(conj Ih(fun _ _ RX=>RX))) Run Good Time).
- intros x y Mx Op (Gx & Ix & Pre).
pose proof(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
refine(conj Gy(conj _ (pending_operand h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia) Order Op Pre))).
destruct Op as(_ & Dm & B & W).
pose proof(RM x Gx)as(hp & _ & _ & _ & H & _ & Lim & _).
refine(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first (RM x Gx)(RM y Gy)
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp (RM x Gx)(RM y Gy) H Dm B _)) Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here (Gx & Ix & Pre) En Body Bound.
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx (conj Gl(conj Dom(conj Byte _))) Gx).
intros ptr H;change scratchStart with (w2n heap_limit)in H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- exact(evm_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia) Before ltac:(lia) O BA Low Gl Dom Byte W).
- exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL (proj1 Order) Gap ltac:(lia) O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(pinned_peers origin x z bs pl rows n bo arr tx log builder msg fence first (RM x Gx)(RM z Gz) _ Dom Ix).
pose proof(RM x Gx)as(top & _ & _ & _ & H & _ & Cap & _).
destruct Eff as[S|[W|W]].
- refine(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z top (RM x Gx)(RM z Gz) H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- refine(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x z top (RM x Gx)(RM z Gz) H Dom Byte _)).
intros;apply W;right;lia.
- exact(read_peers_key x z bs pl rows n bo arr tx log builder msg fence first (proj1 Order)(proj2 Order) Gl Dom Byte W (RM x Gx)). }
refine(pending_buffer h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia) Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(saved_warm_entry head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_ & Rx).
destruct(proj2(readable_sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(runtime_warm_reads origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML Order (RM e Ge)
(proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix) Body). }
intros _ X RX;specialize(Pre (RM x Gx) X RX).
exact(storage_warm_reservations head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia) Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body X (preserve_reservations_frame x e bs tx msg fence first eq_refl X Pre)).
+ destruct(readable_saved_original_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx & Step).
destruct(store_original_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz & _) & Keep). refine(conj Gz(conj (Keep Ix) _)).
intros _;exact(preserve_reservations_trans h x z bs tx msg fence first (Pre Rx) Step).
+ pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:readable_block x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(created_key_reads x bs tx msg fence first target (created_key_keep h x bs tx msg fence first target (Pre (RM x Gx)) Created) Index))
as(hq & item & Pq & Sq & Rq & Wq & Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(located_readable_key x bs pl rows n bo arr tx log builder msg fence first target (RM x Gx) Index Pos). }
destruct(store_current_reads origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz & _) & Iz).
refine(conj Gz(conj Iz _)).
intros _;refine(preserve_reservations_trans h x z bs tx msg fence first (Pre (RM x Gx)) _).
destruct Position as[Created|Pos].
* exact(proj2(created_current_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Created Pre Gh Rh At Here En Body Bound Index)).
* exact(proj2(saved_current_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2(proj1(proj2(proj1 Ih)))) Pos) Cache Sep PW Placed Loc Pos Gh Rh At Here En Body Bound Index)).
+ exact(Write site args x p ls rt v z At Here (conj Gx(conj Ix Pre)) En Body Bound).
Qed.
End Qz28b8.

Module Qz28b9.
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
Import Qzd65 Qz21de Qz229a Qz256b Qz229b Qz2113 Qz211b Qz1f11 Qz182c Qz182f Qz23fd Qz22f6 Qz184b Qz2121 Qz211c Qz1c32 Qz1f3a Qz210a Qz8b7 Qz2f2 Qzd4 Qz3 Qz1 Qz156e Qz1669 Qz1665 Qz44f Qz184e Qz4a Qz319 Qzd52 Qz1521 Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qz129a Qz54 Qzed2 Qze3 Qz12cb Qze97 Qz5 Qz670 Qzc08 Qz1e Qz146c Qz185a Qz6a5 Qz159 Qzd60 Qz129d Qz8c5 Qzeed Qz1631 Qz4f.
Import Qz28b4 Qz27c3 Qz27ae Qz25f6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem created_read_selection origin input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
created_key s bs tx msg fence first target ->read_indexes s bs tx ->pinned_reads origin s bs tx msg ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\(preserves_reservations s en bs tx msg fence first /\pinned_reads origin en bs tx msg) /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Marks Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map (Qze3.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
pose proof(preserve_reservations_frame s account bs tx msg fence first Entry)as Pre.
destruct(created_key_reads account bs tx msg fence first target
(created_key_keep s account bs tx msg fence first target Pre Created)
(read_indexes_state_frame s account bs tx Entry Ix))as(Phase & Block).
destruct(resident_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qze3.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:preserves_reservations s after bs tx msg fence first).
{ apply(preserve_reservations_trans s account after bs tx msg fence first (preserve_reservations_frame s account bs tx msg fence first Entry)).
exact(resident_reservations input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ (Qze3.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target Phase
Block Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))). }
assert(Rec:pinned_reads origin after bs tx msg).
{ exact(resident_optional_reads origin input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ (Qze3.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target Phase Block Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))
(pinned_frame origin s account bs tx msg Entry Marks)). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(sstore_selection head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me (MoveG after en Frame Ga) (MoveR after en Frame Ra) B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[refine(conj _ (pinned_frame origin after x bs tx msg E Rec));exact(preserve_reservations_trans s after x bs tx msg fence first Save (preserve_reservations_frame after x bs tx msg fence first E))|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem created_set_reads origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->created_key y bs tx msg fence first target ->pinned_reads origin y bs tx msg ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\pinned_reads origin z bs tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Marks Addr Arg Older Above Body Bound.
destruct(created_read_selection origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Position Iy Marks Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & (Save & Rec) & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(created_key_row en bs tx msg fence first target (Build_record_table 32 20 24 8) hp outer
(created_key_keep y en bs tx msg fence first target Save Position) ltac:(cbn[tx_rows List.In];tauto) eq_refl
(proj2 Slot) Ptr (proj1 Ro))as Query.
pose proof(resident_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Query A K T Update)as Gf.
pose proof(selected_read_peers en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v
Me We Selected Before ltac:(lia) After Older A K T (or_introl(created_key_keep y en bs tx msg fence first target Save Position)) Update)as Peers.
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exact(pinned_frame origin fin z bs tx msg Frame
(pinned_peers origin en fin bs pl rows n bo arr tx log builder msg fence first (RM en Ge) (RM fin Gf) Peers
(proj1(evaluate_invariants _ _ _ _ Update)) Rec)).
Qed.
End Qz28b9.

Module Qz28ba.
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
Import list.
Import pan_commonProps.
Import Qz2145 Qz1f0d Qz1c13 Qz21de Qz2568 Qz229a Qz256b Qz256f Qz1f38 Qz227b Qz1bf4 Qz1f11 Qz20f7 Qz182c Qz22ec Qz24a5 Qz256c Qz24a4 Qz182f Qz184b Qz256e Qz2570 Qz2571 Qz1f31 Qz212c Qz212d Qz212f Qz2144 Qz2130 Qz228a Qz215b Qz1c32 Qz1f1e Qz1f39 Qz2560 Qz1f3a Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qzf18 Qz138d Qz1899 Qz3e4 Qz138b Qz1531 Qz1529 Qz1527 Qz44f Qz184e Qz1a9 Qzde Qz8b1 Qz1aac Qz11ff Qzd52 Qz12bc Qz138f Qz473 Qz1b3d Qzf21 Qz18 Qzdf7 Qz2ac Qz5d5 Qze1 Qz8c7 Qz81 Qz8b8 Qz11c8 Qz129a Qz54 Qz55 Qze3 Qz138e Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1631 Qz4f.
Import Qze97 Qz28b5 Qz257c Qz260d Qz1ebf Qz28b8 Qz27ae Qz28b9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem sstore_body_pinned origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
(created_key h bs tx msg fence first target \/separated_block_account_key bs target) ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
remaining_links h tx ->
G h ->R h items ->
pinned_reads origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->G t /\pinned_reads origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose (RM:=mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(store_body_reads origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia) BA ltac:(lia) All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here (Gx & Pins & Pre) En Body Bound.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(created_write_records input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia) BA ltac:(lia) All
Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_ & Rows & _) & _);exact Rows.
- destruct(located_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia) BA ltac:(lia) All
Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_ & Rows & _);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(storage_buffer_rows y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia) Ry)as Wy.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(read_indexes_state_frame x y bs tx eq_refl Ix)as Iy.
assert(Result:G z /\pinned_reads origin z bs tx msg /\
(runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first ->preserves_reservations y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(created_top_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Iy (created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (RM x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position) Addr KeyArg Older Body Bound)as Post.
destruct(created_set_reads origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy
(created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (RM x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position)
(pinned_frame origin x y bs tx msg eq_refl Pins) Addr KeyArg Older Above Body Bound)as(Gz & Iz).
exact(conj Gz(conj Iz Post)).
- destruct(located_set_reads origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos
(pinned_frame origin x y bs tx msg eq_refl Pins) Addr KeyArg Older Above Body Bound)as(Gz & Iz).
exact(conj Gz(conj Iz(set_storage_top_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz & Iz & Post).
refine(conj Gz(conj Iz _)).
intro Rt;refine(preserve_reservations_trans h x z bs tx msg fence first (Pre (RM x Gx)) _).
exact(preserve_reservations_trans x y z bs tx msg fence first (preserve_reservations_frame x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End Qz28ba.

Module Qz28bb.
Import Qze2e Qz8e9 Qz927.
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
Import Qz2145 Qz1f0d Qz1c13 Qz21de Qz2568 Qz229a Qz256b Qz256f Qz1f38 Qz227b Qz1bf4 Qz20f7 Qz182c Qz22ec Qz24a5 Qz256c Qz24a4 Qz182f Qz184b Qz256e Qz2570 Qz2571 Qz1f31 Qz212c Qz212d Qz212f Qz2144 Qz2130 Qz228a Qz215b Qz1c32 Qz1f1e Qz1f39 Qz2560 Qz1f3a Qz105f Qz8b7 Qzd4 Qz3 Qz17c Qzf18 Qz138d Qz1899 Qz3e4 Qz138b Qz1531 Qz1529 Qz1527 Qz44f Qz184e Qz1a9 Qzde Qz8b1 Qz1aac Qz11ff Qzd52 Qz12bc Qz138f Qz473 Qz1b3d Qzf21 Qz18 Qzdf7 Qz2ac Qz5d5 Qze1 Qz8c7 Qz81 Qz8b8 Qz11c8 Qz129a Qz54 Qz55 Qze3 Qz138e Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1631 Qz4f.
Import Qz1848 Qz22eb Qz28ba Qz27af Qz27ae Qz1f11.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem sstore_dispatch_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first s ev ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n tx+72<=w2n address ->remaining_links s tx ->w2n msg+176<=lo ->beacon_reads s bs tx msg ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
pinned_reads s t bs tx msg /\active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Layout Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as <-.
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
pose proof Loc as(pm0 & addr0 & P0 & C0 & K0 & L0).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))
as(cm & target & Ptr & Cell & Safe & Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(simple2_reads_dispatch 85 (or_introl eq_refl) main sys s t ev rec bs pl rows n bo arr tx log builder msg fence first (proj1(proj1 Live)) Path Fetch Ms Fr Gap
(executing_stack_floor s ev rec(proj1 Live)) _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:remaining_links h tx)by(exact(proj2(call_records_frame s h tx msg Eq)Marks)).
assert(Mode:created_key h bs tx msg fence first target \/Qz1ebf.separated_block_account_key bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(created_key_keep s h bs tx msg fence first target (preserve_reservations_frame s h bs tx msg fence first Eq) Created). }
pose proof(sstore_body_pinned s input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF
(fun p u A=>Sk p u(lreach_reached _ _ _ _ A)) Safe Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep Mode PW (cache_placed_eq s h ws bs Eq Placed) Location Hm
HereG
(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia) After Eq Rows)
(pinned_frame s s h bs tx msg Eq (conj Reads(fun _ _=>eq_refl))) Older Above Eval Good End)as(Gy & Pins).
exact(conj(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h y Gy)Pins).
Qed.
End Qz28bb.

Module Qz28bc.
Import Qze2e.
Import Qz8e9 Qz927.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz20b0 Qz20fa Qz20f8 Qz182c Qz1822 Qz1f2e Qz8b7 Qz3 Qz44f Qz1684 Qz1a9 Qz8b1 Qzd52 Qz133e Qz18 Qz1da Qz5d5 Qz15af Qz81 Qze3 Qz5 Qz1e Qz8f2 Qz1631.
Import Qz2104 Qz1f39 Qz1466 Qz12bc Qz1300 Qz138e Qz138d Qz1c5b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.



Import Qz200d Qz2064 Qz27cc Qz22ec Qz2515 Qz28b2 Qz28b3 Qz25f4 Qz1f11 Qzf0c Qzd4 Qz6f5.
Import Qz1bf4 Qze93 Qz28bb Qz25fe Qz2611 Qz2577 Qz22a2 Qz2273 Qz22eb Qz4a Qzde.
Theorem sstore_head_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding Joint
Sponge Nib PL B After O BA Low Older Above Packet KeyGap Early Fetch Call Before Key Kpl Target
Layout.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path)as OriginHead.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof Joint as(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & _ & _ & Al & _).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & Slot & Account).
pose proof(proj1(proj2 Before))as(Warm & Fields).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint)as Reads.
pose proof(proj1(proj2 Target))as Marks.
assert(Align:aligned_stack s ev rec)by exact(conj(proj1 X)(ex_intro _ _ (conj H32 Al))).
destruct(sstore_dispatch_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L (proj1 Ix) (proj1 Target ev E) Before KeyGap After O BA Low Older Marks Above Reads Key Layout Fetch Call)
as((Post & Pins) & _).
destruct(proj1 Target ev E)as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Safe:forall i,i=168 \/i=176 ->sstore_word ev (ev+n2w i)%w).
{ intros i I j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Off in Eq by lia;lia. }
assert(PlacedPost:G t /\startup_stack t ev rec).
{ destruct Position as[Pos|Pos].
- destruct(located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items (ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib OriginHead (ex_intro _ driver Path) Early PL KeyGap After O BA Low
Older Above Packet Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call (Safe _ (or_introl eq_refl))
ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
- destruct(created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items (ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib (ex_intro _ driver Path) Early PL KeyGap After O BA Low
Older Above Packet Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call (Safe _ (or_introl eq_refl))
ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
}
destruct PlacedPost as(Gt & Stack).
refine(reads_to_head t ev rec bs pl rows n bo arr tx log builder msg fence first
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)
(proj1(proj1(proj2 Gt))) Post Fr Lo Gap Stack _).
assert(Cells:forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell.
assert(Diff:(ev+n2w i)%w<>(rec+n2w 32)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite Off,R32 in Eq by lia;lia).
destruct Position as[Pos|Pos].
- refine(proj2(located_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache (ev+n2w i)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call
(Safe i I) ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia) (conj _ Diff))).
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia.
- refine(proj2(created_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache (ev+n2w i)%w D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call
(Safe i I) ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia) (conj _ Diff))).
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia.
}
unfold child_message_links,load_table;unfold gas_cell in Pins,Cells.
rewrite (Cells 168 (or_introl eq_refl)),(Cells 176 (or_intror eq_refl)),
(Pins 152 (or_introl eq_refl)),(Pins 160 (or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End Qz28bc.

Module Qz28bd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz20b0 Qz20fa Qz20f8 Qz182c Qz1822 Qz1f2e Qz8b7 Qz3 Qz44f Qz1684 Qz1a9 Qz8b1 Qzd52 Qz133e Qz18 Qz1da Qz5d5 Qz15af Qz81 Qze3 Qz5 Qz1e Qz8f2 Qz1631.
Import Qz2104 Qz1f39 Qz1466 Qz12bc Qz1300 Qz138e Qz138d Qz1c5b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.



Import Qz200d Qz2064 Qz27cc Qz22ec Qz2515 Qz28b2 Qz28b3 Qz25f4 Qz1f11 Qzf0c Qzd4 Qz6f5.
Theorem sload_head_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding Joint
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Kpl Target
Layout.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof Joint as(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & _ & _ & Al & _).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & Slot & Account).
pose proof(proj1(proj2 Before))as(Warm & Fields).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint)as Reads.
destruct(sload_dispatch_reads input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib (ex_intro _ driver Path) (or_intror Early) PL KeyGap After O BA Low
Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key (or_introl Slot) Ptr Cell Account
Work Prefix Sep Loc Rows Before Fetch Call Warm Fields Reads)as(Post & Pins).
destruct(readable_sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib (ex_intro _ driver Path) (or_intror Early) PL KeyGap After O BA Low
Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key (or_introl Slot) Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(Gt & Stack & _).
refine(reads_to_head t ev rec bs pl rows n bo arr tx log builder msg fence first
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)
(proj1(proj1(proj2 Gt))) Post Fr Lo Gap Stack _).
pose proof(sload_access_cells input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key Layout Fetch Call)as Cells.
unfold child_message_links,load_table;unfold gas_cell in Pins,Cells.
rewrite (Cells 168 (or_introl eq_refl)),(Cells 176 (or_intror eq_refl)),
(Pins 152 (or_introl eq_refl)),(Pins 160 (or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End Qz28bd.

Module Qz28be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz20b0 Qz269b Qz20c4 Qz20f8 Qz2090 Qz27d0 Qz289e Qz1 Qz1b3 Qz1b4 Qz130e Qzf46 Qzf Qz12fe Qz15af Qz1742 Qz3b9.
Import Qz20fa Qz2064 Qz2515 Qz27cf Qz20ba Qz8b7 Qzd4 Qz3 Qz1c1f Qz450 Qz44f Qz1a9 Qz8b1 Qz23 Qz1b51 Qz18 Qz1da Qzdf7 Qz1374 Qz2c Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz129f.
Import Qz127b Qz54.
Import Qz289f Qz28a9 Qz1c32 Qz1f39 Qzd52.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Import Qz21a8 Qz184b Qz28aa Qz28bd Qz182c Qz1f39 Qz2515 Qz181f Qz1f11 Qz20fa Qz133e Qz44f Qz1631 Qz8f2 Qz138d.
Definition after_sload_reads:list N:=[85;240;241;242;244;245;250;255].
Lemma sload_partition i:List.In i after_transient ->i<>84 ->List.In i after_sload_reads.
Proof. unfold after_transient,after_sload_reads;cbn[List.In];intros H Ne;assert(84<>i)by congruence;tauto. Qed.

Theorem boundary_reads_sload input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(block_key_address bs)+64<=w2n log ->
lower<=edge ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->edge<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_sload_reads head edge ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_transient head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low KeyGap Le Prior Credit Snap (Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec (w2n op) 84)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem (sload_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le (N.eq_le_incl _ _ (eq_sym End)) Origin Prior Credit)as Funding.
pose proof(Qz450.declaration_base guestAst _ s0 D)as Base.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx & Targets & kb & Early & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(joint_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock x) a Frame
(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
assert(Ka:FLOOKUP(globals a)evm_key_name=Some(ValWord kb))by(now rewrite(f_equal (@globals 64 _) Frame:globals a=globals x)).
destruct(sload_head_reads input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path Hit Time Funding J SP Nib PL Before After O BA Low KeyGap Early Fetch Run
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)
Ka ltac:(lia) (readable_same bs tx msg fence first x a Frame Targets)
(storage_layout_frame start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout))as(Ix & Warm).
split;intros;assumption.
Qed.
End Qz28be.

Module Qz28bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz20b0 Qz269b Qz20c4 Qz20f8 Qz2090 Qz27d0 Qz289e Qz1 Qz1b3 Qz1b4 Qz130e Qzf46 Qzf Qz12fe Qz15af Qz1742 Qz3b9.
Import Qz20fa Qz2064 Qz2515 Qz27cf Qz20ba Qz8b7 Qzd4 Qz3 Qz1c1f Qz450 Qz44f Qz1a9 Qz8b1 Qz23 Qz1b51 Qz18 Qz1da Qzdf7 Qz1374 Qz2c Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz129f.
Import Qz127b Qz54.
Import Qz289f Qz28a9 Qz1c32 Qz1f39 Qzd52.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Import Qz21a8 Qz184b Qz28aa Qz28bc Qz28be Qz182c Qz1f39 Qz2515 Qz181f Qz1f11 Qz20fa Qz133e Qz44f Qz1631 Qz8f2 Qz138d.
Definition after_store_reads:list N:=[240;241;242;244;245;250;255].
Lemma store_partition i:List.In i after_sload_reads ->i<>85 ->List.In i after_store_reads.
Proof. unfold after_sload_reads,after_store_reads;cbn[List.In];intros H Ne;assert(85<>i)by congruence;tauto. Qed.

Theorem boundary_reads_store input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n pl+64<=w2n bs ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n(block_key_address bs)+64<=w2n log ->
lower<=edge ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->edge<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_store_reads head edge ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_sload_reads head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low Older Above Packet KeyGap Le Prior Credit Snap (Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec (w2n op) 85)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem (store_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le (N.eq_le_incl _ _ (eq_sym End)) Origin Prior Credit)as Funding.
pose proof(Qz450.declaration_base guestAst _ s0 D)as Base.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx & Targets & kb & Early & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(joint_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock x) a Frame
(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
assert(Ka:FLOOKUP(globals a)evm_key_name=Some(ValWord kb))by(now rewrite(f_equal (@globals 64 _) Frame:globals a=globals x)).
destruct(sstore_head_reads input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path Hit Time Funding J SP Nib PL Before After O BA Low Older Above Packet KeyGap Early Fetch Run
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)
Ka ltac:(lia) (readable_same bs tx msg fence first x a Frame Targets)
(storage_layout_frame start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout))as(Ix & Warm).
split;intros;assumption.
Qed.
End Qz28bf.

Module Qz28c0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20b0 Qz27cd Qz269b Qz21ae Qz21ad Qz20f8 Qz2109 Qz182c Qz289f Qz2515 Qz184b Qz1f39 Qz21a8 Qz28bf Qz1f4d Qz8b7 Qz3 Qz450 Qz138d Qz44f Qz1b4 Qz23 Qzd52 Qz133e Qzf46 Qzf Qz18 Qz1da Qz2c Qz5d5 Qz81 Qz5 Qz1e Qz1631.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Definition after_destruct_reads:list N:=[240;241;242;244;245;250].
Lemma destruct_partition i:List.In i after_store_reads ->i<>255 ->List.In i after_destruct_reads.
Proof. unfold after_store_reads,after_destruct_reads;cbn[List.In];intros H Ne;assert(255<>i)by congruence;tauto. Qed.

Theorem boundary_reads_destruct input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n pl+64<=w2n bs ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->lo=w2n packet+96 ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall y,Qzf46.driver_prefix head y ->enters_loop frame_guard y=true ->edge<=clock y ->banked_buffer_head start y) ->
lower<=edge ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->edge<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_destruct_reads head edge ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first after_store_reads head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low L0 FP FB Bank Le Prior Credit Snap (Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec (w2n op) 255)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem (destruct_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(dispatch_layout_at start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le (N.eq_le_incl _ _ (eq_sym End)) Origin Prior Credit)as Funding.
pose proof(Qz450.declaration_base guestAst _ s0 D)as Base.
destruct Origin as(x & y & Pr & On & Step & Next & Frame & Exit & Tick & Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx & Targets & Logs & kb & Early & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(joint_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock x) a Frame
(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
destruct(Bank y (Qzf46.prefix_next head x y Pr On Step) Next ltac:(lia))
as(ev & rec & tail & root & stack & (St & _) & _).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)as Ga.
destruct(destruct_head_reads cell dir floor packet stop input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path Hit Time Funding ltac:(lia) Fetch Run After Before J (proj1(proj2 Ga))
(readable_same bs tx msg fence first x a Frame Targets)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x a Frame Logs)
(storage_layout_frame start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
L0 PL O BA Low SP Nib FP FB Ga (ex_intro _ ev(ex_intro _ rec(startup_stack_frame_eq y b ev rec Exit St))))as(Ix & Warm).
split;intros;assumption.
Qed.
End Qz28c0.

Module Qz28c1.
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
Import Qz1cfc Qz224d Qz24da Qz2212 Qz2276 Qz2249 Qz2217 Qz181e Qz24d7 Qz24d3 Qz24d5 Qz22eb Qz1f47 Qz24d9 Qz1f39 Qz1f3a Qz8b7 Qzd4 Qz3 Qz2b5 Qz44f Qz1a9 Qz4a Qz1376 Qz8b1 Qz127b Qz473 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz6f5 Qze3 Qz5 Qz1010 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_body_buffer input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
placed_frame_buffer h ev ->placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(destruct_high_words input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
exact(upper_emit_call input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Packet Header
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call p Above).
- destruct(readable_destruct_deletion_input input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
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
End Qz28c1.

Module Qz28c2.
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
Import Qz1cfc Qz24bf Qz28c1 Qz24c0 Qz24c1 Qz24e1 Qz24df Qz181e Qz22eb Qz1f47 Qz1f39 Qz1f3a Qz8b7 Qz3 Qz1c1f Qz44f Qz1a9 Qz8b1 Qz127b Qz1b51 Qz18 Qzdf7 Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz54 Qz5 Qz1010 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_chain_ready input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
placed_frame_buffer s ev ->
(forall h site args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
rj_inv s ev rec tail l bs tx msg fence first x ->
Qz81.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv s ev rec tail l bs tx msg fence first z) ->
forall t,evaluate(frame_dispatch_call,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf Emit t Call.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
pose proof(proj1 B)as N.
refine(destruct_chain_dispatch main start s t root stack ev rec tail l bs tx msg fence first Site Fetch
(path_mapped _ _ _ _ M Site) N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(reached_return_time _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(destruct_body_buffer input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log h y r Hit Eq Run Flow Low _).
change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(destruct_chain_flow h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _
(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq (proj1(proj2 B))) Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(destruct_query_rj input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal
h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4: exact(Q ltac:(cbn[Qz24df.destruct_queries map In];auto) At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(deletion_site_rj s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X & C & Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.
End Qz28c2.

Module Qz28c3.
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
Import Qz1cfc Qz28c2 Qz2249 Qz24e2 Qz24e4 Qz24e5 Qz2217 Qz181e Qz20b3 Qz24d3 Qz22eb Qz220e Qz1f47 Qz1f39 Qz1f3a Qz105f Qz8b7 Qz3 Qz1c1f Qz44f Qz1a9 Qz127b Qz23 Qz1b51 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1010 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_chain_complete input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
placed_frame_buffer s ev ->
log_tail_apart s ev tail ->
forall t,evaluate(frame_dispatch_call,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf Apart t Call.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
pose proof(proj1 B)as N.
refine(destruct_chain_ready input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(emit_relocation_step input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.
pose proof(readable_emit_prefix_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b site args lower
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
End Qz28c3.

Module Qz28c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz20b0 Qz28c3 Qz2617 Qz27cd Qz2638 Qz20b3 Qz21ae Qz21ad Qz20f8 Qz289d Qz205f Qz182c Qz2515 Qz184b Qz27d1 Qz1f50 Qz1f39 Qz21a8 Qz1f4d Qz8b7 Qz3 Qz450 Qz138d Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz23 Qz189a Qz1aac Qzd52 Qz133e Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz5d5 Qz10 Qz1afa Qz81 Qze3 Qz5 Qz1e Qzc Qz8f2 Qz1631.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import Ast.
Import ListNotations.

Lemma destruct_packet_iteration input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
lower<=edge ->edge<clock x ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
readable_launcher bs tx msg fence first x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
~log_conflict (dec_clock x) ->lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cleanup_step (dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 255)) ->
Head y /\banked_buffer_head start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear L0 FP FB Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_ & _ & Joint).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(shrinking_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Past))as Visit.
assert(Iter:reached main sys frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.

pose proof(declaration_base guestAst _ s0 D)as Base.
assert(FromHead:reached driver head frame_dispatch_call en).
{ refine(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl Joint)as Je.
pose proof(readable_same bs tx msg fence first x en eq_refl Targets)as Ready.

pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)as Good.
pose proof(proj1(proj2 Ge))as Orders.
pose proof(proj1(proj1(proj1 J)))as(E & R & _).
pose proof Je as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
set(builder:=BuilderKeyBuffer buf).
assert(B:bal_inv en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en)
by exact(conj N(conj J(conj(conj(proj1(proj1(proj1 J))) L)Ix))).
assert(Apart:log_tail_apart en ev tail).
{ intros q data cap Q Data Cap Small LowD p r b len I Seg;apply NNPP;intro Bad.
apply Clear;exists ev,rec,tail;split;[exact Cs|].
exists q,data,cap,p,r,b,len;exact(conj Q(conj Data(conj Cap(conj Small(conj LowD(conj I(conj Seg Bad))))))). }
pose proof(proj1 Ready ev E)as Loc.
pose proof(proj1(proj2 Ready))as Marks.
destruct(destruct_chain_complete input ctxt s0 k main sys en start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Sys U P (path_mapped _ _ _ _ M Sys) Here Fetch B Loc Order ltac:(lia) TimeSys Len Orders Marks
(proj1(proj1 Good)ev E) Buf Apart u Call)as(Post & PlacedU).
split;[exact(conj Post PlacedU)|split].
- refine(destruct_head_reads cell dir floor packet stop input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path FromHead TimeSys _ ltac:(lia) Fetch Call After Before Je Orders Ready Good Len
L0 PL O BA Low SP Nib FP FB Ge (ex_intro _ ev(ex_intro _ rec(proj1(proj1(proj1 Post)))))).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
- right;intros items Rows.
pose proof(destruct_layout_preserved en bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys u lower root stack ev rec tail l aa ak D Sys Here U P TimeSys ltac:(lia) Before After Orders Marks Good Len
B Loc Order Fetch Call)as Advance.
destruct(destruct_common_rows en bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Len Good E)
as(ws & item & initial & Placed & (Gap0 & Safe) & Live0 & Prefix).
destruct(floored_rows_meet en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial items Live0 Rows)
as(kept & Common & Sub).
exists kept;split;[|intros q I;exact(proj2(Sub q I))].
refine(proj1(Advance ws item kept Placed (conj _ (fun parent A q I=>Safe parent A q (proj1(Sub q I)))) Common Prefix)).
intros b len d width I Sg;refine(Gap0 b len d width _ Sg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r & Ir & Sg2)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg2).
Qed.
End Qz28c4.

Module Qz28c5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz20b0 Qz20f8 Qz205f Qz2064 Qz2515 Qz25f1 Qz27cf Qz27d1 Qz27d0 Qz20c2 Qz1f39 Qz21a8 Qz1f4d Qz8b7 Qzd4 Qz3 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz127b Qz23 Qz189a Qz1aac Qzd52 Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz5d5 Qz10 Qz1afa Qz81 Qz54 Qze3 Qz5 Qz1e Qzc Qz129f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import Ast.
Import ListNotations.

Lemma resident_self_packet input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
lower<=edge ->edge<clock x ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
past_meter head edge ->
transaction_fields_after_record x tx ->readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cleanup_step (dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 71)) ->
Head y /\banked_buffer_head start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Fields Read Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_ & _ & Ix0 & W0 & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(account_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl (conj Ix0 W0))
as(Ix & child & r & aa & ak & Fr & Lo & Gap & (E' & R' & _) & L).
pose proof(proj1(proj1(proj1 J)))as(E & R & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Past))as Visit.
assert(Iter:reached main sys frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.

pose proof(readable_same bs tx msg fence first x en eq_refl Read)as Ren.
destruct(proj1 Ren ev E)as(cm & target & Msg & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Fen:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame x en tx Fields);intros;reflexivity. }
split.
{ refine(simple_packet_dispatch main sys en u root stack ev rec tail l 71 bs tx msg fence first (or_introl eq_refl)
Here Fetch (path_mapped _ _ _ _ M Site) N _ Call).
intros h z r0 SiteH Eq Run Good.
destruct(bal_inv_frame en en h root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak Eq
(conj N(conj J(conj(conj (proj1(proj1(proj1 J))) L)Ix))))as(_ & (X & R0 & _) & (_ & Lh) & Ih).
assert(Bh:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
assert(Fh:transaction_fields_after_record h tx).
{ apply(transaction_field_floor_frame en h tx Fen);intros spec I;unfold gas_cell;now rewrite(f_equal (@memory 64 _) Eq:memory h=memory en). }
destruct(proj1(readable_same bs tx msg fence first en h Eq Ren)ev (proj1(proj1(proj1 X))))
as(ch & tgt & PtrH & TgtH & Kh & Ph).
assert(Lh0:w2n ch+40<=scratchStart \/w2n ev+280<=w2n(ch+n2w 32)%w).
{ destruct Ph as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
destruct(resident_self_reads input ctxt s0 k sys h z r0 lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ch tgt
D Sys SiteH U P TimeSys Floor Order N Lh0 PtrH TgtH Fh Kh
(conj Bh(conj(conj X(conj R0(fun _ _=>eq_refl)))(conj Ih(ex_intro _ aa(ex_intro _ ak Lh))))) Run Good)as(By & Jy & _).
exact(conj Jy By). }
split.
{ assert(Reach:reached driver head frame_dispatch_call en).
{ refine(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w G Pos Tick)). }
refine(self_read_site input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Path Reach U P TimeSys Floor Order Fen Ren _ _ Fetch Call).
- exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
- exact(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl (conj Ix0 W0)). }
right;intros items Rows.
destruct(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)
as(ws & item & _ & Work & _ & _ & _ & Prefix & _).
exact(proj2(readable_self_dispatch_rows input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first cm target aa ak first (n2w 0) address lo items ws item kb
D Sys Here U P TimeSys Floor Order Before After N Lim Msg Tgt TK Fen Lo J Ix L Work Prefix Rows Fetch Call)).
Qed.
End Qz28c5.

Module Qz28c6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20b0 Qz21ad Qz20f8 Qz2092 Qz289d Qz205f Qz289f Qz2515 Qz28c5 Qz1f39 Qz1f4d Qz3 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qzd52 Qzf46 Qzf Qz1da Qz2e5 Qz2c Qz5d5 Qz10 Qz15af Qz81 Qz5 Qz15ac Qz1e Qzc Qz129f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(separated_head start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition boundary_writer (codes:list N) (s t:S) j:Prop:=
cleanup_step s t j \/
(~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\~short_stack_at s b /\
(List.In(w2n b)codes \/160<=w2n b<=164 /\log_conflict s)).

Definition boundary_writes (codes:list N):Prop:=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut ->
metered_head x ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->
boundary_writer codes (dec_clock x)y j ->Head y /\banked_buffer_head start y.

Theorem boundary_writes_self input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
transaction_fields_after_record x tx /\readable_launcher bs tx msg fence first x /\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
boundary_writes after_self_reads ->packet_at_cut start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D Eq main Sys Path U P Time Floor Before After Le Prior Credit Snap Other x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|Rest] & _)]|(NC & pc & b & Pc & Fetch & NE & NS & Bad)].
- apply Step;now left.
- pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Fields & Targets & kb & Layout).
unfold w2w in Fetch;rewrite <-Byte in Fetch.
rewrite Eq in *.
exact(resident_self_packet input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo
D U P Sys Path Time Floor Before After Pr On Run ltac:(lia) Sep Bank W Le Strict Prior Credit Fields Targets Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl Rest))))) ].
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Boundary.
End Qz28c6.

Module Qz28c7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20b0 Qz28c4 Qz28c0 Qz21ad Qz20f8 Qz2092 Qz289d Qz205f Qz182c Qz2515 Qz1f39 Qz28bf Qz28c6 Qz1f4d Qz3 Qz138d Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qzd52 Qzf46 Qzf Qz1da Qz2e5 Qz2c Qz5d5 Qz10 Qz15af Qz81 Qz5 Qz15ac Qz1e Qzc Qz8f2 Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(separated_head start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition activation_writer (codes:list N) (s t:S) j:Prop:=
cleanup_step s t j \/
(~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\~short_stack_at s b /\
(List.In(w2n b)codes \/(160<=w2n b<=164 \/w2n b=255) /\log_conflict s)).

Definition activation_writes (codes:list N):Prop:=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut ->
metered_head x ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->
activation_writer codes (dec_clock x)y j ->Head y /\banked_buffer_head start y.

End Boundary.

Theorem boundary_writes_destruct start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
readable_launcher bs tx msg fence first x /\log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo /\
exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
w2n pl+64<=w2n bs ->
activation_writes start head cut bs pl rows n bo arr tx log buf address msg fence first lo after_destruct_reads ->
boundary_writes start head cut bs pl rows n bo arr tx log buf address msg fence first lo after_store_reads.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After L0 FP FB Le Prior Credit Snap PL Other.
intros x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|[Range Conflict]])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)255)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(destruct_partition _ Byte No))))))]. }
destruct(classic(log_conflict (dec_clock x)))as[Bad|Clear].
{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror(conj(or_intror Code)Bad))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx & Targets & Pack & kb & Kpl & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in *.
exact(destruct_packet_iteration input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop
D U P Sys Path Time Floor Nib O BA Low Gap Before After Pr On Run ltac:(lia) Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear L0 FP FB Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror(conj(or_introl Range)Conflict))))))].
Qed.
End Qz28c7.

Module Qz28c8.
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
Import Qz1c09 Qz21ab Qz21aa Qz20f6 Qz1f47 Qz1f31 Qz1f4a Qz1981 Qzf0d Qzc08 Qz159.
Open Scope N_scope.
Import ListNotations.

Import Qz266d Qz22e0 Qz266c Qz3d1 Qz1377 Qz670.

Lemma saved_parent_index (p r top:word 64) tail:
List.In (p,r) tail ->exists child,List.In (child,p)(saved_pairs top tail).
Proof.
revert top;induction tail as[|(q,u) rest IH];intros top I;[contradiction|].
destruct I as[E|I].
- injection E as <- <-;exists top;now left.
- destruct(IH u I)as(child & J);exists child;now right.
Qed.

(* Suspended frames retain the same cache exclusion as the active
   frame. Each is named by the continuation immediately below it. *)
Lemma chain_cache_gap (s:state 64 HostMemory.HostMemory) ev rec tail bs pl tx msg fence first ws item:
current_chain s ev rec tail ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
live_cache s ws item ->cache_locations pl bs msg item ->
~parked_cache_overlap s ev msg ->suspended_clear s msg ->
forall p r,List.In (p,r)((ev,rec)::tail) ->apart_from(relocated_segment s p)item.
Proof.
intros C (owned & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & Own) Cache Loc Active Clear p r I.
assert(No:~parked_cache_overlap s p msg).
{ destruct I as[E|J].
- injection E as <- <-;exact Active.
- destruct(saved_parent_index p r rec tail J)as(child & Edge).
intro Bad;apply(Clear child p);[exists ev,rec,tail;auto|now left]. }
intros b len c k Sel Seg.
pose proof(proj2(Own p r I b len Sel))as Above.
destruct(Loc c k Seg)as[(_ & End)|High];[right;lia|].
apply NNPP;intro Bad;apply No;exists ws,item,b,len,c,k;split;[exact Cache|split;[now left|auto]].
Qed.
End Qz28c8.

Module Qz28c9.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qzf64 Qzd4 Qz704 Qz6f5 Qz205d Qz1893 Qz188f Qz1f4a Qzf2 Qz4a Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qzf46 Qzf Qz1874 Qz1374 Qz2e5 Qz1b65 Qz188c Qz54 Qz6f6 Qz3b9 Qz3ca Qz1375.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition saved_mark (s:S) r:Prop:=
gas_cell s r 16=panSem.Word(n2w 0) \/
w2n(load_table(memory s)r 48)<=w2n(load_table(memory s)r 8).

Definition saved_marks (s:S)(fs:list(word 64*word 64)):Prop:=
forall p r,List.In(p,r)fs -> saved_mark s r.

Lemma nested_record_room root stack fs:
nested_frames root stack fs -> forall p r,List.In(p,r)fs ->w2n r+104<=dimword 64.
Proof.
intros N;induction N;intros p r [Eq|I].
- injection Eq as <- <-;pose proof(w2n_lt ev);lia.
- contradiction.
- injection Eq as <- <-;pose proof(w2n_lt child);lia.
- exact(IHN p r I).
Qed.

Lemma nested_mark_transport (s t:S) ev rec tail root stack:
nested_frames root stack ((ev,rec)::tail) ->observed_equal s t ev rec ->
saved_marks s ((ev,rec)::tail) ->saved_marks t ((ev,rec)::tail).
Proof.
intros N Obs Old p r I.
pose proof(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
assert(Band:record_band ev rec r).
{ destruct I as[Eq|I];[injection Eq as <- <-;now left|].
right;split;[exact(proj1(nested_records_above _ _ _ _ _ N p r I))|].
exact(nested_record_room _ _ _ N p r (or_intror I)). }
assert(K:forall i,i<64 ->i<>32 ->memory t(r+n2w i)%w=memory s(r+n2w i)%w).
{ intros i B D;exact(Obs _(band_observes_link ev rec r i Gap Band B D)). }
unfold saved_mark,gas_cell,load_table;rewrite !K by lia;exact(Old p r I).
Qed.

Lemma saved_mark_bound (s:S) r parent prev kind m:
saved_mark s r ->frame_link s r parent prev kind m ->kind<>n2w 0 ->
w2n(load_table(memory s)r 48)<=w2n prev.
Proof.
intros [Bad|Bound] (_ & V & K & _) NZ.
- rewrite K in Bad;injection Bad as Eq;contradiction.
- change(w2n(load_table(memory s)r 48)<=w2n(theWord(gas_cell s r 8)))in Bound.
rewrite V in Bound;exact Bound.
Qed.
End Qz28c9.

Module Qz28ca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz28c8 Qz289d Qz2515 Qz25ff Qz22e0 Qz1f4a Qz3d1 Qz1981 Qz5 Qz159.
Import Qz28c9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The allocation interval of each younger frame starts beyond all
   still-live heap buffers of its callers. Scratch buffers do not enter
   this comparison. *)
Fixpoint packets_ordered (s:S)(frames:list(word 64*word 64)):Prop:=
match frames with
| []=>True
| (ev,_)::tail => packets_ordered s tail /\
forall b len,packet_allocations s ev b len ->
forall p r,List.In(p,r)tail ->forall a n,packet_allocations s p a n ->w2n a+n<=w2n b
end.

Definition ordered_head (s:S):Prop:=forall ev rec tail,current_chain s ev rec tail ->
packets_ordered s ((ev,rec)::tail) /\saved_marks s ((ev,rec)::tail).

Lemma ordered_no_conflict s:ordered_head s ->~log_conflict s.
Proof.
intros O (ev & rec & tail & Chain & l & data & cap & p & r & b & len & Slot & D & C & Small & Low & I & Rel & Bad).
apply Bad;right;refine(proj2(proj1(O ev rec tail Chain)) data (8*cap) _ p r I b len (or_introl Rel)).
right;exists l,cap;auto 6.
Qed.

Lemma packets_ordered_back s t frames:
packets_ordered s frames ->
(forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
packets_ordered t frames.
Proof.
induction frames as[|[ev rec] tail IH];[auto|].
intros(Old & Before)Back;split.
- apply IH;[exact Old|intros p r I;exact(Back p r (or_intror I))].
- intros b len A p r I a n B.
exact(Before b len (Back ev rec (or_introl eq_refl) b len A) p r I a n (Back p r (or_intror I) a n B)).
Qed.

Definition packets_below (s:S)(tail:list(word 64*word 64))(hp:word 64):Prop:=
forall p r,List.In(p,r)tail ->forall a n,packet_allocations s p a n ->w2n a+n<=w2n hp.

Lemma parked_below s ev rec tail bs tx msg fence first hp:
current_chain s ev rec tail ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
packets_below s tail hp.
Proof.
intros Chain Target C Ptr p prev I a n Item.
destruct(saved_parent_index p prev rec tail I)as(ch & J).
assert(Edge:parked_edge s ch p)by(exists ev,rec,tail;exact(conj Chain J)).
pose proof(proj2(proj2(proj1(proj1(proj2(proj2 Target)) ch p Edge))))as LogP.
assert(Single:reserved_chain s bs tx msg fence first [(p,prev)]).
{ destruct C as(owns & Rt & All);exists owns;split;[exact Rt|].
intros q r [Eq|Bad];[injection Eq as <- <-;exact(All p prev (or_intror I))|contradiction]. }
pose proof(reserve_active_packet s bs tx msg fence first p prev [] Single LogP)as RX.
destruct RX as(h & _ & _ & _ & Top & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
unfold heap_ptr_at in Ptr,Top;rewrite Ptr in Top;injection Top as <-.
exact(proj2(proj2(Bound a n Item))).
Qed.

Lemma ordered_advance s t ev rec tail hp:
packets_ordered s ((ev,rec)::tail) ->packets_below s tail hp ->
(forall p r,List.In(p,r)tail ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b) ->
packets_ordered t ((ev,rec)::tail).
Proof.
intros(Older & Before)Below Back Advance;split;[exact(packets_ordered_back s t tail Older Back)|].
intros b len Alloc p r I a n Other.
specialize(Back p r I a n Other).
destruct(Advance b len Alloc)as[Old|New];[exact(Before b len Old p r I a n Back)|exact(N.le_trans _ _ _ (Below p r I a n Back) New)].
Qed.
End Qz28ca.

Module Qz28cb.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qzf64 Qz28ca Qz205d Qz1893 Qz188f Qz1f4a Qzf2 Qz4a Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qzf46 Qzf Qz1874 Qz1374 Qz2e5 Qz1b65 Qz188c Qz54 Qz6f6 Qz3b9 Qz3ca Qz1375.
Import Qz28c9.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma ordered_push (s t:S) ev rec tail root stack child fresh kind msg:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->ordered_head s ->
active_child t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->
saved_mark t fresh ->kind<>n2w 0 ->frame_link t fresh ev rec kind msg ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len) ->
(forall b len,~packet_allocations t child b len) ->ordered_head t.
Proof.
intros C N (_ & Full & _) Old Et Ct Mark NZ Link Obs Parent Empty e top rest (E & R & Chain).
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t child fresh _ (spill_child t child fresh ev rec kind msg _ NZ Link Sp) _ Chain)as Eq.
injection Eq as <-.
split.
2:{ intros p r [Pair|I].
- injection Pair as <- <-;exact Mark.
- exact(nested_mark_transport s t ev rec tail root stack N Obs (proj2(Old ev rec tail C)) p r I). }
split;[|intros b len A;exfalso;exact(Empty b len A)].
apply(packets_ordered_back s t _ (proj1(Old ev rec tail C))).
intros p r [Pair|I].
- injection Pair as <- <-;exact Parent.
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(parked_allocations_high s t ev p r High Fr Above (Full p r I)).
Qed.

Lemma ordered_root head n:reflected_potential 1 head=Some n ->ordered_head (initial_frames head).
Proof.
intros Meter ev top tail (A & B & Ch).
destruct(singleton_meter_structure head n Meter)as(e & r & E & R & Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root(initial_frames head)e r Tag))as Eq.
injection Eq as ->;split.
2:{ intros p q [Pair|I];[injection Pair as <- <-;now left|contradiction]. }
split;[exact I|intros b len A0 p prev []].
Qed.

Definition order_transition head (cut:N) (Valid:S->Prop):Prop:=
forall a b,Qzf46.driver_prefix head a ->enters_loop frame_guard a=true ->
evaluate(frame_iteration,dec_clock a)=(None,b) ->enters_loop frame_guard b=true ->
cut<clock b ->Valid a ->Valid b ->ordered_head a ->ordered_head b.

Lemma ordered_history head cut (Valid:S->Prop) n:
reflected_potential 1 head=Some n ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->Valid x) ->
order_transition head cut Valid ->
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->ordered_head x.
Proof.
intros Meter Prior Step x Trace;induction Trace as[|a b P IH On Iter];intros Next After.
- exact(ordered_root head n Meter).
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock b<=clock a-1)in Le.
exact(Step a b P On Iter Next After (Prior a P On ltac:(lia))
(Prior b (Qzf46.prefix_next head a b P On Iter) Next After)(IH On ltac:(lia))).
Qed.

Lemma ordered_frame (s t:S):state_frame t=state_frame s ->ordered_head s ->ordered_head t.
Proof.
intros Frame Old ev rec tail (E & R & Ch).
assert(C:current_chain s ev rec tail).
{ rewrite(f_equal (@globals 64 _) Frame:globals t=globals s)in E,R.
exact(conj E(conj R(spill_chain_memory t s ev rec _ (eq_sym (f_equal (@memory 64 _)Frame)) Ch))). }
split.
2:{ unfold saved_marks,saved_mark,Qzd4.gas_cell;rewrite(f_equal (@memory 64 _)Frame:memory t=memory s);exact(proj2(Old ev rec tail C)). }
apply(packets_ordered_back s t _ (proj1(Old ev rec tail C))).
intros p r I b len.
change(packet_allocations (state_frame t) p b len ->packet_allocations (state_frame s) p b len).
now rewrite Frame.
Qed.
End Qz28cb.

Module Qz28cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf64 Qz1b6d Qz28ca Qz205d Qz2515 Qz1893 Qz188f Qz1f4a Qz4a Qz1376 Qz3d1 Qz8b1 Qz1374 Qz2c Qz188c Qze93 Qz1981 Qz5 Qz3b9 Qz3ca Qz159 Qz1375.
Import Qz28c9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

(* The surviving frame can be the old top, or the parent exposed by a pop. *)
Lemma ordered_survivor (s t:S) ev rec tail root stack hp:
spill_chain s ev rec ((ev,rec)::tail) ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->(packets_ordered s ((ev,rec)::tail) /\saved_marks s ((ev,rec)::tail)) ->packets_below s tail hp ->
startup_stack t ev rec ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b) ->
ordered_head t.
Proof.
intros C N Full Old Below (Et & Ct & _) Obs Advance e top rest (E & R & Chain).
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ C
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
split;[|exact(nested_mark_transport s t ev rec tail root stack N Obs (proj2 Old))].
refine(ordered_advance s t ev rec tail hp (proj1 Old) Below _ Advance).
intros p r I.
destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(parked_allocations_high s t ev p r High Fr Above (Full p r I)).
Qed.

Lemma ordered_local (s t:S) ev rec tail root stack bs tx msg fence first hp:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
startup_stack t ev rec ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b) ->
ordered_head t.
Proof.
intros C N (_ & Full & _) Old Read Chain H.
exact(ordered_survivor s t ev rec tail root stack hp (proj2(proj2 C)) N Full (Old ev rec tail C)
(parked_below s ev rec tail bs tx msg fence first hp C Read Chain H)).
Qed.

Lemma ordered_pop (s t:S) child top ev rec tail root stack bs tx msg fence first hp:
current_chain s child top ((ev,rec)::tail) ->
nested_frames root stack ((child,top)::(ev,rec)::tail) ->
packet_state s child top ((ev,rec)::tail) ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((child,top)::(ev,rec)::tail) ->heap_ptr_at s hp ->
startup_stack t ev rec ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b) ->
ordered_head t.
Proof.
intros C Nested (_ & Full & _) Old Read Chain H.
pose proof(parked_below s child top ((ev,rec)::tail) bs tx msg fence first hp C Read Chain H)as Bound.
destruct(Old child top ((ev,rec)::tail) C)as((PrevOrd & _) & Marks).
assert(Order:packets_ordered s ((ev,rec)::tail) /\saved_marks s ((ev,rec)::tail)).
{ split;[exact PrevOrd|intros p r I;exact(Marks p r (or_intror I))]. }
pose proof(proj2(proj2 C))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(Prev:spill_chain s ev rec ((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest & Eq);injection Eq as <- <- <-;exact Sub. }
refine(ordered_survivor s t ev rec tail root stack0 hp Prev N _ Order _).
- intros p r I;exact(Full p r (or_intror I)).
- intros p r I;exact(Bound p r (or_intror I)).
Qed.
End Qz28cc.

Module Qz28cd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz22c1 Qz21ae Qz21ad Qz258b Qz1cfd Qz28cb Qz28cc Qz28ca Qz205f Qz208e Qz22c2 Qz22c3 Qz2515 Qz1b10 Qz1b08 Qzd4 Qz189e Qz1899 Qz189f Qz1a9 Qz4a Qz1b9 Qz1b3 Qz1b0 Qz1376 Qz3d1 Qz8b1 Qz189a Qzd52 Qzf46 Qz18 Qz1374 Qz2c Qz136c Qz2ac Qz1b65 Qz10 Qz15af Qz1afe Qz1afd Qz1b42 Qz1576 Qz1981 Qz1377 Qz5 Qz1fc5 Qz15ac Qzc.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import ListNotations.
Section Bank.
Local Abbreviation F:=HostMemory.HostMemory.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma ordered_bank_dispatch (s t:state 64 F)ev rec tail root stack l (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
extended_bank_byte(w2n op)=true ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
evaluate(frame_dispatch_call,s)=(None,t) ->Good s ->current_chain s ev rec tail ->
readable_launcher bs tx msg fence first s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
ordered_head s ->ordered_head t.
Proof.
intros Before After Check Fetch M N X Run Head Chain Read Res Old.
pose proof(proj1 X)as Exec.
pose proof(proj1(proj1 Exec))as Ev.
pose proof(proj2(proj1 Head) ev Ev)as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(logFields_refl s ev))Run)as(_ & _ & _ & Logs).
destruct(xinv_extended_bank_byteQ(relocated_segment s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(fun b len R=>R))Run)as(_ & Del).
destruct(extended_bank_byte_frame s t ev rec hp (w2n op) Check Fetch M Fr Low Gap H Max Exec Run)as(End & Obs).
refine(ordered_local s t ev rec tail root stack bs tx msg fence first hp Chain N
(proj1(proj2 X)) Old Read Res H (proj1 End) Obs _).
intros b len Item;left;destruct Item as[S|(header & cap & Slot & Data & Size & Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P & R & C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.

Lemma ordered_short_dispatch (en out:state 64 F)root stack ev rec tail l (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(early_dispatch_exit en op \/short_stack_at en op) ->
eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped en ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l en ->
evaluate(frame_dispatch_call,en)=(None,out) ->Good en ->current_chain en ev rec tail ->
readable_launcher bs tx msg fence first en ->reserved_chain en bs tx msg fence first ((ev,rec)::tail) ->
ordered_head en ->ordered_head out.
Proof.
intros Before After Short Fetch M N Live Call Head Chain Read Res Old.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof Ps as(Act & Tl & _).
pose proof(executing_stack_floor en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
pose proof(proj2(proj1 Head) ev Ev)as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & Hp & Al & Hi & _) & _) & _).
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
refine(ordered_local en out ev rec tail root stack bs tx msg fence first hp Chain N
Ps Old Read Res Hp (proj1 Wo) Obs _).
intros b len A;left;exact(active_packet_back en out ev rec Act Own b len A).
Qed.

Lemma ordered_pending (start head x y:state 64 F) j:
mapped head ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Qzf46.driver_prefix head x ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
readable_launcher bs tx msg fence first x ->Good x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
ordered_head x ->~ordered_head y ->Qz258b.log_pending (dec_clock x)y j.
Proof.
intros M Before After P Past Read Logs Run W Old Bad.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Past)as Sep.

destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & R) & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
assert(Mx:mapped(dec_clock x))by exact(path_mapped _ _ _ _ M(buffer_prefix_reached head x P)).
destruct(frame_iteration_split _ _ _ (proj1 Mx)Run W)as[Finish|(pc & u & b & w & Pc & Fetch & Call & Grade & End & Cost)];[now left|].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as Hen.
pose proof(readable_same bs tx msg fence first x en eq_refl Read)as Ren.
pose proof(ordered_frame x en eq_refl Old)as Oen.
pose proof(R ev rec tail(conj Ev(conj Cur Spill)))as Rt.
destruct(extended_bank_byte(w2n b))eqn:Check.
{ exfalso;apply Bad;apply(ordered_frame u y End).
exact(ordered_bank_dispatch
(frame_call_state(before_selection(dec_clock x))pc) u ev rec tail root stack l b Before After Check Fetch Mx Nest Xs Call Hen (conj Ev(conj Cur (spill_chain_memory (dec_clock x) en _ _ _ eq_refl Spill))) Ren (reserved_chain_mg (dec_clock x) en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt) Oen). }
destruct(classic(cleanup_step(dec_clock x)y j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
exists pc,b;split;[exact Pc|split;[exact Fetch|split]].
{ apply in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;pose proof(w2n_lt b);change(dimword 8)with 256 in *;lia|].
now rewrite N2Nat.id,Check. }
assert(No:~(early_dispatch_exit en b \/short_stack_at en b)).
{ intro Short;apply Bad;apply(ordered_frame u y End).
exact(ordered_short_dispatch en u root stack ev rec tail l b Before After Short Fetch Mx Nest Xs Call Hen (conj Ev(conj Cur (spill_chain_memory (dec_clock x) en _ _ _ eq_refl Spill))) Ren (reserved_chain_mg (dec_clock x) en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt) Oen). }
change(~early_dispatch_exit en b /\~short_stack_at en b);tauto.
Qed.
End Bank.
End Qz28cd.

Module Qz28ce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz28c7 Qz21ad Qz258b Qz2092 Qz28cd Qz28cb Qz28ca Qz205f Qz2515 Qz1f4d Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qzd52 Qzf46 Qzf Qz18 Qz2e5 Qz2c Qz10 Qz15af Qz6f6 Qz5 Qz15ac Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(separated_head start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition switch_writer (codes:list N) (s t:S) j:Prop:=
cleanup_step s t j \/
(~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\~short_stack_at s b /\
List.In(w2n b)codes).









End Boundary.
End Qz28ce.

Module Qz28cf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cfc Qz2640 Qz27f6 Qz2641 Qz263a Qz2643 Qz2646 Qz263e Qz181e Qz21ae Qz21ad Qz28cb Qz28cc Qz2060 Qz28ca Qz205f Qz2515 Qz25a7 Qz25a4 Qz22e5 Qz1f39 Qz21a8 Qz1f3a Qz1f4d Qz8b7 Qz3 Qz1899 Qz44f Qz1a9 Qz1b3 Qz1b0 Qz8b1 Qz23 Qz1aac Qzd52 Qz133e Qz1b51 Qz18 Qz2c Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_destruct_dispatch input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->ordered_head s ->ordered_head t.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved Old.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc & Marks & _).
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(B:bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s)
by exact(conj N(conj J(conj(conj St L)Ix))).
destruct(destruct_dispatch_meter input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch B (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as((Et & Ct & _) & _ & Obs).
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & Tables & _ & Links) & _).
pose proof Stt as(Epost & Cpost & _).
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
refine(ordered_local s t ev rec tail root stack bs tx msg fence first hp (conj Ev(conj Cur Spill)) N
(proj1(proj2 X)) Old Saved C Hp Stt Obs _).
enough(H:destruct_headers s t bs tx msg fence first ev hp).
{ destruct H as(Del & Vector).
intros base len [D0|(q & c0 & S0 & Data & Size & Small & Heap & Len)].
- destruct(Del base len D0);[left;now left|now right].
- destruct(Vector q base c0 S0 Data Size Small)as[(A & V & Z)|(Above & _)];[left;right;exists q,c0;auto 8|now right]. }
pose proof(proj1(proj2 X))as(Packet & _).
pose proof(proj2(proj2(proj2 X)))as Slot.
refine(header_post_result s ev l hp bs tx msg fence first t Slot _).
refine(header_dispatch s ev rec l hp bs tx msg fence first main sys t lower
Ms (proj1 Live) Site Fetch Fr Gap (executing_stack_floor s ev rec Live) Slot Packet Time _ Call).
intros h site f args x body ls rt v z Hit Eq Name At Here Pre En Run Bound.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
change(List.In f (List.map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"] ++
[strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(destruct_prefix_headers input ctxt s0 k main sys hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak lower
D Root U P Ms Site Fetch B (Loc ev Ev) Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq Prefix At Here En Run Bound Pre).
- exact(destruct_emit_headers input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Good Root U P Before After Ms Site Fetch B (Loc ev Ev) Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
- exact(destruct_deletion_headers input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Orders Marks Layout Good Root U P Before After Ms Site Fetch B (Loc ev Ev) Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
Qed.
Theorem ordered_after_destruct input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->readable_launcher bs tx msg fence first s ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_log_left s op) ->saved_pending s t j (fun _ op=>saved_destruct_left s op).
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Edge Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
apply Bad;apply(ordered_frame u t End).
refine(ordered_destruct_dispatch input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After
(orders_memory msg tx s en eq_refl Orders)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good)
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (readable_same bs tx msg fence first s en eq_refl Ready) (ordered_frame x en eq_refl Edge)).
Qed.
End Qz28cf.

Module Qz28d0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1af8 Qz22c6 Qz2233 Qz248a Qz28cc Qz28ca Qz2090 Qz2515 Qz1afc Qz189e Qz189f Qz1a9 Qz3d1 Qz1ae9 Qz1582 Qz18 Qz1374 Qz2c Qz136c Qz188c Qz81 Qz1981 Qz5 Qz1e Qz159.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma ordered_frozen (s t:S) ev rec tail root stack bs tx msg fence first hp:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
bank_words s t ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
ordered_head t.
Proof.
intros C N Pack Old Read Res H (Exec & Obs) Cells.
refine(ordered_local s t ev rec tail root stack bs tx msg fence first hp C N
Pack Old Read Res H (proj1 Exec) Obs _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _) & _).
intros b len A;left;exact(packet_headers_preserved s t ev rec Fr (proj1 Pack) Cells b len A).
Qed.

Lemma ordered_jump_load input ctxt s0 k (s t:S) ev rec tail root stack bs tx msg fence first hp l (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) frame_dispatch_call s ->
(w2n op=53 \/w2n op=86 \/w2n op=87) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
evaluate(frame_dispatch_call,s)=(None,t) ->ordered_head t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X)) Old Read Res H _ _).
all:change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;
assert(Test:w2n op=53 \/exists c,w2n op=jump_byte c)by
(destruct Cases as[Num|[Num|Num]];[now left|right;exists false;exact Num|right;exists true;exact Num]);
destruct Test as[Code|(c & Code)];rewrite Code in Fetch.
- exact(calldata_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap (proj1 X) Call).
- exact(jump_frame_banks c s t ev rec Fetch M Fr Gap (proj1 X) Call).
- intros a A _;exact(calldata_owned input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call a A).
- intros a A _;exact(jump_owned c s t root stack ev rec tail l Fetch M N X Call a A).
Qed.

Lemma ordered_arithmetic input ctxt s0 k (s t:S) ev rec tail root stack bs tx msg fence first hp l (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) frame_dispatch_call s ->
read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
evaluate(frame_dispatch_call,s)=(None,t) ->ordered_head t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X)) Old Read Res H _ _).
- exact(arithmetic_frame_banks input ctxt s0 k s t ev rec _ D Site (proj2(log_arith_checks op Cases)) Fetch M Fr Gap (proj1 X) Call).
- intros a A _;destruct(log_arith_checks op Cases)as(Check & Price).
exact(arith_owned input ctxt s0 k s t root stack ev rec tail l _ bs tx msg fence first D Site Check Price Fetch M N X Res Call a A).
Qed.
End Qz28d0.

Module Qz28d1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz22cf Qz2366 Qz20c3 Qz22b2 Qz2593 Qz2092 Qz28d0 Qz28cb Qz2060 Qz28ca Qz205f Qz2228 Qz2515 Qz259b Qz22e5 Qz1f4d Qz8b7 Qz1b08 Qz3 Qz44f Qz1a9 Qz4a Qz1b3 Qz1b0 Qz1376 Qz8b1 Qz1aac Qzd52 Qz133e Qz1b51 Qz2c Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_account_dispatch input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
((op=49 \/op=63 \/op=59) \/ (op=60 /\copy_ready s)) ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
readable_launcher bs tx msg fence first s ->ordered_head s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
ordered_head t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Read Old Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp
(conj Ev(conj Cur Spill)) N (proj1(proj2 X)) Old Read C Hp _ _).
- destruct Kind as[Kind|(-> & Copy)].
+ destruct(account_dispatch_packet input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt & _ & Obs) & _) & _).
exact(conj (proj1 Xt) Obs).
+ destruct(extcopy_dispatch_packet input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt & _ & Obs) & _) & _).
exact(conj (proj1 Xt) Obs).
- intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
destruct Kind as[Kind|(-> & Copy)].
{ exact(account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x
D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call). }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp x (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(extcopy_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x
D Copy Buf Root Site U P Time Floor Order N Lo (conj X(conj C(fun addr _=>eq_refl))) Ix L Fetch Call Before KeyGap After
(conj Cls(conj Unt(conj Rx Skip))) Hand Cell)).
Qed.

Theorem ordered_after_accounts input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
readable_launcher bs tx msg fence first x ->
metered_head x ->ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ b=>log_writer_filter s b) ->saved_pending s t j (fun _ b=>saved_extcopy_left s b).
Proof.
intros s D start main Sys At U P Time Floor Before After Key Sep Bank Live Read Fuel Old Bad Pending.
destruct Pending as[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj (conj Other _) _)))))).
all: intro Kind;apply Bad;apply(ordered_frame u t End);
refine(ordered_account_dispatch input ctxt s0 k sys en u (w2n op) lower bs pl rows n bo arr tx log buf address msg fence first lo
D _ Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After Key
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start x en eq_refl (N.le_sub_l _ _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
(readable_same _ _ _ _ _ x en eq_refl Read) (ordered_frame x en eq_refl Old) Fetch Call).
- now left.
- right;exact(conj Kind(proj1(meter_ranges x en Fuel eq_refl))).
Qed.
End Qz28d1.

Module Qz28d2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21bc Qz21de Qz21bf Qz235a Qz28d0 Qz28cb Qz2060 Qz28ca Qz205f Qz2228 Qz2515 Qz2539 Qz259f Qz2557 Qz22e5 Qz259d Qz22d6 Qz255b Qz1f39 Qz21a8 Qz1f4d Qz8b7 Qz1b08 Qz3 Qz3c9 Qz189e Qz44f Qz1a9 Qz4a Qz1b3 Qz1b0 Qz1376 Qz8b1 Qz1aac Qzd52 Qz133e Qz1aff Qz1b51 Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz129f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma ordered_exclude (x t:S) j (R:S->word 8->Prop)(test:N->Prop):
let s:=dec_clock x in
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>R s op) ->
(forall en u op,state_frame en=state_frame s ->clock en<=clock s ->reached frame_iteration s frame_dispatch_call en ->
R s op ->test(w2n op) ->eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->ordered_head en ->ordered_head u) ->
saved_pending s t j (fun en op=>R s op /\~test(w2n op)).
Proof.
intros s Old Bad [Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)] Step;[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(ordered_frame u t End).
exact(Step en u op eq_refl (N.le_refl _) Site Other Test Fetch Call (ordered_frame x en eq_refl Old)).
Qed.

Theorem ordered_self input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record s tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->ordered_head s ->ordered_head t.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & LiveRows)
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & _) Fetch Call Saved Old.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
unfold active_child in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(saved_copy_clear ev rec a \/copy_clear ev rec a) ->handler_outside ev rec a ->
cellP s ev rec a(memory s a) ->
call_records s t tx msg /\bank_words s t ev rec /\preserves_regions s t bs tx msg fence first /\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+ refine(proj2(proj1(selfbalance_dispatch_records input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _ (or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+ exact(saved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(reserved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(Cls0 & Hand0 & Unt0 & Rx0 & Cell0).
assert(Clear0:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _ (or_intror Clear0) Hand0 Cell0)as(_ & Bank & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp (conj Ev(conj Cur Spill)) N
(proj1(proj2 X)) Old Saved C Hp Bank _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp x (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(proj2(W x (or_intror(conj Cls(conj Unt(conj Rx Skip)))) Hand Cell)))).
Qed.

Theorem ordered_after_self input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record x tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
readable_launcher bs tx msg fence first x ->ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_tstore_left s op) ->saved_pending s t j (fun _ op=>saved_self_left s op).
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Edge Bad Pending.
refine(ordered_exclude x t j saved_tstore_left (fun v=>v=71) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(ordered_self input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor _ Before After
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read) Old).
change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
Qed.
End Qz28d2.

Module Qz28d3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20ab Qz21ae Qz241d Qz241e Qz21ad Qz2092 Qz28d2 Qz28cc Qz2060 Qz28ca Qz205f Qz2515 Qz25a4 Qz22e5 Qz25a3 Qz1f4d Qzfb0 Qzd7b Qz1b3 Qz8b1 Qz127b Qzd52 Qz18 Qz1374 Qz2c Qz2ac Qz81 Qz54 Qze3 Qz5 Qz1e Qz63.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_after_log (start x t:S) bs pl rows n bo arr tx log buf address msg fence first lo j:
let s:=dec_clock x in
mapped start ->reached Qz1e.entry_call start frame_iteration s ->
guest_arenas x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
readable_launcher bs tx msg fence first x ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_sstore_left s op) ->saved_pending s t j (fun _ op=>saved_log_left s op).
Proof.
intros s M At Ax Good Read Before After Sep Bank Fuel Edge Bad Pending.
refine(ordered_exclude x t j saved_sstore_left (fun v=>160<=v<=164) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
assert(Arena:guest_arenas en)by(change(guest_arenas(state_frame en));rewrite Eq;exact Ax).
pose proof(proj1(meter_ranges x en Fuel Eq))as Copy.
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(selected_buffer start x en Eq Le Bank)as Bn.
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)
as(((B & Xs) & Res) & (P & Rt & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Buf:placed_frame_buffer en ev).
{ destruct Bn as(e & rr & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold active_child in E,Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
destruct(copy_cells en ev Buf Arena (Copy ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(load_cell_word en ev 16)as H16.
pose proof(ex_intro _ _ (conj H32 Align):len_aligned en ev)as Al.
destruct(log_meter_dispatch start en u root stack ev rec tail l (w2n op) _ _
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St & Obs) & _).
destruct Rt as(hp & _ & _ & _ & H & _ & Max & _).
pose proof(conj Ev(conj Cur Spill))as Chain.
pose proof(Res ev rec tail Chain)as C.
pose proof(active_log_range start en u root stack ev rec tail l (w2n op) _ _ bs tx msg fence first hp C H Max
(proj1(proj1 Head) ev Ev) M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as Origin.
exact(ordered_local en u ev rec tail root stack bs tx msg fence first hp Chain N
(proj1(proj2 X)) Old (readable_same _ _ _ _ _ x en Eq Read) C H (proj1 St) Obs
(log_packet_origin en u ev rec l hp (proj2(proj2(proj2 X))) Origin)).
Qed.
End Qz28d3.

Module Qz28d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ab1 Qz1af8 Qz2590 Qz22c9 Qz2592 Qz28d0 Qz28ca Qz2515 Qz189e Qz189f Qz1a9 Qz3d1 Qz18 Qz1374 Qz2c Qz81 Qz1981 Qz5 Qz1e Qz159 Qz1b70.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma ordered_lookup input ctxt s0 k (s t:S) ev rec tail root stack bs tx msg fence first hp l (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) frame_dispatch_call s ->
(w2n op=64 \/w2n op=92) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
evaluate(frame_dispatch_call,s)=(None,t) ->ordered_head t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X)) Old Read Res H _ _).
all:unfold w2w in Fetch;destruct Cases as[Eq|Eq];rewrite Eq in Fetch.
- exact(arithmetic_frame_banks input ctxt s0 k s t ev rec (n2w 64) D Site ltac:(vm_compute;reflexivity) Fetch M Fr Gap (proj1 X) Call).
- exact(tload_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap (proj1 X) Call).
- intros a A _.
exact(anc_log_owned input ctxt s0 k s t root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked ltac:(vm_compute;reflexivity) Fetch M N X Res Call a A).
- intros a A _.
exact(tload_log_owned input ctxt s0 k s t root stack ev rec tail l bs tx msg fence first D Site Fetch M N X Res Call a A).
Qed.

Lemma ordered_memory (s t:S) ev rec tail root stack bs tx msg fence first hp l op:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_head s ->readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->heap_ptr_at s hp ->
w2n hp<=scratchStart ->bank_words s t ev rec ->memory_actions s t ev rec op ->ordered_head t.
Proof.
intros C N X Old Read Res H Max Bank (_ & _ & _ & Low & Cells).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X)) Old Read Res H Bank _).
intros a A _;exact(packet_cells_preserved s t root stack ev rec tail l hp N X H Cells
(fun x _ B=>Low x ltac:(lia)) a A).
Qed.
End Qz28d4.

Module Qz28d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz258e Qz2591 Qz2592 Qz21ad Qz258b Qz28d0 Qz28cb Qz28d4 Qz28ca Qz205f Qz2515 Qz22e5 Qz1f4d Qz1899 Qz189f Qz1b3 Qz1b0 Qz3d1 Qz8b1 Qz18 Qz1b0f Qz1374 Qz2c Qz1b1e Qz1ac2 Qz1b65 Qz10 Qz1b42 Qz1afa Qz81 Qz5 Qz1e Qzc Qz63.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem ordered_basic input ctxt s0 k (x y:S) j bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped x ->reached Qz1e.entry_call start frame_iteration (dec_clock x) ->
guest_arenas x ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
ordered_head x ->~ordered_head y ->Qz258b.log_pending (dec_clock x)y j ->
saved_pending (dec_clock x)y j (fun _ b=>after_memory_filter (dec_clock x)b).
Proof.
intros D start M Iter Arena Sep Bank Read Logs Step W Old Bad [Clean|(NC & pc & b & Pc & Fetch & Other)].
{ now left. }
pose proof(reached_iteration_dispatch _ _ (dec_clock x) y j pc(proj1 M)Iter Step W NC Pc)as Site.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Sep)as Tick.
destruct Tick as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(frame_iteration_split(dec_clock x)y j(proj1 M)Step W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
right;exists pc,b,u;refine(conj Pc(conj Fetch(conj _ (conj Call(conj End _))))).
{ exact(reached_iteration_dispatch _ _ (dec_clock x) y j pc(proj1 M)(reached_root _ _) Step W NC Pc). }
assert(Fail:~ordered_head u)by(intro Yes;exact(Bad(ordered_frame u y End Yes))).
pose proof(xinv_data(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)as Xe.
pose proof(reserved_chain_mg(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl (CR ev rec tail(conj Ev(conj Cur Spill))))as Res.
pose proof(readable_same bs tx msg fence first x en eq_refl Read)as Re.
pose proof(ordered_frame x en eq_refl Old)as Oe.
assert(C:current_chain en ev rec tail)by exact(conj Ev(conj Cur(spill_chain_memory(dec_clock x) en _ _ _ eq_refl Spill))).
pose proof(proj2(proj1 Logs) ev Ev)as(_ & (_ & _ & _ & _ & _ & _ & (hp & old & fresh & warm & Hp & _ & Max & _) & _) & _).
assert(LoadOk:after_load_filter (dec_clock x)b).
{ destruct Other as(I & E & Sht);refine(conj I(conj E(conj Sht _))).
assert(No:~(w2n b=53 \/w2n b=86 \/w2n b=87)).
{ intro Cases;apply Fail;exact(ordered_jump_load input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call). }
clear - No;tauto. }
assert(Ar:after_arith_filter (dec_clock x)b).
{ split;[exact LoadOk|intro Cases;apply Fail;exact(ordered_arithmetic input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call)]. }
assert(Look:after_lookup_filter (dec_clock x)b).
{ split;[exact Ar|intro Cases;apply Fail;exact(ordered_lookup input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call)]. }
apply NNPP;intro Miss;apply Fail.
destruct Bank as(e & r & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;change(active_child x ev)in Ev;unfold active_child in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
pose proof(executing_stack_floor en ev rec(proj1 Xe))as Low.
refine(ordered_memory en u ev rec tail root stack bs tx msg fence first hp l (w2w b) C Nest Xe Oe Re Res Hp Max _
(basic_memory_actions input ctxt s0 k D x pc u ev rec b Site Fetch M Fr Low Gap (proj1 Xe) Buf Arena Call Look Miss)).
assert(Kind:w2n b=81 \/exists rev,w2n b=output_byte rev)by(apply NNPP;intro No;exact(Miss(conj Look No))).
unfold w2w in Fetch;destruct Kind as[Hit|(rev & Hit)];rewrite Hit in Fetch.
- exact(mload_dispatch_bank en u ev rec Fetch M Fr Gap (proj1 Xe) Buf Arena Call).
- exact(output_dispatch_bank input ctxt s0 k en u rev ev rec D Site Fetch M Fr Gap (proj1 Xe) Buf Arena Call).
Qed.
End Qz28d5.

Module Qz28d6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz22c9 Qz2593 Qz22ca Qz21ad Qz258b Qz20c4 Qz2092 Qz28d5 Qz28d0 Qz28cb Qz28ca Qz205f Qz2515 Qz254c Qz22e5 Qz1f4d Qz450 Qz1899 Qz189f Qz44f Qz1a9 Qz1b3 Qz1b0 Qz1376 Qz3d1 Qz8b1 Qz23 Qz2065 Qz18 Qz1374 Qz2c Qz1b65 Qz10 Qz1b42 Qz81 Qz1377 Qze3 Qz5 Qz670 Qz1e Qzc Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_range input ctxt s0 k (x t:S) j bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
metered_head x ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->mapped x ->reached Qz1e.entry_call start frame_iteration (dec_clock x) ->
guest_arenas x ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(frame_iteration,dec_clock x)=(None,t) ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
ordered_head x ->~ordered_head t ->Qz258b.log_pending (dec_clock x)t j ->
saved_pending (dec_clock x)t j (fun _ b=>log_writer_filter (dec_clock x)b).
Proof.
intros D start Meter Sponge PL Mx At Arena Sep Bank Read Logs Step W Old Lost Pending.
pose proof(ordered_basic input ctxt s0 k x t j bs pl rows n bo arr tx log buf address msg fence first lo D Mx At Arena Sep Bank Read Logs Step W Old Lost Pending)as Mid.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Pre & _).
destruct Mid as[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(read_memory_code en (w2n op)))as[Test|No].
2:{ destruct(memory_partition en (w2n op) No (log_read_case _ _ Other))as[In|(_ & Fail)];[exact In|].
exfalso;exact(proj2(proj2(meter_ranges x en Meter eq_refl)) _ Fail). }
exfalso.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(xinv_data x en root stack ev rec tail l Nest eq_refl eq_refl Xs)as Xen.
pose proof(reserved_chain_mg x en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl (CR ev rec tail(conj Ev(conj Cur Spill))))as Cen.
pose proof(readable_same bs tx msg fence first x en eq_refl Read)as Re.
pose proof(ordered_frame x en eq_refl Old)as Oe.
assert(C:current_chain en ev rec tail)by exact(conj Ev(conj Cur(spill_chain_memory x en _ _ _ eq_refl Spill))).
destruct Bank as(e & r0 & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold active_child in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_ & (hp & old & fresh & warm & Ptr & _ & Max & BT & TF & FM & _) & _).
pose proof(keccak_ready_at_dispatch start en M (declaration_base guestAst _ s0 D) Hit)as KR.
destruct(memory_read_interval input ctxt s0 k en u (w2n op) ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap Ptr Max Call)
as(_ & Keys & Keep).
destruct(saved_range_cells input ctxt s0 k en u (w2n op) ev rec D Hit Test (proj2 Other) KR Mx Arena Live Buf Fetch Fr Low Gap Call)
as(Bank & _).
destruct(log_range_cells input ctxt s0 k en u (w2n op) ev rec D Hit Test (proj2 Other) KR Mx Arena Live Buf Fetch Fr Low Gap Call)as(_ & Cells).
apply Lost;apply(ordered_frame u t End).
refine(ordered_frozen en u ev rec tail root stack bs tx msg fence first hp C Nest (proj1(proj2 Xen)) Oe Re Cen Ptr Bank _).
pose proof(proj1(proj1(proj2 Xen)))as Full.
intros z Z _;refine(packet_cells_preserved en u root stack ev rec tail l hp Nest Xen Ptr Cells _ z Z).
intros a A Fit.
destruct(packet_heap_reserved en ev rec hp a (full_pair en ev rec Full) Fr Ptr A Fit)as(base & len & R & Cw).
destruct Cen as(owns & _ & Res).
pose proof(proj2(Res ev rec (or_introl eq_refl) base len R)).
unfold contained_word in Cw;apply Keep;lia.
Qed.
End Qz28d6.

Module Qz28d7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz2092 Qz1bf4 Qz28d0 Qz28d2 Qz2060 Qz28ca Qz205f Qz2228 Qz2515 Qz259f Qz22e5 Qz25a1 Qz20c8 Qz22a6 Qz22a7 Qz1f39 Qz21a8 Qz1f4d Qz8b7 Qz3 Qz138d Qzd7b Qz1b3 Qz8b1 Qzd52 Qz133e Qz18 Qz5d5 Qz81 Qze3 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem ordered_after_sload input ctxt s0 k lower sys x t bs pl rows n bo arr tx log buf msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_self_left s op) ->saved_pending s t j (fun _ op=>saved_sload_left s op).
Proof.
intros s D start builder main M Base U P Sys At Time Sep Bank Fuel Joint B After Key Ready Layout Edge Bad Pending.
refine(ordered_exclude x t j saved_self_left (fun v=>v=84) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)as(((H & Xs) & Chain) & _).
destruct(joint_frame bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)as(_ & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
pose proof(proj1(meter_ranges x en Fuel Eq))as Copy.
pose proof(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)as Len.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Here.
destruct H as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack en ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word en ev 32)A). }
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
rewrite <-(f_equal globals Eq:globals en=globals s)in Key.
pose proof(layout_head_cache start en bs pl rows n bo arr tx log buf address msg fence first lo kb Key Len)as CacheHead.
refine(ordered_frozen en u ev rec tail root stack bs tx msg fence first hp (conj Ev(conj Cur Spill)) N
(proj1(proj2 X)) Old (readable_same _ _ _ _ _ x en Eq Ready) (Chain ev rec tail(conj Ev(conj Cur Spill))) Hp
(proj1(initialized_sload_dispatch input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Here Fr Gap Align L Time U P CacheHead Fetch Call)) _).
intros z Own High.
destruct(packet_scratch_shape en root stack ev rec tail l hp N X Hp Hi z Own High)as(Cls & Hand & Unt & Rx & Watch).
exact(initialized_sload_cell input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log builder msg fence first a b lower z
D M Base Sys Here Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch).
Qed.
End Qz28d7.

Module Qz28d8.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz458 Qz17c Qz1 Qz318 Qz3e4 Qz1a9 Qz45c Qze78 Qz6b4 Qz1ba0 Qz10 Qz5 Qze82 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma store_cursor {F}(s t:state 64 F):
code s=guest_table ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
ordered_record_globals(globals s) ->ordered_record_globals(globals t).
Proof.
intros C Fetch Run Order.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
set(en:=dispatch_entry s(n2w 85)).
assert(Op:has_word en(strlit "op")(w2w(n2w 85:word 8):word 64)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
pose proof(fun z r=>ordinary_dispatch_cursor en z (n2w 85) r C Op eq_refl Order)as Cursor.
destruct(frame_call_execution s t _ k C Fetch Run W)as(z & j & J & [(rv & Body & -> & _)|(exn & h & Body & Error & _)]).
- exact(Cursor z _ Body I).
- destruct(Cursor z _ Body I)as(rec & Cur & Ord).
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in *.
assert(Cz:code caught=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
assert(Checks:excludes_site sp_unsafe neutral frame_error_call=true /\check_live false frame_error_call=true /\directly_safe frame_error_call)
by(vm_compute;repeat split;reflexivity).
destruct Checks as(Ex & Live & Safe).
exists rec;split.
+ rewrite(run_keeps_key _ _ (proj2 active_writer_table)(frame_error_call,caught) Cz eq_refl _ _ Error);exact Cur.
+ exact(cap_run frame_error_call caught t(w2n rec) None Cz Ex Live Safe Ord Error I).
Qed.
End Qz28d8.

Module Qz28d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2273 Qz28d8 Qzd4 Qz3c9 Qz1893 Qz1a9 Qz4a Qz1ff7 Qzde Qz8b1 Qz127b Qz1aff Qz2c Qz6b4 Qze93 Qz6f5 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Definition store_observer {F}(s t:state 64 F) ev rec:=
forall a,sstore_word ev a ->scratchStart<=w2n a ->w2n rec<=w2n a ->
handler_outside ev rec a ->memory t a=memory s a.

Theorem store_placement {F}(s t:state 64 F) ev rec l:
code s=guest_table ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
frame_record ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->placed_frame_buffer s ev ->
startup_stack t ev rec ->store_observer s t ev rec ->
(forall fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->fp_floor(w2n fp)(globals t)) ->
observed_equal s t ev rec /\placeP t ev rec l /\placed_frame_buffer t ev.
Proof.
intros C Fetch Run Fr Gap ((St & Bank & Record) & Pl & Log) Buf Stack Watch Mono.
pose proof St as(E & R & _ & b & sp & cap & fp & top & B & _ & K & _ & _ & _ & _ & T & Fp & _ & Ord & _).
destruct Bank as(base & size & ptr & B0 & K0 & T0 & Top & Apart).
rewrite T in T0;injection T0 as <-;rewrite B in B0;injection B0 as <-;rewrite K in K0;injection K0 as <-.
assert(Order:ordered_record_globals(globals s))by(exists rec;split;[exact R|exists fp,top;auto]).
destruct(store_cursor s t C Fetch Run Order)as(r & Cr & f & p & Fp' & Ptr & _ & Limit).
pose proof Stack as(Et & Rt & _);rewrite Rt in Cr;injection Cr as <-.
destruct Record as(e & r & A & Cur & _ & Low & _ & Saved).
unfold active_child in E,A;rewrite E in A;injection A as <-;rewrite R in Cur;injection Cur as <-.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Obs:observed_equal s t ev rec).
{ intros a (H & D).
assert(Band:w2n rec<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct H as[(i & I & ->)|Large];[rewrite frame_slot_offset by lia|];lia. }
apply Watch;[|lia|lia|split;[|exact D]];intros i I Eq;subst a;cbn[List.In]in I;
rewrite frame_slot_offset in Band by lia;lia. }
assert(Keep:forall i,List.In i [8;24;32;40;88;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;cbn[List.In]in I;unfold gas_cell.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply frame_slot_offset;lia).
apply Watch;[|lia|lia|split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia]];
intros j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !frame_slot_offset in Eq by lia;lia. }
split;[exact Obs|split].
- split.
+ split;[exact Stack|split].
* exists b,cap,p;rewrite !Keep by(cbn;auto 8);auto 8.
* exists ev,rec;split;[exact Et|split;[exact Rt|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Link:forall i,i<64 ->i<>32 ->memory t(rec+n2w i)%w=memory s(rec+n2w i)%w).
{ intros i I Ne;apply Obs;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia]. }
unfold gas_cell,load_table in *;rewrite !Link by lia;exact Saved.
+ split;[intros u v D H;rewrite Keep in D,H by(cbn;auto 8);exact(Pl u v D H)|rewrite Keep by(cbn;auto 8);exact Log].
- destruct Buf as(w & Fw & Rest);destruct(Mono w Fw)as(w' & Fw' & Le).
exists w';split;[exact Fw'|].
unfold gas_cell in Keep;unfold load_table in *;rewrite !Keep by(cbn;auto 8);lia.
Qed.
End Qz28d9.

Module Qz28da.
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
Import Qz28d9 Qz1b08 Qz4a Qzde Qz2c Qz136c Qz136f Qz5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.

Import ListNotations.

Lemma store_scratch {F}(s t:state 64 F) ev rec hp:
pair_packet s ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->heap_ptr_at s hp ->w2n hp<=scratchStart ->
store_observer s t ev rec ->
forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x.
Proof.
intros Pack Fr Gap Hp Hi Watch x Cell High.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;lia).
assert(Band:w2n rec+104<=w2n x /\(w2n x<w2n ev \/w2n x=w2n ev+88 \/w2n x=w2n ev+136)).
{ destruct(active_cell_shape_hp s ev rec hp x Pack Fr Hp Cell)as[H|[H|[->| ->]]];rewrite ?Off by lia;lia. }
apply Watch;[|exact High|lia|split;[|intro Eq;rewrite Eq,R32 in Band;lia]];
intros i I Eq;cbn[List.In]in I;rewrite Eq,Off in Band by lia;lia.
Qed.
End Qz28da.

Module Qz28db.
Import Qz8e9 Qz927.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz25fe Qz2577 Qz2611 Qz22a2 Qz1bf4 Qz182c Qz22ec Qz2515 Qz2273 Qz1f39 Qz28d9 Qz28da Qz1f3a Qz8b7 Qz3 Qz138d Qz1893 Qz189f Qz44f Qz1684 Qzd7b Qz1a9 Qz4a Qz1ff7 Qz1376 Qz8b1 Qz127b Qzd52 Qz133e Qz1aff Qz18 Qz1374 Qz136c Qz5d5 Qze93 Qze1 Qz31e Qz81 Qz8b8 Qz129a Qz1981 Qze3 Qz5 Qz1e Qz8f2 Qz1631.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.

Theorem store_dispatch_placement input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
placed_frame_buffer s ev ->
observed_equal s t ev rec /\placeP t ev rec l /\placed_frame_buffer t ev /\
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & Slot & Account).
destruct(proj1 Target ev E)as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Safe:forall i,i=168 \/i=176 ->sstore_word ev (ev+n2w i)%w).
{ intros i I j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Off in Eq by lia;lia. }
assert(PlacedPost:G t /\startup_stack t ev rec).
{ destruct Position as[Pos|Pos].
- destruct(located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items (ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call (Safe _ (or_introl eq_refl))
ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
- destruct(created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items (ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call (Safe _ (or_introl eq_refl))
ltac:(rewrite Off by lia;lia) ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
}
destruct PlacedPost as(Gt & Stack).

assert(Watch:store_observer s t ev rec).
{ intros watch High Top Level Hand.
destruct Position as[Pos|Pos].
- exact(proj2(located_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call High Top Level Hand)).
- exact(proj2(created_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call High Top Level Hand)).
}
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
assert(Mono:forall fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->fp_floor(w2n fp)(globals t)).
{ intros fp Fp.
pose proof(reached_return_time _ _ _ _ Site)as Tick;rewrite Call in Tick;cbn[snd]in Tick.
refine(dispatch_fp_mono s t (w2n fp)lower None Code _ Call Logic.I ltac:(lia) _).
- intros p x args Sub Here LowX.
assert(Al:alloc_site p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(alloc_arenas start x p lower M Base U P Al(Qze3.reached_trans _ _ _ _ _ _ At Sub)LowX).
- exists fp;auto using N.le_refl. }
destruct(store_placement s t ev rec l Code Fetch Call Fr Gap (conj(proj1 X)(proj2(proj2 X))) Buf Stack Watch Mono)as(Obs & Place & Buffer).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
split;[exact Obs|split;[exact Place|split;[exact Buffer|]]].
exact(store_scratch s t ev rec hp (full_pair s ev rec (proj1(proj1(proj2 X)))) Fr Gap Hp Limit Watch).
Qed.
End Qz28db.

Module Qz28dc.
Import Qz8e9 Qz927.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2233 Qz2092 Qz28d2 Qz28cc Qz2060 Qz28ca Qz205f Qz182c Qz2515 Qz184b Qz22e5 Qz25a1 Qz25a3 Qz1f39 Qz21a8 Qz28db Qz1f4d Qz8b7 Qz3 Qz138d Qz44f Qz1684 Qz1b3 Qz8b1 Qzd52 Qz133e Qz18 Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz8f2 Qz1631.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters.
Theorem ordered_after_sstore input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->

readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_sload_left s op) ->saved_pending s t j (fun _ op=>saved_sstore_left s op).
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Pending.
refine(ordered_exclude x t j saved_sload_left (fun v=>v=85) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)as(((H & Xs) & C) & _).
destruct H as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l & X) & _).
pose proof(joint_frame bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)as J.
pose proof(readable_same bs tx msg fence first x en Eq Ready)as Target.
pose proof J as(Ix & (child & rr & a & b & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf).
pose proof St as(E' & _);pose proof(proj1 Se)as Ee.
unfold active_child in Ev,E',Ee;rewrite Ev in E',Ee;injection E' as <-;injection Ee as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _).
rewrite <-(f_equal globals Eq:globals en=globals s)in Key.
destruct(store_dispatch_placement input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys (reached_trans _ _ _ _ _ _ At Site) Time N X (C ev rec tail Chain)
(proj1(meter_ranges x en Fuel Eq)) J SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before) Key
(proj1(proj2 Target)) (proj2(proj2(proj1 Ix))) Older Above Stop Target
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout) Buf)
as(Obs & Place & Buffer & Hot).
refine(ordered_local en u ev rec tail root stack bs tx msg fence first hp Chain N
(proj1(proj2 X)) Old Target (C ev rec tail Chain) Hp (proj1(proj1 Place)) Obs _).
intros base len A;left;exact(packet_headers_preserved en u ev rec Fr (proj1(proj1(proj2 X))) Hot base len A).
Qed.
End Qz28dc.

Module Qz28dd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz21bc Qz2092 Qz1bf4 Qz28d0 Qz28d2 Qz2060 Qz28ca Qz205f Qz2228 Qz2515 Qz2539 Qz259b Qz21e9 Qz22e5 Qz259d Qz2555 Qz1f39 Qz21a8 Qz246f Qz1f4d Qz8b7 Qz1b08 Qzd4 Qz3 Qz450 Qz138d Qz189e Qzd7b Qz1a9 Qz4a Qz1b3 Qz1376 Qz8b1 Qz23 Qzd52 Qz133e Qz18 Qz2c Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz129f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem ordered_tstore_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock sys ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->ordered_head s ->ordered_head t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz450.declaration_base guestAst _ s0 D)as Base.
assert(Align:aligned_stack s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->
bank_words s t ev rec /\preserves_regions s t bs tx msg fence first /\gas_cell t rec i=gas_cell s rec i).
{ intros i Choice;destruct(short_saved_words ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:saved_copy_clear ev rec a).
{ refine(conj Slot(conj Unt(conj (proj1 Slot) _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(saved_tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a
D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand
(saved_slot_apart s ev rec a _ Slot(conj Live eq_refl))). }
intros Read Old.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
refine(ordered_frozen s t ev rec tail root stack bs tx msg fence first hp (conj Ev(conj Cur Spill)) N
(proj1(proj2 X)) Old Read (Chain ev rec tail(conj Ev(conj Cur Spill))) Hp (proj1(Watch 72(or_introl eq_refl))) _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp x (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x
D M Base Root Site Cut U P After Fr Gap Lo (proj1(proj1 X)) Fields Key Kpl PL Layout Fetch Call
(conj Cls(conj Unt(conj Rx Skip))) Hand Cell))).
Qed.

Theorem ordered_after_tstore input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
metered_head x ->readable_launcher bs tx msg fence first x ->ordered_head x ->~ordered_head t ->
saved_pending s t j (fun _ op=>saved_extcopy_left s op) ->saved_pending s t j (fun _ op=>saved_tstore_left s op).
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Read Edge Bad Pending.
refine(ordered_exclude x t j saved_extcopy_left (fun v=>v=93) Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(ordered_tstore_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (proj1(meter_ranges x en Fuel Eq)) Sys (reached_trans _ _ _ _ _ _ At Site) U P Cut After _ _ Kpl PL
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same _ _ _ _ _ x en Eq Read) Old).
- change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qz28dd.

Module Qz28de.
Import Qz8e9 Qz927.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21ad Qz258b Qz2092 Qz28d1 Qz28d3 Qz28d6 Qz28d2 Qz28d7 Qz28dc Qz28dd Qz28ca Qz205f Qz182c Qz2515 Qz25a4 Qz22e5 Qz1f39 Qz1f4d Qz8b7 Qz3 Qz138d Qz44f Qz1684 Qz1b3 Qzd52 Qz133e Qz18 Qz2ac Qz5d5 Qz10 Qz81 Qze3 Qz5 Qz1e Qzc Qz8f2 Qz1631 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters.
Theorem ordered_writers input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->

readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
ordered_head x ->~ordered_head t ->
guest_arenas x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some j ->
Qz258b.log_pending s t j ->saved_pending s t j (fun _ op=>saved_log_left s op).
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Pending.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof(proj2(proj1(proj2 Before)))as Fields.
refine(ordered_after_log start x t bs pl rows n bo arr tx log buf address msg fence first lo j
M Hit Arena Good Ready B After Sep Bank Fuel Edge Bad _).
refine(ordered_after_sstore input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad _).
refine(ordered_after_sload input ctxt s0 k lower sys x t bs pl rows n bo arr tx log buf msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint B After Key Ready Layout Edge Bad _).
refine(ordered_after_self input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time ltac:(lia) Fields B After Layout Sep Bank Joint Ready Edge Bad _).
refine(ordered_after_tstore input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time B After Fields Key Early PL Layout Sep Bank Joint Fuel Ready Edge Bad _).
refine(ordered_after_accounts input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo j
D Sys At U P Time ltac:(lia) B After KeyGap Sep Bank Joint Ready Fuel Edge Bad _).
exact(ordered_range input ctxt s0 k x t j bs pl rows n bo arr tx log buf address msg fence first lo
D Fuel SP PL Mx Hit Arena Sep Bank Ready Good Run W Edge Bad Pending).
Qed.
End Qz28de.

Module Qz28df.
Import Qz8e9 Qz927.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz28c0 Qz21ae Qz21ad Qz258b Qz2092 Qz28ce Qz28cf Qz28de Qz2060 Qz28ca Qz205f Qz208f Qz182c Qz2515 Qz1f39 Qz21a8 Qz1f4d Qz8b7 Qz3 Qz138d Qz44f Qz1684 Qz1b3 Qzd52 Qz133e Qz18 Qz5d5 Qz10 Qz81 Qz5 Qz1e Qzc Qz8f2 Qz1631 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters.
Theorem order_routes input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->

readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
ordered_head x ->~ordered_head t ->
guest_arenas x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some j ->
joint_live bs pl rows n bo arr tx log builder msg fence first (dec_clock t) ->
Qz258b.log_pending s t j ->switch_writer after_destruct_reads s t j.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Post Pending.
pose proof(ordered_writers input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Pending)as Mid.
destruct(ordered_after_destruct input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time ltac:(lia)
(readable_same bs tx msg fence first x s eq_refl Ready)
(proj1(proj2 Before))
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x s eq_refl Good)
B After (storage_layout_frame _ x s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After eq_refl Layout) Post
(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Sep)
(selected_buffer _ x s eq_refl ltac:(change(clock x-1<=clock x);lia) Bank) Joint Edge Bad Mid)
as[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|].
destruct Pending as[Finish|(NC & _)];[now left|right;split;[exact NC|]].
destruct Other as((((((((Filter & Accounts) & Ext) & Store) & Self) & LoadNo) & Sstore) & Logs) & Kill).
destruct Filter as(AfterMem & Bytes).
destruct AfterMem as((((Bytes0 & NotEarly & Short & _) & _) & _) & _).
exists pc,op;refine(conj Pc(conj Fetch(conj NotEarly(conj Short _)))).
clear - Bytes Accounts Ext Store Self LoadNo Sstore Logs Kill.
unfold packet_writers in Bytes;cbn[List.In]in Bytes.
unfold after_destruct_reads;cbn[List.In];lia.
Qed.
End Qz28df.

Module Qz28e0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21b0 Qz2064 Qz21a8 Qz3 Qz1 Qz1af Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz189a Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz10 Qz40 Qz275f Qz81 Qz54 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).

Lemma clock_identifies_prefix {F}(head a b:state 64 F):
Qzf46.driver_prefix head a ->Qzf46.driver_prefix head b ->
clock a=clock b ->a=b.
Proof.
intros A B Eq.
set(C:=fun z:state 64 F=>clock z=clock a ->a=z).
assert(Trace:forall t,Qzf46.driver_prefix head t ->clock a<=clock t ->layout_trace head C t).
{ intros t P;induction P as[|x y Pr IH On Step];intro Le;[constructor|].
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock y<=clock x-1)in T.
exact(layout_next head C x y (IH ltac:(lia)) Pr On ltac:(unfold C;lia) Step). }
exact(trace_through head C a b (Trace a A (N.le_refl _)) B (fun _=>eq_refl) ltac:(lia) (eq_sym Eq)).
Qed.

Lemma finish_work {F}(s t mid:state 64 F) k:
code s=guest_table -> evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
evaluate(frame_step_select,before_selection s)=(None,mid) ->has_word mid(strlit "done")(n2w 1) ->
cleanup_step s t k.
Proof.
intros C E W Sel Done.
destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & fin & b & [= <-] & Body & B & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body B) as (mid0 & j & h & Select & J & Finish & H & ->).
change(evaluate(frame_step_select,before_selection s)=(None,mid0))in Select.
rewrite Select in Sel;injection Sel as ->.
destruct (frame_step_selection _ _ _ Select J) as [(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- exists mid,fin,h;split;[exact Select|];split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]].
change (k=2+(1+j+h)) in K;lia.
- destruct (frame_fetch_byte _ _ Call) as (byte & Byte).
assert (D:has_word u (strlit "done")(n2w 0)).
{ unfold has_word;rewrite (frame_call_preserves_done (frame_call_state (before_selection s) pc) u n C Call N).
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set (last:=st) in * end.
assert (Dl:has_word last (strlit "done")(n2w 0)).
{ unfold last,leave_local,has_word;cbn [set_locals set_var locals res_var].
repeat match goal with |- context [match ?x with Some _=>_ | None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold has_word in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.

Theorem exact_cleanup_switch {F}(head mid b:state 64 F):
mapped head ->reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->read_origin head mid b ->
exists x z j,Qzf46.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,z) /\enters_loop frame_guard z=true /\
clock z=clock b /\state_frame b=state_frame z /\
source_work statement_steps frame_iteration(dec_clock x)=Some j /\cleanup_step (dec_clock x)z j.
Proof.
intros M Hit Done Run (pre & next & Pr & Enter & Iter & Next & _ & _ & Tick & _).
destruct(reached_finish_selection head mid (proj1 M) Hit)as(x & Past & On & Sel).
set(z:=leave_local (dec_clock x)b(strlit "done")).
assert(Step:evaluate(frame_iteration,dec_clock x)=(None,z)).
{ unfold z.
change frame_iteration with (Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite (evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(frame_step_select,?st)]=>change(evaluate(frame_step_select,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite (proj2 (bool_decide_spec _) eq_refl);reflexivity.
}
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & W).
assert(Ident:z=next)by exact(clock_identifies_prefix head z next (prefix_next head x z Past On Step)
(prefix_next head pre next Pr Enter Iter) Tick).
exists x,z,j;refine(conj Past(conj On(conj Step(conj _ (conj eq_refl(conj eq_refl(conj W _))))))).
- now rewrite Ident.
- exact(finish_work (dec_clock x) z mid j (proj1(path_mapped _ _ _ _ M (buffer_prefix_reached head x Past))) Step W Sel Done).
Qed.
End Qz28e0.

Module Qz28e1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz275e Qz275d Qz28ce Qz2064 Qz3 Qz1 Qz150 Qz1ae0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3b8 Qzf46 Qzf Qz1da Qz2e5 Qz10 Qz15af Qze1 Qz81 Qz54 Qz13ae Qz330 Qze3 Qz5 Qz1e Qzc Qz1cec Qz142d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).

Lemma dispatch_route_exact {F}(u x:state 64 F):
follows_route dispatch_edges frame_iteration u frame_dispatch_call x ->
exists pc,eval u (gas_load(strlit "ev")0)=Some pc /\x=frame_call_state(before_selection u)pc.
Proof.
intros R.
destruct R as(q & a & Q & A & R);injection Q as <-.
destruct R as(q & b & Q & B & R);injection Q as <-.
assert(a=before_selection u).
{ exact(resume_before _ _ _ A). }
subst a.
destruct(seq_child_cases _ _ _ _ _ B)as[(_ & ->)|(Bad & _)];[|discriminate Bad].
destruct R as(q & c & Q & C & R);injection Q as <-.
destruct R as(q & d & Q & D & R);injection Q as <-.
destruct R as(q & e & Q & E & R);injection Q as <-.
destruct R as(q & f & Q & F0 & R);injection Q as <-.
destruct R as(q & g & Q & G & _ & ->);injection Q as <-.
inversion C;subst;inversion D;subst;inversion E;subst;inversion F0;subst;inversion G;subst.
match goal with H:eval _ (Const _) = Some _ |- _ =>injection H as <- end.
eexists;split;[|reflexivity];assumption.
Qed.

Lemma dispatch_not_cleanup {F}(u x y z:state 64 F) j:
follows_route dispatch_edges frame_iteration u frame_dispatch_call x ->
code x=guest_table ->evaluate(frame_dispatch_call,x)=(None,y) ->~cleanup_step u z j.
Proof.
intros Path Code Call (mid & t & r & Step & Done & _).
destruct(resume_selection u x y Path Code Call)as(v & Sel & Frame & T & Keys).
rewrite Step in Sel;injection Sel as <-.
unfold has_word in Done;rewrite(Keys _ (or_introl eq_refl))in Done.
pose proof(bind_same u (strlit "done")(n2w 0))as Off.
unfold has_word in Off;unfold before_selection in Done;rewrite Off in Done;discriminate Done.
Qed.

Import SourceSemantics.

(* The local pc and err bindings matter for dispatch. Reconstruct the
   actual step rather than identifying states from their memories. *)
Theorem exact_dispatch_switch (start sys head a b:state 64 HostMemory.HostMemory) (op:word 8) codes:
code start=guest_table ->reached Qz1e.entry_call start system_body sys ->
reached system_body sys driver head ->reached driver head frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->read_origin head a b ->
List.In(w2n op)codes ->~priced_stack_at a op ->
exists x y j,Qzf46.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
clock y=clock b /\state_frame b=state_frame y /\
source_work statement_steps frame_iteration(dec_clock x)=Some j /\
switch_writer codes (dec_clock x)y j.
Proof.
intros C Base Hd At Fetch Run (pre & next & _ & _ & _ & Next & _ & _ & Tick & _) I Price.
destruct(recover_relative_route _ _ _ _ system_body start sys a dispatch_iteration_route
ltac:(vm_compute;reflexivity) C Base (reached_trans _ _ _ _ _ _ Hd At))as(iter & Seen & R).
destruct(system_iteration_prefix start sys iter C Base Seen)as(h & x & Visit & Past & On & Eq).
assert(h=head)by(exact(unique_system_driver sys h head (path_code _ _ C _ _ Base) Visit Hd)).
subst h iter.
pose proof(path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Base (reached_trans _ _ _ _ _ _ Hd At)))as Code.
destruct(resume_iteration _ a b R Code Run)as(y & Step & Frame & T & Guard).
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & W).
exists x,y,j;refine(conj Past(conj On(conj Step(conj _ (conj T(conj (eq_sym Frame)(conj W _))))))).
- destruct(frame_loop_enter next Next)as(v & _ & _ & Pos).
unfold enters_loop in On|-*;rewrite Guard,T,Tick.
change(eval(dec_clock x)frame_guard)with(eval x frame_guard).
rewrite (proj2(N.eqb_neq _ _)Pos).
destruct(frame_loop_enter x ltac:(exact On))as(w & G & NW & _).
rewrite G in On|-*.
apply Bool.andb_true_iff in On;apply Bool.andb_true_iff;split;[exact(proj1 On)|reflexivity].
- right;split;[exact(dispatch_not_cleanup _ _ _ _ j R Code Run)|].
destruct(dispatch_route_exact _ _ R)as(pc & Pc & ->).
exists pc,op;refine(conj Pc(conj Fetch(conj _ (conj _ I)))).
+ intro Early;apply Price;right;left;exact Early.
+ intro Short;apply Price;right;right;exact Short.
Qed.
End Qz28e1.

Module Qz28e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz28e0 Qz28e1 Qz28ce Qz289f Qz2064 Qz8b7 Qz3 Qz1b3 Qz1b4 Qzf46 Qzf Qz18 Qz1da Qz2c Qz12fe Qz10 Qz15af Qz81 Qz5 Qz1e Qzc.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (read_head (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma exact_reads (start sys head:S) cut codes:
let main:=function_body guestFn_process_unchecked_system_transaction in
code start=guest_table ->mapped head ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
(forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
clock y=cut ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
switch_writer codes (dec_clock x)y j ->RH y) ->
boundary_reads bs pl rows n bo arr tx log builder msg fence first codes head cut.
Proof.
intros main C Mh Sys Path Read;split.
- intros a b Hit Done Run End Origin _ _ _.
destruct(exact_cleanup_switch head a b Mh Hit Done Run Origin)
as(x & y & j & Pr & On & Step & Next & Time & Frame & Work & Clean).
exact(read_frame bs pl rows n bo arr tx log builder msg fence first y b Frame
(Read x y j Pr On Step Next (eq_trans Time End) Work (or_introl Clean))).
- intros a b op Hit Fetch Run End Origin _ _ In.
assert(Recover:~priced_stack_at a op ->RH b).
{ intro Price.
destruct(exact_dispatch_switch start sys head a b op codes C Sys Path Hit Fetch Run Origin In Price)
as(x & y & j & Pr & On & Step & Next & Time & Frame & Work & Case).
exact(read_frame bs pl rows n bo arr tx log builder msg fence first y b Frame
(Read x y j Pr On Step Next (eq_trans Time End) Work Case)). }
split;[intros _ _ _ _ No _;exact(proj1(Recover No))|intros _ _ _ _ _ No;exact(proj2(Recover No))].
Qed.
End Residual.
End Qz28e2.

Module Qz28e3.
Import Qz25a8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz275e Qz275d Qz28ce Qz2064 Qz3 Qz1 Qz150 Qz1ae0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3b8 Qzf46 Qzf Qz1da Qz2e5 Qz10 Qz15af Qze1 Qz81 Qz54 Qz13ae Qz330 Qze3 Qz5 Qz1e Qzc Qz1cec Qz142d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import SourceSemantics.
Import Qz25a7 Qz22e5 Qz1b9 Qz22de Qz208f Qz15af Qz1582 Qz1594 Qze6a Qze6b.
Import Qz18 Qz15ac Qz28c0 Qz1afa Qz23cb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma switch_launch (s t:S) j:
mapped s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some j ->
switch_writer after_destruct_reads s t j ->
cleanup_step s t j \/record_launch s t.
Proof.
intros M Run W [Finish|(NC & pc & op & Pc & Fetch & NE & NS & Bytes)];[now left|right].
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(q & u & byte & k & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)(reached_root _ _)Run W NC Pc)as Site.
set(en:=frame_call_state(before_selection s)pc)in *.
assert(Early:~early_dispatch_exit en op)by exact NE.
assert(Short:~short_stack_at en op)by exact NS.
assert(Launch:w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250).
{ clear - Bytes.
unfold after_destruct_reads in Bytes;cbn[List.In]in Bytes;lia. }
exists pc,op,u;refine(conj Pc(conj Fetch(conj _(conj Launch(conj Site(conj Call End)))))).
intros [Paid|[E|Sh]];[|exact(Early E)|exact(Short Sh)].
clear - Paid Launch.
destruct Paid as[Test|[A|[A|[A|[([] & J)|([] & Sw)]]]]];try (cbn[jump_byte extended_swap_byte]in *;lia).
exact(launch_outside_stack_effect op Launch Test).
Qed.
End Qz28e3.

Module Qz28e4.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qzf64 Qzd4 Qz704 Qz6f5 Qz205d Qz1893 Qz188f Qz1f4a Qzf2 Qz4a Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qzf46 Qzf Qz1874 Qz1374 Qz2e5 Qz1b65 Qz188c Qz6f6 Qz3b9 Qz3ca Qz1375.
Import Qz28c9 Qz55 Qz54.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition published_mark (s:S):Prop:=
forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->saved_mark s r.

Lemma published_data (s t:S):memory_globals t=memory_globals s ->published_mark s ->published_mark t.
Proof.
intros Eq Old;unfold published_mark,saved_mark,gas_cell.
rewrite(f_equal fst Eq:memory t=memory s),(f_equal snd Eq:globals t=globals s);exact Old.
Qed.

Lemma publish_mark (entry final t:S) child cr sp prev:
w2n cr+104<=w2n child ->w2n sp<=w2n prev ->
gas_cell entry cr 48=panSem.Word sp ->gas_cell entry cr 8=panSem.Word prev ->
FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) ->
observed_equal entry final child cr ->memory_globals t=memory_globals final ->published_mark t.
Proof.
intros Gap Bound Saved Link C Obs Back;apply(published_data final t Back).
intros r R;rewrite C in R;injection R as <-;right.
change(w2n(theWord(gas_cell final cr 48))<=w2n(theWord(gas_cell final cr 8))).
assert(K:forall i,i<64 ->i<>32 ->gas_cell final cr i=gas_cell entry cr i).
{ intros i B D;exact(Obs _(band_observes_link child cr cr i Gap (or_introl eq_refl) B D)). }
rewrite !K by lia;rewrite Saved,Link;exact Bound.
Qed.
End Qz28e4.

Module Qz28e5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd4 Qz3 Qz1 Qz1273 Qz1272 Qz1271 Qz18 Qz1377 Qz5 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.


Definition deletion_extent {F}(s:state 64 F) ev:Prop:=
forall top,heap_ptr_at s top ->forall b len,relocated_segment s ev b len ->
24<=len /\w2n b+len<=w2n top.

Lemma ready_extent {F}(s:state 64 F) ev tab k n o c size stride:
gas_cell s ev 136=panSem.Word tab ->deletion_ready s tab k n o c size stride ->
deletion_extent s ev.
Proof.
intros Pub (keys & nodes & ord & pos & next & root & tag & cap & (_ & Head & Lay & _) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)
top Ptr b len (d & x & y & z & q & Sl & K0 & N0 & O0 & C0 & Bound & Low & -> & End).
rewrite Pub in Sl;injection Sl as <-.
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
rewrite(proj2 Ks)in K0;injection K0 as <-.
rewrite(proj2 Ns)in N0;injection N0 as <-.
rewrite(proj2 Os)in O0;injection O0 as <-.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in C0;injection C0 as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
destruct Place as[(_ & _ & _ & _ & A & _)|(_ & A & B & hp & H & U & _)].
- change(w2n heap_limit)with scratchStart in A;lia.
- unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;lia.
Qed.
End Qz28e5.

Module Qz28e6.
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
Import Qz28ca Qz28e5 Qz188c Qz1375 Qz1376 Qz159 Qz1377 Qz135f Qz670 Qzd4 Qz1273 Qz6c0 Qz3 Qz5 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma ordered_active_sep (s:state 64 HostMemory) ev rec tail:
packets_ordered s ((ev,rec)::tail) ->full_packet s ev rec ->tail_full s tail ->
active_sep s ev tail.
Proof.
intros (_ & Order) (tab & ok & on & oo & oc & size & stride & Pub & R & (Lo & ON & NK & KT & _) & _) Tl
tab0 st Tab St Sm p r b len I Rel a (Base & Bound).
rewrite Pub in Tab;injection Tab as <-.
destruct(ready_stride _ _ _ _ _ _ _ _ R)as(S8 & SB).
rewrite S8 in St;injection St as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst st.
destruct(Tl p r I)as(d & k & n & o & c & z & w & Pd & Rd & _).
assert(Low:w2n a+8<=scratchStart).
{ destruct R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (hp & Hp & _ & Limit) & _).
pose proof(ready_extent s p d k n o c z w Pd Rd hp Hp b len Rel)as(_ & End).
change(w2n hp<=scratchStart)in Limit;lia. }
intros keys nodes ord cap K N O C Small.
pose proof R as(keys' & nodes' & ord' & pos & next & root & tag & cap' & (O' & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as <-.
rewrite(proj2 Ns)in N;injection N as <-.
rewrite(proj2 Os)in O;injection O as <-.
change(w2n heap_limit)with scratchStart in *.
destruct Place as[(Ek & En & Eo & Ec & Hn & _)|(Sk & KE & NO & top & Pt & End & Limit)].
- subst ok on oo oc;unfold seg_apart;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.

assert(Seg:relocated_segment s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _ (conj eq_refl _))))))));lia. }
pose proof(Order _ _ (or_introl Seg) p r I b len (or_introl Rel))as Earlier.
unfold seg_apart;repeat split;left;lia.
Qed.
End Qz28e6.

Module Qz28e7.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qz188e Qz1959 Qz27e1 Qz21b0 Qz28ca Qz28e6 Qzd4 Qz188f Qz1376 Qz3d1 Qz8b1 Qz1be7 Qz1374 Qz188c Qz1b66 Qz1be6 Qz1981 Qz3b9 Qz3ca.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.

Definition packet_placement (t:S) ev rec :=
exists l,bank_placement t ev rec l /\gas_cell t ev 88=panSem.Word l.

Lemma launch_reassemble (start s t:S) ev rec tail root stack bs tx msg fence first:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
launch_result s t ev rec ->banked_launch_head start t ->ordered_head t ->
packet_state t ev rec tail ->parked_packets t tail ->
reserved_chain t bs tx msg fence first ((ev,rec)::tail) ->
packet_placement t ev rec ->
(~active_child t ev ->~packet_loss_shape t /\
forall c r,active_child t c ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->
full_packet t c r /\packet_placement t c r) ->
reserved_full_head start t bs tx msg fence first /\
forall c r frames,current_chain t c r frames ->frames=tail \/frames=(ev,rec)::tail.
Proof.
intros C N (Obs & _ & Route) Bank Order (Fp & Tl & Sep) Park Res Parent Child.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
destruct Route as[(Et & Ct & _)|(child & fresh & kind & m & Et & Ct & _ & _ & Below & NZ & Link & _)].
- destruct Parent as(l & Place & Slot).
split.
+ exact(reserved_pushed_head start t ev rec tail l bs tx msg fence first Bank
(conj Et(conj Ct Sp))Res Fp Tl Sep Place Slot Park).
+ intros c r frames (E & R & Chain).
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-;now left.
- assert(Diff:~active_child t ev).
{ unfold active_child in *;intro E;rewrite Et in E;injection E as <-.
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _);lia. }
destruct(Child Diff)as(Empty & Ready).
destruct(Ready child fresh Et Ct)as(Full & l & Place & Slot).
pose proof(spill_child t child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:current_chain t child fresh ((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(tail_full_push t ev rec tail Fp Tl)as All.
split.
+ refine(reserved_pushed_head start t child fresh _ l bs tx msg fence first Bank Ct0 _ Full All
(ordered_active_sep t child fresh _ (proj1(Order _ _ _ Ct0)) Full All) Place Slot
(conj Parent(conj Sep Park))).
destruct Res as(owns & T & Kept);exists owns;split;[exact T|].
intros p r [Pair|I] b len Rel.
* injection Pair as <- <-;exfalso;apply Empty;exists child;split;[exact Et|left;exists b,len;now left].
* exact(Kept p r I b len Rel).
+ intros c r frames (E & R & Chain).
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t child fresh _ Ch _ Chain)as Eq;injection Eq as <-;now right.
Qed.
End Qz28e7.

Module Qz28e8.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qzf64 Qz28ca Qz205d Qz1893 Qz188f Qz1f4a Qzf2 Qz4a Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qzf46 Qzf Qz1874 Qz1374 Qz2e5 Qz1b65 Qz188c Qz54 Qz6f6 Qz3b9 Qz3ca Qz1375.
Import Qz27e1 Qz21b0 Qz2233 Qz136c.
Import Qz28c9.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz28cb.
Import Parameters.

(* The gas proof already identifies the resumed caller or the exact
   published link. Only the packet headers require a new observation. *)
Lemma ordered_launch (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state s ev rec tail ->ordered_head s ->launch_result s t ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(~active_child t ev ->~packet_loss_shape t /\forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->saved_mark t r) ->ordered_head t.
Proof.
intros C N Pack Old (Obs & _ & Route) Cells Fresh.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(packet_headers_preserved s t ev rec Fr (proj1 Pack) Cells)as Parent.
destruct Route as[(Et & Ct & _)|(child & fresh & kind & msg & Et & Ct & _ & _ & Below & NZ & Link & _)].
- intros e top rest (E & R & Chain).
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & _ & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
pose proof(proj1(proj2 Pack))as Full.
split;[|exact(nested_mark_transport s t ev rec tail root stack N Obs (proj2(Old ev rec tail C)))].
apply(packets_ordered_back s t _ (proj1(Old ev rec tail C))).
intros p r [Pair|I].
+ injection Pair as <- <-;exact Parent.
+ destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fp).
exact(parked_allocations_high s t ev p r High Fp Above (Full p r I)).
- assert(Diff:~active_child t ev).
{ unfold active_child in *;intro E;rewrite Et in E;injection E as <-;lia. }
refine(ordered_push s t ev rec tail root stack child fresh kind msg C N Pack Old Et Ct (proj2(Fresh Diff) fresh Ct) NZ Link Obs Parent _).
intros b len Alloc;apply(proj1(Fresh Diff)).
+ exists child;split;[exact Et|left;exists b,len;exact Alloc].
Qed.
End Qz28e8.

Module Qz28e9.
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
Import Qz47f Qz27df Qz27e1 Qz3 Qz1 Qz2ec Qz2ee Qz1893 Qz188b Qzfb0 Qz1a9 Qz4a Qz2c2 Qzde Qz8b1 Qz480 Qz18 Qz2c Qz10 Qz81 Qz54 Qz474 Qz165f Qz5 Qz1c5c Qzc Qz3c3 Qze63.
Import Qz28e4.
Import Qz28e7 Qz68 Qzd4.
Import Qz1958 Qz1374.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Import Qz27e2 Qz21b0 Qz28e8 Qz28ca Qz28cb Qz188c Qz1b65 Qz1894 Qz1376 Qz159 Qz136c Qz1374 Qz3d1.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz188a.
Definition caller_placement (t:S) ev rec :=
packet_placement t ev rec /\ (active_child t ev ->executing_stack_state t ev rec) /\
(~active_child t ev ->forall base stack tail,nested_frames base stack ((ev,rec)::tail) ->parked_bank(memory t)ev rec tail=true).

Definition frozen_launch (a y:S) ev :=
forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory y p=memory a p.

Definition launch_evidence (s t:S) ev rec :=
launch_result s t ev rec /\ caller_placement t ev rec /\ frozen_launch s t ev /\ (~active_child t ev ->~packet_loss_shape t).
Definition launch_history (s t:S):Prop :=
ordered_head t /\ forall ev rec tail,current_chain s ev rec tail ->launch_evidence s t ev rec.

Theorem launch_order_dispatch op main(start a out:S)ev rec tail root stack hp:
current_chain a ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_state a ev rec tail ->ordered_head a ->heap_ptr_at a hp ->scratchStart<=w2n rec ->
List.In op [240;241;242;244;245;250] ->
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return r),y) ->
launch_result a y ev rec /\caller_placement y ev rec /\frozen_launch a y ev /\(~active_child y ev ->~packet_loss_shape y /\published_mark y)) ->
(forall h y exn,reached main start (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
launch_fault a y ev rec /\caller_placement y ev rec /\frozen_launch a y ev) ->
evaluate(frame_dispatch_call,a)=(None,out) ->ordered_head out /\launch_evidence a out ev rec.
Proof.
intros C N Pack Old Hp Low Kind Site Fetch M Fe Gap Success Failed Call.
enough(Aux:caller_placement out ev rec /\frozen_launch a out ev /\ (~active_child out ev ->~packet_loss_shape out /\published_mark out)).
{ destruct Aux as(Placed & Aux).
pose proof(activation_credit_dispatch op main start a out ev rec Kind Site Fetch M Fe Gap
(fun h y r V E R=>proj1(Success h y r V E R))
(fun h y ex V E R=>proj1(Failed h y ex V E R)) Call)as Meter.
exact(conj(ordered_launch a out ev rec tail root stack C N Pack Old Meter (proj1 Aux) (proj2 Aux))
(conj Meter(conj Placed(conj(proj1 Aux)(fun Lost=>proj1(proj2 Aux Lost)))))). }
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:activation_opcode op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(opcode_installed op Valid))as Fn.
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(handler_return_gen main start en z op _ _ rv (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & val & Visit & Eq & Eval & Fin).
change(caller_placement (state_frame z) ev rec /\frozen_launch a (state_frame z) ev /\ (~active_child (state_frame z) ev ->~packet_loss_shape (state_frame z) /\published_mark (state_frame z))).
rewrite Fin;exact(proj2(Success x y val Visit Eq Eval)).
- destruct(handler_exception_gen main start en z op _ _ exn (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Both:launch_fault a z ev rec /\caller_placement z ev rec /\frozen_launch a z ev).
{ change(launch_fault a (state_frame z) ev rec /\caller_placement (state_frame z) ev rec /\frozen_launch a (state_frame z) ev).
rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Bad & ((l & Pl & Slot) & Still & _) & Keep).
destruct Bad as(Ez & Cz & Bz & Obs & Len & Pay).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev";strlit "cur_cont"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
change(caller_placement (state_frame out) ev rec /\frozen_launch a (state_frame out) ev /\ (~active_child (state_frame out) ev ->~packet_loss_shape (state_frame out) /\published_mark (state_frame out))).
rewrite End;split.
{ change(caller_placement u ev rec).
split.
2:{ split.
2:{ intro No;apply False_ind;apply No;unfold active_child;rewrite Keys by(now left);exact Ez. }
intros _;exact(executing_stack_exception entry u ev rec err v Mz Fe Gap (Still Ez) Arg Exec). }
assert(Same:forall i,List.In i [8;88;232] ->gas_cell u ev i=gas_cell z ev i).
{ intros i I;unfold gas_cell;apply Words;split.
- intros off Off SameAddr;apply offset_equal in SameAddr;change(dimword 64)with 18446744073709551616 in *;
cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap). }
split.
+ intros p Own High;rewrite <-(Keep p Own High);apply Words.
exact(cell_handler_outside a ev rec hp p (full_pair a ev rec (proj1 Pack)) Fe Hp Low Own).
+ intros No;exfalso;apply No;change(active_child u ev);unfold active_child.
rewrite Keys by(now left);exact Ez.
Qed.
End Qz28e9.

Module Qz28ea.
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

Import Qz27e3 Qz2093 Qz20b0 Qz27e7 Qz27dd Qz27e2 Qz2815 Qz27e1 Qz1736 Qz21ad Qz20f8 Qz2092 Qz21bb Qz182c Qz2854 Qz2875 Qz2515 Qz1f39 Qz1f4d Qz8b7 Qz3 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz189a Qzd52 Qz133e Qzf46 Qzf45 Qzf Qz18 Qz1da Qzdf7 Qz2e5 Qz2ac Qz5d5 Qz10 Qz15af Qz81 Qz54 Qze3 Qz5 Qz15ac Qz1e Qzc Qz8f2 Qz63.
Import Qz2899 Qz289a Qz251a Qz21a8 Qz242a Qz2869 Qz2376 Qz2898 Qz2824 Qz480 Qz205f.
Import Qz188a Qz127b Qzfb0 Qz2c.
Import Qz289b Qz28e9 Qz21b0 Qz28cb Qz28ca Qz22de Qz3d1 Qz1374 Qz188c Qz159 Qz1981 Qz189f Qz1899 Qz1b65.
Import Qz28e4.
Import Qz28e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem ordered_activation_dispatch lower input ctxt s0 k sys x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
G x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
guest_arenas x ->metered_head x ->ordered_head x ->
record_launch (dec_clock x) y ->
(forall en (b:word 8) h z r ev rec tail,
(exists pc,en=frame_call_state(before_selection(dec_clock x))pc) ->
reached frame_iteration (dec_clock x) frame_dispatch_call en ->state_frame en=state_frame x ->
List.In(w2n b)[240;241;242;244;245;250] ->
current_chain x ev rec tail ->placed_frame_buffer x ev ->
reached frame_dispatch_call en (function_body(opcode_decl(w2n b))) h ->
state_frame h=state_frame en ->evaluate(function_body(opcode_decl(w2n b)),h)=(r,z) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
caller_placement z ev rec /\frozen_launch en z ev /\(~active_child z ev ->~packet_loss_shape z /\published_mark z)) ->
launch_history x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena
(base & credit & (_ & e & q & A & _ & Al & _) & _) Old
(pc & b & u & Pc & Fetch & Price & Kind & Site & Call & End) Rule.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
pose proof Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buffer & _).
pose proof(proj1 Live)as(E & R & _).
unfold active_child in E,A;rewrite E in A;injection A as <-.
assert(C:current_chain x ev rec tail)by exact(conj E(conj R Spill)).
destruct(proj2(proj1(proj1 Sep)) ev rec tail C)as((l & X) & _).
pose proof(xinv_data x en root stack ev rec tail l Nest eq_refl eq_refl X)as Xe.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof Arena as(hp & fp & sp & (Hp & _) & _).
assert(Bytes:List.In(w2n b)[240;241;242;244;245;250])by(cbn[List.In];intuition congruence).
assert(Mx:mapped en)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys
(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Pr)))).
enough(Facts:ordered_head u /\launch_evidence en u ev rec).
{ split;[exact(ordered_frame u y End(proj1 Facts))|].
intros e2 r2 rest (E2 & R2 & _).
rewrite E in E2;injection E2 as <-;rewrite R in R2;injection R2 as <-.
change(launch_evidence (state_frame x)(state_frame y) ev rec);rewrite End;exact(proj2 Facts). }
refine(launch_order_dispatch (w2n b) frame_dispatch_call en en u ev rec tail root stack hp
(conj E(conj R(spill_chain_memory x en ev rec _ eq_refl Spill))) Nest (proj1(proj2 Xe))
(ordered_frame x en eq_refl Old) Hp (executing_stack_floor x ev rec Live) Bytes
(reached_root _ _) Fetch Mx Fr Gap _ _ Call).
all:intros h z v Hit H Body;
pose proof(launch_outcome start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x kb en ev rec b h z _ D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order
Pr On Sep Bank Joint Gx Read Logs Layout Arena Bytes Site Buffer eq_refl Live Al Hit H Body)as Out;
pose proof(Rule en b h z _ ev rec tail (ex_intro _ pc eq_refl) Site eq_refl Bytes C Buffer Hit H Body)as Keep.
- exact(conj Out(Keep(or_introl(ex_intro _ v eq_refl)))).
- destruct(Keep(or_intror(ex_intro _ v eq_refl)))as(Pl & Hot & _).
exact(conj(Out eq_refl)(conj Pl Hot)).
Qed.
End Cleanup.
End Qz28ea.

Module Qz28eb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qz2486 Qz23cb Qz21ad Qz205f Qz21aa Qz2514 Qz22de Qz1f47 Qz266c Qz22e0 Qz22e1 Qz1f39 Qz266e Qz267a Qz266d Qz2690 Qzd4 Qz1376 Qz3d1 Qz8b1 Qz18 Qz1be6 Qz1981 Qz3b9.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition packet_header_change (s t:S) p:Prop:=
gas_cell t p 88<>gas_cell s p 88 \/gas_cell t p 136<>gas_cell s p 136 \/
(exists tab i,gas_cell s p 136=panSem.Word tab /\List.In i [32;40;48;80] /\gas_cell t tab i<>gas_cell s tab i) \/
(exists l i,gas_cell s p 88=panSem.Word l /\List.In i [0;16] /\gas_cell t l i<>gas_cell s l i).

Lemma header_change_needed (s t:S) p prev bs pl tx msg fence first:
reserved_chain s bs tx msg fence first [(p,prev)] ->full_packet s p prev ->
reserved_log s bs tx msg fence first p ->~suspended_loss s p msg ->
(parked_cache_overlap t p msg ->cache_step s t pl bs msg) ->suspended_loss t p msg ->packet_header_change s t p.
Proof.
intros Single Pk Log Clear Step Bad.
apply NNPP;intro No.
pose proof Pk as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(L:gas_cell t p 88=gas_cell s p 88)by(apply NNPP;intro N;apply No;now left).
assert(T:gas_cell t p 136=gas_cell s p 136)by(apply NNPP;intro N;apply No;right;now left).
assert(D:forall i,List.In i [32;40;48;80] ->gas_cell t tab i=gas_cell s tab i).
{ intros i I;apply NNPP;intro N;apply No;right;right;left;exists tab,i;auto. }
assert(V:forall l i,gas_cell s p 88=panSem.Word l ->List.In i [0;16] ->gas_cell t l i=gas_cell s l i).
{ intros l i Sl I;apply NNPP;intro N;apply No;right;right;right;exists l,i;auto. }
destruct Bad as[Conflict|(l & Sl & Tiny)].
- destruct(Step Conflict)as(hp & ws & item & next & Ptr & Live & Loc & Carry & New).
refine(cache_carry_packet s t bs pl tx msg fence first p prev [] hp ws item next Ptr Single Log Live Loc
(fun C=>Clear(or_introl C)) Carry New _ Conflict).
intros b len [Seg|(l & cap & Sl & Data & Size & Rest)].
+ left;exact(relocated_back_five s t p tab b len Name T D Seg).
+ right;exists l,cap;rewrite L in Sl;rewrite V in Data,Size by(cbn;auto);auto.
- rewrite L in Sl;rewrite V in Tiny by(cbn;auto);apply Clear;right;exists l;auto.
Qed.

Definition launch_damage (s t:S) pl bs p:Prop:=
cache_header_write s t pl bs \/packet_header_change s t p \/
(~active_child s p /\forall r,~parked_edge s r p).

Theorem launch_damage_needed start (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb p:
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reserved_full_head start s bs tx msg fence first ->readable_saved bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
suspended_clear s msg ->suspended_loss t p msg ->launch_damage s t pl bs p.
Proof.
intros EqWs Cs (((e & top & tail & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain)
Read ((Logs & _) & Clean & Capacity) Clear Loss.
destruct(classic(cache_header_write s t pl bs))as[Change|No];[now left|right].
assert(Step:parked_cache_overlap t p msg ->cache_step s t pl bs msg).
{ intros(w & next & _ & _ & _ & _ & New & _).
destruct Cs as(ws & item & _ & _ & PW & Placed & Loc & (Cache & _) & _).
pose proof Cache as(hp & Ptr & _ & _ & _ & K & (_ & At) & _ & Base & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
rewrite EqWs,K in Kw;injection Kw as <-.
destruct Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in At;rewrite Id in At;injection At as ->.
assert(Same:item=next).
{ apply(descriptor_same s t ws item next Cache New).
intro Ch;apply No;exists ws,item;auto 8. }
subst next;exists hp,ws,item,item;refine(conj Ptr(conj Cache(conj Loc(conj _ New)))).
intros X Away _;exact Away. }
assert(C:current_chain s e top tail)by exact(conj Act(conj Cur Spill)).
destruct(Full e top tail C)as((l & _ & (Active & Tf & _) & _) & _).
destruct(Chain e top tail C)as(owns & T & R).
destruct(classic(active_child s p))as[A|Not].
- left;unfold active_child in Act,A;rewrite Act in A;injection A as <-.
refine(header_change_needed s t e top bs pl tx msg fence first _ Active (Logs e Act) _ Step Loss).
+ exists owns;split;[exact T|];intros q v [Eq|[]];injection Eq as <- <-;apply R with(r:=top);now left.
+ intros[Bad|(v & V & Tiny)];[exact(Clean e Act Bad)|].
destruct Active as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (u & d & _ & _ & Sl & (D & _) & _) & _).
rewrite V in Sl;injection Sl as <-;exact(Capacity e Act v d V D Tiny).
- destruct(classic(exists r,parked_edge s r p))as[(r & Park)|None].
2:{ right;split;[exact Not|intros r H;apply None;now exists r]. }
left;pose proof Park as(ev & rec & fs & (A & B & Ch) & Edge).
unfold active_child in Act;rewrite Act in A;injection A as <-;rewrite Cur in B;injection B as <-.
pose proof(chain_determined s e top _ Spill _ Ch)as Eq;injection Eq as ->.
destruct(saved_position root stack e top fs r p N Edge)as(prev & I & _).
refine(header_change_needed s t p prev bs pl tx msg fence first _ (Tf p prev I)
(proj2(proj2(proj1(Read r p Park)))) (Clear r p Park) Step Loss).
exists owns;split;[exact T|];intros q v [E|[]];injection E as <- <-;apply R with(r:=prev);now right.
Qed.

Lemma classified_launch (start a y:S) bs pl rows n bo arr tx log buf address msg fence first lo kb r0 p:
mapped a ->record_launch (dec_clock a) y ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
reserved_full_head start a bs tx msg fence first ->readable_saved bs tx msg fence first a ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head a bs pl rows n bo arr tx log buf address msg fence first lo ->
suspended_clear a msg ->parked_edge y r0 p ->suspended_loss y p msg ->
launch_handler (dec_clock a) y (fun _ h t _=>
parked_edge t r0 p /\suspended_loss t p msg /\suspended_writer h t pl bs msg r0 p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\launch_damage a t pl bs p).
Proof.
intros M Launch Post Res Saved Cs Good Clear Edge Loss.
destruct(suspended_launch start a y bs pl rows n bo arr tx log buf address msg fence first lo r0 p
M Launch Post Res Saved Clear Edge Loss)
as(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & En & Hr & (Park & Damage & Writer & Eq) & Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj (conj Park(conj Damage(conj Writer(conj Eq _)))) Suffix))))))))).
refine(launch_damage_needed start a t bs pl rows n bo arr tx log buf address msg fence first lo kb p _ Cs Res Saved Good Clear Damage).
rewrite Eq,(f_equal globals En:globals h=globals a);reflexivity.
Qed.
End Qz28eb.

Module Qz28ec.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qzf64 Qz28eb Qz22e0 Qz22e1 Qz267a Qz2352 Qzd4 Qz4a Qzde Qz1376 Qz3d1 Qz1374 Qz3b9 Qz1375.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition deletion_header_change (s t:S) p:Prop:=
gas_cell t p 136<>gas_cell s p 136 \/
exists tab i,gas_cell s p 136=panSem.Word tab /\List.In i [32;40;48;80] /\gas_cell t tab i<>gas_cell s tab i.

Lemma older_headers (s t:S) ev p prev:
above_active_frame s t ev ->frame_record p ->w2n ev+280<=w2n prev ->
full_packet s p prev ->~packet_header_change s t p.
Proof.
intros Hi (_ & Roof & _) Gap (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _).
specialize(Above l L).
change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->gas_cell t q i=gas_cell s q i).
{ intros q i H Bound;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros[Bad|[Bad|[(u & i & U & I & Bad)|(u & i & U & I & Bad)]]].
- apply Bad;apply High;lia.
- apply Bad;apply High;lia.
- rewrite Tab in U;injection U as <-;apply Bad;apply High;cbn in I;lia.
- rewrite L in U;injection U as <-;apply Bad;apply High;cbn in I;lia.
Qed.

Lemma pushed_damage (s t:S) ev rec tail root stack child next r p pl bs:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->
current_chain t child next ((ev,rec)::tail) ->upper_switch s t ev rec ->
parked_edge t r p ->launch_damage s t pl bs p ->
cache_header_write s t pl bs \/ (r=next /\p=ev /\deletion_header_change s t ev).
Proof.
intros C N Full (Act & Cur & Spill) (Hi & _ & Log & Slots)
(ch & cr & rest & (A & B & Sp) & Edge) [Cache|Damage];[now left|right].
rewrite Act in A;injection A as <-;rewrite Cur in B;injection B as <-.
pose proof(chain_determined t child next _ Spill _ Sp)as Same;injection Same as <-.
destruct Edge as[Eq|Older].
- injection Eq as <- <-;split;[reflexivity|split;[reflexivity|]].
destruct Damage as[[Bad|[Tab|[Cell|(l & i & L & I & Lost)]]]|(No & _)].
+ exfalso;apply Bad;apply Slots;now left.
+ now left.
+ now right.
+ exfalso;apply Lost;apply(Log l L);cbn in I;lia.
+ exact(False_rect _ (No(proj1 C))).
- exfalso;destruct Damage as[Change|(_ & No)].
+ destruct(saved_position root stack ev rec tail r p N Older)as(prev & I & _).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Gap & Fr).
exact(older_headers s t ev p prev Hi Fr Gap (Full p prev I) Change).
+ apply(No r);exists ev,rec,tail;auto.
Qed.
End Qz28ec.

Module Qz28ed.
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
Import Qz2370 Qz2357 Qz236d Qzd4 Qz2c0 Qz2b5 Qz188a Qzd7b Qzf2 Qz4a Qz2c2 Qzde Qz8b1 Qz18a0 Qz4e7 Qz18 Qzdbc Qz2c4 Qze91 Qz2ac Qz3d2 Qzf57 Qze5f Qz81 Qz54 Qz55 Qz49e Qze43 Qze3 Qz5 Qz1e Qz86c Qzf56 Qz63.
Import Qz28e4 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma quiet_upper_mark input ctxt s0 k (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->quiet_generic_arguments s ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
published_mark t /\~active_child t ev /\forall a,w2n rec<=w2n a ->(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Quiet Run.
pose proof Ga as(ha & fa & sa & (_ & Fpa & Spa) & _ & _ & Floor0 & Fit & _).
pose proof Stack as((Ev & Old & Emp0 & _) & (base & cap & top & _ & _ & T & B & _) & _).
destruct Emp0 as(empty & Empty).
assert(Emp0:empty_word s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as <-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:separated_records ev rec [])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(saved_transfer_launch s t ev rec [] empty (proj1 Ms) Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & G & Addr & Stor & Zero & Mark & Keys & Len & Outer & Older & Qt & Args).
rewrite Spa in S0;injection S0 as <-.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Spa;injection Spa as <-.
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
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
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

assert(Q:quiet_transfer entry msg).
{ exact(upper_quiet_transfer site entry msg(w2n msg)Room(N.le_refl _)(mapped_addrs site entry Msite Men) HighCell (Qt Quiet)). }
destruct(quiet_start_links input ctxt s0 k entry final child cr msg out D
(reached_trans _ _ _ _ _ _ Root LocalStart) Ev' Cur' Fr Bottom Gap Ptr Q Body)as(ChildActive & CurF & Watch & _).
split.
{ refine(publish_mark entry final t child cr sp rec Gap B _ _ CurF Watch Final).
- apply Saved;unfold has_word;rewrite Slots by(cbn;auto);exact Mark.
- rewrite Marks by auto;unfold gas_cell;rewrite(f_equal memory AF:memory ready=memory opened);exact OldRec. }
split.
{ intro Same;unfold active_child in Same,ChildActive;rewrite(f_equal snd Final:globals t=globals final),ChildActive in Same;injection Same as <-;lia. }
intros a H Ne;rewrite(f_equal fst Final:memory t=memory final).
rewrite (Watch a),(HighCell a ltac:(lia));[apply Older;right;split;[lia|exact Ne]|].
split;[right;lia|].
intro Eq;subst a;rewrite frame_slot_offset in H by lia;lia.
Qed.

Lemma quiet_upper input ctxt s0 k (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->quiet_generic_arguments s ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
forall a,w2n rec<=w2n a ->(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Quiet Run.
exact(proj2(proj2(quiet_upper_mark input ctxt s0 k s t ev rec D Root Ms Ga Fr0 Gap0 Stack Quiet Run))).
Qed.
End Qz28ed.

Module Qz28ee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2228 Qz28ec Qz2234 Qz222a Qz189f Qz4a Qz1374 Qz136c Qz55 Qz5 Qz159.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma setup_deletion (s pre en t:S) ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
memory_globals pre=memory_globals en ->
(forall a,w2n rec<=w2n a ->(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory en a) ->~deletion_header_change s t ev.
Proof.
intros Nest X Hp Hi Ok Data Upper.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Packet:forall a,owned_packet_cell s ev a ->scratchStart<=w2n a ->memory pre a=memory s a).
{ intros a Own Floor.
destruct(reject_watch_seed s root stack ev rec tail l hp a Nest X Hp Hi Own Floor)as(Cls & _ & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Hi a Own Floor)as(_ & Hand & _).
exact(proj2(proj2(proj2(proj1 Ok rec a Fr Gap Cls Hand Cell)))). }

pose proof(proj1(proj1(proj2 X)))as(tab & k & nod & ord & cap & size & stride & Tab & _ &
(A & B & C & D & E) & _ & Above & _).
destruct Fr as(Floor & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Keep:forall a,owned_packet_cell s ev a ->w2n rec<=w2n a ->w2n a<=w2n ev+136 ->
scratchStart<=w2n a ->memory t a=memory s a).
{ intros a Own Low High F.
rewrite (Upper a Low),<-(f_equal fst Data:memory pre=memory en);[exact(Packet a Own F)|].
intros i I Eq;subst a;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;cbn in I;lia).
cbn in I;lia. }
intros[Lost|(u & i & U & I & Lost)].
- apply Lost;apply Keep.
+ left;exists tab;split;[exact Tab|right;now left].
+ rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Tab in U;injection U as <-.
assert(Small:i<=80)by(cbn in I;lia).
assert(Off:w2n(tab+n2w i)%w=w2n tab+i)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
apply Lost;apply Keep;try lia.
left;exists tab;split;[exact Tab|right;right;left;lia].
Qed.
End Qz28ee.

Module Qz28ef.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qz1c09 Qz236f Qz2514 Qz2234 Qz1f39 Qz266e Qz266d Qz2352 Qz188a Qz3d1 Qz8b1 Qz1b65 Qz55 Qz1be6 Qz3b9.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma prefix_parked_clear (start s pre t:S) ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:
reserved_full_head start s bs tx msg fence first ->readable_saved bs tx msg fence first s ->
suspended_clear s msg ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
executing_stack_state s ev rec ->executing_stack_state pre ev rec ->
upper_switch s pre ev rec ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
memory_globals pre=memory_globals t ->memaddrs t=memaddrs pre ->be t=be pre ->
suspended_clear t msg.
Proof.
intros (((e & top & tail & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain) Read Clear
(ws & item & L & _ & _ & _ & Loc & Prefix & _) ((A & C & _) & _) ((Et & Ct & _) & _) Up (_ & _ & Cache)
Eq D B r p (e1 & rec1 & tail1 & (A1 & C1 & Sp) & Edge) Loss.
unfold active_child in Act,A,Et;rewrite A in Act;injection Act as <-.
rewrite C in Cur;injection Cur as <-.
pose proof(f_equal snd Eq:globals pre=globals t)as G.
pose proof(f_equal fst Eq:memory pre=memory t)as Mem.
rewrite G in Et,Ct;rewrite Et in A1;injection A1 as <-;rewrite Ct in C1;injection C1 as <-.
assert(Cs:current_chain s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(upper_spill s pre ev rec tail root stack Cs N Up)as U.
pose proof(spill_chain_memory pre t ev rec _ (eq_sym Mem) U)as V.
pose proof(chain_determined t ev rec _ V _ Sp)as Same;injection Same as <-.
destruct(Full ev rec tail Cs)as((_ & _ & (_ & Tf & _) & _) & _).
pose proof(proj1 Prefix)as Live.
pose proof Live as(hp & Ptr & _).
pose proof(live_cache_same pre t ws item (proj1(Cache ws item kb Prefix)) (eq_sym Eq) D B)as New.
refine(suspended_carry s t ev rec tail root stack r p bs pl tx msg fence first hp ws item item Cs N Tf Edge _
(Chain ev rec tail Cs) Read Clear Ptr Live Loc _ New Loss).
- intros q High;rewrite <-Mem;exact(proj1 Up q High).
- intros X Away _;exact Away.
Qed.
End Qz28ef.

Module Qz28f0.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1890 Qzd4 Qz188a Qz1374 Qz71b Qz3b9 Qz1958.
Open Scope N_scope.
Import ListNotations.

Lemma popped_bank {F} (s t:state 64 F) ev rec tail base stack:
nested_frames base stack ((ev,rec)::tail) ->executing_stack_state s ev rec ->
parent_push_fits s ev ->
(forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i) ->
parked_bank(memory t)ev rec tail=true.
Proof.
intros Nest ((E & _ & _ & b & h & c & fp & top & B & H & C & Size & Lim & Floor & Gap & _) &
(b' & c' & ptr & B' & C' & _ & Bound & Side) & _) Fits Keep.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-.
unfold parent_push_fits,cell_nat in Fits;rewrite H,C in Fits;cbn in Fits.
rewrite <-(Keep 8 ltac:(cbn;auto)) in B.
rewrite <-(Keep 16 ltac:(cbn;auto)) in H.
rewrite <-(Keep 232 ltac:(cbn;auto)) in C.
unfold parked_bank;apply Bool.andb_true_iff;split.
- exact(proj2(proj2(active_bank_from_fields t base stack ev rec tail b h c ptr Nest B H C Gap Side Size Lim Bound))(proj1 Fits)).
- apply N.leb_le;change(scratchStart<=w2n(theWord(gas_cell t ev 8)));rewrite B;exact Floor.
Qed.
End Qz28f0.

Module Qz28f1.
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
Import Qz21bc Qz1c13 Qz21bf Qz1f4b Qz2233 Qz21ab Qz21ad Qz2084 Qz21c0 Qz222a Qz1f39 Qz8b7 Qz189f Qz184e Qz200f Qz1f4a Qz4a Qzde Qz8b1 Qzd52 Qz1aff Qz1374 Qz2c Qz136c Qz1981 Qzf0d Qz5 Qz2228 Qz3c9 Qz1b44.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Import Qz159 Qz28e9 Qz2234 Qz21b0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context (s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack ((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:heap_ptr_at s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Hypothesis Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo.

Lemma frozen_rejection:
rejection_tail pre t ev ->frozen_launch s t ev /\active_child t ev.
Proof.
intros Tail.
destruct(nested_frame_geometry _ _ _ N0)as((Fr & Gap & _) & _).
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
memory t x=memory s x /\active_child t ev).
{ intros x Own High.
destruct(reject_watch_seed s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_ & Hand & _).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away (proj1 Ok rec x Fr Gap Cls Hand Cell))
as((_ & ((Et & _) & _) & _ & Eq) & _).
exact(conj Eq Et). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
refine(proj2(Keep (ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma frozen_publication:
(forall q,w2n rec<=w2n q ->(forall i,List.In i [144;152;216] ->q<>(ev+n2w i)%w) ->memory t q=memory pre q) ->frozen_launch s t ev.
Proof.
intros Upper q Own High.
destruct(nested_frame_geometry _ _ _ N0)as((Fr & Gap & _) & _).
destruct(reject_watch_seed s root stack ev rec tail l hp q N0 X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N0 X Hp Hi q Own High)as(_ & Hand & _ & Low & _).
rewrite Upper by (first [exact Low|intros i I;apply Away;cbn in I|-*;tauto]).
exact(proj2(proj2(proj2(proj1 Ok rec q Fr Gap Cls Hand Cell)))).
Qed.
End Prefix.
End Qz28f1.

Module Qz28f2.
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
Import Qz21bc Qz1c13 Qz21bf Qz1f4b Qz2233 Qz21ab Qz21ad Qz2084 Qz21c0 Qz222a Qz1f39 Qz8b7 Qz189f Qz184e Qz200f Qz1f4a Qz4a Qzde Qz8b1 Qzd52 Qz1aff Qz1374 Qz2c Qz136c Qz1981 Qzf0d Qz5 Qz2228 Qz3c9 Qz1b44.
Import Qz28f0 Qz71b Qz188a.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Import Qz159 Qz28e9 Qz2234 Qz21b0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzd4 Qz188e Qz1895 Qz28e7 Qz1cfd.
Lemma watched_placement (s t:S) ev rec tail l:
frame_record ev ->w2n rec+104<=w2n ev ->xinv ev rec tail l s ->
(forall a,copy_clear ev rec a ->handler_outside ev rec a ->
(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) ->
cellP s ev rec a(memory s a) ->cellP t ev rec a(memory s a)) ->
frozen_launch s t ev ->caller_placement t ev rec.
Proof.
intros Fr Gap (Stack & (Full & _) & Pl & L) Watch Keep.
destruct Fr as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct Full as(tab & keys & nodes & ord & cap & size & stride & Name & _ &
(Ord & Node & Keys & Low & _) & (log & data & count & lim & Log & _ & _ & Fit & _) & Bound & Before & _).
rewrite L in Log;injection Log as <-.
specialize(Before l L).
assert(H:w2n rec+104<=w2n l)by lia.
assert(Slot:gas_cell t ev 88=panSem.Word l).
{ unfold gas_cell;rewrite Keep;[exact L|left;exists tab;split;[exact Name|now left]|].
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Window:forall a,w2n rec+104<=w2n a ->w2n a+8<=w2n l+24 ->cellP t ev rec a(memory s a)).
{ intros a A B.
assert(Dist:forall i,i<=232 ->a<>(ev+n2w i)%w).
{ intros i I Eq;subst a;rewrite frame_slot_offset in B by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply Watch.
- unfold copy_clear,kept_class,operand_untouched;repeat split;try lia;
try (apply Dist;lia);intros i I;apply Dist;cbn[List.In]in I;intuition lia.
- split;[intros i I;apply Dist;cbn[List.In]in I;intuition lia|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply Dist;unfold refund_frame_fields in I;cbn[List.In]in I;intuition lia.
- split;[exact Stack|split;[|reflexivity]].
intros base c Bb Cc;specialize(Pl base c Bb Cc);lia. }
split.
2:{ pose proof(proj1(Window l H ltac:(lia)))as Live;split;[intros _;exact Live|intro No;exfalso;exact(No(proj1(proj1 Live)))]. }
exists l;split;[|exact Slot].
intros base c Bb Cc.
destruct(Window l H ltac:(lia))as(((_ & _ & _ & b & height & limit & fp & top & W & _ & V & _ & Size & _) &
(bb & cc & sp & B0 & C0 & _ & _ & Side) & _) & _).
rewrite Bb in B0,W;rewrite Cc in C0,V;injection B0 as <-;injection W as <-;injection C0 as <-;injection V as <-.
destruct Side as[Below|Above];[right;lia|].
destruct(N.le_gt_cases (w2n base) (w2n l+16))as[In|After].
- pose proof(proj1(proj2(Window base Above ltac:(lia))) base c Bb Cc);lia.
- assert(F:w2n(l+n2w 16)%w=w2n l+16)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
pose proof(proj1(proj2(Window (l+n2w 16)%w ltac:(lia) ltac:(lia))) base c Bb Cc);lia.
Qed.

Import Qz28f1 Qz68.
Section Prefix.
Context (s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack ((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:heap_ptr_at s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Hypothesis Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo.


Lemma rejected_placement:
rejection_tail pre t ev ->caller_placement t ev rec.
Proof.
intros Tail.
destruct(nested_frame_geometry _ _ _ N0)as((Fr & Gap & _) & _).
refine(watched_placement s t ev rec tail l Fr Gap X _ (proj1(frozen_rejection s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp N0 X Hp Hi Ok Tail))).
intros a Clear Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec a Fr Gap Clear Away (proj1 Ok rec a Fr Gap Clear Hand Cell)))).
Qed.

Lemma published_placement:
executing_stack_state pre ev rec ->parent_push_fits pre ev ->
~active_child t ev ->
(forall q,w2n rec<=w2n q ->(forall i,List.In i [144;152;216] ->q<>(ev+n2w i)%w) ->memory t q=memory pre q) ->
caller_placement t ev rec.
Proof.
intros Live Fit Diff Upper.
destruct(nested_frame_geometry _ _ _ N0)as((Fr & Gap & _) & _).
assert(Mid:frozen_launch s pre ev).
{ intros q Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N0 X Hp Hi q Own High)as(_ & Hand & _ & Low & _).
destruct(reject_watch_seed s root stack ev rec tail l hp q N0 X Hp Hi Own High)as(Cls & Away & Cell).
exact(proj2(proj2(proj2(proj1 Ok rec q Fr Gap Cls Hand Cell)))). }
destruct(watched_placement s pre ev rec tail l Fr Gap X
(fun a Cls Hand _ Cell=>proj2(proj1 Ok rec a Fr Gap Cls Hand Cell)) Mid)as((v & P & V) & _).
assert(Same:forall i,i<=232 ->i<>144 ->i<>152 ->i<>216 ->gas_cell t ev i=gas_cell pre ev i).
{ intros i B A D E;unfold gas_cell;apply Upper.
- destruct Fr as(_ & R & _);change scratchEnd with 2965299200 in R.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros j J Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn[List.In]in J;intuition lia. }
split.
2:{ split;[contradiction|]. intros _ base st older Nest.
apply(Qz28f0.popped_bank pre t ev rec older base st Nest Live Fit).
intros i I;apply Same;cbn[List.In]in I;intuition lia. }
exists v;split;[|rewrite Same by lia;exact V].
intros b c B C;rewrite Same in B,C by lia;exact(P b c B C).
Qed.
End Prefix.
End Qz28f2.

Module Qz28f3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz477 Qz2230 Qz222a Qz1b4d Qz1b4b Qz2231 Qz21b0 Qz2229 Qz21b7 Qz3 Qz1 Qz1a9 Qzde Qz8b1 Qz480 Qz3de Qze0 Qz18 Qz186f Qz872 Qz2c Qz2ac Qz5d5 Qz10 Qzf57 Qz1c17 Qz81 Qz54 Qz55 Qz1cc Qz165f Qze3 Qz5 Qz1e Qzc Qz86c Qzf6b.
Import Qz28e4.
Import Qz28f2 Qz28e7.
Import Qz71b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz28f1 Qz28e9 Qz28ed Qz2234 Qz2228 Qz188a Qz1374 Qz159 Qz189f Qz23d7 Qz23 Qz4a Qz63 Qz1aff Qz136c.

Lemma frozen_quiet input ctxt s0 k lower (s h t:S) f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(function_body f)h ->lower<=clock t ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
(forall pre rr,evaluate(started_prefix(function_body f),h)=(rr,pre) ->launch_flow rr ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
(forall pre,evaluate(started_prefix(function_body f),h)=(None,pre) ->parent_push_fits pre ev) ->
evaluate(function_body f,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
caller_placement t ev rec /\frozen_launch s t ev /\(~active_child t ev ->~packet_loss_shape t /\published_mark t).
Proof.
intros D start U P Hit Time Kind Nest X Hp Hi Ready RoomFit HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Stack:forall pre (en:S) rr,evaluate(started_prefix(function_body f),h)=(rr,pre) ->launch_flow rr ->
memory_globals pre=memory_globals en ->executing_stack_state en ev rec).
{ intros pre en rr Pre L Data.
apply(executing_stack_data pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):Qz136c.owned_packet_cell s ev(ev+n2w 88)%w)as Own.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_ & Hand & _).
destruct(reject_watch_seed s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls & Away & Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(started_prefix(function_body f),h)=(rr,pre) ->launch_flow rr ->
rejection_tail pre t ev ->caller_placement t ev rec /\frozen_launch s t ev /\(~active_child t ev ->~packet_loss_shape t /\published_mark t)).
{ intros pre rr Pre L Tail.
destruct(frozen_rejection s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi (Ready pre rr Pre L) Tail)as(K & E).
split;[exact(rejected_placement s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi (Ready pre rr Pre L) Tail)|].
split;[exact K|intro No;contradiction]. }
assert(Ga:forall en mid rr,reached(function_body f)h begin_generic en ->
evaluate(begin_generic,en)=(rr,mid) ->guest_arenas en).
{ intros en mid rr R Eval.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Hit R) ltac:(lia)). }
assert(K:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f))=fst(started_parts(operand_suffix op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0 & Op0 & Args).
assert(Cut:prefix_target started_mark [] (function_body f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f)))Qz1b4b.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct Flow as[(value & ->)|(exn & ->)].
- destruct(checked_call_post op0 _ h t value Op0 Args Cut Mh HRun)as(pre & en & mid & flag & post & fin & Prefix & Data & R & E & Q & One & Fp0 & Mp & Tail & Exit).
pose proof(Stack pre en None Prefix Logic.I Data)as St.
pose proof(proj1 St)as(A & Cur & (empty & Empty) & _).
pose proof(Ga en mid _ R E)as Arena.
destruct(classic(flag=ValWord(n2w 1)))as[Success|Fail].
2:{ refine(Reject pre None Prefix Logic.I _).
exact(rejection_tail_sound h pre en mid post fin t f ev flag value Mh Prefix Data R
(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E Fail) Fp0 Mp Tail Exit). }
pose proof(One Success)as Eq;rewrite Success in E.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Reach.
split.
+ refine(published_placement s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi (Ready pre None Prefix Logic.I) (Stack pre pre None Prefix Logic.I eq_refl) (RoomFit pre Prefix) _ _).
{ unfold active_child;rewrite(f_equal globals Eq:globals t=globals mid);exact(proj1(proj2(quiet_upper_mark input ctxt s0 k en mid ev rec D Reach (path_mapped _ _ _ _ Mh R) Arena Fr Gap St Q E))). }
intros q Low Away;rewrite(f_equal (@memory 64 _) Eq:memory t=memory mid),(f_equal fst Data:memory pre=memory en).
exact(quiet_upper input ctxt s0 k en mid ev rec D Reach (path_mapped _ _ _ _ Mh R) Arena Fr Gap St Q E q Low Away).
+ split.
* refine(frozen_publication s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi (Ready pre None Prefix Logic.I) _).
intros q Low Away;rewrite(f_equal (@memory 64 _) Eq:memory t=memory mid),(f_equal fst Data:memory pre=memory en).
exact(quiet_upper input ctxt s0 k en mid ev rec D Reach (path_mapped _ _ _ _ Mh R) Arena Fr Gap St Q E q Low Away).
* intros _;split;[|exact(published_data mid t (f_equal (@memory_globals _) Eq) (proj1(quiet_upper_mark input ctxt s0 k en mid ev rec D Reach (path_mapped _ _ _ _ Mh R) Arena Fr Gap St Q E)))];intro Bad.
pose proof Arena as(hp0 & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Fit & _).
pose proof(proj1(proj2 St))as(base & cap & top & _ & _ & T & Bound & _).
rewrite Sp in T;injection T as <-.
refine(push_no_packet_loss input ctxt s0 k en mid ev rec [] D Reach A Arena
(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp (conj Fit Bound))))) (conj Fr(conj Gap _)) (or_introl Q) E
(packet_loss_data t mid (f_equal(@memory_globals _)Eq) Bad)).
intros a I;inversion I.
- destruct(checked_throw op0 _ h t exn Op0 Args Cut Mh HRun)as[Early|(pre & en & mid & Prefix & Data & R & Q & E & F)].
+ exact(Reject t _ Early eq_refl (rejection_tail_same t ev)).
+ pose proof(proj1(Stack pre en None Prefix Logic.I Data))as(A & Cur & Empty & _).
exact(Reject pre None Prefix Logic.I (throw_generic_tail h pre en mid t f ev exn Mh Prefix Data R A Empty (Ga en mid _ R E) E F)).
Qed.
End Qz28f3.

Module Qz28f4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz20f7 Qz223e Qz25ee Qz1c32 Qz1f39 Qz8b7 Qzd52 Qz159.
Open Scope N_scope.

Lemma fresh_storage {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fresh_step x y ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After (hp & stop & Frame & Keys & Hi) (ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
pose proof Cache as(_ & _ & _ & top & _ & _ & _ & (Ht & _ & _ & BT & TF & FM & MF & FH & _) & _).
unfold heap_ptr_at in H,Ht;rewrite H in Ht;injection Ht as <-.
apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
intros q _ Bound;apply Keep;lia.
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
exact(cache_prefix_heap_only x y ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp stop Cache H Ptr Al Bounds Keys D B Keep).
- refine(rows_heap_step x y hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Frame _ Before After).
intros k [<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.
End Qz28f4.

Module Qz28f5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2243 Qz2351 Qz2360 Qz2699 Qz1f39 Qz21a8 Qz8b7 Qz3 Qz1197 Qz188a Qz44f Qz23 Qzd52 Qz1300 Qz18 Qzdf7 Qz12fe Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz1cc Qze3 Qz5 Qz1e Qz8f2 Qz173.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\
(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
split;[exact(record_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run Key)|].
destruct Key as(target & Addr & Mode).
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
destruct Idx as(RM & C & Idx).
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intro L.
exact(setup_lookup_storage address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After (executing_stack_data x en ev rec eq_refl St) RM C Idx Order Addr Mode Run
(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End Qz28f5.

Module Qz28f6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qze6b Qz4f5 Qz1a8 Qz21be Qz21bf Qz2506 Qz1cfe Qz2351 Qz21e6 Qz21c1 Qz2226 Qz1ac0 Qzd4 Qz3 Qzfcc Qz3c9 Qzd7b Qz4a Qzde Qz50 Qz2c8 Qz8b1 Qz127b Qz1aff Qz477 Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz123b Qz31e Qz479 Qz55 Qz6f5 Qz491 Qz1cc Qz71b Qz5 Qz173 Qz63 Qz68.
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
Lemma fits_store (x z:state 64 F) dst val r:
slot_write[72;184]dst val=true ->active_child x ev ->
evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->parent_push_fits x ev ->parent_push_fits z ev.
Proof.
intros Sq Ev Run Flow Fits.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev ptr v Sq Ev A V)as(i & wv & In & -> & ->).

apply(fits_fields x z ev Fits);intros j J;unfold gas_cell;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.

Local Abbreviation Entry:=(fun x=>Live x /\record_words o x rec).
Local Abbreviation Inv:=(fun x=>Entry x /\parent_push_fits x ev).

Lemma entry_transfer:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Entry x ->Entry z.
Proof.
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B (((Reg & Cell) & Px) & Bf & Ga).
assert(H:operand_heap x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(regions_operand o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold above_active_frame;intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }

intros x z E D B (Base & W);split;[exact(T x z E D B Base)|].
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact(W i I).
Qed.

Theorem checked_room_suffix (e:state 64 F) stmt bnd extra special suffix:
checked_extra_effects special(effect_function bnd 5)suffix=true ->
(forall f,bnd f=true ->launch_bnd f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(member_name setup_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation stmt e Inv site f args) ->
(forall q,special q=true ->launch_store q=false ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
preserves_phrase stmt e Inv q) ->
preserves_phrase stmt e Inv suffix.
Proof.
intros Check Class M Writers Special.
assert(T0:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B (Base & Fits);split;[exact(entry_transfer x z E D B Base)|].
apply(fits_fields x z ev Fits);intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }
refine(checked_extra_effects_sound _ e Inv T0 _(checked_function_invocation _ _ Inv T0 bnd _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as((Ix & W) & Fits).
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
+ apply bool_decide_spec in Chg;split.
2:{ subst f;apply(fits_fields x z ev Fits);intros i I;unfold gas_cell.
apply(charge_gas_keeps_cell x z args p ls rt r0 ev (proj1 Mx) Ev Enter Body Fl);
intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
split;[split|apply Step;rewrite Chg;reflexivity].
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
+ apply bool_decide_spec in Pop;split.
2:{ subst f;exact(pop_keeps_room x z ev rec args p ls rt r0 Mx Fr Sx Enter Body Fl Fits). }
split;[split|apply Step;rewrite Pop;reflexivity].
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
2:{ apply(fits_fields x z ev Fits);intros i I;unfold gas_cell.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
apply Mem;left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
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
destruct Full as((Ix & W0) & Fits);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split.
2:{ exact(fits_store x z _ _ r0 Sp (proj1(proj1(proj1(proj2(proj1(proj1 Ix)))))) Body Fl Fits). }
split.
2:{ intros i I;rewrite <- (W0 i I).
exact(record_store ev rec Fr Gap x z _ _ r0 Sp (proj1(proj1(proj1(proj2(proj1(proj1 Ix)))))) Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W & Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(light_launch_store_keep x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

Theorem checked_room_setup (e y:state 64 F) stmt bnd extra special:
(exists k sh args suffix,stmt=DecCall k sh(strlit "stack_pop")args suffix /\

checked_extra_effects special(effect_function bnd 5)suffix=true) ->
(forall f,bnd f=true ->launch_bnd f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(member_name setup_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation stmt e Inv site f args) ->
(forall q,special q=true ->launch_store q=false ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
preserves_phrase stmt e Inv q) ->
Entry e ->evaluate(stmt,e)=(None,y) ->Inv y.
Proof.
intros (key & sh & es & tail & -> & Check) Class M Writers Special Seed Run.
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in *.
pose proof(proj1(proj2(proj1(proj1(proj1 Seed)))))as St.
refine(start_with_pop e y key sh es tail ev rec Entry M Fr St entry_transfer _
(checked_room_suffix e stmt bnd extra special tail Check Class M Writers Special) Seed Run).
assert(Here:calls_here stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At (Ix & W) Enter Body Fl.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
split;[split|].
- exact(setup_stack o bs tx msg fence first ev rec a Fr Gap Clear P Move stmt e stmt (strlit "stack_pop") es M (or_intror eq_refl) Here x p ls rt r z At (proj1 Ix) Enter Body Fl).
- exact(proj2(buffer_arenas_stack_invocation stmt e ev rec M Fr stmt (strlit "stack_pop") es ltac:(auto) Here x p ls rt r z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
- intros i I;exact(proj2(saved_writer_cell stmt e ev rec (rec+n2w i)%w _ M Fr Gap (or_introl(ex_intro _ i(conj I eq_refl)))
stmt (strlit "stack_pop") es eq_refl Here x p ls rt r z At (conj Sx(W i I)) Enter Body Fl)).
Qed.

Theorem quiet_room_setup (e y:state 64 F) f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,member_name setup_writers f=true ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e Inv site f args) ->
Entry e ->evaluate(started_prefix(function_body f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
refine(checked_room_setup e y _ launch_bnd (fun _=>false) launch_store _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros;now left.
- intros site f args _ [W|W];[exact(Writers site f args W)|discriminate W].
- intros;congruence.
Qed.
End Prefix.
End Qz28f6.

Module Qz28f7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2506 Qz2243 Qz165e Qzd4 Qz3 Qz1197 Qz1899 Qz188a Qzf98 Qz44f Qz4a Qzde Qz127b Qz23 Qz1abc Qz473 Qz1300 Qz18 Qzdf7 Qz12fe Qz1b1e Qz2ac Qz5d5 Qz31e Qz81 Qz1cc Qz71b Qze3 Qz5 Qz1cbf Qz1e Qz173 Qz63.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fits_scratch (x z:S) ev:
frame_record ev ->parent_push_fits x ev ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->parent_push_fits z ev.
Proof.
intros (L & H & _) Fit K.
change(scratchStart<=w2n ev)in L;change scratchEnd with 2965299200 in H.
apply(fits_fields x z ev Fit);intros i I;unfold gas_cell;apply K.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma fits_extend (start x z:S) site ev rec args p ls rt r:
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->placed_frame_buffer x ev ->guest_arenas x ->
Qz81.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
parent_push_fits x ev ->parent_push_fits z ev.
Proof.
intros Cs Root Here Mx Fe Gap Sx Bf Ba Enter Body Fl.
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
destruct(expand_facts u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).

intros Fits;apply(fits_fields x z ev Fits);intros i I;unfold gas_cell;apply Hz.
all: pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
try (intro Eq;apply(f_equal w2n)in Eq);
rewrite ?frame_slot_offset in * by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma fits_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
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
lookup_arg bs tx (set_locals ls(dec_clock x)) ->frame_record ev ->parent_push_fits x ev ->parent_push_fits z ev.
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
intros (_ & H & _) Fits;apply(fits_fields x z ev Fits);intros i I;unfold gas_cell.
change scratchEnd with 2965299200 in H.
assert(Bound:w2n rec<=w2n(ev+n2w i)%w)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys en z target v (ev+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Path U P Time Sponge Idx Order Addr Mode Sp (N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound) Run).
Qed.
End Qz28f7.

Module Qz28f8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz222b Qz222c Qz2238 Qz26a1 Qz1f39 Qz165e Qz8b7 Qz3 Qzf98 Qzde Qz127b Qz1abc Qzd52 Qz473 Qz1aff Qz1f22 Qzf45 Qz18 Qz1b1e Qz31e Qz81 Qz5 Qz1e Qz173 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Section Writers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Layout:=(fun x:S=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma expand_storage (x t:S) ev rec addr site args p ls rt r:
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec addr ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz81.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_driver_memory x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev ->
cellP x ev rec addr(memory x addr) ->Layout x ->Layout t.
Proof.
intros Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Cell LayoutX.
assert(Seed:setup_live x bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr x).
{ split;[split;[intros owns T;exists owns;auto|exact Cell]|split;auto]. }
destruct(setup_expand start x t x ev rec bs pl rows n bo arr tx log buf address msg fence first lo addr site args p ls rt r
Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Seed)as(_ & _ & Data).
apply(setup_storage start x t bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
pose proof(proj1 Cell)as Sx.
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
pose proof LayoutX as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _) & _).
intros ws _ _ q _ Bound;apply Low;change(w2n hp<=scratchStart)in Max;lia.
Qed.

Lemma warm_storage (x z:S) ev rec a args p ls rt r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
placed_frame_buffer x ev ->guest_arenas x ->cellP x ev rec a(memory x a) ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
setup_key (set_locals ls(dec_clock x)) ev ->Layout x ->Layout z.
Proof.
intros M Fr Gap Clear Before After Root Bf Ga Cell Enter Body Fl Key LayoutX.
assert(Seed:setup_context x bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(setup_warm_call x bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt r
M Fr Gap Clear Before After Seed Enter Body Fl Key)as((_ & Data & _) & _).
apply(setup_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
destruct Key as(addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body). }
intros ws Low Top.
exact(setup_warm_band en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws
M (proj1(proj1(proj1 Cell))) Fr (root_driver_memory_frame x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root) Arg Body Low Top).
Qed.
End Writers.
End Qz28f8.

Module Qz28f9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz2506 Qz28f4 Qz222d Qz235a Qz21c2 Qz2243 Qz2362 Qz21bb Qz223a Qz235c Qz223e Qz2363 Qz28f5 Qz2351 Qz2360 Qz269e Qz21c0 Qz28f6 Qz28f7 Qz222b Qz222c Qz2238 Qz21c1 Qz28f8 Qz1f39 Qz21a8 Qz2237 Qz8b7 Qzd4 Qz3 Qz1197 Qzf94 Qzf90 Qz188a Qz44f Qzde Qz2c8 Qz127b Qz23 Qzd52 Qz1aff Qz1bee Qzf21 Qzf45 Qz18 Qzdf7 Qze89 Qz12fe Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz55 Qz1cc Qz71b Qze3 Qz5 Qz1e Qz8f2 Qzf73 Qz173 Qz2072 Qz2070 Qz63 Qz68.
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

Lemma quiet_storage_room start h pre f0 ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached Qz1e.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(None,pre) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\(Layout x ->Layout z) /\(parent_push_fits x ev ->parent_push_fits z ev)) ->
Tables s ->Live ev rec (ev+n2w 112)%w pre /\parent_push_fits pre ev.
Proof.
intros Kind Hit H Run Before After M0 Buffer Arena M Fr Gap Stack
LayoutS Init Safe Price Layout Lookup Seed.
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
set(Extra:=fun x=>Layout x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:(((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec) /\parent_push_fits pre ev).
{ destruct Result as((((W & _ & R) & Bg) & _) & Fit);exact(conj(conj(conj W R)Bg)Fit). }
refine(quiet_room_setup s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 Kind Mh _ _ Run).
- intros site f args Name Here x p ls rt v z Visit ((((WaX & Lx0 & Other) & BgX) & Rx) & Fit) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->parent_push_fits z ev ->
(((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec) /\parent_push_fits z ev).
{ intros ((W & T) & Bg) R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(fits_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Fit). }
3:{ exact(expand_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2 Lx) CellX Lx0). }
2:{ exact(record_trans s x z rec Rx (record_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply member_name_in in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(started_prefix(function_body f0))h q y ->
Live ev rec a y ->Qz81.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(Layout y ->Layout z') /\(parent_push_fits y ev ->parent_push_fits z' ev)).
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
pose proof Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
4:{ exact(fits_scratch x z ev Fr Fit High). }
3:{ exact(warm_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(record_trans s x z rec Rx (record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)). }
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
enough(Z:Live ev rec a z /\record_words s z rec /\Layout z /\parent_push_fits z ev).
{ destruct Z as(L & R & Lay & Room);exact(Join L R Lay Room). }
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\Layout y /\parent_push_fits y ev) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E D B (Lu & Ru & Su & Room);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ split;[|apply(fits_fields u y ev Room);intros;unfold gas_cell;now rewrite(f_equal fst E:memory y=memory u)].
refine(refund_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory u y _) Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su & Room);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(fresh_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)|destruct Fresh as(_ & _ & _ & _ & Hi);exact(fits_scratch u y ev Fr Room Hi)]].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass & KeepFit).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(conj(Pass (storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0))(KeepFit Fit)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass & KeepFit).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)(KeepFit Fit)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(storage_layout_frame start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun k _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
Lemma quiet_room_prefix input ctxt s0 k sys lower h pre f0 ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(None,pre) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Live ev rec (ev+n2w 112)%w pre /\parent_push_fits pre ev.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(quiet_priced_sites s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init (proj1 Seed))as Pricing.
refine(quiet_storage_room start h pre f0 ev rec kb Kind (reached_trans _ _ _ _ _ _ Sys Hit) H Exec
Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing _ Seed).
intros site args x p ls rt v z.
intros St0 Handles Here Visit Enter Run Key.
destruct(record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap St0 Handles Here Visit Enter Run Key)as(R & L).
refine(conj R(conj L _)).
exact(fits_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Hit U P Time Sponge Order Gap St0 Handles Here Visit Enter Run Key Fr).
Qed.
End Loss.
End Qz28f9.

Module Qz28fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf64 Qz1c09 Qz2370 Qz236f Qz2358 Qz28eb Qz20b2 Qz2359 Qz2353 Qz205f Qz2243 Qz223f Qz235f Qz28ec Qz26b0 Qz2363 Qz2364 Qz28ed Qz251b Qz2351 Qz2360 Qz2234 Qz236a Qz22e0 Qz28ee Qz2238 Qz1f39 Qz21a8 Qz268f Qz266d Qz28ef Qz2352 Qz236b Qz1f4d Qz8b7 Qzd4 Qz3 Qz188a Qz44f Qz1a9 Qz1b3 Qze50 Qz3d1 Qz8b1 Qz480 Qz23 Qz1aac Qzd52 Qz133e Qz477 Qzf45 Qz18 Qz1374 Qz2ac Qz1b65 Qz5d5 Qzf57 Qz81 Qz54 Qz55 Qz1cc Qz1be6 Qze3 Qz5 Qz1e Qz8f2 Qz86c Qz63.
Import Qz28f3 Qz28e9 Qz21b0 Qz186f.
Import Qz28e4.
Import Qz28e7.
Import Qz28f9 Qz2515 Qz129f.
Open Scope N_scope.

Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Lemma quiet_order_fields input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
transaction_fields_after_record x tx ->readable_launcher bs tx msg fence first (dec_clock x) ->
forall d op h t ret ev cont,
reached frame_iteration (dec_clock x) frame_dispatch_call d ->state_frame d=state_frame x ->
(op=244 \/op=250) ->reached frame_dispatch_call d(function_body(opcode_decl op))h ->
state_frame h=state_frame d ->active_child x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cont) ->
evaluate(function_body(opcode_decl op),h)=(ret,t) ->
(exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->
caller_placement t ev cont /\frozen_launch d t ev /\(~active_child t ev ->~packet_loss_shape t /\published_mark t).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _) Joint TxOrder Old
d op h t ret active cont LocalSite Frame Op LocalHit HH Act CT Run Flow0.
assert(H:state_frame h=state_frame(dec_clock x))by exact(eq_trans HH Frame).
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(storage_layout_frame start x (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(active_child x ev)in Ev;unfold active_child in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold active_child in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite (f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite (f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(initialized_dispatch_key_order input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(active=ev)by(change(active_child x ev)in Ev;unfold active_child in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
cbn[dec_clock set_clock globals]in Cur;rewrite Cur in CT;injection CT as <-.
change(caller_placement t ev rec /\frozen_launch (state_frame d)t ev /\(~active_child t ev ->~packet_loss_shape t /\published_mark t));rewrite Frame.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.

assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
refine(frozen_quiet input ctxt s0 k lower (dec_clock x) h t (opcode_decl op) ret ev rec root stack tail l hp
bs pl rows n bo arr tx log buf address msg fence first lo D U P
(reached_trans _ _ _ _ _ _ Sys Hit) Lt Kind Nest Xs Hp Hi _ _ Run Flow0).
2:{ intros pre Exec.
exact(proj2(Qz28f9.quiet_room_prefix (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre (opcode_decl op) ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Exec
Before After Buf Arena Mx Fr Gap (proj1 Xs) LayoutTick (ex_intro _ aa(ex_intro _ ak Linked))
(conj Ix(conj TxOrder (proj1(proj2 Old)))))). }
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(lookup_failure_impossible input ctxt s0 k sys (dec_clock x) d op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(reduce_lookup (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(reduce_price (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(quiet_setup_failure (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick
(ex_intro _ aa(ex_intro _ ak Linked)) h (opcode_decl op) pre r _ eq_refl
(reached_trans _ _ _ _ _ _ Site LocalHit) LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }

Qed.
End Setup.
End Qz28fa.

Module Qz28fb.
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

Import Qz27e3 Qz2093 Qz20b0 Qz27e7 Qz27dd Qz27e2 Qz2815 Qz27e1 Qz1736 Qz21ad Qz20f8 Qz2092 Qz21bb Qz182c Qz2854 Qz2875 Qz1f39 Qz1f4d Qz8b7 Qz3 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz189a Qzd52 Qz133e Qzf46 Qzf45 Qzf Qz18 Qz1da Qzdf7 Qz2e5 Qz2ac Qz5d5 Qz10 Qz15af Qz81 Qz54 Qze3 Qz5 Qz15ac Qz1e Qzc Qz8f2 Qz63.
Import Qz2899 Qz289a Qz251a Qz21a8 Qz242a Qz2869 Qz2376 Qz2898 Qz2824 Qz480 Qz205f.
Import Qz188a Qz127b Qzfb0 Qz2c.
Import Qz289b Qz28e9 Qz21b0 Qz28cb Qz28ca Qz22de Qz3d1 Qz1374 Qz188c Qz159 Qz1981 Qz189f Qz1899 Qz1b65.
Import Qz28ea Qz28fa.
Import Qz28e4.
Import Qz28e7.
Import Qz2515.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem ordered_after_quiet lower input ctxt s0 k sys x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
G x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
guest_arenas x ->metered_head x ->ordered_head x ->
record_launch (dec_clock x) y ->
(forall en (b:word 8) h z r ev rec tail,
(exists pc,en=frame_call_state(before_selection(dec_clock x))pc) ->
reached frame_iteration (dec_clock x) frame_dispatch_call en ->state_frame en=state_frame x ->
List.In(w2n b)[240;241;242;245] ->
current_chain x ev rec tail ->placed_frame_buffer x ev ->
reached frame_dispatch_call en (function_body(opcode_decl(w2n b))) h ->
state_frame h=state_frame en ->evaluate(function_body(opcode_decl(w2n b)),h)=(r,z) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
caller_placement z ev rec /\frozen_launch en z ev /\(~active_child z ev ->~packet_loss_shape z /\published_mark z)) ->
launch_history x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch Rule.
refine(ordered_activation_dispatch start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint
Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:{ refine(Rule en b h z r ev rec tail Pc Site Frame _ C Buffer Hit H Body Flow).
cbn[List.In]in Kind|-*;intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Pr))as Visit.
destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
exact(quiet_order_fields bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia) KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx))) (readable_same bs tx msg fence first x (dec_clock x) eq_refl Read)
en (w2n b) h z r ev rec Site Frame Quiet Hit H (proj1 C) (proj1(proj2 C)) Body Flow).
Qed.
End Cleanup.
End Qz28fb.

Module Qz28fc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2351 Qz2360 Qz2699 Qz1f39 Qz21a8 Qz8b7 Qz3 Qz1197 Qz188a Qz44f Qz23 Qzd52 Qz1300 Qz18 Qzdf7 Qz12fe Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz1cc Qze3 Qz5 Qz1e Qz8f2 Qz173.
Import Qz2387 Qz2243 Qzde Qz1b56 Qzfc.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma funds_record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(before_mark funds_mark(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\
(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Fr Gap St Handles Here At Enter Run Key.
split;[exact(proj1(funds_record_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run Key))|].
destruct Key as(target & Addr & Mode).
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
destruct Idx as(RM & C & Idx).
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intro L.
exact(setup_lookup_storage address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After (executing_stack_data x en ev rec eq_refl St) RM C Idx Order Addr Mode Run
(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End Qz28fc.

Module Qz28fd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2377 Qz21bf Qz2378 Qz237e Qz2244 Qz2243 Qz2362 Qz21bb Qz2517 Qz2522 Qz22eb Qz2351 Qz240b Qz2240 Qz2238 Qz1f39 Qz8b7 Qz1b56 Qzd4 Qz3 Qz1 Qz1197 Qz44f Qz4a Qzde Qzfc Qz8b1 Qz480 Qz23 Qzd52 Qz12bc Qz1aff Qzf45 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz1e Qz173 Qz63 Qz4f.
Import Qz2523 Qz2685 Qz229a Qz26aa Qz20f7 Qz21ab Qz2680 Qz1c13 Qz8b8 Qz1ebf Qz2151 Qz1c5b Qz1f1e Qz11c8.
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


Theorem paid_account_storage input ctxt s0 k sys h op ev rec a lower kb:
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
(f=strlit "get_account" ->sender_site site=true) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender LayoutX.
pose proof(proj1(readable_paid_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender))as((_ & ((Rz & Cz) & _) & _) & _).
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof LiveX as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique x ws item w q (proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0 (Rz rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
enough(Band:setter_band x z ws bs)by(intros q0 Lo Hi;apply Band;lia).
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

pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:lookup_key en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys en z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Addr Low End (proj1(proj1 Ix))).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End (proj1(proj1 Ix)) Work Floor Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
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

destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(alive_band ws input ctxt s0 k sys en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After Layout (proj1 Ix) Addr KeyArg Low End Work Run).
Qed.
End Loss.
End Qz28fd.

Module Qz28fe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz2506 Qz2227 Qz2351 Qz28f6 Qz2241 Qz2240 Qz21c1 Qz1b56 Qzd4 Qz3 Qz3c9 Qz4a Qzde Qz2c8 Qzfc Qz127b Qz1c19 Qz1bec Qz18 Qz872 Qz2ac Qz498 Qz31e Qz479 Qz71b Qz5 Qz173 Qz63 Qz68.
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
Local Abbreviation Entry:=(fun x=>Live x /\record_words o x rec).

Local Abbreviation Inv:=(fun x=>Entry x /\parent_push_fits x ev).

Theorem paid_room_setup (e y:state 64 F) f0:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
preserves_invocation(before_mark funds_mark(function_body f0))e Inv site f args) ->
Entry e ->evaluate(before_mark funds_mark(function_body f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(checked_room_setup o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ no_getter extra sender_special _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros f B;unfold no_getter in B;apply andb_true_iff in B as[B Ne].
unfold call_bnd,cc_bnd in B;unfold extra;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+ apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args _ [Wr|Ext] Here.
+ refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+ unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
* apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
* apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At ((Ix & W) & Fits) En Body Flow.
split;[split|].
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
all:(
pose proof(path_mapped _ _ _ _ M At)as Mx;
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev;
destruct En as(vs & _ & Look & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1c19.charge_lookup Look)as ->;
destruct state_charge_writes_checked as(A & K & Fw);
pose proof(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r0 (proj1 Mx) Ev A K Fw charge_cw Body)as Keep).
2:{ apply(fits_fields x z ev Fits);intros i I;unfold gas_cell;apply Keep;intros j J Eq.
apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia. }
intros i I;rewrite <-(W i I);unfold gas_cell;apply Keep;intros j J Eq.
pose proof(record_low ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No T;refine(sender_leaf _ e Inv q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End Qz28fe.

Module Qz28ff.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz2506 Qz28f4 Qz223b Qz28fc Qz235a Qz28fd Qz21c2 Qz2243 Qz2362 Qz28fe Qz2387 Qz21bb Qz223a Qz235c Qz223e Qz2523 Qz22eb Qz2351 Qz2360 Qz269e Qz21c0 Qz264f Qz28f7 Qz222b Qz222c Qz2238 Qz21c1 Qz28f8 Qz1f39 Qz21a8 Qz8b7 Qz1b56 Qzd4 Qz3 Qz1197 Qzf94 Qzf90 Qz1899 Qz188a Qz44f Qz4a Qzde Qz2c8 Qzfc Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qz1aff Qz1bee Qzf21 Qzf45 Qz1300 Qz18 Qzdf7 Qze89 Qz12fe Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz55 Qz71b Qze3 Qz5 Qz1cbf Qz1e Qz8f2 Qzf73 Qz173 Qz2070 Qz63 Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Lemma funds_fits_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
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
lookup_arg bs tx (set_locals ls(dec_clock x)) ->frame_record ev ->parent_push_fits x ev ->parent_push_fits z ev.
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
intros (_ & H & _) Fits;apply(fits_fields x z ev Fits);intros i I;unfold gas_cell.
change scratchEnd with 2965299200 in H.
assert(Bound:w2n rec<=w2n(ev+n2w i)%w)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys en z target v (ev+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Path U P Time Sponge Idx Order Addr Mode Sp (N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound) Run).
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

Lemma paid_room_prefix input ctxt s0 k sys lower h pre op ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
Live ev rec (ev+n2w 112)%w pre /\parent_push_fits pre ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(paid_sites_at s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init (proj1 Seed) Fr Stack)as Price.

pose proof(fun site args x p ls rt v z=>funds_record_storage address lo kb buf input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(M:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
assert(Ev:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(readable_paid_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec (ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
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
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:(((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec) /\parent_push_fits pre ev).
{ destruct Result as((((W & _ & R) & Bg) & _) & Fit);exact(conj(conj(conj W R)Bg)Fit). }
refine(paid_room_setup s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 Kind Mh _ _ Run).
- intros site f args Name Here Sender x p ls rt v z Visit ((((WaX & Lx0 & Other) & BgX) & Rx) & Fit) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->parent_push_fits z ev ->
(((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec) /\parent_push_fits z ev).
{ intros ((W & T) & Bg) R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(fits_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Fit). }
3:{ exact(expand_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2 Lx) CellX Lx0). }
2:{ exact(record_trans s x z rec Rx (record_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply member_name_in in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(before_mark funds_mark(function_body f0))h q y ->
Live ev rec a y ->Qz81.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(LayoutAt y ->LayoutAt z') /\(parent_push_fits y ev ->parent_push_fits z' ev)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
destruct(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key)as(R & L).
refine(conj R(conj L _)).
exact(funds_fits_lookup input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Floor Order Gap St Ix Here' Path Enter' Body' Key Fr). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
apply Join;[exact Lz|exact(record_trans s x z rec Rx W)| |].
2:{ apply(fits_fields x z ev Fit);intros off Bound.
exact(proj2(proj2(paid_account_slot off ltac:(lia) s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender))). }
exact(paid_account_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Lx0). }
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
pose proof Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
4:{ exact(fits_scratch x z ev Fr Fit High). }
3:{ exact(warm_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(record_trans s x z rec Rx (record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark funds_mark(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\LayoutAt z /\parent_push_fits z ev).
{ destruct Z as(L & R & Lay & Room);exact(Join L R Lay Room). }
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\LayoutAt y /\parent_push_fits y ev) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E Dom B (Lu & Ru & Su & Room);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ split;[|apply(fits_fields u y ev Room);intros;unfold gas_cell;now rewrite(f_equal fst E:memory y=memory u)].
refine(refund_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory u y _) Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su & Room);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(fresh_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)|destruct Fresh as(_ & _ & _ & _ & Hi);exact(fits_scratch u y ev Fr Room Hi)]].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass & KeepFit).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(conj(Pass (storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0))(KeepFit Fit)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass & KeepFit).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)(KeepFit Fit)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(storage_layout_frame start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun k _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qz28ff.
